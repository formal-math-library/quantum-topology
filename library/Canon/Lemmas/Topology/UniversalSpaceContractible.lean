import Canon.Lemmas.Topology.ClassifyingSpaceBar
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible

/-!
# The universal space of a group is contractible

The universal space `EG = (⊔ₙ G^{n+1} × Δⁿ) / ∼` of a group `G` is the union of the cones, with
apex the vertex `[e]`, on its simplices: the point `x` of the simplex `[g₀, …, gₙ]` and a height
`s` give the point `(1 - s, s x)` of the simplex `[e, g₀, …, gₙ]`.  At height `1` this is the
point `x` itself and at height `0` the vertex `[e]`, so the cones contract `EG` to a point
(`UniversalSpace.instContractibleSpace`).
-/

universe u

open TopologicalSpace Topology unitInterval

namespace stdSimplex

variable {m n : ℕ}

/-- The point `(1 - s, s x₀, …, s xₙ)` of the standard simplex of one dimension more: the point
at height `s` of the segment from the vertex `0` to the point `x` of the opposite face. -/
noncomputable def cone (s : I) (x : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨(1 - (s : ℝ)) • Pi.single 0 1 + (s : ℝ) • FunOnFinite.linearMap ℝ ℝ Fin.succ x,
    convex_stdSimplex ℝ (Fin (n + 2)) (single_mem_stdSimplex ℝ 0) (stdSimplex.map Fin.succ x).2
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))⟩

/-- As a function, `cone s x` is `1 - s` times the vertex `0` plus `s` times the point `x` pushed
forward along `Fin.succ`. -/
theorem cone_coe (s : I) (x : stdSimplex ℝ (Fin (n + 1))) :
    ⇑(cone s x) = (1 - (s : ℝ)) • Pi.single 0 1 + (s : ℝ) • FunOnFinite.linearMap ℝ ℝ Fin.succ x :=
  rfl

/-- At height `1` the point `cone 1 x` is the point `x` of the face opposite to the vertex `0`. -/
theorem cone_one (x : stdSimplex ℝ (Fin (n + 1))) : cone 1 x = stdSimplex.map Fin.succ x := by
  ext i
  simp [cone_coe]

/-- At height `0` the point `cone 0 x` is the vertex `0`. -/
theorem cone_zero (x : stdSimplex ℝ (Fin (n + 1))) : cone 0 x = stdSimplex.vertex 0 := by
  ext i
  simp [cone_coe]

/-- A monotone map of index sets, extended by a new least index that goes to the new least
index. -/
def consOrderHom (θ : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.cases 0 fun i ↦ (θ i).succ
  monotone' i j hij := by
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        simp only [Fin.cases_succ]
        exact Fin.succ_le_succ_iff.2 (θ.monotone (Fin.succ_le_succ_iff.1 hij))

/-- The extension `consOrderHom θ` restricts to `θ` on the old indices: `consOrderHom θ ∘ Fin.succ =
Fin.succ ∘ θ`. -/
theorem consOrderHom_comp_succ (θ : Fin (m + 1) →o Fin (n + 1)) :
    ⇑(consOrderHom θ) ∘ Fin.succ = Fin.succ ∘ θ :=
  rfl

/-- The cone construction commutes with the maps of simplices of monotone maps of the index
sets. -/
theorem map_cone (θ : Fin (m + 1) →o Fin (n + 1)) (s : I) (x : stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex.map (consOrderHom θ) (cone s x) = cone s (stdSimplex.map θ x) := by
  apply stdSimplex.ext
  rw [stdSimplex.map_coe, cone_coe, cone_coe, map_add, map_smul, map_smul,
    FunOnFinite.linearMap_piSingle, stdSimplex.map_coe, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← FunOnFinite.linearMap_comp, ← FunOnFinite.linearMap_comp]
  rfl

/-- The point `cone s x` depends continuously on the pair `(x, s)`. -/
theorem continuous_cone : Continuous fun p : stdSimplex ℝ (Fin (n + 1)) × I ↦ cone p.2 p.1 := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul
      ((FunOnFinite.continuous_linearMap ℝ ℝ Fin.succ).comp
        (continuous_subtype_val.comp continuous_fst)))

end stdSimplex

namespace UniversalSpace

variable {G : Type u}

/-- The cone, with a new first entry `e`, on a point of a simplex: the point `(1 - s, s x)` of
the simplex `[e, g₀, …, gₙ]`. -/
noncomputable def coneCell [One G] (s : I) (c : Cells G) : Cells G :=
  ⟨c.1 + 1, Fin.cons 1 c.2.1, stdSimplex.cone s c.2.2⟩

/-- The cone map of the universal space at height `s`: it carries the point `x` of the simplex
`[g₀, …, gₙ]` to the point `(1 - s, s x)` of the simplex `[e, g₀, …, gₙ]`. -/
noncomputable def coneMap [One G] (s : I) : UniversalSpace G → UniversalSpace G :=
  Quot.lift (fun c ↦ mk (coneCell s c)) (by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    have e := mk_comp (stdSimplex.consOrderHom θ) (Fin.cons 1 g : Fin (n + 2) → G)
      (stdSimplex.cone s x)
    rw [stdSimplex.map_cone] at e
    refine Eq.trans (congrArg (fun k ↦ mk ⟨m + 1, k, stdSimplex.cone s x⟩) (funext fun i ↦ ?_)) e
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl)

/-- The cone map at height `s` sends the point of the universal space given by a point `c` of a
simplex to the point given by `coneCell s c`. -/
theorem coneMap_mk [One G] (s : I) (c : Cells G) : coneMap s (mk c) = mk (coneCell s c) :=
  rfl

/-- At height `1` the cone map is the identity. -/
theorem coneMap_one [One G] (p : UniversalSpace G) : coneMap 1 p = p := by
  obtain ⟨n, g, x, rfl⟩ := exists_mk_eq p
  rw [coneMap_mk]
  change mk ⟨n + 1, Fin.cons 1 g, stdSimplex.cone 1 x⟩ = _
  rw [stdSimplex.cone_one]
  exact (mk_comp (Fin.succOrderEmb (n + 1)).toOrderHom (Fin.cons 1 g : Fin (n + 2) → G) x).symm

/-- At height `0` the cone map is constant, at the vertex `[e]`. -/
theorem coneMap_zero [One G] (p : UniversalSpace G) :
    coneMap 0 p = mk ⟨0, fun _ ↦ 1, stdSimplex.vertex 0⟩ := by
  obtain ⟨n, g, x, rfl⟩ := exists_mk_eq p
  rw [coneMap_mk]
  change mk ⟨n + 1, Fin.cons 1 g, stdSimplex.cone 0 x⟩ = _
  rw [stdSimplex.cone_zero]
  have e := mk_comp (⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ : Fin 1 →o Fin (n + 2))
    (Fin.cons 1 g : Fin (n + 2) → G) (stdSimplex.vertex 0)
  rw [show stdSimplex.map (⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ : Fin 1 →o Fin (n + 2))
    (stdSimplex.vertex (0 : Fin 1)) = (stdSimplex.vertex 0 : stdSimplex ℝ (Fin (n + 2))) from
    stdSimplex.map_vertex _ _] at e
  exact e.symm

section Topology

variable [TopologicalSpace G] [One G]

/-- The point `coneCell s c` depends continuously on the pair `(c, s)`. -/
theorem continuous_coneCell : Continuous fun q : Cells G × I ↦ coneCell q.2 q.1 := by
  have h : Continuous fun r : Σ n : ℕ, ((Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1))) × I ↦
      coneCell r.2.2 ⟨r.1, r.2.1⟩ := by
    refine continuous_sigma fun n ↦ ?_
    have h1 : Continuous fun a : ((Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1))) × I ↦
        (Fin.cons 1 a.1.1 : Fin (n + 2) → G) :=
      continuous_pi fun i ↦ by
        induction i using Fin.cases with
        | zero => exact continuous_const
        | succ i => exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun a : ((Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1))) × I ↦
        stdSimplex.cone a.2 a.1.2 :=
      stdSimplex.continuous_cone.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (@continuous_sigmaMk ℕ (fun n : ℕ ↦ (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)))
      _ (n + 1)).comp (h1.prodMk h2)
  exact h.comp (Homeomorph.sigmaProdDistrib :
    (Σ n : ℕ, (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1))) × I ≃ₜ _).continuous

/-- The cone maps of a point of the universal space, as a path of heights. -/
noncomputable def conePath (p : UniversalSpace G) : C(I, UniversalSpace G) where
  toFun s := coneMap s p
  continuous_toFun := by
    obtain ⟨n, g, x, rfl⟩ := exists_mk_eq p
    exact (simplex (Fin.cons 1 g : Fin (n + 2) → G)).continuous.comp
      (stdSimplex.continuous_cone.comp (continuous_const.prodMk continuous_id))

/-- The path `conePath p` depends continuously on the point `p` of the universal space. -/
theorem continuous_conePath :
    Continuous (conePath : UniversalSpace G → C(I, UniversalSpace G)) := by
  refine continuous_coinduced_dom.2 (continuous_from_compactlyGenerated _ fun S g ↦ ?_)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : S × I ↦ coneCell q.2 (g q.1) :=
    continuous_coneCell.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)
  have hc := @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Cells G)) _ _ _ continuous_mk
    (continuous_compactlyGenerated_of_compactSpace.{u} h)
  exact hc

/-- The cone maps depend continuously on the point and the height together. -/
theorem continuous_coneMap : Continuous fun q : UniversalSpace G × I ↦ coneMap q.2 q.1 :=
  ContinuousMap.continuous_uncurry_of_continuous ⟨conePath, continuous_conePath⟩

/-- The universal space of a group is contractible. -/
instance instContractibleSpace : ContractibleSpace (UniversalSpace G) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨mk ⟨0, fun _ ↦ 1, stdSimplex.vertex 0⟩, ⟨{
    toFun := fun q ↦ coneMap (σ q.1) q.2
    continuous_toFun := continuous_coneMap.comp
      (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
    map_zero_left := fun p ↦ by
      change coneMap (σ 0) p = p
      rw [unitInterval.symm_zero, coneMap_one]
    map_one_left := fun p ↦ by
      change coneMap (σ 1) p = _
      rw [unitInterval.symm_one, coneMap_zero]
      rfl }⟩⟩

end Topology

end UniversalSpace
