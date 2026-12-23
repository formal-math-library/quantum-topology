/-
Potentials of path transports on the space of a complex of flags.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Potentials on the space of a complex of flags

A path on the space of a complex of flags is homotopic to one along the edges of the simplices, so
a function is a potential of a path transport as soon as it is one on every simplex.

## Main results

* `Links5.FlagSpace.continuous_of_prod`: continuity of functions of a point and a parameter.
* `Links5.FlagSpace.isPotentialOn_univ`: potentials on the simplices are potentials.
-/

open Set Topology unitInterval

namespace Links5.FlagSpace

variable {X : Type*} {n : ℕ} {s : Fin (n + 1) → Equiv.Perm X}

/-- A function of a point and a parameter is continuous when it is so on every simplex. -/
theorem continuous_of_prod {K T : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace T] {f : FlagSpace s → K → T}
    (hf : ∀ x, Continuous fun a : stdSimplex ℝ (Fin (n + 1)) × K => f (point s x a.1) a.2) :
    Continuous fun a : FlagSpace s × K => f a.1 a.2 := by
  have hp : ∀ p, Continuous (f p) := fun p => by
    obtain ⟨x, z, rfl⟩ := exists_point p
    exact (hf x).comp (Continuous.prodMk_right z)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨fun p => ⟨f p, hp p⟩,
    continuous_iff.2 fun x => ContinuousMap.continuous_of_continuous_uncurry _ (hf x)⟩

/-- The point on the way from a point of the simplex to its vertex `i`. -/
noncomputable def toward (i : Fin (n + 1)) (z : stdSimplex ℝ (Fin (n + 1))) (c : I) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨(1 - c.1) • z.1 + c.1 • Pi.single i 1,
    convex_stdSimplex ℝ _ z.2 (single_mem_stdSimplex ℝ i) (sub_nonneg.2 c.2.2) c.2.1 (by ring)⟩

/-- The way to a vertex is continuous in all arguments. -/
theorem continuous_toward (i : Fin (n + 1)) :
    Continuous fun a : stdSimplex ℝ (Fin (n + 1)) × I => toward i a.1 a.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- A point has a coordinate that does not vanish. -/
theorem exists_coord_ne_zero (p : FlagSpace s) : ∃ i, p.coord.1 i ≠ 0 := by
  by_contra! h
  have := p.coord.2.2
  simp [h] at this

/-- The points off the faces opposite to the vertices of one dimension are an open set. -/
theorem isOpen_coord_ne_zero (i : Fin (n + 1)) : IsOpen {p : FlagSpace s | p.coord.1 i ≠ 0} :=
  isOpen_ne_fun ((continuous_apply i).comp (continuous_subtype_val.comp continuous_coord))
    continuous_const

/-- The contraction to the vertices `i`, at a speed that vanishes on the opposite faces. -/
noncomputable def contraction (i : Fin (n + 1)) (φ : ℝ → I) (hφ : φ 0 = 0) (p : FlagSpace s)
    (c : I) : FlagSpace s :=
  lift (F := fun x z => point s x (toward i z (c * φ (z.1 i)))) (fun j x z hj => by
    refine point_step ?_ x
    by_cases h : j = i
    · subst h
      simp [toward, hj, hφ]
    · simp [toward, hj, h]) p

/-- The contraction is continuous. -/
theorem continuous_contraction (i : Fin (n + 1)) {φ : ℝ → I} (hφ : φ 0 = 0) (hc : Continuous φ) :
    Continuous fun a : FlagSpace s × I => contraction i φ hφ a.1 a.2 :=
  continuous_of_prod fun x => (continuous_point x).comp <| (continuous_toward i).comp <|
    continuous_fst.prodMk <| continuous_snd.mul <| hc.comp <|
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)

/-- **Potentials on the simplices are potentials.** -/
theorem isPotentialOn_univ [Finite X] {G : Type*} [Group G] {τ : PathTransport (FlagSpace s) G}
    {g : FlagSpace s → G} (hg : ∀ (x : X) {z z' : stdSimplex ℝ (Fin (n + 1))} (γ : Path z z'),
      τ.toFun (γ.map (continuous_point x)) = (g (point s x z))⁻¹ * g (point s x z')) :
    τ.IsPotentialOn univ g := by
  rw [show (univ : Set (FlagSpace s)) = ⋃ i, {p | p.coord.1 i ≠ 0} from
    (iUnion_eq_univ_iff.2 exists_coord_ne_zero).symm]
  refine PathTransport.IsPotentialOn.iUnion isOpen_coord_ne_zero fun i a b γ hγ => ?_
  have hc : Continuous fun t : I => (γ t).coord.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_coord.comp γ.continuous))
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  set ε := (γ t₀).coord.1 i
  have hε : 0 < ε := (hγ t₀).symm.lt_of_le ((γ t₀).coord.2.1 i)
  -- the contraction, complete along the path
  let φ : ℝ → I := fun r => projIcc 0 1 zero_le_one (r / ε)
  have hφ : φ 0 = 0 := by simp [φ]
  have hφc : Continuous φ := continuous_projIcc.comp (continuous_id.div_const ε)
  have hφ1 : ∀ t, φ ((γ t).coord.1 i) = 1 := fun t =>
    projIcc_of_right_le _ ((one_le_div hε).2 (ht₀ (mem_univ t)))
  have hH := continuous_contraction (s := s) i hφ hφc
  let f : C(FlagSpace s, FlagSpace s) :=
    ⟨fun p => contraction i φ hφ p 1, hH.comp (Continuous.prodMk_left 1)⟩
  let F : (ContinuousMap.id (FlagSpace s)).Homotopy f :=
    { toFun := fun a => contraction i φ hφ a.2 a.1
      continuous_toFun := hH.comp continuous_swap
      map_zero_left := fun p => by
        obtain ⟨x, z, rfl⟩ := exists_point p
        show point s x _ = point s x z
        congr 1
        simp [toward]
      map_one_left := fun p => rfl }
  -- the ends of the tracks of the path are one vertex
  have hf : ∀ t, f (γ t) = f a := by
    have hfin : (range fun x => point s x (stdSimplex.vertex i)).Finite := finite_range _
    have hmem : ∀ t, f (γ t) ∈ range fun x => point s x (stdSimplex.vertex i) := fun t => by
      have h1 := hφ1 t
      obtain ⟨x, z, h⟩ := exists_point (γ t)
      rw [← h] at h1 ⊢
      refine ⟨x, ?_⟩
      show point s x _ = point s x (toward i z (1 * φ (z.1 i)))
      rw [show φ (z.1 i) = 1 from h1]
      congr 1
      exact Subtype.ext (by simp [toward])
    intro t
    have h := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete
      (f.continuous.comp γ.continuous).continuousOn
      (fun t _ => hmem t) (mem_univ t) (mem_univ 0)
    exact h.trans (congrArg f γ.source)
  have key : ∀ p, τ.toFun (F.evalAt p) = (g p)⁻¹ * g (f p) := fun p => by
    obtain ⟨x, z, rfl⟩ := exists_point p
    let δ : Path z (toward i z (φ (z.1 i))) :=
      { toFun := fun t => toward i z (t * φ (z.1 i))
        continuous_toFun := (continuous_toward i).comp
          (continuous_const.prodMk (continuous_id.mul continuous_const))
        source' := by
          rw [zero_mul]
          exact Subtype.ext (by simp [toward])
        target' := by rw [one_mul] }
    rw [τ.toFun_congr (F.evalAt (point s x z)) (δ.map (continuous_point x)) fun t => rfl, hg]
    refine congrArg (fun p => (g (point s x z))⁻¹ * g p) ?_
    show point s x _ = point s x (toward i z (1 * φ (z.1 i)))
    rw [one_mul]
  have h := congrArg (fun τ' => τ'.toFun γ) (τ.comap_eq_gauge_of_homotopy F)
  have h1 : (τ.comap f).toFun γ = 1 :=
    (τ.toFun_congr (γ.map f.continuous) (Path.refl (f a)) hf).trans (τ.map_refl _)
  have hb : f b = f a := γ.target ▸ hf 1
  simp only [h1, PathTransport.gauge_toFun, key, hb] at h
  rw [← mul_inv_eq_iff_eq_mul, one_mul, eq_inv_mul_iff_mul_eq] at h
  exact h.symm.trans (by group)

/-- The way from a vertex to a point of the simplex. -/
noncomputable def wayFrom (i : Fin (n + 1)) (z : stdSimplex ℝ (Fin (n + 1))) :
    Path (stdSimplex.vertex i) z where
  toFun c := toward i z (σ c)
  continuous_toFun := (continuous_toward i).comp (continuous_const.prodMk continuous_symm)
  source' := Subtype.ext (by simp [toward])
  target' := Subtype.ext (by simp [toward])

/-- The way from a vertex to a point of a face stays in the face. -/
theorem wayFrom_eq_zero {i j : Fin (n + 1)} (h : j ≠ i) {z : stdSimplex ℝ (Fin (n + 1))}
    (hz : z.1 j = 0) (c : I) : (wayFrom i z c).1 j = 0 := by
  show (toward i z (σ c)).1 j = 0
  simp [toward, hz, h]

/-- Where the top-dimensional cells are cones, kept apart, every path transport has a potential
that is one at their centres. -/
theorem exists_isPotentialOn_univ [Finite X] {G : Type*} [Group G] {i : Fin (n + 1)}
    (hi : s i = 1) (τ : PathTransport (FlagSpace s) G) : ∃ u : FlagSpace s → G,
      τ.IsPotentialOn univ u ∧ ∀ x, u (point s x (stdSimplex.vertex i)) = 1 := by
  let u : FlagSpace s → G :=
    lift (F := fun x z => τ.toFun ((wayFrom i z).map (continuous_point x))) fun j x z hj => by
      by_cases h : j = i
      · subst h
        rw [hi, Equiv.Perm.one_apply]
      · exact τ.toFun_congr _ _ fun c => point_step (wayFrom_eq_zero h hj c) x
  have := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ i⟩
  refine ⟨u, isPotentialOn_univ fun x z z' γ => ?_, fun x => ?_⟩
  · rw [eq_inv_mul_iff_mul_eq]
    refine (τ.map_trans _ _).symm.trans ?_
    rw [← Path.map_trans]
    exact τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, continuous_point x⟩)
  · refine (τ.toFun_congr _ (Path.refl (point s x (stdSimplex.vertex i))) fun c => ?_).trans
      (τ.map_refl _)
    show point s x (toward i _ (σ c)) = point s x _
    congr 1
    exact Subtype.ext (by simp [toward, ← add_smul])

end Links5.FlagSpace
