import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarPoints

/-!
# Sheared points

Finitely many framed points times the cube, with their coordinates mixed with the preceding ones
by `b` and the first translated by `c (t₀ - 1/2)`, form a framed family of objects for `b` and a
slope `c` continuous in the parameter. With both zero it is the object of the points, with `b = 1`
and another slope the bordism of the straight profile of inverse slope, so the latter gives the
object back up to a path.

## Main definitions

* `Canon.Bordism.FramedPoints.shear`: the sheared family of objects.

## Main results

* `Canon.Bordism.FramedPoints.π₀_mk_shearObject`: all shears give the same component.
-/

open CategoryTheory Set Filter Topology Opposite Simplicial
open scoped ContDiff

namespace Canon.Bordism

variable {r l : ℕ} {F : Finset (ℕ → ℝ)} {b : C(TopologicalSimplex l, unitInterval)}
  {c : C(TopologicalSimplex l, ℝ)} {p : Point (r + 1) l}

/-- The height over a point `x` at a time and a parameter: `x` mixed with the preceding coordinate
by `b`, the first coordinate translated by `c (t₀ - 1/2)`. -/
noncomputable def shearHeight (b : C(TopologicalSimplex l, unitInterval))
    (c : C(TopologicalSimplex l, ℝ))
    (x : ℕ → ℝ) (q : (Fin (r + 1) → ℝ) × TopologicalSimplex l) : ℕ → ℝ :=
  shiftMix (b q.2) (c q.2 * (q.1 0 - 1 / 2)) x

/-- The points over the cube with heights over the points of `F`. -/
def shearSet (r : ℕ) (F : Finset (ℕ → ℝ)) (b : C(TopologicalSimplex l, unitInterval))
    (c : C(TopologicalSimplex l, ℝ)) : Set (Point (r + 1) l) :=
  {p | timeParam p ∈ (unitGrid (fun _ : Fin (r + 1) ↦ 0) l).box ∧
    ∃ x ∈ F, p.1.1 = shearHeight b c x (timeParam p)}

theorem continuous_shearHeight (b : C(TopologicalSimplex l, unitInterval))
    (c : C(TopologicalSimplex l, ℝ)) (x : ℕ → ℝ) :
    Continuous (shearHeight (r := r) b c x) := by
  have hb : Continuous fun q : (Fin (r + 1) → ℝ) × TopologicalSimplex l ↦ (b q.2 : ℝ) :=
    continuous_subtype_val.comp (b.continuous.comp continuous_snd)
  refine continuous_pi fun j ↦ ?_
  cases j with
  | zero =>
    exact ((continuous_const.sub hb).mul continuous_const).add
      ((c.continuous.comp continuous_snd).mul
        (((continuous_apply 0).comp continuous_fst).sub continuous_const))
  | succ j => exact ((continuous_const.sub hb).mul continuous_const).add (hb.mul continuous_const)

theorem isClosed_shearSet (hp : p ∈ closure (shearSet r F b c))
    (hbox : timeParam p ∈ (unitGrid (fun _ : Fin (r + 1) ↦ 0) l).box) :
    p ∈ shearSet r F b c := by
  have hc : IsClosed (⋃ x ∈ F, Set.ofPred fun q : Point (r + 1) l ↦
      q.1.1 = shearHeight b c x (timeParam q)) :=
    F.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_eq (continuous_fst.comp continuous_fst)
      ((continuous_shearHeight b c x).comp continuous_timeParam)
  obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 (closure_minimal (fun q hq ↦ by
    obtain ⟨x, hx, h⟩ := hq.2
    exact mem_iUnion₂.2 ⟨x, hx, h⟩) hc hp)
  exact ⟨hbox, x, hx, hp⟩

theorem isBounded_shearSet :
    Bornology.IsBounded ((fun q : Point (r + 1) l ↦ q.1.1) '' shearSet r F b c) := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
  have hK : IsCompact (Set.pi univ (fun _ : Fin (r + 1) ↦ Icc (0 : ℝ) 1) ×ˢ
      (univ : Set (TopologicalSimplex l))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_univ
  have hbd : Bornology.IsBounded (⋃ x ∈ F, (fun q ↦ shearHeight b c x q j) ''
      (Set.pi univ (fun _ : Fin (r + 1) ↦ Icc (0 : ℝ) 1) ×ˢ
        (univ : Set (TopologicalSimplex l)))) :=
    (Bornology.isBounded_biUnion_finset F).2 fun x _ ↦
      (hK.image ((continuous_apply j).comp (continuous_shearHeight b c x))).isBounded
  refine hbd.subset ?_
  rintro _ ⟨_, ⟨q, ⟨hbox, x, hx, hq⟩, rfl⟩, rfl⟩
  refine mem_iUnion₂.2 ⟨x, hx, timeParam q, ⟨fun i _ ↦ ?_, trivial⟩, (congrFun hq j).symm⟩
  exact Ioo_subset_Icc_self (by simpa [unitGrid] using hbox i)

/-- The straightened set: no height. -/
def shearModel (r N : ℕ) : Submodule ℝ ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) :=
  (LinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin (r + 1) → ℝ)).ker

theorem finrank_shearModel (r N : ℕ) : Module.finrank ℝ (shearModel r N) = r + 1 := by
  rw [shearModel, LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    Module.finrank_fin_fun]

theorem shearHeight_eq_zero {x : ℕ → ℝ} {N : ℕ} (hx : ∀ j, N ≤ j → x j = 0)
    (q : (Fin (r + 1) → ℝ) × TopologicalSimplex l) {j : ℕ} (hj : N + 1 ≤ j) :
    shearHeight b c x q j = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [shearHeight, shiftMix, hx i (by omega), hx (i + 1) (by omega)]

theorem injective_shearHeight (b : C(TopologicalSimplex l, unitInterval))
    (c : C(TopologicalSimplex l, ℝ)) (q : (Fin (r + 1) → ℝ) × TopologicalSimplex l) :
    Function.Injective fun x ↦ shearHeight b c x q :=
  shiftMix_injective _ _

/-- Near one of its points the set is a straightened one. -/
theorem exists_shearChart {N : ℕ} (hN : ∀ x ∈ F, ∀ j, N ≤ j → x j = 0)
    {q₀ : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l}
    (hq₀ : inclPoint (N + 1) q₀ ∈ shearSet r F b c) :
    ∃ x ∈ F, ∃ Φ : OpenPartialHomeomorph
        (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l)
        (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l),
      q₀ ∈ Φ.source ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
        IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
        IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
        (∀ q, (Φ.symm q).1 = q.1 + (fun j : Fin (N + 1) ↦ shearHeight b c x (q.1.2, q.2) j, 0)) ∧
        ∀ q ∈ Φ.source, (q ∈ inclPoint (N + 1) ⁻¹' shearSet r F b c ↔
          (Φ q).1 ∈ shearModel r N) := by
  classical
  obtain ⟨hbox₀, x, hxF, hx₀⟩ := hq₀
  refine ⟨x, hxF, ?_⟩
  let δ : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l →
      (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) :=
    fun q ↦ (fun j ↦ shearHeight b c x (q.1.2, q.2) j, 0)
  have hδs : IsSmoothAlongFibres δ univ := by
    have hg : ContDiff ℝ ∞ fun e : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × ℝ × ℝ ↦
        ((fun j : Fin (N + 1) ↦ shiftMix e.2.1 (e.2.2 * (e.1.2 0 - 1 / 2)) x j, 0) :
          (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) := by
      refine ContDiff.prodMk (contDiff_pi.2 (Fin.cases ?_ fun i ↦ ?_)) contDiff_const
      · simp only [Fin.val_zero, shiftMix]
        fun_prop
      · simp only [Fin.val_succ, shiftMix]
        fun_prop
    exact IsSmoothAlongFibres.of_contDiff_param hg
      ((continuous_subtype_val.comp b.continuous).prodMk c.continuous) univ
  have hδc : Continuous δ := continuousOn_univ.1 hδs.continuousOn
  have hδ : ∀ (e e' : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) s, e.2 = e'.2 →
      δ (e, s) = δ (e', s) := fun e e' s h ↦ by simp [δ, h]
  let G : Homeomorph (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l)
      (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l) :=
    { toFun := fun q ↦ (q.1 - δ q, q.2)
      invFun := fun q ↦ (q.1 + δ q, q.2)
      left_inv := fun q ↦ Prod.ext (by
        show q.1 - δ q + δ (q.1 - δ q, q.2) = q.1
        rw [hδ (q.1 - δ q) q.1 q.2 (by simp [δ])]; simp) rfl
      right_inv := fun q ↦ Prod.ext (by
        show q.1 + δ q - δ (q.1 + δ q, q.2) = q.1
        rw [hδ (q.1 + δ q) q.1 q.2 (by simp [δ])]; simp) rfl
      continuous_toFun := (continuous_fst.sub hδc).prodMk continuous_snd
      continuous_invFun := (continuous_fst.add hδc).prodMk continuous_snd }
  let U : Set (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l) :=
    inclPoint (N + 1) ⁻¹' (timeParam ⁻¹' (unitGrid (fun _ : Fin (r + 1) ↦ 0) l).box ∩
      (⋃ y ∈ F.erase x, Set.ofPred fun p : Point (r + 1) l ↦
        p.1.1 = shearHeight b c y (timeParam p))ᶜ)
  have hU : IsOpen U := IsOpen.preimage (continuous_inclPoint _)
    (((IntervalGrid.isOpen_box _).preimage continuous_timeParam).inter
      ((F.erase x).finite_toSet.isClosed_biUnion fun y _ ↦
        isClosed_eq (continuous_fst.comp continuous_fst)
          ((continuous_shearHeight b c y).comp continuous_timeParam)).isOpen_compl)
  have hid : IsSmoothAlongFibres (P := TopologicalSimplex l)
      (fun q ↦ (q.1 : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ))) univ :=
    IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id
  refine ⟨G.toOpenPartialHomeomorph.restrOpen U hU, ⟨trivial, hbox₀, fun h ↦ ?_⟩,
    fun q _ ↦ rfl, ?_, ?_, fun q ↦ rfl, fun q hq ↦ ?_⟩
  · obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 h
    exact (Finset.mem_erase.1 hy).1 (injective_shearHeight b c _ (hy'.symm.trans hx₀))
  · exact (((hid.add (hδs.comp_left (-ContinuousLinearMap.id ℝ _))).congr isOpen_univ
      fun q _ ↦ by simp [G, sub_eq_add_neg]) :
        IsSmoothAlongFibres (fun q ↦ (G q).1) univ).mono (subset_univ _)
  · exact (hid.add hδs).mono (subset_univ _)
  · obtain ⟨-, hbox, hne⟩ := hq
    have hmodel : (G q).1 ∈ shearModel r N ↔
        (inclPoint (N + 1) q).1.1 = shearHeight b c x (q.1.2, q.2) := by
      simp only [G, δ, shearModel, LinearMap.mem_ker, LinearMap.fst_apply,
        Homeomorph.homeomorph_mk_coe,
        Equiv.coe_fn_mk, Prod.fst_sub, sub_eq_zero]
      refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
      · by_cases hj : j < N + 1
        · simpa [inclPoint, Nat.lt_succ_iff.1 hj] using congrFun h ⟨j, hj⟩
        · rw [shearHeight_eq_zero (hN x hxF) _ (not_lt.1 hj)]
          simp [inclPoint, show ¬j ≤ N by omega]
      · simpa [inclPoint, Nat.lt_succ_iff.1 j.2] using congrFun h j
    show inclPoint (N + 1) q ∈ shearSet r F b c ↔ (G q).1 ∈ shearModel r N
    rw [hmodel]
    refine ⟨?_, fun h ↦ ⟨hbox, x, hxF, h⟩⟩
    rintro ⟨-, y, hy, h⟩
    by_cases hyx : y = x
    · exact hyx ▸ h
    · exact absurd (mem_iUnion₂.2 ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, h⟩) hne

/-- The tangent vectors of the set: those of the times, the first with slope `c`. -/
def shearTangent (c : ℝ) : (Fin (r + 1) → ℝ) →ₗ[ℝ] Ambient (r + 1) where
  toFun w := (Pi.single 0 (c * w 0), w)
  map_add' v w := Prod.ext (by simp [mul_add, Pi.single_add]) rfl
  map_smul' d w := Prod.ext (by simp [← Pi.single_smul, mul_left_comm]) rfl

theorem verticalTangent_shearSet (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0)
    (hp : p ∈ shearSet r F b c) :
    verticalTangent (shearSet r F b c) p = LinearMap.range (shearTangent (c p.2)) := by
  obtain ⟨N, hN⟩ := exists_forall_tail_eq_zero hF
  have hzero : ∀ q ∈ shearSet r F b c, ∀ j, N + 1 ≤ j → q.1.1 j = 0 := by
    rintro q ⟨-, x, hx, hq⟩ j hj
    rw [hq, shearHeight_eq_zero (hN x hx) _ hj]
  obtain ⟨q, rfl⟩ := exists_inclPoint (hzero p hp)
  obtain ⟨x, -, Φ, hsrc, hsnd, hs, hs', hsymm, hmem⟩ := exists_shearChart hN hp
  rw [verticalTangent_inclPoint hzero,
    (span_tangentConeAt_eq_map (show q ∈ inclPoint (N + 1) ⁻¹' shearSet r F b c from hp)
      hsrc hsnd hs hs' hmem).1]
  let A : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ +
      (((c q.2 • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 1))).comp
      (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin (r + 1) → ℝ))).smulRight
        (Pi.single 0 1 : Fin (N + 1) → ℝ)).prod 0)
  have hA : fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ q) = A := by
    refine HasFDerivAt.fderiv ?_
    have he : (fun e ↦ (Φ.symm (e, (Φ q).2)).1) = fun e : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) ↦
        A e + ((fun j : Fin (N + 1) ↦ shiftMix (b q.2) (-(c q.2 / 2)) x j), 0) := funext fun e ↦ by
      rw [hsymm, hsnd q hsrc]
      refine Prod.ext (funext (Fin.cases ?_ fun i ↦ ?_)) ?_
      all_goals simp [A, shearHeight, shiftMix]
      ring
    rw [he]
    exact A.hasFDerivAt.add_const _
  rw [hA, ← Submodule.map_comp]
  have key : ∀ w : Fin (r + 1) → ℝ, inclLinear (r + 1) (N + 1) (A (0, w)) =
      shearTangent (c (inclPoint (N + 1) q).2) w := fun w ↦ by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [inclLinear, A, shearTangent, inclPoint]
      · by_cases h : j < N + 1
        · have : (⟨j, h⟩ : Fin (N + 1)) ≠ 0 := fun e ↦ hj.ne' (congrArg Fin.val e)
          simp [inclLinear, A, shearTangent, Nat.lt_succ_iff.1 h, this, hj.ne']
        · simp [inclLinear, A, shearTangent, Pi.single_eq_of_ne hj.ne']
          rw [dif_neg (by omega)]
          simp
    · simp [inclLinear, A, shearTangent]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨v, w⟩, hv, rfl⟩
    obtain rfl : v = 0 := hv
    exact ⟨w, (key w).symm⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨(0, w), rfl, key w⟩

/-- The points with these heights form a family of bordisms. -/
theorem isBordismFamily_shearSet (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0) :
    IsBordismFamily (unitGrid (fun _ : Fin (r + 1) ↦ 0) l) (shearSet r F b c) where
  mem_box _ hp := hp.1
  exists_chart := by
    obtain ⟨N, hN⟩ := exists_forall_tail_eq_zero hF
    refine ⟨N + 1, ?_, fun q hq ↦ ?_⟩
    · rintro p ⟨-, x, hx, hp⟩ j hj
      rw [hp, shearHeight_eq_zero (hN x hx) _ hj]
    · obtain ⟨x, -, Φ, hsrc, hsnd, hs, hs', -, hmem⟩ := exists_shearChart hN hq
      exact ⟨Φ, shearModel r N, hsrc, finrank_shearModel r N, hsnd, hs, hs', hmem⟩
  isClosed _ hp hbox := isClosed_shearSet hp hbox
  proper K hK hKbox :=
    isCompact_of_isClosed_of_bounded (fun _ hp hb ↦ isClosed_shearSet hp hb)
      isBounded_shearSet hK hKbox
  bounded := isBounded_shearSet
  submersive p hp i j _ w := by
    rw [verticalTangent_shearSet hF hp]
    exact ⟨_, ⟨w, rfl⟩, fun _ _ ↦ rfl⟩

namespace FramedPoints

variable {A B : SimplexCategory}

/-- The point over which a point of a shear lies. -/
noncomputable def shearPoint (b : C(TopologicalSimplex l, unitInterval))
    (c : C(TopologicalSimplex l, ℝ)) (p : Point (r + 1) l) : ℕ → ℝ :=
  Function.invFun (fun x ↦ shearHeight b c x (timeParam p)) p.1.1

theorem shearPoint_eq {x : ℕ → ℝ} (h : p.1.1 = shearHeight b c x (timeParam p)) :
    shearPoint b c p = x := by
  rw [shearPoint, h]
  exact Function.leftInverse_invFun (injective_shearHeight b c _) x

theorem shearPoint_mem (hp : p ∈ shearSet r F b c) : shearPoint b c p ∈ F := by
  obtain ⟨-, x, hx, h⟩ := hp
  rwa [shearPoint_eq h]

/-- Which of finitely many points a point of a shear lies over is locally constant. -/
theorem continuous_shearPoint {S : Set (Point (r + 1) l)} (hS : S ⊆ shearSet r F b c) :
    Continuous fun p : S ↦ (⟨shearPoint b c p.1, shearPoint_mem (hS p.2)⟩ : F) := by
  refine continuous_iff_isClosed.2 fun s _ ↦ ?_
  have h : IsClosed (⋃ x ∈ s, Set.ofPred fun p : S ↦
      p.1.1.1 = shearHeight b c (x : ℕ → ℝ) (timeParam p.1)) :=
    s.toFinite.isClosed_biUnion fun x _ ↦ isClosed_eq
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      ((continuous_shearHeight b c _).comp (continuous_timeParam.comp continuous_subtype_val))
  convert h using 1
  ext p
  simp only [mem_preimage, mem_iUnion₂]
  refine ⟨fun hp ↦ ⟨_, hp, ?_⟩, fun ⟨x, hx, hp⟩ ↦ ?_⟩
  · obtain ⟨-, x, -, hx⟩ := hS p.2
    show p.1.1.1 = shearHeight b c (shearPoint b c p.1) (timeParam p.1)
    rwa [shearPoint_eq hx]
  · convert hx using 1
    exact Subtype.ext (shearPoint_eq hp)

/-- The sheared family of objects of framed points, framed by the sheared frames. -/
noncomputable def shear (X : FramedPoints r) (b : C(TopologicalSimplex A.len, unitInterval))
    (c : C(TopologicalSimplex A.len, ℝ)) :
    StructuredFamily (framingStructure (r + 1)) 1 (fun _ ↦ 0) A :=
  ⟨{ intervals := unitGrid _ _
     part := fun _ ↦ shearSet r X.points b c
     isBordismFamily := fun _ ↦ isBordismFamily_shearSet X.eventually_zero
     disjoint := fun x y h ↦ absurd (Subsingleton.elim x y) h },
   { vec := fun p i ↦ shearTangent (c p.1.2) (X.frame (shearPoint b c p.1) i)
     continuous_vec := by
      have hw : Continuous fun p : (⋃ _ : Fin 1, shearSet r X.points b c : Set _) ↦
          X.frame (shearPoint b c p.1) :=
        (continuous_of_discreteTopology (f := fun x : X.points ↦ X.frame x)).comp
          (continuous_shearPoint (iUnion_subset fun _ ↦ Subset.rfl))
      refine continuous_pi fun i ↦ ?_
      have hwi := (continuous_apply i).comp hw
      exact ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp
        ((c.continuous.comp (continuous_snd.comp continuous_subtype_val)).mul
          ((continuous_apply 0).comp hwi))).prodMk hwi
     linearIndependent := fun p ↦ by
      obtain ⟨_, hp⟩ := mem_iUnion.1 p.2
      exact (X.linearIndependent _ (shearPoint_mem hp)).map' (shearTangent (c p.1.2))
        (LinearMap.ker_eq_bot.2 fun v w h ↦ congrArg Prod.snd h)
     span_eq := fun p ↦ by
      obtain ⟨_, hp⟩ := mem_iUnion.1 p.2
      refine Eq.trans ?_ ((verticalTangent_shearSet X.eventually_zero hp).symm.trans
        (congrArg (verticalTangent · p.1) (iUnion_const _).symm))
      rw [show range (fun i ↦ shearTangent (c p.1.2) (X.frame (shearPoint b c p.1) i)) =
          shearTangent (c p.1.2) '' range (X.frame (shearPoint b c p.1)) from
            range_comp (shearTangent (c p.1.2)) (X.frame (shearPoint b c p.1)),
        Submodule.span_image,
        (X.linearIndependent _ (shearPoint_mem hp)).span_eq_top_of_card_eq_finrank (by simp),
        Submodule.map_top] }⟩

/-- Restricting the parameter restricts the shear. -/
theorem shear_reindex (X : FramedPoints r) (b : C(TopologicalSimplex B.len, unitInterval))
    (c : C(TopologicalSimplex B.len, ℝ)) (f : A ⟶ B) :
    (X.shear b c).reindex some (fun _ ↦ OrderHom.id) f =
      X.shear (b.comp (TopologicalSimplex.map f)) (c.comp (TopologicalSimplex.map f)) := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext rfl (funext fun γ ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ rfl
  exact ⟨fun ⟨h, _, _, _, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, γ, rfl, h, h'⟩⟩

/-- The object of points sheared by a constant mixing and slope. -/
noncomputable def shearObject (X : FramedPoints r) (b : unitInterval) (c : ℝ) :
    GammaSpace.Object (PBordFr (r + 1)) :=
  X.shear (A := ⦋0⦌) (ContinuousMap.const _ b) (ContinuousMap.const _ c)

/-- Objects of points sheared differently are joined by a path. -/
theorem π₀_mk_shearObject (X : FramedPoints r) (b b' : unitInterval) (c c' : ℝ) :
    SSet.π₀.mk (X.shearObject b c) = SSet.π₀.mk (X.shearObject b' c') := by
  have hcoord : ∀ i : Fin 2,
      Continuous fun s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len ↦ s.1 i := fun i ↦
    (continuous_apply i).comp continuous_subtype_val
  have hb : ∀ s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len,
      (b : ℝ) * s.1 0 + b' * s.1 1 ∈ unitInterval := fun s ↦ by
    have h : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2.2
    constructor <;> nlinarith [s.2.1 0, s.2.1 1, b.2.1, b.2.2, b'.2.1, b'.2.2]
  let β : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, unitInterval) :=
    ⟨fun s ↦ ⟨b * s.1 0 + b' * s.1 1, hb s⟩,
      ((continuous_const.mul (hcoord 0)).add (continuous_const.mul (hcoord 1))).subtype_mk hb⟩
  let γ : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, ℝ) :=
    ⟨fun s ↦ c * s.1 0 + c' * s.1 1,
      (continuous_const.mul (hcoord 0)).add (continuous_const.mul (hcoord 1))⟩
  have e : ∀ (d i : Fin 2) (s : TopologicalSimplex 0),
      (TopologicalSimplex.map (SimplexCategory.δ d) s).1 i = if i = d then 0 else 1 := by
    intro d i s
    have hs : s.1 (0 : Fin 1) = 1 := by simpa using s.2.2
    change FunOnFinite.linearMap ℝ ℝ _ s.1 i = _
    rw [FunOnFinite.linearMap_apply_apply]
    fin_cases d <;> fin_cases i <;> simp [SimplexCategory.δ, Finset.sum_filter, hs] <;> decide
  refine SSet.π₀.sound (SSet.Edge.mk (X.shear β γ) ?_ ?_)
  · refine (X.shear_reindex β γ (SimplexCategory.δ 1)).trans (congrArg₂ X.shear ?_ ?_)
    · exact ContinuousMap.ext fun s ↦ Subtype.ext (by simp [β, e 1 0 s, e 1 1 s])
    · exact ContinuousMap.ext fun s ↦ by simp [γ, e 1 0 s, e 1 1 s]
  · refine (X.shear_reindex β γ (SimplexCategory.δ 0)).trans (congrArg₂ X.shear ?_ ?_)
    · exact ContinuousMap.ext fun s ↦ Subtype.ext (by simp [β, e 0 0 s, e 0 1 s])
    · exact ContinuousMap.ext fun s ↦ by simp [γ, e 0 0 s, e 0 1 s]

end FramedPoints

end Canon.Bordism
