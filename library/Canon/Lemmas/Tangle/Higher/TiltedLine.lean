import Canon.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Tangle.Higher.PlaneLine

/-!
# A tilted line as a framed tangle

The line `x = c y` of the plane `ℝ^1 × ℝ^1`, cut down to the box of the standard intervals, is a
framed curve: its normal line is spanned by `(1, -c)`, and the lines spanned by
`(1, -(1 - t) c)`, for `t` from `0` to `1`, form a nullhomotopy of its Gauss map that ends at the
base line, spanned by `(1, 0)`.  For `c ≠ 0` this is a framed tangle whose framing is not
constant in time.

## Main definitions

* `HigherTangle.TangSimplex.tilted c k l`: the constant family of framed curves whose manifold is
  the line `x = c y`.
-/

open scoped Topology

namespace HigherTangle

open HigherBord Module InnerProductSpace

/-! ### The tilted line -/

variable {l : ℕ} {k : Fin (0 + 1) → ℕ}

/-- The linear functional `v ↦ x - c y` on the plane. -/
noncomputable def fibreTiltMap (c : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ :=
  innerSL ℝ (tiltNormal c)

/-- The value of the functional `(x, y) ↦ x - c y`. -/
theorem fibreTiltMap_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    fibreTiltMap c v = v (Sum.inl 0) - c * v (Sum.inr 0) :=
  inner_tiltNormal c v

/-- The functional `(x, y) ↦ x - c y` is surjective. -/
theorem fibreTiltMap_surjective (c : ℝ) : Function.Surjective (fibreTiltMap c) := fun a =>
  ⟨a • EuclideanSpace.single (Sum.inl 0) 1, by simp [fibreTiltMap_apply]⟩

/-- The orthogonal complement of the line `x = c y` is spanned by `(1, -c)`. -/
theorem orthogonal_ker_fibreTiltMap (c : ℝ) :
    (LinearMap.ker (fibreTiltMap c : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →ₗ[ℝ] ℝ))ᗮ =
      ℝ ∙ tiltNormal c := by
  have h : LinearMap.ker (fibreTiltMap c : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →ₗ[ℝ] ℝ) =
      (ℝ ∙ tiltNormal c)ᗮ := by
    ext v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rfl
  rw [h, Submodule.orthogonal_orthogonal]

/-- The linear map `(x, y, s) ↦ (x - c y, s_0 + ⋯ + s_l)` on the ambient space of the families of
curves in the plane. -/
noncomputable def ambientTiltMap (c : ℝ) (l : ℕ) : Ambient 1 (0 + 1) l →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1 0 - c * z.2.1 0, ∑ j, z.2.2 j)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          ring
        · simp [Finset.sum_add_distrib]
      map_smul' := fun a x => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring
        · simp [Finset.mul_sum] }

/-- The value of the linear map `(x, y, s) ↦ (x - c y, s_0 + ⋯ + s_l)`. -/
theorem ambientTiltMap_apply (c : ℝ) (z : Ambient 1 (0 + 1) l) :
    ambientTiltMap c l z = (z.1 0 - c * z.2.1 0, ∑ j, z.2.2 j) :=
  rfl

/-- The linear map `(x, y, s) ↦ (x - c y, s_0 + ⋯ + s_l)` is surjective. -/
theorem ambientTiltMap_surjective (c : ℝ) : Function.Surjective (ambientTiltMap c l) := by
  rintro ⟨a, b⟩
  refine ⟨(fun _ => a, 0, Pi.single 0 b), ?_⟩
  rw [ambientTiltMap_apply]
  simp

/-- The manifold of the tilted line `x = c y` of the plane, cut down to the box of the standard
intervals, as a constant family. -/
def tiltSet (c : ℝ) (k : Fin (0 + 1) → ℕ) (l : ℕ) : Set (Total 1 (0 + 1) l) :=
  {x | x.1 0 = c * x.2.1 0 ∧ x.2 ∈ boxFamily fun i => standardIntervals (k i) l}

/-- The tilted line in the box has bounded image in the first factor. -/
theorem tiltSet_isBounded (c : ℝ) : Bornology.IsBounded (Prod.fst '' tiltSet c k l) := by
  refine isBounded_iff_forall_norm_le.2 ⟨|c| * (4 * (k 0 : ℝ) + 3), ?_⟩
  rintro _ ⟨x, ⟨hx, hbox⟩, rfl⟩
  have hb := hbox 0
  rw [standardIntervals_a_zero, standardIntervals_b_last] at hb
  have hk : (0 : ℝ) ≤ (k 0 : ℝ) := Nat.cast_nonneg _
  have hy : |x.2.1 0| ≤ 4 * (k 0 : ℝ) + 3 := abs_le.2 ⟨by linarith, by linarith⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hx, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg c)

/-- The tilted line is closed in the first factor times the family of boxes. -/
theorem tiltSet_isClosed (c : ℝ) :
    ∀ x ∈ closure (tiltSet c k l), x.2 ∈ boxFamily (fun i => standardIntervals (k i) l) →
      x ∈ tiltSet c k l := by
  intro x hx hbox
  have hcl : IsClosed {x : Total 1 (0 + 1) l | x.1 0 = c * x.2.1 0} :=
    isClosed_eq ((continuous_apply 0).comp continuous_fst)
      (continuous_const.mul ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, hbox⟩

/-- Over the family of boxes, the tilted line is a fibre of the surjective linear map
`(x, y, s) ↦ (x - c y, s_0 + ⋯ + s_l)`. -/
theorem exists_isOpen_tiltSet (c : ℝ) :
    ∃ W : Set (Ambient 1 (0 + 1) l), IsOpen W ∧
      (∀ x : Total 1 (0 + 1) l, x.toAmbient ∈ W ↔
        x.2 ∈ boxFamily fun i => standardIntervals (k i) l) ∧
      Total.toAmbient '' tiltSet c k l ∩ W = {z | ambientTiltMap c l z = (0, 1)} ∩ W := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 1 fun i : Fin (0 + 1) =>
    standardIntervals (k i) l
  refine ⟨W, hW, hWI, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hzW⟩
    refine ⟨?_, hzW⟩
    change ambientTiltMap c l x.toAmbient = (0, 1)
    rw [ambientTiltMap_apply]
    exact Prod.ext (sub_eq_zero.2 hx.1) x.2.2.2
  · rintro ⟨hz, hzW⟩
    change ambientTiltMap c l z = (0, 1) at hz
    rw [ambientTiltMap_apply] at hz
    have h1 : z.1 0 - c * z.2.1 0 = 0 := congrArg Prod.fst hz
    have h3 : ∑ j, z.2.2 j = 1 := congrArg Prod.snd hz
    have hxz : Total.toAmbient (r := 1) (z.1, z.2.1, ⟨z.2.2, h3⟩) = z := rfl
    exact ⟨⟨(z.1, z.2.1, ⟨z.2.2, h3⟩), ⟨sub_eq_zero.1 h1,
      (hWI (z.1, z.2.1, ⟨z.2.2, h3⟩)).1 hzW⟩, hxz⟩, hzW⟩

/-- The tilted line is submersive over the extended simplex. -/
theorem tiltSet_submersion (c : ℝ) :
    ∀ x ∈ tiltSet c k l, IsSubmersiveOnAt (1 + l) (Total.toAmbient '' tiltSet c k l)
      (simplexProj 1 (0 + 1) l) (simplexDirection l) x.toAmbient := by
  intro x hx
  obtain ⟨W, hW, hWI, hMW⟩ := exists_isOpen_tiltSet (k := k) (l := l) c
  refine isSubmersiveOnAt_of_linear (c := 2) (by simp [Module.finrank_prod])
    (by rw [finrank_ambient]; omega) (ambientTiltMap c l) (ambientTiltMap_surjective c)
    (0, 1) hW hMW ((hWI x).2 hx.2) _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientTiltMap_apply] at hv
    exact (mem_simplexDirection _).2 (congrArg Prod.snd hv)
  intro h hh
  rw [mem_simplexDirection] at hh
  refine ⟨(0, 0, h), ?_, rfl⟩
  rw [ambientTiltMap_apply]
  exact Prod.ext (by simp) hh

/-- The tilted line is submersive over its box coordinate together with the extended simplex: it
is nowhere horizontal. -/
theorem tiltSet_cut_submersive (c : ℝ) :
    ∀ i j, ∀ x ∈ tiltSet c k l,
      (standardIntervals (k i) l).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (standardIntervals (k i) l).b j x.2.2 →
      IsSubmersiveOnAt (1 + l) (Total.toAmbient '' tiltSet c k l) (cutProj 1 (0 + 1) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  intro i j x hx _ _
  obtain ⟨W, hW, hWI, hMW⟩ := exists_isOpen_tiltSet (k := k) (l := l) c
  refine isSubmersiveOnAt_of_linear (c := 2) (by simp [Module.finrank_prod])
    (by rw [finrank_ambient]; omega) (ambientTiltMap c l) (ambientTiltMap_surjective c)
    (0, 1) hW hMW ((hWI x).2 hx.2) _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientTiltMap_apply] at hv
    exact ⟨trivial, (mem_simplexDirection _).2 (congrArg Prod.snd hv)⟩
  rintro ⟨u, h⟩ huh
  have hh : ∑ j, h j = 0 := (mem_simplexDirection h).1 (Submodule.mem_prod.1 huh).2
  have hi : ∀ j' : Fin (0 + 1), i ≤ j' := fun j' =>
    Fin.le_def.2 (by have := i.2; have := j'.2; omega)
  refine ⟨(fun _ => c * u ⟨0, hi 0⟩, fun j' => u ⟨j', hi j'⟩, h), ?_, ?_⟩
  · rw [ambientTiltMap_apply]
    exact Prod.ext (by simp) hh
  · rfl

/-- In the box, the fibres of the tilted line are the zero set of the functional
`(x, y) ↦ x - c y`. -/
theorem fibre_tiltSet_inter (c : ℝ) (s : ExtSimplex l) :
    fibre (tiltSet c k l) s ∩
        {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) |
          (fun j => v (Sum.inr j), s) ∈ boxFamily fun i => standardIntervals (k i) l} =
      {v | fibreTiltMap c v = 0} ∩
        {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) |
          (fun j => v (Sum.inr j), s) ∈ boxFamily fun i => standardIntervals (k i) l} := by
  ext v
  constructor
  · rintro ⟨⟨h1, -⟩, h4⟩
    refine ⟨?_, h4⟩
    change fibreTiltMap c v = 0
    rw [fibreTiltMap_apply]
    exact sub_eq_zero.2 h1
  · rintro ⟨h, h4⟩
    change fibreTiltMap c v = 0 at h
    rw [fibreTiltMap_apply] at h
    exact ⟨⟨sub_eq_zero.1 h, h4⟩, h4⟩

/-- The fibres of the tilted line have local equations with one component. -/
theorem exists_isLocalEquation_fibre_tiltSet (c : ℝ) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (hv : v ∈ fibre (tiltSet c k l) s) :
    ∃ F : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) → Fin (1 + 0) → ℝ,
      IsLocalEquation (fibre (tiltSet c k l) s) v F := by
  obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear (c := 1 + 0) (by simp)
    (fibreTiltMap c) (fibreTiltMap_surjective c) 0
    (isOpen_setOf_mem_boxFamily 1 (fun i => standardIntervals (k i) l) s)
    (fibre_tiltSet_inter c s) (x := v) hv.2
  exact ⟨F, hF⟩

/-- A subset of the plane that agrees on an open set with the line `x = c y` has, at its points
in this open set, the normal line spanned by `(1, -c)`. -/
theorem orthogonal_tangentSpace_of_inter_eq_line (c : ℝ)
    {M U : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)))} (hU : IsOpen U)
    (hM : M ∩ U = {v | v (Sum.inl 0) = c * v (Sum.inr 0)} ∩ U)
    {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))} (hvU : v ∈ U) (hv : v ∈ M) :
    (tangentSpace M v)ᗮ = ℝ ∙ tiltNormal c := by
  have hM' : M ∩ U = {v | fibreTiltMap c v = 0} ∩ U := by
    rw [hM]
    congr 1
    ext w
    change _ ↔ fibreTiltMap c w = 0
    rw [fibreTiltMap_apply, sub_eq_zero]
    rfl
  rw [tangentSpace_eq_ker_of_linear (fibreTiltMap c) (fibreTiltMap_surjective c) 0 hU hM' hvU hv]
  exact orthogonal_ker_fibreTiltMap c

/-- The normal line of the tilted line is spanned by `(1, -c)`. -/
theorem orthogonal_tangentSpace_fibre_tiltSet (c : ℝ) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (hv : v ∈ fibre (tiltSet c k l) s) :
    (tangentSpace (fibre (tiltSet c k l) s) v)ᗮ = ℝ ∙ tiltNormal c := by
  rw [tangentSpace_eq_ker_of_linear (fibreTiltMap c) (fibreTiltMap_surjective c) 0
    (isOpen_setOf_mem_boxFamily 1 (fun i => standardIntervals (k i) l) s)
    (fibre_tiltSet_inter c s) hv.2 hv]
  exact orthogonal_ker_fibreTiltMap c

/-- The tilted line `x = c y` of the plane as a constant family of framed curves: the intervals
are the standard intervals, the manifold is the part of the line in the box that they span, and
the framing turns the normal line, spanned by `(1, -c)`, to the base line through the lines
spanned by `(1, -(1 - t) c)`. -/
noncomputable def TangSimplex.tilted (c : ℝ) (k : Fin (0 + 1) → ℕ) (l : ℕ) :
    TangSimplex 1 0 1 k l where
  I i := standardIntervals (k i) l
  M := tiltSet c k l
  subset_box _ hx := hx.2
  isBounded := tiltSet_isBounded c
  isClosed := tiltSet_isClosed c
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (tiltSet_isBounded c) (tiltSet_isClosed c) hK hKc
  submersion := tiltSet_submersion c
  cut_submersive := tiltSet_cut_submersive c
  framing s :=
    Framing.ofEuclidean
      (isSubmanifold := exists_isLocalEquation_fibre_tiltSet c s)
      (toFun := fun _ t => tiltLine ((1 - (t : ℝ)) * c))
      (continuous_toFun := continuous_tiltLine.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const))
      (map_zero := fun x => by
        rw [toSubmodule_tiltLine, orthogonal_tangentSpace_fibre_tiltSet c s x.1 x.2]
        simp)
      (map_one := fun x => by
        rw [toSubmodule_tiltLine, ← span_single_eq_basePlane]
        simp [tiltNormal])
  continuous_framing := continuous_tiltLine.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul continuous_const)

/-- The points of the fibres of the tilted line: the vectors `(x, y)` of the plane with `x = c y`
whose coordinate `y` lies in the box spanned by the standard intervals. -/
theorem TangSimplex.mem_fibre_tilted_iff (c : ℝ) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    v ∈ fibre (TangSimplex.tilted c k l).M s ↔
      v (Sum.inl 0) = c * v (Sum.inr 0) ∧
        ∀ i : Fin (0 + 1), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < 4 * (k i : ℝ) - 1 := by
  change (v (Sum.inl 0) = c * v (Sum.inr 0) ∧
    ∀ i : Fin (0 + 1), (standardIntervals (k i) l).a 0 s < v (Sum.inr i) ∧
      v (Sum.inr i) < (standardIntervals (k i) l).b (Fin.last (k i)) s) ↔ _
  simp only [standardIntervals_a_zero, standardIntervals_b_last]

/-- The framing of a simplex of framed curves with a fibre on the line `x = c y`, for `y` between
`-3` and `3`, starts at every point of this fibre at the line spanned by `(1, -c)`. -/
theorem TangSimplex.toSubmodule_framing_zero_of_fibre_eq_line (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l) (c : ℝ)
    (hσ : fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3})
    (x : fibre σ.M s) : ((σ.framing s).toFun x 0).toSubmodule = ℝ ∙ tiltNormal c := by
  rw [(σ.framing s).map_zero_eq x]
  have hU : IsOpen {v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) |
      -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} := by
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) => v (Sum.inr 0) := by
      fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hx : (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) ∈
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} :=
    hσ ▸ x.2
  refine orthogonal_tangentSpace_of_inter_eq_line c hU ?_ hx.2 x.2
  rw [hσ]
  ext v
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2⟩⟩

/-- The framing of a simplex of framed curves with a fibre on a tilted line `x = c y`, `c ≠ 0`,
is not constant in time at any point of this fibre. -/
theorem TangSimplex.framing_zero_ne_one_of_fibre_eq_line (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l) {c : ℝ} (hc : c ≠ 0)
    (hσ : fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3})
    (x : fibre σ.M s) : (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 := by
  intro h
  have h0 := TangSimplex.toSubmodule_framing_zero_of_fibre_eq_line σ s c hσ x
  rw [h, (σ.framing s).map_one x] at h0
  exact hc ((span_tiltNormal_eq_basePlane_iff c).1 h0.symm)

section Faces

open CategoryTheory Opposite Simplicial

/-- The tilted line as a 1-morphism of the space of framed curves in `ℝ^1 × ℝ^1`, with its source
and its target: the part of the line `x = c y` with `-3 < y < 3` is the manifold of a vertex of
the level `(1)`; its face along the inclusion of the vertex `0` is the part of the line with
`-3 < y < -1`, and its face along the inclusion of the vertex `1` is the part with `1 < y < 3`. -/
theorem Tang.exists_line_source_target (c : ℝ) :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ s, fibre σ.M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3}) ∧
      (∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < -1}) ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ 1 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} := by
  refine ⟨TangSimplex.tilted c _ 0, fun s => Set.ext fun v => ?_, fun s => Set.ext fun v => ?_,
    fun s => Set.ext fun v => ?_⟩
  · rw [TangSimplex.mem_fibre_tilted_iff]
    constructor
    · rintro ⟨h1, h3⟩
      have := h3 0
      norm_num at this
      exact ⟨h1, this⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, fun i => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by simp)
      norm_num
      exact h3
  · have hδ : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = 0 := rfl
    change (v ∈ fibre (TangSimplex.tilted c (fun _ => 1) 0).M s ∧ ∀ i : Fin (0 + 1),
      (standardIntervals 1 0).a ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) s <
          v (Sum.inr i) ∧
        v (Sum.inr i) <
          (standardIntervals 1 0).b ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) s) ↔ _
    rw [TangSimplex.mem_fibre_tilted_iff, hδ]
    simp only [standardIntervals]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      have := h3 0
      norm_num at this
      exact ⟨h1, this⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, fun i => ?_⟩, fun i => ?_⟩ <;> obtain rfl : i = 0 := Fin.ext (by simp)
      · norm_num
        exact ⟨h3, by linarith⟩
      · norm_num
        exact ⟨h3, h4⟩
  · have hδ : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 1 := rfl
    change (v ∈ fibre (TangSimplex.tilted c (fun _ => 1) 0).M s ∧ ∀ i : Fin (0 + 1),
      (standardIntervals 1 0).a ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) s <
          v (Sum.inr i) ∧
        v (Sum.inr i) <
          (standardIntervals 1 0).b ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) s) ↔ _
    rw [TangSimplex.mem_fibre_tilted_iff, hδ]
    simp only [standardIntervals]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      have := h3 0
      norm_num at this
      exact ⟨h1, this⟩
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, fun i => ?_⟩, fun i => ?_⟩ <;> obtain rfl : i = 0 := Fin.ext (by simp)
      · norm_num
        exact ⟨by linarith, h4⟩
      · norm_num
        exact ⟨h3, h4⟩

/-- The faces of the tilted line.  The part of the tilted line selected by monotone maps `g` of
the index sets of the intervals is the part of the line between the left end point of the
interval `g 0` and the right end point of the interval `g (last)`. -/
theorem TangSimplex.mem_fibre_tilted_reindex_iff (c : ℝ) {k' : Fin (0 + 1) → ℕ}
    (g : ∀ i : Fin (0 + 1), Fin (k' i + 1) →o Fin (k i + 1)) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :
    v ∈ fibre ((TangSimplex.tilted c k l).reindex g).M s ↔
      v (Sum.inl 0) = c * v (Sum.inr 0) ∧ 4 * ((g 0 0 : ℕ) : ℝ) - 3 < v (Sum.inr 0) ∧
        v (Sum.inr 0) < 4 * ((g 0 (Fin.last (k' 0)) : ℕ) : ℝ) - 1 := by
  change (v ∈ fibre (TangSimplex.tilted c k l).M s ∧ ∀ i : Fin (0 + 1),
    (standardIntervals (k i) l).a (g i 0) s < v (Sum.inr i) ∧
      v (Sum.inr i) < (standardIntervals (k i) l).b (g i (Fin.last (k' i))) s) ↔ _
  rw [TangSimplex.mem_fibre_tilted_iff]
  simp only [standardIntervals]
  have h0 : (0 : ℝ) ≤ ((g 0 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((g 0 (Fin.last (k' 0)) : ℕ) : ℝ) ≤ (k 0 : ℝ) := by
    exact_mod_cast (g 0 (Fin.last (k' 0))).is_le
  constructor
  · rintro ⟨⟨hc, -⟩, h⟩
    exact ⟨hc, h 0⟩
  · rintro ⟨hc, h2, h3⟩
    refine ⟨⟨hc, fun i => ?_⟩, fun i => ?_⟩ <;> obtain rfl : i = 0 := Fin.ext (by simp)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨h2, h3⟩

/-- Composition of framed curves.  The tilted line `x = c y` with three intervals is a vertex of
the level `(2)` of the space of framed curves in `ℝ^1 × ℝ^1`.  Its face that omits the last
interval is the part of the line with `-3 < y < 3`, its face that omits the first interval is the
part with `1 < y < 7`, and its face that omits the middle interval, the composite of the two, is
their union, the part with `-3 < y < 7`. -/
theorem Tang.exists_line_composite (c : ℝ) :
    ∃ σ : ((Tang 1 0 1).obj (op fun _ => ⦋2⦌)) _⦋0⦌,
      (∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋1⦌) (Y := fun _ => ⦋2⦌)
          fun _ => SimplexCategory.δ 2)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3}) ∧
      (∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋1⦌) (Y := fun _ => ⦋2⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ 1 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 7}) ∧
      ∀ s, fibre (((Tang 1 0 1).map (Quiver.Hom.op (X := fun _ => ⦋1⦌) (Y := fun _ => ⦋2⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M s =
        {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 7} := by
  refine ⟨TangSimplex.tilted c _ 0, fun s => Set.ext fun v => ?_, fun s => Set.ext fun v => ?_,
    fun s => Set.ext fun v => ?_⟩
  · refine (TangSimplex.mem_fibre_tilted_reindex_iff c _ s v).trans ?_
    change _ ∧ 4 * ((((0 : Fin 3) : ℕ) : ℝ)) - 3 < _ ∧ _ < 4 * ((((1 : Fin 3) : ℕ) : ℝ)) - 1 ↔ _
    norm_num
  · refine (TangSimplex.mem_fibre_tilted_reindex_iff c _ s v).trans ?_
    change _ ∧ 4 * ((((1 : Fin 3) : ℕ) : ℝ)) - 3 < _ ∧ _ < 4 * ((((2 : Fin 3) : ℕ) : ℝ)) - 1 ↔ _
    norm_num
  · refine (TangSimplex.mem_fibre_tilted_reindex_iff c _ s v).trans ?_
    change _ ∧ 4 * ((((0 : Fin 3) : ℕ) : ℝ)) - 3 < _ ∧ _ < 4 * ((((2 : Fin 3) : ℕ) : ℝ)) - 1 ↔ _
    norm_num

end Faces

end HigherTangle
