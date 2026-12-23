import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Contraction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SparseQuotients
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.EulerVectors

/-!
# Twisted functionals on contracted charts that leave every family

Let the multiplicative group act on smooth charts of a prestack and contract some of the
coordinates, such that every family of points meets the fixed loci of finitely many charts only.
Then for almost all charts there are no functionals on the top cohomology of a slender crystal that
are horizontal along the coordinates of positive weight, twisted by a character that does not
involve the contracted ones, and vanish on the multiples of the others.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.IsSlender.finite_setOf_functional`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Triangulated Module
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A) {μ : Fin n → ℤ}
  (hμ : ∀ i, μ i ≠ 0 → 0 < μ i ∧ 0 < W.weight i)

/-- The coordinates with other weights, if only coordinates of positive weight get a weight other
than zero, and this is positive. -/
def regrade : Φ.WeightedCoordinates A where
  coord := W.coord
  weight := μ
  value := 0
  coeff_algebraMap := W.coeff_algebraMap
  der_coord := W.der_coord
  value_eq_zero _ _ := rfl
  exists_sub_mem f := by
    obtain ⟨g, hg, hfg⟩ := W.exists_sub_mem f
    have hI : Ideal.span (W.coord '' {i | W.weight i ≤ 0}) ≤
        Ideal.span (W.coord '' {i | μ i ≤ 0}) :=
      Ideal.span_mono (Set.image_mono fun i (hi : W.weight i ≤ 0) => not_lt.1 fun h =>
        hi.not_gt (hμ i h.ne').2)
    suffices h : ∃ g' ∈ Algebra.adjoin A (W.coord '' {i | 0 < μ i}),
        g - g' ∈ Ideal.span (W.coord '' {i | μ i ≤ 0}) by
      obtain ⟨g', hg', h⟩ := h
      exact ⟨g', hg', sub_add_sub_cancel f g g' ▸ add_mem (hI hfg) h⟩
    clear hfg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, -, rfl⟩ := hx
      by_cases hi : 0 < μ i
      · exact ⟨_, Algebra.subset_adjoin ⟨i, hi, rfl⟩, by simp⟩
      · exact ⟨0, zero_mem _, (sub_zero (W.coord i)).symm ▸
          Ideal.subset_span (Set.mem_image_of_mem _ (not_lt.1 hi))⟩
    | algebraMap a => exact ⟨_, Subalgebra.algebraMap_mem _ a, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', hx⟩ := hx
      obtain ⟨y', hy', hy⟩ := hy
      exact ⟨_, add_mem hx' hy', add_sub_add_comm x y x' y' ▸ add_mem hx hy⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', hx⟩ := hx
      obtain ⟨y', hy', hy⟩ := hy
      refine ⟨_, mul_mem hx' hy', ?_⟩
      rw [show x * y - x' * y' = x * (y - y') + y' * (x - x') by ring]
      exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx)

end DifferentialFrame.WeightedCoordinates

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (ht : ∀ n F, t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
    X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F))
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)}

include ht in
/-- **Twisted functionals on contracted charts that leave every family** are zero. -/
theorem IsSlender.finite_setOf_functional (hF : IsSlender t F) (hF₀ : t.le 0 F) {J : Type u}
    {w : J → X.obj} [∀ j, Algebra.Smooth k (X.p.obj (w j))]
    (hw : ∀ j, X.HasInfinitesimalLifting (w j))
    (hc : ∀ j (x : X.obj), ∃ (c : X.obj) (m : x ⟶ c) (n : w j ⟶ c),
      (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : w j ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {n : J → ℕ} (c : ∀ j, CoordinateSystem k (X.p.obj (w j)) (Fin (n j)))
    (s : ∀ j, ClassicalPrestack.Scaling (w j))
    {μ : ∀ j, Fin (n j) → ℤ} (hμ : ∀ j i, (c j).coord i ∈ (s j).functionWeight (μ j i))
    (hI : ∀ x : X.obj, {j | ∃ (y : X.obj) (_ : x ⟶ y) (g : w j ⟶ y),
      (Ideal.span ((c j).coord '' {i | μ j i ≠ 0})).map (X.p.map g).hom ≠ ⊤}.Finite) :
    {j | ∃ (W : (c j).differentialFrame.WeightedCoordinates k) (Q : Type u) (_ : AddCommGroup Q)
      (_ : Module ℚ Q) (φ : (chartCohomology (w j) 0).obj F →+ Q), W.coord = (c j).coord ∧
        (∀ i, μ j i ≠ 0 → 0 < μ j i ∧ 0 < W.weight i ∧ W.value i = 0) ∧
          (∀ i m, φ (W.operator i • m) = 0) ∧ φ ≠ 0}.Finite := by
  refine (hF.finite_setOf_ne_top ht hF₀ hw hc hI).subset ?_
  rintro j ⟨W, Q, _, _, φ, hW, hμW, hφ, h0⟩
  let D := differentialOperators k (X.p.obj (w j))
  let M : ModuleCat D := (chartCohomology (w j) 0).obj F
  let _ : Module ℚ M := Module.compHom M ((algebraMap k D).comp (algebraMap ℚ k))
  let W' := W.regrade fun i hi => ⟨(hμW i hi).1, (hμW i hi).2.1⟩
  have hE : ⨆ ν, (W'.eulerEnd M).eigenspace ν = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun m => ?_
    have hm : m ∈ AddSubgroup.closure {x : M | ∃ ν : ℤ, (1 : ℤ) • W'.euler • x = ν • x} :=
      closure_eigenvectors_scaling W' (q := 1) (s j) (fun i => by
        rw [one_mul]
        exact hW ▸ hμ j i) F 0 ▸ AddSubgroup.mem_top m
    simp only [one_smul] at hm
    induction hm using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨ν, hν⟩ := hx
      exact Submodule.mem_iSup_of_mem (ν : ℚ) (W'.mem_eigenspace.2
        (hν.trans (Int.cast_smul_eq_zsmul ℚ ν x).symm))
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
  let K : Submodule D M :=
    { carrier := {m | ∀ P : D, φ (P • m) = 0}
      add_mem' := fun hx hy P => by rw [smul_add, map_add, hx, hy, add_zero]
      zero_mem' := fun P => by rw [smul_zero, map_zero]
      smul_mem' := fun a m hm P => by rw [← mul_smul]; exact hm _ }
  refine ⟨K, fun h => h0 (AddMonoidHom.ext fun m => ?_), fun m => ?_⟩
  · have h1 : φ ((1 : D) • m) = 0 := (h ▸ Submodule.mem_top : m ∈ K) 1
    rwa [one_smul] at h1
  · obtain ⟨r, hr⟩ := DifferentialFrame.WeightedCoordinates.exists_pow_apply_eq_zero (W := W)
      (W' := W') rfl hμW hφ hE m
    exact ⟨r, fun f hf P => hr f (hW ▸ hf) P⟩

end SatakeTheory.CoarseFunctor.Joint

end
