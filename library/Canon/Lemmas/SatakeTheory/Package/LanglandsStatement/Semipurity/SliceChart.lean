import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsStatement.Semipurity.SliceModules
import Canon.Lemmas.LanglandsStatement.Semipurity.SupportedQuotient
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeRhamCount

/-!
# Charts that are products of an orbit and a slice

Let the functions of an affine open be the polynomials in `z_1, …, z_d` and `σ_1, …, σ_p` and let
vector fields triangular for brackets, killing the `σ` and triangular on the `z`, act locally
nilpotently on the sections of a coherent D-module. Then finitely many sections killed by the
`∂/∂z` generate. The operators in the `σ` act on the space of killed sections, and the module
they generate from such generators has no non-zero maps to modules torsion along the `σ` as soon
as the D-module has none to modules supported on a closed set containing `σ = 0`.

## Main results

* `Semipurity.exists_orbit_killed_generators`: killed generators.
* `Semipurity.eq_zero_of_hom_slice`: no maps to torsion modules along the slice.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace ClassicalLanglands
  SatakePackage.ClassicalLanglands Monodromic

namespace SatakePackage.Semipurity

open _root_.Semipurity

attribute [local instance] sectionsAlgebra opRing

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U))

/-- The coordinates of a chart that is a product of an orbit and a slice, in one list. -/
def sliceCoordinates : CoordinateSystem k Γ(X.left, U) (Fin (d + p)) :=
  .ofMvPolynomial ((MvPolynomial.renameEquiv k finSumFinEquiv).symm.trans e)

omit [CharZero k] in
/-- The coordinates in the list. -/
theorem sliceCoordinates_coord (i : Fin d ⊕ Fin p) :
    (sliceCoordinates e).coord (finSumFinEquiv i) = e (MvPolynomial.X i) := by
  rw [sliceCoordinates, CoordinateSystem.ofMvPolynomial_coord, AlgEquiv.trans_apply]
  refine congrArg e ?_
  simp

omit [CharZero k] in
/-- The coordinates generate the functions. -/
theorem adjoin_slice_eq_top :
    Algebra.adjoin k (Set.range (fun a => e (MvPolynomial.X (Sum.inl a))) ∪
      Set.range fun l => e (MvPolynomial.X (Sum.inr l))) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨r, rfl⟩ := e.surjective f
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add r r' h h' => rw [map_add]; exact add_mem (h trivial) (h' trivial)
  | mul_X r i h =>
    rw [map_mul]
    refine mul_mem (h trivial) (Algebra.subset_adjoin ?_)
    rcases i with a | l
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨l, rfl⟩

variable (hU : IsAffineOpen U)

/-- The derivative along a coordinate of the chart, as a vector field. -/
def sliceField (i : Fin d ⊕ Fin p) : vectorFields X U :=
  ⟨(differentialFrameOn X hU (sliceCoordinates e)).op (finSumFinEquiv i),
    isVectorField_restrictOperators_op hU (sliceCoordinates e) le_rfl (finSumFinEquiv i)⟩

/-- It differentiates along the coordinate. -/
theorem vectorFieldDerivation_sliceField_coord (i j : Fin d ⊕ Fin p) :
    vectorFieldDerivation (sliceField e hU i) (e (MvPolynomial.X j)) = if i = j then 1 else 0 := by
  rw [← sliceCoordinates_coord]
  refine (differentialFrameOn_op_apply X hU (sliceCoordinates e) _ _).trans ?_
  rw [CoordinateSystem.deriv_coord]
  exact if_congr finSumFinEquiv.injective.eq_iff rfl rfl

/-- The commutation relation with functions. -/
theorem sliceField_mul_mulOn (i : Fin d ⊕ Fin p) (f : Γ(X.left, U)) :
    (sliceField e hU i).1 * mulOn X U f = mulOn X U f * (sliceField e hU i).1 +
      mulOn X U (vectorFieldDerivation (sliceField e hU i) f) :=
  (vectorField_mul_mulOn (sliceField e hU i) f).trans (add_comm _ _)

/-- The derivatives commute. -/
theorem sliceField_commute (i j : Fin d ⊕ Fin p) :
    Commute (sliceField e hU i).1 (sliceField e hU j).1 :=
  (differentialFrameOn X hU (sliceCoordinates e)).op_commute _ _

/-- The relation of a derivative with a coordinate of the slice. -/
theorem sliceField_mul_mulOn_inr (i : Fin d ⊕ Fin p) (l : Fin p) :
    (sliceField e hU i).1 * mulOn X U (e (MvPolynomial.X (Sum.inr l))) =
      mulOn X U (e (MvPolynomial.X (Sum.inr l))) * (sliceField e hU i).1 +
        if i = Sum.inr l then 1 else 0 := by
  rw [sliceField_mul_mulOn, vectorFieldDerivation_sliceField_coord, apply_ite (mulOn X U), map_one,
    map_zero]

/-- The operators of the slice. -/
def sliceWeylHom : WeylAlgebra k (Fin p) →ₐ[k] differentialOperatorsOn X U :=
  WeylAlgebra.lift (fun l => mulOn X U (e (MvPolynomial.X (Sum.inr l))))
    (fun l => (sliceField e hU (Sum.inr l)).1)
    (fun _ _ => ((Commute.all _ _).map (mulOn X U)).eq)
    (fun _ _ => (sliceField_commute e hU _ _).eq)
    (fun i j h => (sliceField_mul_mulOn_inr e hU (Sum.inr i) j).trans
      (by rw [if_neg (fun hij => h (Sum.inr_injective hij)), add_zero]))
    (fun i => (sliceField_mul_mulOn_inr e hU (Sum.inr i) i).trans (by rw [if_pos rfl]))

/-- The coordinates of the slice act by multiplication. -/
theorem sliceWeylHom_X (l : Fin p) :
    sliceWeylHom e hU (WeylAlgebra.X l) = mulOn X U (e (MvPolynomial.X (Sum.inr l))) := by
  simp [sliceWeylHom, WeylAlgebra.lift, WeylAlgebra.X]

/-- The derivations of the slice act by the derivatives. -/
theorem sliceWeylHom_D (l : Fin p) :
    sliceWeylHom e hU (WeylAlgebra.D l) = (sliceField e hU (Sum.inr l)).1 := by
  simp [sliceWeylHom, WeylAlgebra.lift, WeylAlgebra.D]

/-- The operators of the slice commute with the derivatives along the orbit. -/
theorem commute_sliceWeylHom (P : WeylAlgebra k (Fin p)) (a : Fin d) :
    Commute (sliceWeylHom e hU P) (sliceField e hU (Sum.inl a)).1 := by
  induction P using Weyl.induction_left with
  | one => rw [map_one]; exact Commute.one_left _
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | smul c P hP => rw [map_smul]; exact hP.smul_left c
  | X l P hP =>
    rw [map_mul, sliceWeylHom_X]
    refine Commute.mul_left ?_ hP
    refine Commute.symm ?_
    rw [Commute, SemiconjBy, sliceField_mul_mulOn_inr, if_neg (by simp), add_zero]
  | D l P hP =>
    rw [map_mul, sliceWeylHom_D]
    exact (sliceField_commute e hU _ _).mul_left hP

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A subgroup of sections stable under functions and both families of derivatives is stable
under all operators. -/
theorem smul_mem_of_slice (A : AddSubgroup (sectionsModule X M U))
    (hf : ∀ f, ∀ m ∈ A, mulOn X U f • m ∈ A)
    (hw : ∀ a, ∀ m ∈ A, (sliceField e hU (Sum.inl a)).1 • m ∈ A)
    (hE : ∀ l, ∀ m ∈ A, (sliceField e hU (Sum.inr l)).1 • m ∈ A)
    (P : differentialOperatorsOn X U) (m : sectionsModule X M U) (hm : m ∈ A) : P • m ∈ A := by
  refine (differentialFrameOn X hU (sliceCoordinates e)).smul_mem_of_forall (fun f x hx => ?_)
    (fun i x hx => ?_) P hm
  · rw [coe_differentialFrameOn_coeff]
    exact hf f x hx
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
    · exact hw j x hx
    · exact hE j x hx

variable {v : Fin d → vectorFields X U}
  (hvσ : ∀ a l, vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inr l))) = 0)
  (hvz : ∀ a, vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inl a))) = 1)
  (hvz' : ∀ a b, b < a → vectorFieldDerivation (v a) (e (MvPolynomial.X (Sum.inl b))) = 0)

include hvσ hvz hvz' in
/-- A section killed by triangular fields along the orbit is killed by the derivatives. -/
theorem sliceField_smul_eq_zero {h : sectionsModule X M U} (hh : ∀ a, (v a).1 • h = 0)
    (a : Fin d) : (sliceField e hU (Sum.inl a)).1 • h = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d ≤ (a : ℕ) + j := ⟨d, Nat.le_add_left _ _⟩
  induction j generalizing a with
  | zero => exact absurd a.2 (by omega)
  | succ j ih =>
    have hva : (v a).1 = ∑ l, mulOn X U (vectorFieldDerivation (v a)
        ((sliceCoordinates e).coord l)) * (differentialFrameOn X hU (sliceCoordinates e)).op l := by
      refine (vectorField_eq_sum hU (sliceCoordinates e) le_rfl (v a).2).trans
        (Finset.sum_congr rfl fun l _ => ?_)
      rw [restrictSections_self]
      rfl
    have hsum := congrArg (fun P : differentialOperatorsOn X U => P • h) hva
    simp only [hh a, Finset.sum_smul] at hsum
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hsum
    simp only [sliceCoordinates_coord, hvσ, map_zero, zero_mul, zero_smul, Finset.sum_const_zero,
      add_zero] at hsum
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h),
      hvz, map_one, one_mul] at hsum
    · exact hsum.symm
    · rcases lt_or_gt_of_ne hb with hlt | hgt
      · rw [hvz' a b hlt, map_zero, zero_mul, zero_smul]
      · rw [mul_smul]
        refine (congrArg _ ?_).trans (smul_zero _)
        exact ih b (by have := Fin.lt_def.1 hgt; omega)

include hvz hvz' in
/-- Sections killed by the fields along the orbit generate. -/
theorem span_killed_eq_top
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (hnil : ∀ a, ∀ m : sectionsModule X M U, ∃ N : ℕ, (v a).1 ^ N • m = 0) :
    Submodule.span (differentialOperatorsOn X U)
      {h : sectionsModule X M U | ∀ a, (v a).1 • h = 0} = ⊤ := by
  have hk : ∀ c, mulOn X U (algebraMap k Γ(X.left, U) c) =
      algebraMap k (differentialOperatorsOn X U) c := fun c => functionOperators_algebraMap (U := U)
          c
  have hv : ∀ a f, (v a).1 * mulOn X U f =
      mulOn X U f * (v a).1 + mulOn X U (vectorFieldDerivation (v a) f) :=
    fun a f => (vectorField_mul_mulOn (v a) f).trans (add_comm _ _)
  refine eq_top_iff.2 fun m _ => ?_
  have hm := mem_closure_smul_killed (D := differentialOperatorsOn X U)
    (N := sectionsModule X M U) (ψ := mulOn X U) hk hv hbr hvz hvz' hnil m
  refine (AddSubgroup.closure_le (Submodule.span (differentialOperatorsOn X U)
    {h : sectionsModule X M U | ∀ a, (v a).1 • h = 0}).toAddSubgroup).2 ?_ hm
  rintro x ⟨f, h, hh, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span hh)

include hvσ hvz hvz' in
/-- **Killed generators.** -/
theorem exists_orbit_killed_generators
    [Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U)]
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (hnil : ∀ a, ∀ m : sectionsModule X M U, ∃ N : ℕ, (v a).1 ^ N • m = 0) :
    ∃ (r : ℕ) (s : Fin r → sectionsModule X M U),
      Submodule.span (differentialOperatorsOn X U) (Set.range s) = ⊤ ∧
      ∀ a i, (sliceField e hU (Sum.inl a)).1 • s i = 0 := by
  classical
  have htop := span_killed_eq_top e hvz hvz' hbr hnil (M := M)
  obtain ⟨t, htH, ht⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).1 (htop ▸ Module.Finite.fg_top)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ?_, fun a i =>
    sliceField_smul_eq_zero e hU hvσ hvz hvz' (htH (t.equivFin.symm i).2) a⟩
  rw [show Set.range (fun i => (t.equivFin.symm i).1) = (t : Set (sectionsModule X M U)) from
    Set.ext fun x => ⟨fun ⟨i, hi⟩ => hi ▸ (t.equivFin.symm i).2,
      fun hx => ⟨t.equivFin ⟨x, hx⟩, by simp⟩⟩, ← ht, htop]

variable [Smooth X.hom]

/-- **No maps to torsion modules along the slice.** -/
theorem eq_zero_of_hom_slice (hM : isQuasicoherentDModule X M)
    (hUc : ∀ A : X.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ U : X.left.Opens) : Set X.left))
    {C : Set X.left} (hC : IsClosed C)
    (hσC : ∀ x ∈ U, (∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l)))) → x ∈ C)
    (hfree : ∀ Q, isQuasicoherentDModule X Q → IsZeroOn Q ⟨Cᶜ, hC.isOpen_compl⟩ →
      ∀ φ : M ⟶ Q, φ = 0)
    {r : ℕ} {s : Fin r → sectionsModule X M U}
    (hgen : Submodule.span (differentialOperatorsOn X U) (Set.range s) = ⊤)
    {M₀ : Type u} [AddCommGroup M₀] [Module (WeylAlgebra k (Fin p)) M₀]
    (ι : M₀ →+ sectionsModule X M U) (hι : Function.Injective ι)
    (hιρ : ∀ P x, ι (P • x) = sliceWeylHom e hU P • ι x)
    (hιw : ∀ a x, (sliceField e hU (Sum.inl a)).1 • ι x = 0) (hs : ∀ i, s i ∈ Set.range ι)
    {T : Type u} [AddCommGroup T] [Module (WeylAlgebra k (Fin p)) T]
    (hT : ∀ l (y : T), ∃ a : ℕ, (WeylAlgebra.X l : WeylAlgebra k (Fin p)) ^ a • y = 0)
    (g : M₀ →ₗ[WeylAlgebra k (Fin p)] T) : g = 0 := by
  refine eq_zero_of_hom_torsion (k := k) (D := differentialOperatorsOn X U)
    (N := sectionsModule X M U) (ψ := mulOn X U)
    (w := fun a => (sliceField e hU (Sum.inl a)).1)
    (δ := fun a => vectorFieldDerivation (sliceField e hU (Sum.inl a)))
    (z := fun a => e (MvPolynomial.X (Sum.inl a)))
    (σ := fun l => e (MvPolynomial.X (Sum.inr l)))
    (ε := fun l => vectorFieldDerivation (sliceField e hU (Sum.inr l)))
    (sliceWeylHom e hU) (sliceWeylHom_X e hU) (fun c => functionOperators_algebraMap (U := U) c)
    (fun a => sliceField_mul_mulOn e hU (Sum.inl a))
    (fun l f => by rw [sliceWeylHom_D]; exact sliceField_mul_mulOn e hU (Sum.inr l) f)
    (fun a b => sliceField_commute e hU _ _) (fun l a => commute_sliceWeylHom e hU _ a)
    (fun a b => (vectorFieldDerivation_sliceField_coord e hU _ _).trans
      (if_congr Sum.inl_injective.eq_iff rfl rfl))
    (fun a l => (vectorFieldDerivation_sliceField_coord e hU _ _).trans (if_neg (by simp)))
    (adjoin_slice_eq_top e)
    (fun A hf hw hE => smul_mem_of_slice e hU A hf hw fun l m hm => by
      rw [← sliceWeylHom_D]; exact hE l m hm)
    (fun Q hQ => ?_) hgen ι hι hιρ hιw hs hT g
  rw [← Submodule.span_eq Q]
  exact eq_top_of_forall_hom_eq_zero hM hU hUc (Q : Set (sectionsModule X M U)) hQ hC hσC hfree

end SatakePackage.Semipurity
