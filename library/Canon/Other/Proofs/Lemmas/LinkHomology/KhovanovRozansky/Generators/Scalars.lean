import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateHom
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multiplication by a polynomial of the boundary points

A polynomial in the variables of factorizations that is homogeneous of degree `d` gives natural
maps of quantum degree `2 d` of factorizations up to homotopy, and so of their complexes. On the
complex of a marking without markless circles the map is zero up to homotopy exactly when the
multiplication is a null map of the chains; being zero passes along isomorphisms and shifts.

## Main definitions

* `scalarMap`: multiplication by a polynomial, as a map of complexes.

## Main results

* `scalarMap_natural`, `scalarMap_eq_zero_of_iso`, `scalarMap_shift_eq_zero`;
* `Marking.scalarMap_eq_zero_iff`: the form for the chains of a marking.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

lemma hasDegree_of_isHomogeneous {σ : Type*} {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) : HasDegree P (2 * (d : ℤ)) := fun m hm => by
  have h : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP hm
  rw [h]

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {P : MvPolynomial σ ℚ} {d : ℕ}
  (hP : P.IsHomogeneous d)

include hP in
lemma isHomogeneousMap_scalar (M : MatrixFactorization n w) :
    IsHomogeneousMap (M := M.toGradedFreeModule)
      (N := (M.shift 0 (-(2 * (d : ℤ)))).toGradedFreeModule) (P • LinearMap.id) 0 0 := by
  classical
  rintro i (j : M.Index) m h
  change (M.basis.repr (P • M.basis i) j).coeff m ≠ 0 at h
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul] at h
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same, mul_one] at h
    refine ⟨show M.parity i + 0 = M.parity i + 0 from rfl, ?_⟩
    show 2 * (m.degree : ℤ) + (M.degree i + -(2 * (d : ℤ))) = M.degree i + 0
    have := hasDegree_of_isHomogeneous hP m h
    omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero, coeff_zero] at h
    exact absurd rfl h

/-- Multiplication by a homogeneous polynomial of degree `d`, of quantum degree `2 d`. -/
def scalarHom (M : MatrixFactorization n w) : M ⟶ M.shift 0 (-(2 * (d : ℤ))) :=
  ⟨P • LinearMap.id, isHomogeneousMap_scalar hP M, by
    rw [shift_differential, if_pos rfl]
    exact LinearMap.ext fun v => (M.differential.map_smul P v)⟩

lemma scalarHom_naturality {M N : MatrixFactorization n w} (f : M ⟶ N) :
    f ≫ scalarHom hP N = scalarHom hP M ≫ shiftHom f rfl rfl :=
  hom_ext (LinearMap.ext fun v => (f.1.map_smul P v).symm)

/-- Multiplication by a polynomial on factorizations up to homotopy. -/
def scalarAt (X : CategoryTheory.Quotient (homotopic n w)) :
    X ⟶ (quotientShift n w 0 (-(2 * (d : ℤ)))).obj X :=
  (CategoryTheory.Quotient.functor _).map (scalarHom hP X.as)

lemma scalarAt_naturality {X Y : CategoryTheory.Quotient (homotopic n w)} (f : X ⟶ Y) :
    f ≫ scalarAt hP Y = scalarAt hP X ≫ (quotientShift n w 0 (-(2 * (d : ℤ)))).map f := by
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg _ (scalarHom_naturality hP f)).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _))

/-- Multiplication by a polynomial on a complex. -/
def scalarMap (K : CochainComplex (CategoryTheory.Quotient (homotopic n w)) ℤ) :
    K ⟶ ((quotientShift n w 0 (-(2 * (d : ℤ)))).mapHomologicalComplex _).obj K where
  f i := scalarAt hP (K.X i)
  comm' i j _ := (scalarAt_naturality hP (K.d i j)).symm

lemma scalarMap_natural {K L : CochainComplex (CategoryTheory.Quotient (homotopic n w)) ℤ}
    (f : (HomotopyCategory.quotient _ _).obj K ⟶ (HomotopyCategory.quotient _ _).obj L) :
    f ≫ (HomotopyCategory.quotient _ _).map (scalarMap hP L) =
      (HomotopyCategory.quotient _ _).map (scalarMap hP K) ≫
        ((quotientShift n w 0 (-(2 * (d : ℤ)))).mapHomotopyCategory _).map f := by
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  refine ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans
    ((congrArg _ ?_).trans ((HomotopyCategory.quotient _ _).map_comp _ _))
  exact HomologicalComplex.hom_ext _ _ fun i => scalarAt_naturality hP (f.f i)

/-- Where multiplication is zero it is zero on every isomorphic complex. -/
lemma scalarMap_eq_zero_of_iso {K L : CochainComplex (CategoryTheory.Quotient (homotopic n w)) ℤ}
    (e : (HomotopyCategory.quotient _ _).obj K ≅ (HomotopyCategory.quotient _ _).obj L)
    (h : (HomotopyCategory.quotient _ _).map (scalarMap hP L) = 0) :
    (HomotopyCategory.quotient _ _).map (scalarMap hP K) = 0 := by
  have := scalarMap_natural hP e.hom
  rw [h, Limits.comp_zero] at this
  exact (cancel_mono (((quotientShift n w 0 (-(2 * (d : ℤ)))).mapHomotopyCategory _).map e.hom)).1
    (this.symm.trans Limits.zero_comp.symm)

/-- Shifts commute. -/
def shiftSwapHom (M : MatrixFactorization n w) (p : ZMod 2) (q s : ℤ) :
    (M.shift 0 q).shift p s ⟶ (M.shift p s).shift 0 q :=
  ⟨LinearMap.id, fun i j m h => by
      obtain ⟨h₁, h₂⟩ := isHomogeneousMap_id (M := M.toGradedFreeModule) i j m h
      refine ⟨?_, ?_⟩
      · show M.parity j + p + 0 = M.parity i + 0 + p + 0
        rw [h₁]
      · show 2 * (m.degree : ℤ) + (M.degree j + s + q) = M.degree i + q + s + 0
        omega,
    LinearMap.ext fun v => by
      obtain rfl | rfl := (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p <;> rfl⟩

/-- Shifts commute on factorizations up to homotopy. -/
def shiftSwap (p : ZMod 2) (q s : ℤ) :
    quotientShift n w 0 q ⋙ quotientShift n w p s ⟶ quotientShift n w p s ⋙ quotientShift n w 0 q
    where
  app X := (CategoryTheory.Quotient.functor _).map (shiftSwapHom X.as p q s)
  naturality X Y f := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      ((congrArg _ (hom_ext rfl)).trans ((CategoryTheory.Quotient.functor _).map_comp _ _))

/-- Where multiplication is zero it is zero on the shifted complex. -/
lemma scalarMap_shift_eq_zero {K : CochainComplex (CategoryTheory.Quotient (homotopic n w)) ℤ}
    (h : (HomotopyCategory.quotient _ _).map (scalarMap hP K) = 0) (p : ZMod 2) (s : ℤ) :
    (HomotopyCategory.quotient _ _).map
      (scalarMap hP (((quotientShift n w p s).mapHomologicalComplex _).obj K)) = 0 := by
  have e : scalarMap hP (((quotientShift n w p s).mapHomologicalComplex _).obj K) =
      ((quotientShift n w p s).mapHomologicalComplex _).map (scalarMap hP K) ≫
        (NatTrans.mapHomologicalComplex (shiftSwap p (-(2 * (d : ℤ))) s) _).app K := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    show _ = (CategoryTheory.Quotient.functor _).map (shiftHom (scalarHom hP (K.X i).as) rfl rfl) ≫
      (CategoryTheory.Quotient.functor _).map (shiftSwapHom (K.X i).as p _ s)
    exact (congrArg (CategoryTheory.Quotient.functor _).map (hom_ext rfl :
      scalarHom hP ((K.X i).as.shift p s) =
        shiftHom (scalarHom hP (K.X i).as) rfl rfl ≫ shiftSwapHom (K.X i).as p _ s)).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _)
  refine (congrArg (HomotopyCategory.quotient _ _).map e).trans
    (((HomotopyCategory.quotient _ _).map_comp _ _).trans ?_)
  have h₀ := congrArg (((quotientShift n w p s).mapHomotopyCategory _).map) h
  rw [Functor.map_zero] at h₀
  exact (congrArg (· ≫ _) h₀).trans Limits.zero_comp

end MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (ν : Marking D) (n : ℕ)
  {P : MvPolynomial (Fin b) ℚ} {d : ℕ} (hP : P.IsHomogeneous d)

include hP in
/-- Multiplication by a polynomial is a map of the chains up to homotopy. -/
lemma isStateMorphism_smul : ν.IsStateMorphism ν n 0 (2 * (d : ℤ)) (P • LinearMap.id) := by
  classical
  refine ⟨fun p₀ i j v hv s S a e h => ?_, ?_, 0, fun p₀ i j v _ s S a e h => ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.smul_apply, coeff_smul,
      smul_eq_mul, coeff_mul] at h
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hdeg := hasDegree_of_isHomogeneous hP x.1 (left_ne_zero_of_mul hne)
    obtain ⟨h₁, h₂, h₃⟩ := hv s S a x.2 (right_ne_zero_of_mul hne)
    refine ⟨by rw [h₁, add_zero], by rw [h₂, add_zero], ?_⟩
    rw [← Finset.mem_antidiagonal.1 hx, map_add, Nat.cast_add]
    linarith
  · refine LinearMap.ext fun v => ?_
    simp
  · simp at h
  · refine LinearMap.ext fun v => ?_
    simp

variable [IsEmpty ν.MarklessCircle] {ε : Fin b → Bool} (hε : D.isInward = ε)

/-- Multiplication by a polynomial is zero on the complex exactly when it is null on the chains. -/
theorem scalarMap_eq_zero_iff :
    (HomotopyCategory.quotient _ _).map (scalarMap hP (ν.homotopyCube n hε)) = 0 ↔
      ν.IsStateNull ν n 0 (2 * (d : ℤ)) (P • LinearMap.id) := by
  have hg := ν.isStateMorphism_smul n hP
  rw [← stateHom_eq_zero_iff hε hε hg]
  let I := (finiteCohomology n (boundaryPotential n ε)).ι.mapHomotopyCategory (ComplexShape.up ℤ)
  let u := (HomotopyCategory.quotient _ _).mapIso
    (shiftInclusionIso (n := n) (w := boundaryPotential n ε) 0 (-(2 * (d : ℤ)))
      (ν.cubeComplex n hε))
  have e : I.map (stateHom hε hε hg) ≫ u.hom =
      (HomotopyCategory.quotient _ _).map (scalarMap hP (ν.homotopyCube n hε)) := by
    refine ((HomotopyCategory.quotient _ _).map_comp _ _).symm.trans (congrArg _ ?_)
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    show (CategoryTheory.Quotient.functor _).map (componentHom hε hε hg.1 hg.2.1 i i _) ≫
      _ = (CategoryTheory.Quotient.functor _).map (scalarHom hP (ν.chains n hε i))
    refine Eq.trans (congrArg (_ ≫ ·) ?_) ((Category.comp_id _).trans (congrArg _ ?_))
    · exact Category.id_comp _
    · refine MatrixFactorization.hom_ext (LinearMap.ext fun v => ?_)
      show ν.takeLevel n hε i (P • ν.putLevel n hε i v) = P • v
      rw [map_smul, ν.takeLevel_putLevel]
  rw [← e]
  exact ⟨fun h => I.map_injective (by
    rw [Functor.map_zero]
    exact (cancel_mono u.hom).1 (h.trans Limits.zero_comp.symm)),
    fun h => (congrArg (I.map · ≫ u.hom) h).trans
      ((congrArg (· ≫ u.hom) (I.map_zero _ _)).trans Limits.zero_comp)⟩

end Marking

end Canon.LinkHomology.KhovanovRozansky

end
