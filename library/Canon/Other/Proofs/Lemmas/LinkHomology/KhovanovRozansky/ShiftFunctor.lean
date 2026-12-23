import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Composing the shifts of `hmf_w`

The shifts `⟨p⟩{q}` compose by adding, on `hmf_w` and on the homotopy category of complexes over
it, and `⟨0⟩{0}` is the identity.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky.MatrixFactorization

open GradedFreeModule

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- Shifting twice is shifting by the sum. -/
lemma shift_shift_add (M : MatrixFactorization n w) (p p' : ZMod 2) (a b : ℤ) :
    (M.shift p a).shift p' b = M.shift (p + p') (a + b) := by
  obtain ⟨⟨C, I, β, par, deg⟩, d, hsq, hd⟩ := M
  have h₁ : (fun i => par i + p + p') = fun i => par i + (p + p') :=
    funext fun i => add_assoc _ _ _
  have h₂ : (fun i => deg i + a + b) = fun i => deg i + (a + b) :=
    funext fun i => add_assoc _ _ _
  have hz : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  simp only [shift]
  congr 1
  · exact congrArg₂ (fun (π : I → ZMod 2) (δ : I → ℤ) =>
      ({ Carrier := C, Index := I, basis := β, parity := π, degree := δ } :
        GradedFreeModule σ)) h₁ h₂
  all_goals rcases hz p with rfl | rfl
  all_goals rcases hz p' with rfl | rfl
  all_goals first | exact proof_irrel_heq _ _ | rfl | exact neg_neg d

/-- The shift by zero changes nothing. -/
lemma shift_zero (M : MatrixFactorization n w) : M.shift 0 0 = M := by
  obtain ⟨⟨C, I, β, par, deg⟩, d, hsq, hd⟩ := M
  simp [shift]

/-- The identity between two objects of `hmf_w` with equal factorizations. -/
def HMF.isoOfEq {X Y : HMF n w} (h : X.toFactorization = Y.toFactorization) : X ≅ Y :=
  eqToIso (by
    obtain ⟨⟨X⟩, hX⟩ := X
    obtain ⟨⟨Y⟩, hY⟩ := Y
    obtain rfl : X = Y := h
    rfl)

/-- The class of a map commutes with relabelling its source and target. -/
lemma HMF.homMk_comp_isoOfEq {M M' N N' : MatrixFactorization n w} (hM : M.HasFiniteCohomology)
    (hM' : M'.HasFiniteCohomology) (hN : N.HasFiniteCohomology) (hN' : N'.HasFiniteCohomology)
    (eM : M = M') (eN : N = N') (g : M ⟶ N) (g' : M' ⟶ N') (h : HEq g.1 g'.1) :
    (ObjectProperty.homMk ((Quotient.functor (homotopic n w)).map g) :
        (⟨⟨M⟩, hM⟩ : HMF n w) ⟶ ⟨⟨N⟩, hN⟩) ≫ (HMF.isoOfEq eN).hom =
      (HMF.isoOfEq eM).hom ≫ (ObjectProperty.homMk ((Quotient.functor (homotopic n w)).map g') :
        (⟨⟨M'⟩, hM'⟩ : HMF n w) ⟶ ⟨⟨N'⟩, hN'⟩) := by
  subst eM eN
  obtain rfl : g = g' := hom_ext (eq_of_heq h)
  simp [HMF.isoOfEq]

variable (n w)

/-- The shift functors compose by adding. -/
def shiftFunctorComp (p p' : ZMod 2) (a b : ℤ) :
    shiftFunctor n w p a ⋙ shiftFunctor n w p' b ≅ shiftFunctor n w (p + p') (a + b) :=
  NatIso.ofComponents (fun X => HMF.isoOfEq (shift_shift_add X.toFactorization p p' a b))
    fun {X Y} f => by
      obtain ⟨⟨M⟩, hM⟩ := X
      obtain ⟨⟨N⟩, hN⟩ := Y
      obtain ⟨f⟩ := f
      obtain ⟨g, rfl⟩ := Quot.exists_rep f
      exact HMF.homMk_comp_isoOfEq _ _ _ _ (shift_shift_add M p p' a b)
        (shift_shift_add N p p' a b) _ _ HEq.rfl

/-- `⟨0⟩{0}` is the identity functor. -/
def shiftFunctorZero : shiftFunctor n w 0 0 ≅ 𝟭 (HMF n w) :=
  NatIso.ofComponents (fun X => HMF.isoOfEq (shift_zero X.toFactorization))
    fun {X Y} f => by
      obtain ⟨⟨M⟩, hM⟩ := X
      obtain ⟨⟨N⟩, hN⟩ := Y
      obtain ⟨f⟩ := f
      obtain ⟨g, rfl⟩ := Quot.exists_rep f
      exact HMF.homMk_comp_isoOfEq _ _ _ _ (shift_zero M) (shift_zero N) _ _ HEq.rfl

variable {ι : Type} (c : ComplexShape ι)

/-- The shifts compose by adding on the homotopy category of complexes over `hmf_w`. -/
def shiftComplexesComp (p p' : ZMod 2) (a b : ℤ) :
    (shiftFunctor n w p a).mapHomotopyCategory c ⋙
        (shiftFunctor n w p' b).mapHomotopyCategory c ≅
      (shiftFunctor n w (p + p') (a + b)).mapHomotopyCategory c :=
  Functor.mapHomotopyCategoryCompIso (shiftFunctorComp n w p p' a b) c

/-- `⟨0⟩{0}` fixes every complex over `hmf_w` up to isomorphism. -/
def shiftComplexesZero (K : HomotopyCategory (HMF n w) c) :
    ((shiftFunctor n w 0 0).mapHomotopyCategory c).obj K ≅ K :=
  (HomotopyCategory.quotient _ c).mapIso
    ((NatIso.mapHomologicalComplex (shiftFunctorZero n w) c ≪≫
      Functor.mapHomologicalComplexIdIso _ c).app K.as)

/-- Equal shifts give isomorphic complexes. -/
def shiftComplexesCongr {p p' : ZMod 2} (hp : p = p') {a a' : ℤ} (ha : a = a')
    (K : HomotopyCategory (HMF n w) c) :
    ((shiftFunctor n w p a).mapHomotopyCategory c).obj K ≅
      ((shiftFunctor n w p' a').mapHomotopyCategory c).obj K :=
  eqToIso (by subst hp ha; rfl)

end Canon.LinkHomology.KhovanovRozansky.MatrixFactorization
