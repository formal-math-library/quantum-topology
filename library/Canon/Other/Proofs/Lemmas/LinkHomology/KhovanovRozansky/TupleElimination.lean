import Canon.Other.Proofs.Lemmas.Algebra.Homology.ThreeTermComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftedCopies
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Cancelling complexes of sums of copies of one factorization

A complex over `hmf_w` in degrees `-1`, `0`, `1` whose terms are sums of shifted copies of one
factorization and whose differentials are given by matrices of external polynomials is homotopy
equivalent to one copy in degree `0` as soon as matrices of the required degrees split it so.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky.MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- An isomorphism, up to homotopy, of an object of `hmf_w` with a sum of shifted copies. -/
abbrev CopiesPresentation (M : MatrixFactorization n w) (p : ZMod 2) {d : ℕ} (a : Fin d → ℤ)
    (X : HMF n w) : Type :=
  X.obj ≅ (CategoryTheory.Quotient.functor (homotopic n w)).obj
    (pi fun i => M.shift p (a i))

variable {M : MatrixFactorization n w} {p : ZMod 2} {d d' d'' : ℕ} {a : Fin d → ℤ}
  {a' : Fin d' → ℤ} {a'' : Fin d'' → ℤ} {X Y Z : HMF n w}

/-- The map of two presented objects with a given matrix. -/
def presentedHom (e : CopiesPresentation M p a X) (e' : CopiesPresentation M p a' Y)
    (Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ))
    (h : HasShiftDegree a a' Φ) : X ⟶ Y :=
  ObjectProperty.homMk
    (e.hom ≫ (CategoryTheory.Quotient.functor _).map (M.tupleHom p a a' Φ h) ≫ e'.inv)

lemma presentedHom_congr (e : CopiesPresentation M p a X) (e' : CopiesPresentation M p a' Y)
    {Φ Φ' : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    (eq : Φ = Φ') (h : HasShiftDegree a a' Φ) :
    presentedHom e e' Φ h = presentedHom e e' Φ' (eq ▸ h) := by
  subst eq
  rfl

lemma presentedHom_comp (e : CopiesPresentation M p a X) (e' : CopiesPresentation M p a' Y)
    (e'' : CopiesPresentation M p a'' Z)
    {Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    {Ψ : (Fin d' → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d'' → MvPolynomial σ ℚ)}
    (hΦ : HasShiftDegree a a' Φ) (hΨ : HasShiftDegree a' a'' Ψ) :
    presentedHom e e' Φ hΦ ≫ presentedHom e' e'' Ψ hΨ =
      presentedHom e e'' (Ψ ∘ₗ Φ) (hΦ.comp hΨ) := by
  apply ObjectProperty.hom_ext
  simp only [presentedHom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    Category.assoc, Iso.inv_hom_id_assoc, ← tupleHom_comp M p hΦ hΨ, Functor.map_comp]

lemma presentedHom_id (e : CopiesPresentation M p a X) :
    presentedHom e e LinearMap.id (hasShiftDegree_id a) = 𝟙 X := by
  apply ObjectProperty.hom_ext
  simp only [presentedHom, ObjectProperty.homMk_hom, tupleHom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]
  rfl

lemma presentedHom_add (e : CopiesPresentation M p a X) (e' : CopiesPresentation M p a' Y)
    {Φ Φ' : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    (h : HasShiftDegree a a' Φ) (h' : HasShiftDegree a a' Φ') :
    presentedHom e e' (Φ + Φ') (h.add h') = presentedHom e e' Φ h + presentedHom e e' Φ' h' := by
  apply ObjectProperty.hom_ext
  simp only [presentedHom, ObjectProperty.homMk_hom]
  change e.hom ≫ (CategoryTheory.Quotient.functor _).map _ ≫ e'.inv =
    e.hom ≫ (CategoryTheory.Quotient.functor _).map (M.tupleHom p a a' Φ h) ≫ e'.inv +
      e.hom ≫ (CategoryTheory.Quotient.functor _).map (M.tupleHom p a a' Φ' h') ≫ e'.inv
  rw [← Preadditive.comp_add, ← Preadditive.add_comp, M.tupleHom_add p h h']
  rfl

lemma presentedHom_zero (e : CopiesPresentation M p a X) (e' : CopiesPresentation M p a' Y) :
    presentedHom e e' 0 (hasShiftDegree_zero a a') = 0 := by
  apply ObjectProperty.hom_ext
  simp only [presentedHom, ObjectProperty.homMk_hom, tupleHom_zero]
  change e.hom ≫ 0 ≫ e'.inv = 0
  rw [zero_comp, comp_zero]

/-- A map is given by a matrix if it is so between the presentations. -/
lemma presentedHom_eq_of_map {M' N' : MatrixFactorization n w} {hM : M'.HasFiniteCohomology}
    {hN : N'.HasFiniteCohomology} (e : CopiesPresentation M p a (⟨⟨M'⟩, hM⟩ : HMF n w))
    (e' : CopiesPresentation M p a' (⟨⟨N'⟩, hN⟩ : HMF n w))
    {Φ : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d' → MvPolynomial σ ℚ)}
    (h : HasShiftDegree a a' Φ) {ι : pi (fun i => M.shift p (a i)) ⟶ M'}
    {π : N' ⟶ pi (fun i => M.shift p (a' i))}
    (hι : e.inv = (CategoryTheory.Quotient.functor _).map ι)
    (hπ : e'.hom = (CategoryTheory.Quotient.functor _).map π) {f : M' ⟶ N'}
    (he : ι ≫ f ≫ π = M.tupleHom p a a' Φ h) :
    presentedHom e e' Φ h = ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map f) := by
  apply ObjectProperty.hom_ext
  simp only [presentedHom, ObjectProperty.homMk_hom, ← he, Functor.map_comp, ← hι, ← hπ,
    Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
  exact Category.comp_id _

variable {d₁ d₀ d₂ : ℕ} {a₁ : Fin d₁ → ℤ} {a₀ : Fin d₀ → ℤ} {a₂ : Fin d₂ → ℤ} {b : Fin 1 → ℤ}

/-- The matrices that split a complex with three terms onto one copy in the middle. -/
structure TupleSplitting (σ : Type) {d₁ d₀ d₂ : ℕ} (a₁ : Fin d₁ → ℤ) (a₀ : Fin d₀ → ℤ)
    (a₂ : Fin d₂ → ℤ) (b : Fin 1 → ℤ)
    (D₁ : (Fin d₁ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₀ → MvPolynomial σ ℚ))
    (D₂ : (Fin d₀ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₂ → MvPolynomial σ ℚ)) where
  /-- A left inverse of the first differential. -/
  r : (Fin d₀ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₁ → MvPolynomial σ ℚ)
  /-- The part over the last term. -/
  t : (Fin d₀ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₂ → MvPolynomial σ ℚ)
  /-- A right inverse of the second differential. -/
  s : (Fin d₂ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₀ → MvPolynomial σ ℚ)
  /-- The map onto the remaining copy. -/
  l : (Fin d₀ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin 1 → MvPolynomial σ ℚ)
  /-- The remaining copy. -/
  c : (Fin 1 → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₀ → MvPolynomial σ ℚ)
  r_degree : HasShiftDegree a₀ a₁ r
  t_degree : HasShiftDegree a₀ a₂ t
  s_degree : HasShiftDegree a₂ a₀ s
  l_degree : HasShiftDegree a₀ b l
  c_degree : HasShiftDegree b a₀ c
  r_comp : r ∘ₗ D₁ = LinearMap.id
  comp_s : D₂ ∘ₗ s = LinearMap.id
  l_comp : l ∘ₗ D₁ = 0
  l_comp_s : l ∘ₗ s = 0
  l_comp_c : l ∘ₗ c = LinearMap.id
  decomposition : D₁ ∘ₗ r + s ∘ₗ t + c ∘ₗ l = LinearMap.id

/-- A presented complex with a splitting is homotopy equivalent to the remaining copy. -/
theorem TupleSplitting.nonempty_homotopyEquiv {K L : CochainComplex (HMF n w) ℤ}
    (hK : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i ≠ 0 → IsZero (L.X i))
    {e₁ : CopiesPresentation M p a₁ (K.X (-1))} {e₀ : CopiesPresentation M p a₀ (K.X 0)}
    {e₂ : CopiesPresentation M p a₂ (K.X 1)} (eL : CopiesPresentation M p b (L.X 0))
    {D₁ : (Fin d₁ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₀ → MvPolynomial σ ℚ)}
    {D₂ : (Fin d₀ → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (Fin d₂ → MvPolynomial σ ℚ)}
    (T : TupleSplitting σ a₁ a₀ a₂ b D₁ D₂) (h₁ : HasShiftDegree a₁ a₀ D₁)
    (h₂ : HasShiftDegree a₀ a₂ D₂) (hd₁ : K.d (-1) 0 = presentedHom e₁ e₀ D₁ h₁)
    (hd₂ : K.d 0 1 = presentedHom e₀ e₂ D₂ h₂) : Nonempty (HomotopyEquiv K L) := by
  have : IsIso (presentedHom e₂ e₀ T.s T.s_degree ≫ K.d 0 1) := by
    rw [hd₂, presentedHom_comp, presentedHom_congr _ _ T.comp_s, presentedHom_id]
    infer_instance
  refine Canon.ThreeTermComplex.nonempty_homotopyEquiv hK hL
    (presentedHom e₀ e₁ T.r T.r_degree) (presentedHom e₀ e₂ T.t T.t_degree)
    (presentedHom e₂ e₀ T.s T.s_degree) (presentedHom e₀ eL T.l T.l_degree)
    (presentedHom eL e₀ T.c T.c_degree) ?_ ?_ ?_ ?_ ?_
  · rw [hd₁, presentedHom_comp, presentedHom_congr _ _ T.r_comp, presentedHom_id]
  · rw [hd₁, presentedHom_comp, presentedHom_congr _ _ T.l_comp, presentedHom_zero]
  · rw [presentedHom_comp, presentedHom_congr _ _ T.l_comp_s, presentedHom_zero]
  · rw [presentedHom_comp, presentedHom_congr _ _ T.l_comp_c, presentedHom_id]
  · rw [hd₁, presentedHom_comp, presentedHom_comp, presentedHom_comp, ← presentedHom_add,
      ← presentedHom_add, presentedHom_congr _ _ T.decomposition, presentedHom_id]

end Canon.LinkHomology.KhovanovRozansky.MatrixFactorization
