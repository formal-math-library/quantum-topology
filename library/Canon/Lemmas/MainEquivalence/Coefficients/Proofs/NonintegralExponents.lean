import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.LineExponents
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.VariableBases

/-!
# Direct images without integral exponents

Let `v_1, .., v_r` and `u_1, .., u_s` be the coordinates of an affine space over a field of
characteristic zero, and `E_i` vector fields with weights on the coordinates such that `v_i` has
weight one for `E_i` and zero for the others. Let the exponents of a complex of modules over the
operators for `E_i - v_i` be in `α_i + ℤ`, where no `α_i` is an integer. Then the direct image of
the complex, moved by `r` degrees, has the cohomology of the direct image of its inverse image to
the points where all `v_i` are one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.weightOperator`: the operators.
* `SatakeTheory.MainEquivalence.nonempty_directImage_homology_iso`: the comparison.
-/

universe u

noncomputable section

open CategoryTheory Limits DerivedGeometry
open MvPolynomial (X rename)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The operator of a vector field with given weights on the variables and of a function. -/
def weightOperator {σ : Type} (c : σ → ℤ) (a : MvPolynomial σ k) :
    differentialOperators k (MvPolynomial σ k) :=
  relativeOperator k k _ (weightField k c) + mulOperator a

/-- Rings of polynomials are smooth. -/
instance smooth_mvPolynomial_fin (n : ℕ) : Algebra.Smooth k (MvPolynomial (Fin n) k) :=
  ⟨inferInstance, inferInstance⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} (i : Fin (n + 1)) {c : Fin (n + 1) → ℤ} {a : MvPolynomial (Fin n) k}
  {M : DerivedCategory (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin (n + 1)) k)))}

/-- Exponents of direct images that forget one coordinate. -/
theorem integralExponents_directImage_rename [CharZero k]
    (hM : integralExponents (weightOperator c (rename i.succAbove a)) M) :
    integralExponents (weightOperator (c ∘ i.succAbove) a)
      ((directImage (rename i.succAbove)).obj M) := by
  let := (rename (R := k) i.succAbove).toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
    .of_algebraMap_eq fun x => ((rename i.succAbove).commutes x).symm
  obtain ⟨e, he⟩ := exists_algEquiv_succAbove k i
  obtain ⟨b, hb, h₁, D, hD⟩ := exists_monomialBasis_of_algEquiv e
  exact hb.integralExponents_directImage (weightField_rename k c i.succAbove) hD (m := c i)
    (by rw [h₁, he, weightField_X]) (fun _ => rfl) hM

/-- Exponents of inverse images to the points where one coordinate is a constant. -/
theorem integralExponents_derivedPullback_eval (hc : c i = 0)
    {g : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k}
    (hg : ∀ j, g (X (i.succAbove j)) = X j)
    {t : k} (ht : g (X i) = algebraMap k _ t)
    (hM : integralExponents (weightOperator c (rename i.succAbove a)) M) :
    integralExponents (weightOperator (c ∘ i.succAbove) a) ((derivedPullback g).obj M) := by
  let := (rename (R := k) i.succAbove).toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
    .of_algebraMap_eq fun x => ((rename i.succAbove).commutes x).symm
  obtain ⟨e, he⟩ := exists_algEquiv_succAbove k i
  obtain ⟨b, hb, h₁, D, hD⟩ := exists_monomialBasis_of_algEquiv e
  have hg' : g.comp (rename i.succAbove) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun j => by simp [hg]
  exact hb.integralExponents_derivedPullback (weightField_rename k c i.succAbove) hD
    (by rw [h₁, he, weightField_X, hc, zero_smul]) (AlgHom.congr_fun hg') (c := t)
    (by rw [h₁, he, ht]) hM

omit M in
/-- The direct image along the identity. -/
theorem nonempty_directImage_id_iso (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    Nonempty (directImage (AlgHom.id k A) ≅ 𝟭 _) := by
  obtain ⟨e⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  exact ⟨(directImageAdjunction _).rightAdjointUniq (Adjunction.id.ofNatIsoLeft e.symm)⟩

omit i in
/-- Exponents of direct images that forget all coordinates but the first. -/
theorem integralExponents_directImage_first [CharZero k] {a : MvPolynomial (Fin 1) k}
    (hM : integralExponents (weightOperator c (rename (fun _ => 0) a)) M) :
    integralExponents (weightOperator (fun _ => c 0) a)
      ((directImage (rename (R := k) fun _ : Fin 1 => (0 : Fin (n + 1)))).obj M) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := nonempty_directImage_id_iso (k := k) (MvPolynomial (Fin 1) k)
    have h : rename (R := k) (fun _ : Fin 1 => (0 : Fin (0 + 1))) = AlgHom.id k _ :=
      MvPolynomial.algHom_ext fun j => by rw [Fin.fin_one_eq_zero j]; simp
    have hc : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Fin.fin_one_eq_zero j]
    rw [h] at hM ⊢
    rw [hc]
    exact (integralExponents _).prop_of_iso (e.symm.app M) hM
  | succ n ih =>
    let f : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin (n + 1)) k := rename fun _ => 0
    let g : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 2)) k :=
      rename (Fin.last (n + 1)).succAbove
    have h : rename (R := k) (fun _ : Fin 1 => (0 : Fin (n + 2))) = g.comp f :=
      MvPolynomial.algHom_ext fun j => by simp [f, g]
    rw [h] at hM ⊢
    have h₁ := ih (integralExponents_directImage_rename (Fin.last (n + 1)) hM)
    have hc : c ((Fin.last (n + 1)).succAbove 0) = c 0 := by simp
    rw [← hc]
    exact (integralExponents _).prop_of_iso ((directImageComp f g).symm.app M) h₁

omit i c a M in
/-- **Without integral exponents the direct image along a line, moved by one degree, has the
cohomology of the value at one.** -/
theorem nonempty_directImage_line_iso [CharZero k] {α : k} (hα : ∀ n : ℤ, α ≠ n)
    {g : MvPolynomial (Fin 1) k →ₐ[k] k} (hg : g (X 0) = 1) (p : ℤ) :
    let P := integralExponents (weightOperator (k := k) (fun _ : Fin 1 => 1)
      (-(X 0 + MvPolynomial.C α)))
    Nonempty (P.ι ⋙ directImage (Algebra.ofId k _) ⋙ shiftFunctor _ (1 : ℤ) ⋙
        DerivedCategory.homologyFunctor _ p ≅
      P.ι ⋙ derivedPullback g ⋙ DerivedCategory.homologyFunctor _ p) := by
  obtain ⟨b, hb, h₁, D, hD⟩ :=
    exists_monomialBasis_of_algEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  have hX : b 1 = X 0 := h₁.trans ((AlgEquiv.symm_apply_eq _).2 (by simp))
  have hE : weightField k (fun _ : Fin 1 => 1) = b 1 • D := MvPolynomial.derivation_ext fun j => by
    rw [Fin.fin_one_eq_zero j, weightField_X, Derivation.smul_apply, ← hX, hD, one_smul,
      smul_eq_mul, mul_one]
  refine hb.nonempty_directImage_shift_homology_iso hD (fun _ => rfl) (fun _ => g.commutes _)
    (by rw [hX, hg]) hα (fun x => ?_) p
  show weightField k (fun _ : Fin 1 => 1) x + -(X 0 + MvPolynomial.C α) * x = _
  rw [hE, Derivation.smul_apply, smul_eq_mul, hX, MvPolynomial.smul_eq_C_mul]
  ring

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] i c a M in
/-- Evaluation of the first variable is a change of the base. -/
theorem isPushout_eval {g : MvPolynomial (Fin 1) k →ₐ[k] k} (hg : g (X 0) = 1)
    {g₀ : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k} (h₀ : g₀ (X 0) = 1)
    (h₁ : ∀ j : Fin n, g₀ (X j.succ) = X j) :
    IsPushout (CommAlgCat.ofHom (rename (R := k) fun _ : Fin 1 => (0 : Fin (n + 1))))
      (CommAlgCat.ofHom g) (CommAlgCat.ofHom g₀) (CommAlgCat.ofHom (Algebra.ofId k _)) := by
  refine ⟨⟨CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun j => ?_)⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s => CommAlgCat.ofHom (s.inl.hom.comp (rename Fin.succ)))
      (fun s => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun j => ?_))
      (fun s => CommAlgCat.hom_ext (Subsingleton.elim _ _))
      fun s m hm _ => CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun j => ?_)⟩⟩
  · rw [Fin.fin_one_eq_zero j]
    simp [h₀, hg]
  · induction j using Fin.cases with
    | zero =>
      have h : s.inl.hom (rename (fun _ : Fin 1 => (0 : Fin (n + 1))) (X 0)) =
        s.inr.hom (g (X 0)) := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom s.condition) (X 0)
      rw [MvPolynomial.rename_X, hg, map_one] at h
      simp [h₀, h]
    | succ j => simp [h₁]
  · have h : m.hom (g₀ (X j.succ)) = s.inl.hom (X j.succ) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) (X j.succ)
    rw [h₁] at h
    simp [h]

/-- The first `r` of `s + r` coordinates. -/
abbrev first (s : ℕ) {r : ℕ} (i : Fin r) : Fin (s + r) :=
  i.castLE (Nat.le_add_left r s)

/-- Complexes without integral exponents for vector fields whose weights on the first variables are
those of the variables. -/
def nonintegralExponents {s r : ℕ} (c : Fin r → Fin (s + r) → ℤ) (α : Fin r → k) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k
      (MvPolynomial (Fin (s + r)) k)))) := fun M =>
  ∀ i, integralExponents (weightOperator (c i)
    (-(X (first s i) + MvPolynomial.C (α i)))) M

omit i c a M in
/-- **Without integral exponents** the direct image along an affine space has the cohomology of the
direct image of the inverse image to the points where the first coordinates are one. -/
theorem nonempty_directImage_homology_iso [CharZero k] {s r : ℕ} {c : Fin r → Fin (s + r) → ℤ}
    (hc : ∀ i j : Fin r, c i (first s j) = if i = j then 1 else 0)
    {α : Fin r → k} (hα : ∀ i (n : ℤ), α i ≠ n)
    {g : MvPolynomial (Fin (s + r)) k →ₐ[k] MvPolynomial (Fin s) k}
    (hg₁ : ∀ i : Fin r, g (X (first s i)) = 1)
    (hg₂ : ∀ j : Fin s, g (X (j.addNat r)) = X j) (p : ℤ) :
    Nonempty ((nonintegralExponents c α).ι ⋙ directImage (Algebra.ofId k _) ⋙
        shiftFunctor _ (r : ℤ) ⋙ DerivedCategory.homologyFunctor _ p ≅
      (nonintegralExponents c α).ι ⋙ derivedPullback g ⋙ directImage (Algebra.ofId k _) ⋙
        DerivedCategory.homologyFunctor _ p) := by
  induction r with
  | zero =>
    obtain rfl : g = AlgHom.id k (MvPolynomial (Fin s) k) := MvPolynomial.algHom_ext hg₂
    obtain ⟨e⟩ := (isInverseImageAlong_derivedPullback
      (AlgHom.id k (MvPolynomial (Fin s) k))).nonempty_id_iso
    exact ⟨Functor.isoWhiskerLeft (nonintegralExponents c α).ι
      (Functor.isoWhiskerLeft (directImage (Algebra.ofId k _)) (Functor.isoWhiskerRight
        (shiftFunctorZero' _ _ Nat.cast_zero) (DerivedCategory.homologyFunctor _ p)) ≪≫
      Functor.isoWhiskerRight e.symm
        (directImage (Algebra.ofId k _) ⋙ DerivedCategory.homologyFunctor _ p))⟩
  | succ r ih =>
    let n := s + r
    let P := nonintegralExponents c α
    let f : k →ₐ[k] MvPolynomial (Fin 1) k := Algebra.ofId k _
    let f₀ : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin (n + 1)) k := rename fun _ => 0
    let h : MvPolynomial (Fin 1) k →ₐ[k] k := MvPolynomial.aeval fun _ => 1
    let g₀ : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
      MvPolynomial.aeval (Fin.cons 1 X)
    let g' : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin s) k := g.comp (rename Fin.succ)
    have hg : g = g'.comp g₀ := MvPolynomial.algHom_ext fun j => by
      induction j using Fin.cases with
      | zero => simp [g₀]; exact hg₁ 0
      | succ j => simp [g₀, g']
    have hg₀ : g₀ (X 0) = 1 := by simp [g₀]
    have hg₀' (j : Fin n) : g₀ (X j.succ) = X j := by simp [g₀]
    let P₀ := integralExponents
      (weightOperator (fun _ : Fin 1 => 1) (-(X 0 + MvPolynomial.C (α 0))))
    let P' := nonintegralExponents (fun (i : Fin r) (j : Fin (s + r)) => c i.succ j.succ)
      fun i => α i.succ
    have h₁ (M : P.FullSubcategory) : P₀ ((directImage f₀).obj M.obj) := by
      have h := integralExponents_directImage_first (c := c 0) (a := -(X 0 + MvPolynomial.C (α 0)))
        (by simpa using M.2 0)
      rwa [show c 0 0 = 1 from (hc 0 0).trans (if_pos rfl)] at h
    have h₂ (M : P.FullSubcategory) : P' ((derivedPullback g₀).obj M.obj) := fun i => by
      have h := integralExponents_derivedPullback_eval 0 (c := c i.succ)
        (a := -(X (first s i) + MvPolynomial.C (α i.succ)))
        ((hc i.succ 0).trans (if_neg (Fin.succ_ne_zero i))) (g := g₀) (t := 1) (by simpa using hg₀')
        (by rw [hg₀, map_one]) (M := M.obj) (by simpa using M.2 i.succ)
      rw [Fin.succAbove_zero] at h
      exact h
    obtain ⟨e₁⟩ := nonempty_directImage_line_iso (hα 0) (g := h) (by simp [h]) p
    obtain ⟨e₂⟩ := nonempty_directImage_comp_derivedPullback (smooth_rename_first k n)
      (isPushout_eval (g := h) (by simp [h]) hg₀ hg₀')
    obtain ⟨e₃⟩ := ih (c := fun i j => c i.succ j.succ) (α := fun i => α i.succ) (g := g')
      (fun i j => (hc i.succ j.succ).trans (by simp)) (fun i => hα i.succ)
      (fun i => (congrArg g (MvPolynomial.rename_X _ _)).trans (hg₁ i.succ))
      (fun j => (congrArg g (MvPolynomial.rename_X _ _)).trans (hg₂ j))
    have hf : Algebra.ofId k (MvPolynomial (Fin (s + (r + 1))) k) = f₀.comp f :=
      Subsingleton.elim _ _
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) p
    let L := P₀.lift (P.ι ⋙ directImage f₀ ⋙ shiftFunctor _ (r : ℤ))
      fun M => (integralExponents_shift_iff _).2 (h₁ M)
    let L' := P'.lift (P.ι ⋙ derivedPullback g₀) h₂
    let a : directImage (f₀.comp f) ⋙ shiftFunctor _ ((r + 1 : ℕ) : ℤ) ≅
        (directImage f₀ ⋙ shiftFunctor _ (r : ℤ)) ⋙ directImage f ⋙ shiftFunctor _ (1 : ℤ) :=
      Functor.isoWhiskerRight (directImageComp f f₀) _ ≪≫
        Functor.isoWhiskerLeft (directImage f₀ ⋙ directImage f)
          (shiftFunctorAdd' _ (r : ℤ) 1 _ (Nat.cast_succ r).symm) ≪≫
        Functor.isoWhiskerLeft (directImage f₀)
          (Functor.isoWhiskerRight ((directImage f).commShiftIso (r : ℤ)).symm _)
    let b : (directImage f₀ ⋙ shiftFunctor _ (r : ℤ)) ⋙ derivedPullback h ≅
        derivedPullback g₀ ⋙ directImage (Algebra.ofId k _) ⋙ shiftFunctor _ (r : ℤ) :=
      Functor.isoWhiskerLeft (directImage f₀) ((derivedPullback h).commShiftIso (r : ℤ)) ≪≫
        Functor.isoWhiskerRight e₂ (shiftFunctor _ (r : ℤ))
    rw [hf, hg]
    exact ⟨Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight a H) ≪≫
      Functor.isoWhiskerLeft L e₁ ≪≫ Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight b H) ≪≫
      Functor.isoWhiskerLeft L' e₃ ≪≫ Functor.isoWhiskerLeft P.ι
        (Functor.isoWhiskerRight (derivedPullbackComp g₀ g') (directImage (Algebra.ofId k _) ⋙ H))⟩

end SatakeTheory.MainEquivalence

end
