/-
Morphisms to odd symplectic vector spaces that keep degrees and brackets.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.Derivations
import Canon.Lemmas.QuantisationTheory.BVBFV.HedgehogFibration.VectorSpace
import Canon.Lemmas.Supergeometry.LineCharts

/-!
# Morphisms to odd symplectic vector spaces

Derivations and brackets of functions on an odd symplectic vector space are given by their values on
the linear forms.  So a morphism to it keeps degrees and brackets if it keeps those of the linear
forms.

## Main results

* `QuantisationTheory.BVBFV.IsVectorSpace.isCompatible`
* `QuantisationTheory.BVBFV.IsVectorSpace.bracket_pullTo_eq_zero`
-/

open TopologicalSpace Supermanifold Module BVBFV

universe u

noncomputable section

namespace QuantisationTheory.BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {T M : Supermanifold.{0}} {s : OddSymplecticStructure M}
  {l : ∀ g, Dual ℝ (V g) →ₗ[ℝ] M.functions ⊤}

/-- **A derivation of the functions on a vector space is zero if it is zero on the linear forms.**
It may be even or odd, and goes along a morphism to the vector space. -/
theorem IsVectorSpace.derivation_eq_zero (hb : IsOddSymplectic b) (hM : IsVectorSpace b s l)
    (f : Hom T M) {U : Opens T.space} {O : Opens M.space} (hU : U ≤ Opens.comap f.toContinuousMap O)
    {D : M.functions O →ₗ[ℝ] T.functions U} {τ : M.functions O →ₐ[ℝ] T.functions U}
    (hτ : τ = (f.pullTo hU).toAlgHom ∨
      τ = (f.pullTo hU).toAlgHom.comp (M.functions O).parity.toAlgHom)
    (hD : ∀ a c, D (a * c) = D a * f.pullTo hU c + τ a * D c)
    (h : ∀ g a, D (M.restrict le_top (l g a)) = 0) : D = 0 := by
  obtain ⟨n, d, l₀, h₀, hx, hθ⟩ := exists_isVectorSpace hb
  obtain ⟨φ, hφ, -⟩ := h₀.existsUnique l hM.parity
  obtain ⟨ψ, hψ, -⟩ := hM.existsUnique l₀ h₀.parity
  have e : ψ.comp φ = Hom.id M := (hM.existsUnique l hM.parity).unique
    (fun g a => by rw [onGlobal_comp, hψ, hφ]) fun g a => M.restrict_refl _ _
  have hO : O ≤ Opens.comap φ.toContinuousMap (Opens.comap ψ.toContinuousMap O) := fun x hx => by
    show ψ.comp φ x ∈ O
    rw [e]
    exact hx
  have key : ∀ g a, φ.pullTo hO ((superDomain n n ⊤).restrict le_top (l₀ g a)) =
      M.restrict le_top (l g a) := fun g a =>
    (congrArg (M.restrict hO) (restrict_onGlobal φ _).symm).trans
      ((M.restrict_restrict _ _ _).trans (congrArg _ (hφ g a)))
  have hz : D ∘ₗ (φ.pullTo hO).toAlgHom.toLinearMap = 0 := by
    refine BVBFV.derivation_eq_zero (b := fun x => φ (f x))
      (α := (f.pullTo hU).toAlgHom.comp (φ.pullTo hO).toAlgHom)
      (τ := τ.comp (φ.pullTo hO).toAlgHom) (fun x hx => hO (hU hx)) (fun i x => ?_) ?_
      (fun a c => (congrArg D (map_mul (φ.pullTo hO).toAlgHom a c)).trans (hD _ _)) (fun i => ?_)
      fun i => ?_
    · refine (evalAt_restrict hU x _).trans ((evalAt_pullback f _ ⟨x, hU x.2⟩).trans ?_)
      refine (evalAt_restrict hO ⟨f x, hU x.2⟩ _).trans ?_
      exact (evalAt_pullback φ _ ⟨f x, hO (hU x.2)⟩).trans (evalAt_evenCoordinate _ i)
    · obtain rfl | rfl := hτ
      · exact .inl rfl
      · exact .inr (AlgHom.ext fun a => congrArg (f.pullTo hU) ((φ.pullTo hO).map_parity a).symm)
    · obtain ⟨g, a, hi⟩ := hx i
      refine (congrArg D (Eq.trans ?_ (key g a))).trans (h g a)
      rw [hi]
      rfl
    · obtain ⟨g, a, hi⟩ := hθ i
      refine (congrArg D (Eq.trans ?_ (key g a))).trans (h g a)
      rw [hi]
      rfl
  refine LinearMap.ext fun a => ?_
  have ha : φ.pullTo hO (ψ.pullTo le_rfl a) = a :=
    (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) ((ψ.pullTo_comp_pullTo φ le_rfl hO).trans
      (Hom.pullTo_congr e _ le_rfl))).trans (M.restrict_refl _ _)
  exact (congrArg D ha.symm).trans (LinearMap.congr_fun hz _)

/-- The bilinear map `B` is an odd bracket in its second argument: a derivation along `γ`. -/
structure IsOddDerivation {A C R : SuperCommAlgebra.{0}} (γ : SuperCommAlgebra.Hom C R)
    (B : A →ₗ[ℝ] C →ₗ[ℝ] R) : Prop where
  of_even : ∀ a c c', A.parity a = a → B a (c * c') = B a c * γ c' + γ (C.parity c) * B a c'
  of_odd : ∀ a c c', A.parity a = -a → B a (c * c') = B a c * γ c' + γ c * B a c'

variable {V' : ℤ → Type u} [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
  {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ} {N : Supermanifold.{0}} {s' : OddSymplecticStructure N}
  {l' : ∀ g, Dual ℝ (V' g) →ₗ[ℝ] N.functions ⊤}

/-- **Odd brackets of functions on two vector spaces are zero if those of the linear forms are.** -/
theorem bracket_eq_zero (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (hM : IsVectorSpace b s l) (hN : IsVectorSpace b' s' l') {f : Hom T M} {g : Hom T N}
    {O : Opens T.space} {U : Opens M.space} {W : Opens N.space}
    {hU : O ≤ Opens.comap f.toContinuousMap U} {hW : O ≤ Opens.comap g.toContinuousMap W}
    {B : M.functions U →ₗ[ℝ] N.functions W →ₗ[ℝ] T.functions O}
    {B' : N.functions W →ₗ[ℝ] M.functions U →ₗ[ℝ] T.functions O}
    (hB : IsOddDerivation (g.pullTo hW) B) (hB' : IsOddDerivation (f.pullTo hU) B')
    (he : ∀ a c, (M.functions U).parity a = a → B a c = B' ((N.functions W).parity c) a)
    (ho : ∀ a c, (M.functions U).parity a = -a → B a c = -B' c a)
    (h : ∀ i a j c, B' (N.restrict le_top (l' j c)) (M.restrict le_top (l i a)) = 0) : B = 0 := by
  have hp : ∀ j c, (N.functions W).parity (N.restrict le_top (l' j c)) =
      (-1 : ℝ) ^ j • N.restrict le_top (l' j c) := fun j c =>
    ((N.restrict _).map_parity _).symm.trans ((congrArg _ (hN.parity j c)).trans (map_smul _ _ _))
  have h₁ : ∀ j c, B' (N.restrict le_top (l' j c)) = 0 := fun j c => by
    rcases Int.even_or_odd j with hj | hj
    · have := hp j c
      rw [hj.neg_one_zpow, one_smul] at this
      exact hM.derivation_eq_zero hb f hU (.inr rfl) (fun a a' => hB'.of_even _ a a' this)
        fun i a => h i a j c
    · have := hp j c
      rw [hj.neg_one_zpow, neg_smul, one_smul] at this
      exact hM.derivation_eq_zero hb f hU (.inl rfl) (fun a a' => hB'.of_odd _ a a' this)
        fun i a => h i a j c
  have h₂ : ∀ a, (M.functions U).parity a = a → B a = 0 := fun a ha =>
    hN.derivation_eq_zero hb' g hW (.inr rfl) (fun c c' => hB.of_even a c c' ha) fun j c => by
      rw [he _ _ ha, hp, map_smul, h₁, smul_zero]
      rfl
  have h₃ : ∀ a, (M.functions U).parity a = -a → B a = 0 := fun a ha =>
    hN.derivation_eq_zero hb' g hW (.inl rfl) (fun c c' => hB.of_odd a c c' ha) fun j c => by
      rw [ho _ _ ha, h₁]
      exact neg_zero
  refine LinearMap.ext fun a => ?_
  have h₄ := h₂ (a + (M.functions U).parity a) (by
    rw [map_add, SuperCommAlgebra.parity_parity, add_comm])
  have h₅ := h₃ (a - (M.functions U).parity a) (by
    rw [map_sub, SuperCommAlgebra.parity_parity, neg_sub])
  have h₆ : (2 : ℝ) • B a = 0 := by
    rw [map_add] at h₄
    rw [map_sub, sub_eq_zero] at h₅
    rwa [← h₅, ← two_smul ℝ] at h₄
  exact (smul_eq_zero.1 h₆).resolve_left two_ne_zero

/-- The bracket of pullbacks is an odd derivation. -/
theorem isOddDerivation_bracket (t : OddSymplecticStructure T) {O : Opens T.space}
    {A C : SuperCommAlgebra.{0}} (α : SuperCommAlgebra.Hom A (T.functions O))
    (γ : SuperCommAlgebra.Hom C (T.functions O)) :
    IsOddDerivation γ
      ((t.bracket O).compl₁₂ α.toAlgHom.toLinearMap γ.toAlgHom.toLinearMap) where
  of_even a c c' ha := by
    refine (congrArg (t.bracket O (α a)) (map_mul γ.toAlgHom c c')).trans ?_
    rw [t.bracket_mul_of_even O _ _ _ ((α.map_parity a).symm.trans (congrArg α ha)), γ.map_parity]
    rfl
  of_odd a c c' ha := by
    refine (congrArg (t.bracket O (α a)) (map_mul γ.toAlgHom c c')).trans ?_
    exact t.bracket_mul_of_odd O _ _ _ ((α.map_parity a).symm.trans ((congrArg α ha).trans
      (map_neg α.toAlgHom a)))

/-- The difference of brackets of pullbacks and pullbacks of brackets is an odd derivation. -/
theorem isOddDerivation_bracket_sub (t : OddSymplecticStructure T) {O : Opens T.space}
    {U : Opens M.space} (φ : SuperCommAlgebra.Hom (M.functions U) (T.functions O)) :
    IsOddDerivation φ ((t.bracket O).compl₁₂ φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap -
      (s.bracket U).compr₂ φ.toAlgHom.toLinearMap) where
  of_even a c c' ha := by
    have h₁ := (isOddDerivation_bracket t φ φ).of_even a c c' ha
    have h₂ := (congrArg φ (s.bracket_mul_of_even U a c c' ha)).trans
      ((map_add φ.toAlgHom _ _).trans
        (congrArg₂ (· + ·) (map_mul φ.toAlgHom _ _) (map_mul φ.toAlgHom _ _)))
    refine (congrArg₂ (· - ·) h₁ h₂).trans ?_
    show _ = (_ - φ (s.bracket U a c)) * φ c' + φ _ * (_ - φ (s.bracket U a c'))
    noncomm_ring
  of_odd a c c' ha := by
    have h₁ := (isOddDerivation_bracket t φ φ).of_odd a c c' ha
    have h₂ := (congrArg φ (s.bracket_mul_of_odd U a c c' ha)).trans
      ((map_add φ.toAlgHom _ _).trans
        (congrArg₂ (· + ·) (map_mul φ.toAlgHom _ _) (map_mul φ.toAlgHom _ _)))
    refine (congrArg₂ (· - ·) h₁ h₂).trans ?_
    show _ = (_ - φ (s.bracket U a c)) * φ c' + φ _ * (_ - φ (s.bracket U a c'))
    noncomm_ring

theorem pullTo_restrict_top (f : Hom T M) {O : Opens T.space} {U : Opens M.space}
    (hU : O ≤ Opens.comap f.toContinuousMap U) (a : M.functions ⊤) :
    f.pullTo hU (M.restrict le_top a) = T.restrict le_top (f.onGlobal a) :=
  (congrArg (T.restrict hU) (restrict_onGlobal f a).symm).trans (T.restrict_restrict _ _ _)

/-- **Functions that are pulled back from two vector spaces have bracket zero if the linear forms
have.** -/
theorem IsVectorSpace.bracket_pullTo_eq_zero (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (hM : IsVectorSpace b s l) (hN : IsVectorSpace b' s' l') (t : OddSymplecticStructure T)
    {f : Hom T M} {g : Hom T N}
    (h : ∀ i a j c, t.bracket ⊤ (g.onGlobal (l' j c)) (f.onGlobal (l i a)) = 0) {O : Opens T.space}
    {U : Opens M.space} {W : Opens N.space} (hU : O ≤ Opens.comap f.toContinuousMap U)
    (hW : O ≤ Opens.comap g.toContinuousMap W) (a : M.functions U) (c : N.functions W) :
    t.bracket O (f.pullTo hU a) (g.pullTo hW c) = 0 :=
  LinearMap.congr_fun₂ (bracket_eq_zero hb hb' hM hN (isOddDerivation_bracket t (f.pullTo hU) _)
    (isOddDerivation_bracket t (g.pullTo hW) (f.pullTo hU))
    (fun a c ha => (t.bracket_comm_of_even O _ _ (((f.pullTo hU).map_parity a).symm.trans
      (congrArg _ ha))).trans (congrArg (t.bracket O · _) ((g.pullTo hW).map_parity c).symm))
    (fun a c ha => t.bracket_comm_of_odd O _ _ (((f.pullTo hU).map_parity a).symm.trans
      ((congrArg _ ha).trans (map_neg (f.pullTo hU).toAlgHom a))))
    fun i a j c => by
      refine (congrArg₂ (fun x y => t.bracket O x y) (pullTo_restrict_top g hW _)
        (pullTo_restrict_top f hU _)).trans ((t.bracket_restrict _ _ _).trans ?_)
      rw [h, map_zero]) a c

/-- **A morphism to a vector space keeps degrees and brackets if it keeps those of the linear
forms.** -/
theorem IsVectorSpace.isCompatible (hb : IsOddSymplectic b) (hM : IsVectorSpace b s l)
    (t : OddSymplecticStructure T) {f : Hom T M}
    (he : ∀ i a, t.euler ⊤ (f.onGlobal (l i a)) = (i : ℝ) • f.onGlobal (l i a))
    (h : ∀ i a j c, t.bracket ⊤ (f.onGlobal (l j c)) (f.onGlobal (l i a)) =
      f.onGlobal (s.bracket ⊤ (l j c) (l i a))) : IsCompatible t s f where
  euler U a := by
    let φ := f.pullTo (le_refl (Opens.comap f.toContinuousMap U))
    have e x : φ x = f.pullback U x := T.restrict_refl _ _
    have hr x : φ (M.restrict le_top x) = T.restrict le_top (f.onGlobal x) :=
      pullTo_restrict_top f le_rfl x
    have hD := hM.derivation_eq_zero hb f le_rfl (.inl rfl)
      (D := t.euler _ ∘ₗ φ.toAlgHom.toLinearMap - φ.toAlgHom.toLinearMap ∘ₗ s.euler U)
      (fun a c => ?_) fun i a => ?_
    · rw [← e, ← e]
      exact sub_eq_zero.1 (LinearMap.congr_fun hD a)
    · have h₁ := (congrArg (t.euler _) (map_mul φ.toAlgHom a c)).trans (t.euler_mul _ _ _)
      have h₂ := (congrArg φ (s.euler_mul U a c)).trans ((map_add φ.toAlgHom _ _).trans
        (congrArg₂ (· + ·) (map_mul φ.toAlgHom _ _) (map_mul φ.toAlgHom _ _)))
      refine (congrArg₂ (· - ·) h₁ h₂).trans ?_
      show _ = (t.euler _ (φ a) - φ (s.euler U a)) * φ c + φ a * (t.euler _ (φ c) - φ (s.euler U c))
      noncomm_ring
    · refine sub_eq_zero.2
        (Eq.trans (b := T.restrict le_top (t.euler ⊤ (f.onGlobal (l i a)))) ?_ ?_)
      · exact (congrArg (t.euler _) (hr _)).trans (t.euler_restrict _ _)
      · refine Eq.trans ?_ ((congrArg φ (s.euler_restrict le_top (l i a))).trans (hr _)).symm
        rw [he, hM.euler]
        exact congrArg _ (map_smul f.onGlobal.toAlgHom _ _).symm
  bracket U a c := by
    let φ := f.pullTo (le_refl (Opens.comap f.toContinuousMap U))
    have e x : φ x = f.pullback U x := T.restrict_refl _ _
    have hr x : φ (M.restrict le_top x) = T.restrict le_top (f.onGlobal x) :=
      pullTo_restrict_top f le_rfl x
    have hp a : (T.functions _).parity (φ a) = φ ((M.functions U).parity a) := (φ.map_parity a).symm
    have hB := bracket_eq_zero hb hb hM hM (isOddDerivation_bracket_sub (s := s) t φ)
      (isOddDerivation_bracket_sub (s := s) t φ) (fun a c ha => ?_) (fun a c ha => ?_)
      fun i a j c => ?_
    · rw [← e, ← e, ← e]
      exact sub_eq_zero.1 (LinearMap.congr_fun₂ hB a c)
    · refine congrArg₂ (· - ·) ((t.bracket_comm_of_even _ _ _ ((hp a).trans (congrArg φ ha))).trans
        (congrArg (t.bracket _ · _) (hp c))) (congrArg φ (s.bracket_comm_of_even U a c ha))
    · have h₁ := t.bracket_comm_of_odd _ (φ a) (φ c) ((hp a).trans ((congrArg φ ha).trans
        (map_neg φ.toAlgHom a)))
      have h₂ := (congrArg φ (s.bracket_comm_of_odd U a c ha)).trans (map_neg φ.toAlgHom _)
      refine (congrArg₂ (· - ·) h₁ h₂).trans ?_
      show _ = -(t.bracket _ (φ c) (φ a) - φ (s.bracket U c a))
      abel
    · refine sub_eq_zero.2 (((congrArg₂ (fun x y => t.bracket _ x y) (hr _) (hr _)).trans
        ((t.bracket_restrict _ _ _).trans (congrArg _ (h i a j c)))).trans ?_)
      exact ((congrArg φ (s.bracket_restrict le_top (l j c) (l i a))).trans (hr _)).symm

end QuantisationTheory.BVBFV
