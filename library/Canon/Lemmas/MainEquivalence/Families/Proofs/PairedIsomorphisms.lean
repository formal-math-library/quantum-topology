import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.SingleIsomorphisms

/-!
# Isomorphisms of pairs

Comparisons of pairs of colours and a module are isomorphisms where those of the colours are, if
those of the modules are isomorphisms; the latter may be tested before an operation on the modules
that is read as a strongly cocartesian arrow.

## Main results

* `SatakeTheory.MainEquivalence.ReadsPair.isIso_restrict`
* `SatakeTheory.MainEquivalence.Comparison.isIso_output_of_isStronglyCocartesian`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Heterogeneously equal maps are isomorphisms together. -/
theorem isIso_iff_of_heq {C : Type*} [Category* C] {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f g) : IsIso f ↔ IsIso g := by
  subst ha hb
  exact eq_of_heq h ▸ Iff.rfl

/-- A side of a square is an isomorphism if the others are. -/
theorem isIso_of_comm {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c}
    {l : c ⟶ d} (e : f ≫ g = h ≫ l) (hf : IsIso f) (hg : IsIso g) (hl : IsIso l) : IsIso h :=
  IsIso.of_isIso_fac_right e.symm

/-- The ends of cocartesian arrows over one map are isomorphic if their sources are. -/
theorem isIso_of_isStronglyCocartesian {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D}
    {a b : D} {f : a ⟶ b} {x₁ y₁ x₂ y₂ : C} {φ₁ : x₁ ⟶ y₁} {φ₂ : x₂ ⟶ y₂}
    (h₁ : P.IsStronglyCocartesian f φ₁) (h₂ : P.IsStronglyCocartesian f φ₂) {c : x₁ ⟶ x₂}
    (hc : P.IsHomLift (𝟙 a) c) (hc' : IsIso c) {d : y₁ ⟶ y₂} (hd : P.IsHomLift (𝟙 b) d)
    (e : φ₁ ≫ d = c ≫ φ₂) : IsIso d := by
  have h₃ : P.IsStronglyCocartesian (𝟙 a ≫ f) (c ≫ φ₂) := inferInstance
  rw [Category.id_comp, ← Category.comp_id f, ← e] at h₃
  have : P.IsStronglyCocartesian (𝟙 b) d :=
    Functor.IsStronglyCocartesian.of_comp P (f := f) (φ := φ₁)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 b) d

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {X n : O} {t : X ⟶ n} {m : Fin (π.obj X).card}
  {r : Fin (π.obj n).card} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂}

/-- Comparisons at one position are inverse images of those at the identity. -/
theorem Comparison.isIso_single_iff (c : Comparison R₁ R₂ Z x₁ x₂)
    {i : Fin (π.obj X).card} (hi : Z (Operation.identity X i)) {ρ : Operation π} (hρ : Z ρ)
    (u : ρ ⟶ Operation.identity X i) (h₁ : P₁.obj x₁ = X) (h₂ : P₂.obj x₂ = X) :
    IsIso (c.app hρ (RootTuple.single u) h₁ h₂) ↔
      IsIso ((pullImaged u).map (c.app hi (RootTuple.output _) h₁ h₂)) :=
  isIso_iff_of_heq (R₁.read_single h₁ u) (R₂.read_single h₂ u)
    ((congr_arg_heq (fun v : ρ ⟶ Operation.identity X i => c.app hρ (RootTuple.single v) h₁ h₂)
      (Category.comp_id u).symm).trans (c.along hρ hi u (RootTuple.output _) h₁ h₂))

namespace ReadsPair

variable {W₁ A₁ F₁ : 𝒴₁} {W₂ A₂ F₂ : 𝒴₂} {e₁ : W₁ ⟶ A₁} {q₁ : W₁ ⟶ F₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
  (H₁ : ReadsPair R₁ Z t m r e₁ q₁) (H₂ : ReadsPair R₂ Z t m r e₂ q₂)
  {b : Comparison R₁ R₂ Z W₁ W₂} {κ : Comparison R₁ R₂ Z A₁ A₂} {d : Comparison R₁ R₂ Z F₁ F₂}

include H₁ H₂

/-- Comparisons of pairs at a colour. -/
theorem isIso_restrict_left [CharZero k] (hκ : b.Commutes κ e₁ e₂) {ρ : Operation π} (hρ : Z ρ)
    {i : Fin (π.obj X).card} (hi : i ≠ m) (u : ρ ⟶ Operation.identity X i)
    {S : ClassicalPrestack k}
    {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory} {h₁ h₂ h₁' h₂'}
    (h : IsIso ((mapHo (pullValues (deRhamMap j))).map
      (κ.app hρ (RootTuple.single u) h₁' h₂'))) :
    IsIso ((mapHo (pullValues (deRhamMap j))).map (b.app hρ (RootTuple.single u) h₁ h₂)) := by
  have i₁ := H₁.isIso hρ hi u h₁ h₁'
  have i₂ := H₂.isIso hρ hi u h₂ h₂'
  have e := congrArg (mapHo (pullValues (deRhamMap j))).map (hκ.map_comp_app hρ
    (𝟙 (RootTuple.single u)) h₁ h₂ h₁' h₂' H₁.isHomLift_left H₂.isHomLift_left)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact isIso_of_comm e (Functor.map_isIso _ _) h (Functor.map_isIso _ _)

/-- Comparisons of pairs at the module. -/
theorem isIso_app_right (hd : b.Commutes d q₁ q₂)
    (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m) (hm : Z (operationAt (𝟙 X) m))
    (hτ : Z (operationAt t r)) (hn : Z (Operation.identity n r))
    (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toFirst (Category.id_comp t) ((ht m).2 rfl))).IsEquivalence) {h₁' h₂'}
    (h : IsIso (d.app hn (RootTuple.output _) h₁' h₂')) {ρ : Operation π} (hρ : Z ρ)
    (u : ρ ⟶ Operation.identity X m) (h₁ h₂) : IsIso (b.app hρ (RootTuple.single u) h₁ h₂) := by
  let v : operationAt t r ⟶ Operation.identity X m := toFirst (Category.id_comp t) ((ht m).2 rfl)
  let g : RootTuple.single v ⟶ RootTuple.single (toOutput t r) :=
    RootTuple.singleMap t (fun j => (ht j).1) (Category.id_comp t) (Category.comp_id t)
  have h₃ : IsIso (d.app hτ (RootTuple.single (toOutput t r)) h₁' h₂') :=
    (d.isIso_single_iff hn hτ _ h₁' h₂').2 inferInstance
  have h₄ : IsIso (b.app hτ (RootTuple.single v) h₁ h₂) :=
    isIso_of_comm (hd.map_comp_app hτ g h₁ h₂ h₁' h₂' H₁.isHomLift_right H₂.isHomLift_right)
      (H₁.isIso_right ht g rfl h₁ h₁' H₁.isHomLift_right) h₃
      (H₂.isIso_right ht g rfl h₂ h₂' H₂.isHomLift_right)
  have := (b.isIso_single_iff hm hτ v h₁ h₂).1 h₄
  have := isIso_of_reflects_iso (b.app hm (RootTuple.output _) h₁ h₂) (pullImaged v)
  exact (b.isIso_single_iff hm hρ u h₁ h₂).2 inferInstance

end ReadsPair

/-- **Comparisons of pairs are isomorphisms on a part** where those of the colours are, if those of
the modules are isomorphisms. -/
theorem ReadsPair.isIso_restrict [CharZero k] (hR₁ : R₁.KeepsSelections)
    (hR₂ : R₂.KeepsSelections) {ρ : Operation π} (hρ : Z ρ) {Y : RootTuple ρ}
    {t : Y.tuple.whole ⟶ n} {m : Fin (π.obj Y.tuple.whole).card} {W₁ A₁ F₁ : 𝒴₁}
    {W₂ A₂ F₂ : 𝒴₂} {e₁ : W₁ ⟶ A₁} {q₁ : W₁ ⟶ F₁} {e₂ : W₂ ⟶ A₂} {q₂ : W₂ ⟶ F₂}
    (H₁ : ReadsPair R₁ Z t m r e₁ q₁)
    (H₂ : ReadsPair R₂ Z t m r e₂ q₂) {b : Comparison R₁ R₂ Z W₁ W₂} {κ : Comparison R₁ R₂ Z A₁ A₂}
    {d : Comparison R₁ R₂ Z F₁ F₂} (hκ : b.Commutes κ e₁ e₂) (hd : b.Commutes d q₁ q₂)
    (ht : ∀ i, InfinityCat.positionMap π t i = some r ↔ i = m)
    (hm : Z (operationAt (𝟙 Y.tuple.whole) m)) (hτ : Z (operationAt t r))
    (hn : Z (Operation.identity n r)) (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toFirst (Category.id_comp t) ((ht m).2 rfl))).IsEquivalence) {h₁'' h₂''}
    (h : IsIso (d.app hn (RootTuple.output _) h₁'' h₂'')) {S : ClassicalPrestack k}
    {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    {h₁' : P₁.obj A₁ = Y.tuple.whole} {h₂' : P₂.obj A₂ = Y.tuple.whole}
    (h' : ∀ l, Y.tuple.position l ≠ m → IsIso ((mapHo (pullValues (deRhamMap j))).map
      (κ.app hρ (RootTuple.single (Y.toPosition l)) h₁' h₂'))) (h₁ h₂) :
    IsIso ((mapHo (pullValues (deRhamMap j))).map (b.app hρ Y h₁ h₂)) := by
  refine b.isIso_restrict_of_single hR₁ hR₂ hρ Y h₁ h₂ fun l => ?_
  obtain rfl | hl := eq_or_ne (Y.tuple.position l) m
  · have := isIso_app_right H₁ H₂ hd ht hm hτ hn hE h hρ (Y.toPosition l) h₁ h₂
    exact Functor.map_isIso _ _
  · exact isIso_restrict_left H₁ H₂ hκ hρ hl _ (h' l hl)

/-- Comparisons at tuples with one chosen position. -/
theorem Comparison.isIso_app_of_single (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    (c : Comparison R₁ R₂ Z x₁ x₂) {ρ : Operation π} (hρ : Z ρ) {Y : RootTuple ρ}
    (hY : Y.tuple.part.card = 1) {l : Fin Y.tuple.part.card} (h₁ h₂)
    (h : IsIso (c.app hρ (RootTuple.single (Y.toPosition l)) h₁ h₂)) :
    IsIso (c.app hρ Y h₁ h₂) := by
  have hl (i : Fin Y.tuple.part.card) : i = l :=
    (Fin.cast_injective hY) (Subsingleton.elim _ _)
  have hs : IsIso ((RootTuple.part ρ).map (Y.select l)) :=
    isIso_of_card_eq_one hY (PartTuple.card_ofSet_singleton _) fun i =>
      mt (Y.part_select l i).1 (not_not.2 (hl i))
  have i₁ : IsIso (R₁.select Y h₁ l) :=
    have := hR₁ (Y.select l) h₁ h₁ (IsHomLift.id h₁)
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (imagedIndex hlift hfac ρ)
      ((RootTuple.part ρ).map (Y.select l)) _
  have i₂ : IsIso (R₂.select Y h₂ l) :=
    have := hR₂ (Y.select l) h₂ h₂ (IsHomLift.id h₂)
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (imagedIndex hlift hfac ρ)
      ((RootTuple.part ρ).map (Y.select l)) _
  exact isIso_of_comm (c.naturality hρ (Y.select l) h₁ h₂ h₁ h₂ (IsHomLift.id h₁)
    (IsHomLift.id h₂)) i₁ h i₂

/-- **Comparisons of the ends of arrows** that are read as strongly cocartesian arrows are
isomorphisms if those of their sources are. -/
theorem Comparison.isIso_output_of_isStronglyCocartesian {σ : Operation π} (hσ : Z σ)
    (hn : Z (Operation.identity σ.tgt σ.root)) (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toOutput σ.hom σ.root)).IsEquivalence) {c : Comparison R₁ R₂ Z x₁ x₂}
    {d : Comparison R₁ R₂ Z y₁ y₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (h : c.Commutes d a₁ a₂)
    {hx₁ hx₂ hy₁ hy₂} {l₁ l₂}
    (s₁ : (imagedIndex hlift hfac σ).IsStronglyCocartesian
      ((RootTuple.part σ).map (RootTuple.operation σ)) ((R₁.read σ).map
        (⟨RootTuple.operation σ, a₁, l₁⟩ : (⟨_, x₁, hx₁⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy₁⟩)))
    (s₂ : (imagedIndex hlift hfac σ).IsStronglyCocartesian
      ((RootTuple.part σ).map (RootTuple.operation σ)) ((R₂.read σ).map
        (⟨RootTuple.operation σ, a₂, l₂⟩ : (⟨_, x₂, hx₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, hy₂⟩)))
    (hc : IsIso (c.app hσ (RootTuple.inputs σ) hx₁ hx₂)) :
    IsIso (d.app hn (RootTuple.output _) hy₁ hy₂) := by
  have h₁ : IsIso (d.app hσ (RootTuple.output σ) hy₁ hy₂) :=
    isIso_of_isStronglyCocartesian s₁ s₂ (c.isHomLift hσ (RootTuple.inputs σ) hx₁ hx₂) hc
      (d.isHomLift hσ (RootTuple.output σ) hy₁ hy₂)
      (h.map_comp_app hσ (RootTuple.operation σ) hx₁ hx₂ hy₁ hy₂ l₁ l₂)
  have := (d.isIso_single_iff hn hσ (toOutput σ.hom σ.root) hy₁ hy₂).1 h₁
  exact isIso_of_reflects_iso _ (pullImaged (toOutput σ.hom σ.root))

end SatakeTheory.MainEquivalence

end
