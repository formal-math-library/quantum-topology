import Canon.Lemmas.MainEquivalence.Families.Proofs.StartedComparisons

/-!
# Comparisons determined by properties

A comparison of two objects over a tuple is given by its maps at the operations out of the tuple.
If each of these maps is the only one with some property, and inverse images keep this property,
then the maps form a comparison.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.exists_of_start`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.Comparison

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂}

/-- **A property that determines the maps of readings** at the operations out of a tuple, and that
their inverse images keep, gives a comparison. -/
theorem exists_of_start [CharZero k] {t : O} (hZ : ∀ {S T T' : O} (τ : T ⟶ S) (τ' : T' ⟶ S)
      {s : Fin (π.obj S).card}, Z (operationAt τ s) → Z (operationAt τ' s))
    (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) {h₁ : P₁.obj x₁ = t}
    {h₂ : P₂.obj x₂ = t}
    (E : ∀ {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s),
      ((R₁.read _).obj ⟨RootTuple.single (toInputAt h), x₁, h₁⟩ ⟶
        (R₂.read _).obj ⟨RootTuple.single (toInputAt h), x₂, h₂⟩) → Prop)
    (he : ∀ {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
      (_ : Z (operationAt τ s)), ∃! φ, (imagedIndex hlift hfac _).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) φ ∧ E h φ)
    (ha : ∀ {S S' : O} {τ : t ⟶ S} {β : S ⟶ S'} {i s s'}
      (h : InfinityCat.positionMap π τ i = some s) (h' : InfinityCat.positionMap π β s = some s')
      (h'' : InfinityCat.positionMap π (τ ≫ β) i = some s') (_ : Z (operationAt τ s))
      (_ : Z (operationAt (τ ≫ β) s')) {φ φ'}, E h φ → φ' ≍ (pullImaged (toFirst rfl h')).map φ →
        E h'' φ') :
    ∃ d : Comparison R₁ R₂ Z x₁ x₂, ∀ {S : O} {τ : t ⟶ S} {i s}
      (h : InfinityCat.positionMap π τ i = some s) (hs : Z (operationAt τ s)),
        E h (d.app hs (RootTuple.single (toInputAt h)) h₁ h₂) := by
  choose m hm hu using @he
  obtain ⟨d, hd, -⟩ := existsUnique_of_start (h₁ := h₁) (h₂ := h₂) hZ hR₁ hR₂
    (fun {S τ i s} h hs => m h hs) (fun {S τ i s} h hs => (hm h hs).1)
    fun {S S' τ β i s s'} h h' h'' hs hs' => by
      have w := toFirst_toInputAt (rfl : τ ≫ β = _) h h' h''
      obtain ⟨φ, hφ, hφ'⟩ := exists_heq_pullImaged (toFirst rfl h') (R₁.read_comp_single h₁ w)
        (R₂.read_comp_single h₂ w) (hm h hs).1
      exact (heq_of_eq (hu h'' hs' φ ⟨hφ', ha h h' h'' hs hs' (hm h hs).2 hφ⟩).symm).trans hφ
  refine ⟨d, fun {S τ i s} h hs => ?_⟩
  rw [hd h hs]
  exact (hm h hs).2

end SatakeTheory.MainEquivalence.Comparison

end
