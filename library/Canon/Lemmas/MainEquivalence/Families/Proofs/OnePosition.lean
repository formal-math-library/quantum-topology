import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPullbacks
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions

/-!
# Comparisons of objects over one position

A comparison of two objects over a tuple with one position is the same as one map of their readings
at the identity.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.existsUnique_of_identity`: the comparison.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {y₁ : 𝒴₁} {y₂ : 𝒴₂} {t : O} {r : Fin (π.obj t).card}

omit [CharZero k] in
/-- Readings at one position are inverse images of those at the identity. -/
theorem ImagedReadings.read_single (h₁ : P₁.obj y₁ = t) {ρ : Operation π}
    (u : ρ ⟶ Operation.identity t r) : (R₁.read ρ).obj ⟨RootTuple.single u, y₁, h₁⟩ =
      (pullImaged u).obj ((R₁.read _).obj ⟨RootTuple.output (Operation.identity t r), y₁, h₁⟩) := by
  refine Eq.trans ?_ (Functor.congr_obj (R₁.moveBase_read u) ⟨RootTuple.output _, y₁, h₁⟩)
  exact congrArg (fun v : ρ ⟶ Operation.identity t r =>
    (R₁.read ρ).obj ⟨RootTuple.single v, y₁, h₁⟩) (Category.comp_id u).symm

namespace Comparison

/-- **Comparisons over one position** are given by one map, at the identity. -/
theorem existsUnique_of_identity (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    (ht : ∀ i, i = r) (hr : Z (Operation.identity t r)) (h₁ : P₁.obj y₁ = t) (h₂ : P₂.obj y₂ = t)
    {g : (R₁.read (Operation.identity t r)).obj ⟨RootTuple.output _, y₁, h₁⟩ ⟶
      (R₂.read (Operation.identity t r)).obj ⟨RootTuple.output _, y₂, h₂⟩}
    (hg : (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part (Operation.identity t r)).obj (RootTuple.output _))) g) :
    ∃! d : Comparison R₁ R₂ Z y₁ y₂, d.app hr (RootTuple.output _) h₁ h₂ = g := by
  have key {ρ : Operation π} {i} (u : ρ ⟶ Operation.identity t i) :
      ∃ b : (R₁.read ρ).obj ⟨RootTuple.single u, y₁, h₁⟩ ⟶
          (R₂.read ρ).obj ⟨RootTuple.single u, y₂, h₂⟩,
        (∀ h : i = r, b ≍ (pullImaged (h ▸ u : ρ ⟶ Operation.identity t r)).map g) ∧
          (imagedIndex hlift hfac ρ).IsHomLift
            (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) b := by
    obtain rfl := (ht i).symm
    obtain ⟨b, hb, hb'⟩ :=
      exists_heq_pullImaged u (R₁.read_single h₁ u) (R₂.read_single h₂ u) hg
    exact ⟨b, fun _ => hb, hb'⟩
  choose m hm hm' using @key
  have hg' : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of 1)) g :=
    (ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) r) :
      (RootTuple.part _).obj (RootTuple.output (Operation.identity t r)) = FinPtd.of 1) ▸ hg
  have hmg : m (𝟙 (Operation.identity t r)) = g := eq_of_heq ((hm _ rfl).trans
    (pullImaged_id_map (R₁.read_single h₁ (𝟙 _)).symm (R₂.read_single h₂ (𝟙 _)).symm hg'))
  have ha {ρ σ : Operation π} (v : ρ ⟶ σ) {i} (u : σ ⟶ Operation.identity t i) :
      m (v ≫ u) ≍ (pullImaged v).map (m u) := by
    obtain rfl := (ht i).symm
    refine (hm (v ≫ u) rfl).trans ((Functor.hcongr_hom (pullImaged_comp v u) g).trans ?_)
    change (pullImaged v).map ((pullImaged u).map g) ≍ (pullImaged v).map (m u)
    congr 1
    · exact (R₁.read_single h₁ u).symm
    · exact (R₂.read_single h₂ u).symm
    · exact (hm u rfl).symm
  obtain ⟨d, hd, hu⟩ := existsUnique_of_single (Z := Z) (fun {ρ} _ {i} u => m u)
    (fun {ρ} _ {i} u => hm' u) (fun {ρ σ} _ _ v {i} u => ha v u) hR₁ hR₂
  refine ⟨d, (hd hr (𝟙 _)).trans hmg, fun d' hd' => hu d' fun {ρ} hρ {i} u => ?_⟩
  obtain rfl := (ht i).symm
  refine eq_of_heq (HEq.trans ?_ ((d'.along hρ hr u (RootTuple.output _) h₁ h₂).trans
    ((heq_of_eq (congrArg (pullImaged u).map hd')).trans (hm u rfl).symm)))
  exact congr_arg_heq (fun v : ρ ⟶ Operation.identity t r => d'.app hρ (RootTuple.single v) h₁ h₂)
    (Category.comp_id u).symm

end Comparison

end SatakeTheory.MainEquivalence
