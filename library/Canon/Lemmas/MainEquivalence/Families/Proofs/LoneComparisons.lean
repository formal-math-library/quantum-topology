import Canon.Lemmas.MainEquivalence.Families.Proofs.ComappedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.ThroughComparisons

/-!
# Comparisons of objects over one position, seen elsewhere

A comparison of two objects over one position is one map of their readings at the identity.  This
map may be seen through an equivalence, and the objects may be those of another category.

## Main results

* `SatakeTheory.MainEquivalence.RootTuple.alone_eq_output`: a tuple with one position.
* `SatakeTheory.MainEquivalence.Comparison.bijective_ofComap`: comparisons of images.
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_through`: maps seen through an equivalence.
-/

universe w u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- The output of an identity is its only position. -/
theorem alone_eq_output (T : PartTuple π) {s : Fin T.part.card} (hs : ∀ j, j = s) :
    alone T hs = output (Operation.identity T.whole (T.position s)) := by
  have key {ρ : Operation π} {X : O} {P P' : FinPtd.{w}} (hP : P.card = 1) (hP' : P'.card = 1)
      {f : π.obj X ⟶ P} {f' : π.obj X ⟶ P'} {p : Fin P.card → Fin (π.obj X).card}
      {p' : Fin P'.card → Fin (π.obj X).card} (hp : ∀ a b, p a = p' b) (h h' e e')
      {a : ρ.src ⟶ X} {b : X ⟶ ρ.tgt} (c c' d d') :
      (⟨⟨X, P, f, p, h, e⟩, a, b, c, d⟩ : RootTuple ρ) =
        ⟨⟨X, P', f', p', h', e'⟩, a, b, c', d'⟩ := by
    obtain ⟨m⟩ := P
    obtain ⟨m'⟩ := P'
    obtain rfl : m = 1 := hP
    obtain rfl : m' = 1 := hP'
    obtain rfl : p = p' := funext fun a => hp a a
    obtain rfl : f = f' := funext fun i => Option.ext fun j => e.trans e'.symm
    rfl
  refine key ((Fintype.card_fin _).symm.trans (Fintype.card_eq_one_iff.2 ⟨s, hs⟩))
    (PartTuple.card_ofSet_singleton _) (fun a b => ?_) _ _ _ _ _ _ _ _
  exact (congrArg T.position (hs a)).trans (PartTuple.position_mem_ofSet b).symm

end RootTuple

namespace Comparison

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₁' 𝒴₂ 𝒴₂' : Type*} [Category* 𝒴₁] [Category* 𝒴₁'] [Category* 𝒴₂] [Category* 𝒴₂']
  {P₁ : 𝒴₁ ⥤ O} {P₁' : 𝒴₁' ⥤ O} {P₂ : 𝒴₂ ⥤ O} {P₂' : 𝒴₂' ⥤ O} {F₁ : 𝒴₁' ⥤ 𝒴₁} {F₂ : 𝒴₂' ⥤ 𝒴₂}
  {hF₁ : ∀ {a b : 𝒴₁'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P₁'.IsHomLift f φ →
    P₁.IsHomLift f (F₁.map φ)}
  {hF₂ : ∀ {a b : 𝒴₂'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P₂'.IsHomLift f φ →
    P₂.IsHomLift f (F₂.map φ)}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)}

/-- **All comparisons of the images** are given by comparisons of the objects. -/
theorem bijective_ofComap {x₁ : 𝒴₁'} {x₂ : 𝒴₂'} : Function.Bijective
    (ofComap : Comparison (R₁.comap F₁ hF₁) (R₂.comap F₂ hF₂) Z x₁ x₂ → _) := by
  have e₁ := Functor.congr_obj (comp_eq_of_isHomLift hF₁) x₁
  have e₂ := Functor.congr_obj (comp_eq_of_isHomLift hF₂) x₂
  refine ⟨fun c d h => ?_, fun c => ⟨{
    obj_eq := e₁.symm.trans (c.obj_eq.trans e₂)
    app hρ Y h₁ h₂ := c.app hρ Y (e₁.trans h₁) (e₂.trans h₂)
    isHomLift hρ Y _ _ := c.isHomLift hρ Y _ _
    naturality hρ _ _ f h₁ h₂ h₁' h₂' i₁ i₂ := ?_
    along hρ hσ u Y _ _ := c.along hρ hσ u Y _ _ }, rfl⟩⟩
  · exact ext fun hρ Y k₁ k₂ => congrArg (fun c : Comparison R₁ R₂ Z (F₁.obj x₁) (F₂.obj x₂) =>
      c.app hρ Y (e₁.trans k₁) (e₂.trans k₂)) h
  · exact (congrArg (· ≫ _) (ImagedReadings.comap_map_eq f (F₁.map_id x₁))).trans
      ((c.naturality hρ f (e₁.trans h₁) (e₂.trans h₂) (e₁.trans h₁') (e₂.trans h₂')
        (isHomLift_id i₁ e₁.symm) (isHomLift_id i₂ e₂.symm)).trans
          (congrArg (_ ≫ ·) (ImagedReadings.comap_map_eq f (F₂.map_id x₂)).symm))

variable [CharZero k] {E : Type (u + 1)} [Category.{0} E] {ℰ : Type*} [Category* ℰ] {t : O}
  {r : Fin (π.obj t).card} {T : E ⥤ RootTuple (Operation.identity t r)}
  {N : ((SSet.truncation 2).obj
    (ImagedTuples hlift hfac (Operation.identity t r))).HomotopyCategory ⥤ ℰ}
  {G₁ : BaseChange (T ⋙ RootTuple.operator _) P₁ ⥤ ℰ}
  {G₂ : BaseChange (T ⋙ RootTuple.operator _) P₂ ⥤ ℰ}

/-- **Comparisons over one position** are given by one map, seen through an equivalence. -/
theorem existsUnique_through (hN : N.IsEquivalence) (hR₁ : R₁.KeepsSelections)
    (hR₂ : R₂.KeepsSelections) (ht : ∀ i, i = r) (hr : Z (Operation.identity t r))
    {p : ℰ ⥤ FinPtd.{u + 1}} (hp : N ⋙ p = imagedIndex hlift hfac _)
    (h₁ : moveBase P₁ T rfl ⋙ R₁.read _ ⋙ N = G₁) (h₂ : moveBase P₂ T rfl ⋙ R₂.read _ ⋙ N = G₂)
    {e : E} (he : T.obj e = RootTuple.output _) {y₁ : 𝒴₁} {y₂ : 𝒴₂} (k₁ k₂)
    {g : G₁.obj ⟨e, y₁, k₁⟩ ⟶ G₂.obj ⟨e, y₂, k₂⟩} (hg : p.IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! c : Comparison R₁ R₂ Z y₁ y₂, c.through hr h₁ h₂ e k₁ k₂ = g := by
  subst h₁ h₂
  obtain ⟨g, rfl⟩ := N.map_surjective g
  have key {Y : RootTuple (Operation.identity t r)} (hY : Y = RootTuple.output _) (l₁ l₂)
      {g : (R₁.read _).obj ⟨Y, y₁, l₁⟩ ⟶ (R₂.read _).obj ⟨Y, y₂, l₂⟩}
      (hg : (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of 1)) g) :
      ∃! c : Comparison R₁ R₂ Z y₁ y₂, c.app hr Y l₁ l₂ = g := by
    subst hY
    exact existsUnique_of_identity hR₁ hR₂ ht hr l₁ l₂ ((ULift.ext _ _
      (PartTuple.card_ofSet_singleton r) : (RootTuple.part _).obj (RootTuple.output
        (Operation.identity t r)) = FinPtd.of 1).symm ▸ hg)
  refine (existsUnique_congr fun c => ?_).1 (key he k₁ k₂ ((isHomLift_map_iff hp).1 hg))
  refine N.map_injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = _) ?_))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Comparison

end SatakeTheory.MainEquivalence
