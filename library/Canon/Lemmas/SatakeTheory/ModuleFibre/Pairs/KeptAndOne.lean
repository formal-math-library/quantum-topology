import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptValues

/-!
# Sections over a tuple with one position that is not kept

When at each kept position of a tuple the kept points are all points, sections over the kept part
and sections at the one other position are the restriction and the value of sections over the tuple.

## Main results

* `SatakeTheory.exists_keepSections_eq`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (vertexSections keepSections)
open LanglandsTheory.Sections (positionBase)

noncomputable section

namespace SatakeTheory

/-- Values at the indices in the range of an injective map and at the one other index are those of
one family. -/
theorem exists_family_of_range_or {ι κ : Type*} {T : ι → Type*} {f : κ → ι}
    (hf : Function.Injective f) {b : ι} (hb : ∀ a, f a ≠ b) (h : ∀ i, i ≠ b → ∃ a, f a = i)
    (x : ∀ a, T (f a)) (y : T b) : ∃ F : ∀ i, T i, (∀ a, F (f a) = x a) ∧ F b = y := by
  classical
  have key : ∀ (a a' : κ) (e : f a' = f a), e ▸ x a' = x a := fun a a' e => by
    obtain rfl := hf e
    rfl
  refine ⟨fun i => if hi : i = b then hi ▸ y else (h i hi).choose_spec ▸ x (h i hi).choose,
    fun a => ?_, ?_⟩
  · dsimp only
    rw [dif_neg (hb a)]
    exact key a _ (h (f a) (hb a)).choose_spec
  · simp

/-- Every section along a space over the base is the restriction of one along an isomorphic
space. -/
theorem exists_restriction_eq {X S K C L : SSet.{w}} {q : X ⟶ S} {u : C ⟶ S} {v : K ⟶ S}
    (r : C ⟶ K) [IsIso r] (h : r ≫ v = u) (F : L ⟶ sectionsOver q u) :
    ∃ G : L ⟶ sectionsOver q v, G ≫ restriction q r h = F := by
  refine ⟨F ≫ restriction q (inv r) ((IsIso.inv_comp_eq r).2 h.symm), sectionsAt_hom_ext ?_⟩
  rw [whiskerLeft_comp_restriction, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [restriction_family, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') {σ₀ : ComposableArrows O 0}

/-- **Sections over the kept part and at the one other position** are those of one section. -/
theorem exists_keepSections_eq
    (hα : ∀ a, IsIso (keptPointsAt ι α hω (keptOperationAt ι σ₀ a)))
    {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ a, keptPosition ι σ₀ a ≠ r)
    (h : ∀ i, i ≠ r → ∃ a, keptPosition ι σ₀ a = i)
    (C : L ⟶ vertexSections ω' β' p (σ₀ ⋙ Φ)) (M : L ⟶ sectionsOver p (positionBase ω β σ₀ r)) :
    ∃ G : L ⟶ vertexSections ω β p σ₀,
      G ≫ keepSections ι p α hω hβ σ₀ = C ∧ G ≫ valueAt ω β p σ₀ r = M := by
  have hα' : ∀ a, IsIso (keptPositionPoints ι α hω σ₀ a) := hα
  choose N hN using fun a => exists_restriction_eq (keptPositionPoints ι α hω σ₀ a)
    (keptPositionPoints_base ι α hω hβ σ₀ a) (C ≫ valueAt ω' β' p (σ₀ ⋙ Φ) a)
  obtain ⟨F, hF, hM⟩ := exists_family_of_range_or
    (T := fun i => L ⟶ sectionsOver p (positionBase ω β σ₀ i)) (ι.strictMono _).injective hr h N M
  obtain ⟨G, hG⟩ := exists_hom_vertexSections F
  refine ⟨G, vertexSections_hom_ext fun a => ?_, (hG r).trans hM⟩
  rw [Category.assoc, keepSections_valueAt, ← Category.assoc, hG, hF, hN]

end SatakeTheory

end
