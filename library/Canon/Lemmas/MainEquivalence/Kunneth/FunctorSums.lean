import Canon.Lemmas.MainEquivalence.Action.ExteriorAdjoint

/-!
# Sums of exterior products under functors

Functors that agree with functors of two variables carry sums of exterior products of arrows to
such sums.

## Main results

* `MainEquivalence.bijective_sumMap_iff`: fully faithful functors keep the Künneth formula.
-/

open CategoryTheory Limits Function
open ExteriorProduct (sumMap sumMap_single)

namespace MainEquivalence

variable {T D₀ D₁ T' D₀' D₁' : Type*} [Category* T] [Category* D₀] [Category* D₁] [Category* T']
  [Category* D₀'] [Category* D₁'] [Preadditive D₀] [Preadditive D₁] [Preadditive D₀']
  [Preadditive D₁'] {p : T ⥤ D₀ ⥤ D₁} {p' : T' ⥤ D₀' ⥤ D₁'} [∀ M, (p.obj M).Additive]
  [∀ M, (p'.obj M).Additive] {F : T ⥤ T'} {F₀ : D₀ ⥤ D₀'} {F₁ : D₁ ⥤ D₁'} [F₀.Additive]
  [F₁.Additive]
  (e : p ⋙ (Functor.whiskeringRight _ _ _).obj F₁ ≅
    F ⋙ p' ⋙ (Functor.whiskeringLeft _ _ _).obj F₀)

include e in
/-- Functors carry sums of exterior products of arrows to such sums. -/
theorem map_sumMap {N M : T} {ι : Type*} (f : ι → (N ⟶ M)) {A G : D₀} (x : ι →₀ (A ⟶ G)) :
    F₁.map (sumMap p f A G x) = (e.hom.app N).app A ≫
      sumMap p' (fun i => F.map (f i)) (F₀.obj A) (F₀.obj G)
        (x.mapRange F₀.map (F₀.map_zero A G)) ≫ (e.inv.app M).app G := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Functor.map_add, hx, hy, Finsupp.mapRange_add (fun _ _ => F₀.map_add),
      map_add, Preadditive.add_comp, Preadditive.comp_add]
  | single i φ =>
    have h : F₁.map ((p.map (f i)).app A) ≫ (e.hom.app M).app A =
        (e.hom.app N).app A ≫ (p'.map (F.map (f i))).app (F₀.obj A) :=
      congrArg (fun t => t.app A) (e.hom.naturality (f i))
    have h' : F₁.map ((p.obj M).map φ) ≫ (e.hom.app M).app G =
        (e.hom.app M).app A ≫ (p'.obj (F.obj M)).map (F₀.map φ) := (e.hom.app M).naturality φ
    rw [Finsupp.mapRange_single, sumMap_single, sumMap_single, Functor.map_comp, Category.assoc,
      ← reassoc_of% h, ← reassoc_of% h']
    simp

include e in
/-- **Fully faithful functors keep the Künneth formula**: that all arrows between two exterior
products are sums of exterior products in one way. -/
theorem bijective_sumMap_iff [F₀.Full] [F₀.Faithful] [F₁.Full] [F₁.Faithful] {N M : T} {ι : Type*}
    (f : ι → (N ⟶ M)) (A G : D₀) : Bijective (sumMap p f A G) ↔
      Bijective (sumMap p' (fun i => F.map (f i)) (F₀.obj A) (F₀.obj G)) := by
  let a : (ι →₀ (A ⟶ G)) ≃+ (ι →₀ (F₀.obj A ⟶ F₀.obj G)) :=
    Finsupp.mapRange.addEquiv (AddEquiv.ofBijective F₀.mapAddHom
      ((Functor.FullyFaithful.ofFullyFaithful F₀).map_bijective A G))
  have h : F₁.map ∘ sumMap p f A G = (((e.app N).app A).symm.homCongr ((e.app M).app G).symm) ∘
      sumMap p' (fun i => F.map (f i)) (F₀.obj A) (F₀.obj G) ∘ a :=
    funext fun x => map_sumMap e f x
  rw [← ((Functor.FullyFaithful.ofFullyFaithful F₁).map_bijective _ _).of_comp_iff', h,
    Equiv.comp_bijective, Bijective.of_comp_iff _ a.bijective]

end MainEquivalence
