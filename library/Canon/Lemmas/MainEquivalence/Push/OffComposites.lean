import Canon.Lemmas.MainEquivalence.Push.Composites

/-!
# Composites of pushes off the zeros of the section

Where a section of a line is invertible, a bundle is isomorphic to its pushes. The isomorphism for a
composite of two pushes is the composite of the two isomorphisms.

## Main results

* `MainEquivalence.PushMap.IsOffMap.trans`
* `MainEquivalence.lift_comp_of_isos`: the same for the inverse isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Off

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c₁ c c₀ : Contraction P} {Y Y₀ Y₁ Z Z₀ : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {L₀ : SchemeTorsor (lineUnits k) Y₀} {s : SectionOfLine L}
  {s₀ : SectionOfLine L₀} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
  {q₀ : Y₀ ⟶ Y₁} {F₁ : SchemeTorsor P Y₁} {m : PushMap c s E q F} {m₀ : PushMap c₀ s₀ F q₀ F₁}

/-- The image of a point of the push that is moved by the first cocharacter. -/
theorem PushMap.comp_trans_units (h : c₁.IsComposite c c₀) {l : MapOver q L L₀}
    (hl : l.hom ≫ s₀.toFun = s.toFun) {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ (E.prod L).tot) (u : T ⟶ lineUnits k) :
    (lift (x ≫ m.toPairs l) (lift (u ≫ c.cocharacter) 1) ≫ (F.prod L₀).act) ≫ m₀.hom =
      lift (x ≫ m.toPairs l ≫ m₀.hom) (u ≫ c.cocharacter) ≫ F₁.act := by
  have := c₀.isMonHom
  have e : lift (x ≫ m.toPairs l) (lift (u ≫ c.cocharacter) 1) ≫ pushCocycle c₀ s₀ F =
      u ≫ c.cocharacter := by
    rw [lift_pushCocycle, Category.assoc, m.toPairs_snd_assoc, hl, h.act_cocharacter,
      MonObj.one_comp, mul_one]
  rw [Category.assoc, m₀.act_hom, comp_lift_assoc, e, lift_fst_assoc, Category.assoc]

/-- **The isomorphism of a bundle with its push for a composite** is a composite, where the section
is invertible. -/
theorem PushMap.IsOffMap.trans (h : c₁.IsComposite c c₀) {l : MapOver q L L₀}
    (hl : l.hom ≫ s₀.toFun = s.toFun) {q₁ : Y ⟶ Y₁} (hq : q ≫ q₀ = q₁) {v : Z ⟶ Y} {v₀ : Z₀ ⟶ Y₀}
    {g : Z ⟶ Z₀} (hg : g ≫ v₀ = v ≫ q) {a : MapOver v (F.pullback (v ≫ q)) E}
    (ha : m.IsOffMap v a) {a₀ : MapOver v₀ (F₁.pullback (v₀ ≫ q₀)) F} (ha₀ : m₀.IsOffMap v₀ a₀)
    {o : MapOver g (F₁.pullback (v ≫ q₁)) (F₁.pullback (v₀ ≫ q₀))}
    (ho : o.hom ≫ F₁.pullbackFst (v₀ ≫ q₀) = F₁.pullbackFst (v ≫ q₁))
    {b : MapOver (𝟙 Z) (F₁.pullback (v ≫ q₁)) (F.pullback (v ≫ q))}
    (hb : b.hom ≫ F.pullbackFst (v ≫ q) = o.hom ≫ a₀.hom) {a₁ : MapOver v (F₁.pullback (v ≫ q₁)) E}
    (ha₁ : b.hom ≫ a.hom = a₁.hom) : (m.trans h l hl m₀ hq).IsOffMap v a₁ :=
    fun {T} x u r h₁ h₂ h₃ => by
  have h₄ := ha₀ (lift (x ≫ m.toPairs l) (lift (u ≫ c.cocharacter) 1) ≫ (F.prod L₀).act) u
    (r ≫ o.hom) (by
      rw [Category.assoc, SchemeTorsor.act_prodSnd_assoc, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, lift_snd, Category.assoc,
        reassoc_of% (L₀.action.act_one_point (x ≫ m.toPairs l ≫ F.prodSnd L₀)),
        m.toPairs_snd_assoc, hl, h₁]) (by
      rw [Category.assoc, ho, h₂, m.comp_trans_units h hl, h.cocharacter_eq,
        MonObj.comp_mul]
      exact F₁.action.act_mul _ _ _) (by
      rw [Category.assoc, o.isPullback.w_assoc, hg, reassoc_of% h₃, Category.assoc,
        (F.prod L₀).act_proj, lift_fst_assoc, SchemeTorsor.prod_proj F L₀, Category.assoc,
        m.toPairs_fst_assoc, m.hom_proj])
  rw [← ha₁, ← Category.assoc]
  refine ha x u _ h₁ ?_ ?_
  · rw [Category.assoc, hb, ← Category.assoc, h₄, Category.assoc, SchemeTorsor.act_prodFst,
      comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, Category.assoc, m.toPairs_fst]
  · rw [Category.assoc, b.isPullback.w_assoc, Category.id_comp]
    exact h₃

end Off

section Pushed

variable {B : Scheme.{u}} {P : Over B} [GrpObj P] {Y Y₀ Y₁ Z Z₀ : Over B} {E : SchemeTorsor P Y}
  {F : SchemeTorsor P Y₀} {F₁ : SchemeTorsor P Y₁} {v : Z ⟶ Y} {w : Z ⟶ Y₀} {v₀ : Z₀ ⟶ Y₀}
  {w₀ : Z₀ ⟶ Y₁} {w₁ : Z ⟶ Y₁} {g : Z ⟶ Z₀}

/-- A composite of isomorphisms of restrictions, and its inverse. -/
theorem lift_comp_of_isos (hg : g ≫ v₀ = w) {a : MapOver v (F.pullback w) E}
    {a₀ : MapOver v₀ (F₁.pullback w₀) F} {a₁ : MapOver v (F₁.pullback w₁) E}
    {o : MapOver g (F₁.pullback w₁) (F₁.pullback w₀)}
    (ho : o.hom ≫ F₁.pullbackFst w₀ = F₁.pullbackFst w₁)
    {b : MapOver (𝟙 Z) (F₁.pullback w₁) (F.pullback w)}
    (hb : b.hom ≫ F.pullbackFst w = o.hom ≫ a₀.hom) (ha₁ : b.hom ≫ a.hom = a₁.hom) :
    ((MapOver.ofPullback F v₀).lift ((a.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)).compOver
      (.ofPullback F w) (Category.id_comp _)) g hg).hom ≫
        ((a₀.lift (.ofPullback F v₀) (𝟙 _) (Category.id_comp _)).compOver (.ofPullback F₁ w₀)
          (Category.id_comp _)).hom =
      ((a₁.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)).compOver (.ofPullback F₁ w₁)
        (Category.id_comp _)).hom := by
  let i := a.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)
  let i₀ := a₀.lift (.ofPullback F v₀) (𝟙 _) (Category.id_comp _)
  let i₁ := a₁.lift (.ofPullback E v) (𝟙 _) (Category.id_comp _)
  let n := (MapOver.ofPullback F v₀).lift (i.compOver (.ofPullback F w) (Category.id_comp _)) g hg
  have hi : i.hom ≫ a.hom = E.pullbackFst v := MapOver.lift_hom_fst ..
  have hi₀ : i₀.hom ≫ a₀.hom = F.pullbackFst v₀ := MapOver.lift_hom_fst ..
  have hi₁ : i₁.hom ≫ a₁.hom = E.pullbackFst v := MapOver.lift_hom_fst ..
  have hn : n.hom ≫ F.pullbackFst v₀ = i.hom ≫ F.pullbackFst w := MapOver.lift_hom_fst ..
  have h₁ : i₁.hom ≫ b.hom = i.hom := congrArg MapOver.hom (MapOver.hom_ext_of_comp a
    (m := i₁.compOver b (Category.id_comp _)) (m' := i) (by
      show (i₁.hom ≫ b.hom) ≫ a.hom = _
      rw [Category.assoc, ha₁, hi₁, hi]))
  have h₂ : n.hom ≫ i₀.hom = i₁.hom ≫ o.hom := congrArg MapOver.hom (MapOver.hom_ext_of_comp a₀
    (m := n.compOver i₀ (Category.comp_id g)) (m' := i₁.compOver o (Category.id_comp g)) (by
      show (n.hom ≫ i₀.hom) ≫ a₀.hom = (i₁.hom ≫ o.hom) ≫ a₀.hom
      rw [Category.assoc, hi₀, hn, Category.assoc, ← hb, reassoc_of% h₁]))
  show n.hom ≫ i₀.hom ≫ F₁.pullbackFst w₀ = i₁.hom ≫ F₁.pullbackFst w₁
  rw [reassoc_of% h₂, ho]

end Pushed

end MainEquivalence

end
