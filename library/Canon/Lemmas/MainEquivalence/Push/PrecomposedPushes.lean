import Canon.Lemmas.MainEquivalence.Push.PairAtlas
import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# Pushes to a base change of a bundle

A push to a bundle that is a base change factors uniquely through it over a map of algebras, and
composes with the isomorphism of a bundle with its push where the section has no zeros.

## Main results

* `MainEquivalence.TypePush.Push.existsUnique_precomp`: pushes to a base change.
* `MainEquivalence.TypePush.Push.toPushed_precomp`,
  `MainEquivalence.TypePush.Push.inducedRestriction_precomp`: the isomorphism with the push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' Y₁ : Over B}
  {E : SchemeTorsor G Y'} {κ : E.tot ⊗ G ⟶ G'} {q : Y' ⟶ Y} {F : SchemeTorsor G' Y}

/-- **Maps equivariant along a cocycle to a base change.** -/
theorem CocycleMap.exists_comp_eq (h : E.CocycleMap κ q F) {F₁ : SchemeTorsor G' Y₁} {f : Y₁ ⟶ Y}
    (m : MapOver f F₁ F) {q₁ : Y' ⟶ Y₁} (w : q₁ ≫ f = q) :
    ∃ h₁ : E.CocycleMap κ q₁ F₁, h₁.hom ≫ m.hom = h.hom := by
  have e : h.hom ≫ F.proj = (E.proj ≫ q₁) ≫ f := by rw [h.hom_proj, Category.assoc, w]
  have h₁ := m.isPullback.lift_fst _ _ e
  have h₂ := m.isPullback.lift_snd _ _ e
  refine ⟨⟨m.isPullback.lift _ _ e, h₂, m.isPullback.hom_ext ?_ ?_⟩, h₁⟩
  · rw [Category.assoc, h₁, h.act_hom, Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc, h₁]
  · have h₃ : F₁.act ≫ F₁.proj = fst _ _ ≫ F₁.proj := F₁.act_proj
    rw [Category.assoc, h₂, ← Category.assoc, E.act_proj, Category.assoc, Category.assoc, h₃,
      lift_fst_assoc, Category.assoc, h₂]

end AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

section Restriction

variable {B : Scheme.{u}} {P G : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y Y₀ Y₁ V : Over B}
  {E : SchemeTorsor P Y} {v : V ⟶ Y} {q : V ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- The map of induced bundles of a composite. -/
theorem inducedRestriction_comp (m : MapOver q (E.pullback v) F) {F₁ : SchemeTorsor P Y₁}
    {f : Y₀ ⟶ Y₁} (e : MapOver f F F₁) {q₁ : V ⟶ Y₁} {m₁ : MapOver q₁ (E.pullback v) F₁}
    (w : q ≫ f = q₁) (h : m₁.hom = m.hom ≫ e.hom) :
    (inducedRestriction j m₁).hom = (inducedRestriction j m).hom ≫ (inducedMapOver j e).hom := by
  obtain rfl : m.compOver e w = m₁ := MapOver.ext h.symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (congrArg MapOver.hom (inducedMapOver_compOver m e w))

end Restriction

section Off

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y₀ Y₁ V : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀}
  {F : SchemeTorsor P Y₀} {q₁ : Y ⟶ Y₁} {F₁ : SchemeTorsor P Y₁} {v : V ⟶ Y}

/-- The isomorphism of a push with the bundle and base changes of the push. -/
theorem PushMap.IsOffMap.of_comp {m : PushMap c s E q F} {m₁ : PushMap c s E q₁ F₁}
    {a : MapOver v (F₁.pullback (v ≫ q₁)) E} (ha : m₁.IsOffMap v a) {f : Y₀ ⟶ Y₁}
    (e : MapOver f F F₁) (h : m.hom ≫ e.hom = m₁.hom)
    {b : MapOver (𝟙 V) (F.pullback (v ≫ q)) (F₁.pullback (v ≫ q₁))}
    (hb : b.hom ≫ F₁.pullbackFst (v ≫ q₁) = F.pullbackFst (v ≫ q) ≫ e.hom) :
    m.IsOffMap v (b.compOver a (Category.id_comp v)) := fun {T} x u r h₁ h₂ h₃ => by
  have h₄ := ha x u (r ≫ b.hom) h₁
    (by rw [Category.assoc, hb, reassoc_of% h₂, e.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc, h])
    (by rw [Category.assoc, reassoc_of% b.isPullback.w]; exact h₃)
  exact (Category.assoc _ _ _).symm.trans h₄

/-- The map from the bundle to a push and base changes of the push. -/
theorem PushMap.lift_choose_compOver {m : PushMap c s E q F} {m₁ : PushMap c s E q₁ F₁}
    (hm : ∃! a : MapOver v (F.pullback (v ≫ q)) E, m.IsOffMap v a)
    (hm₁ : ∃! a : MapOver v (F₁.pullback (v ≫ q₁)) E, m₁.IsOffMap v a) {f : Y₀ ⟶ Y₁}
    (e : MapOver f F F₁) (h : m.hom ≫ e.hom = m₁.hom) (w : (v ≫ q) ≫ f = v ≫ q₁) :
    (hm₁.choose.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)).compOver
        (.ofPullback F₁ (v ≫ q₁)) (Category.id_comp _) =
      ((hm.choose.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)).compOver
        (.ofPullback F (v ≫ q)) (Category.id_comp _)).compOver e w := by
  let b := (MapOver.ofPullback F₁ (v ≫ q₁)).lift ((MapOver.ofPullback F (v ≫ q)).compOver e w) (𝟙 _)
    (Category.id_comp _)
  have hb : b.hom ≫ F₁.pullbackFst _ = F.pullbackFst _ ≫ e.hom := MapOver.lift_hom_fst ..
  have ha : b.compOver hm₁.choose (Category.id_comp _) = hm.choose :=
    hm.unique (PushMap.IsOffMap.of_comp hm₁.choose_spec.1 e h hb) hm.choose_spec.1
  let d := hm.choose.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)
  let d' := hm₁.choose.lift (.ofPullback E v) (𝟙 V) (Category.id_comp v)
  have hd : (d.hom ≫ b.hom) ≫ hm₁.choose.hom = E.pullbackFst v :=
    (Category.assoc _ _ _).trans ((congrArg (fun a => d.hom ≫ a.hom) ha).trans
      (MapOver.lift_hom_fst ..))
  have key : d'.hom = d.hom ≫ b.hom := by
    refine hm₁.choose.isPullback.hom_ext ((MapOver.lift_hom_fst ..).trans hd.symm) ?_
    rw [Category.assoc, b.isPullback.w, Category.comp_id, d.isPullback.w, d'.isPullback.w]
  refine MapOver.ext ((congrArg (· ≫ F₁.pullbackFst _) key).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (d.hom ≫ ·) hb).trans (Category.assoc _ _ _).symm)

end Off

namespace TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}
  {Z : BundlesOfType X π V} {E₀ E₁ : BundlesOfType X π V₀}

/-- **Pushes to a base change.** -/
theorem Push.existsUnique_precomp (p : t.Push c Z E₀) (n : E₀ ⟶ E₁)
    {φ : E₁.right.algebra ⟶ Z.right.algebra} (h : n.right.map ≫ φ = p.base) :
    ∃! q : t.Push c Z E₁, q.base = φ ∧ q.precomp n = p := by
  have w : X ◁ (algSpec (.of k)).map φ.op ≫ X ◁ (algSpec (.of k)).map n.right.map.op =
      X ◁ (algSpec (.of k)).map p.base.op := by
    rw [← h]
    exact whiskerLeft_algSpec_comp X _ _
  obtain ⟨m, hm⟩ := p.map.exists_comp_eq n.right.torsor w
  have hn : E₀.hom.map ≫ n.right.map = E₁.hom.map :=
    congrArg (fun n => n.map) (StructuredArrow.w n)
  refine ⟨⟨φ, ?_, m, ?_⟩, ⟨rfl, Push.ext h hm⟩, fun q hq => Push.ext hq.1 ?_⟩
  · exact (congrArg (· ≫ φ) hn).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (E₀.hom.map ≫ ·) h).trans p.map_comp_base))
  · rw [← BundlesOfType.hom_toType n, reassoc_of% hm, p.hom_toType]
  · obtain ⟨rfl, hq⟩ := hq
    refine n.right.torsor.isPullback.hom_ext ?_ (q.map.hom_proj.trans m.hom_proj.symm)
    exact (congrArg (fun p => p.map.hom) hq).trans hm.symm

variable {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} (r : t.SectionMap s)

/-- The isomorphism of a bundle with its push to a base change. -/
theorem Push.toPushed_precomp (p : t.Push c Z E₁) (n : E₀ ⟶ E₁) :
    ((p.precomp n).toPushed r).hom = (p.toPushed r).hom ≫ n.right.torsor.hom :=
  congrArg MapOver.hom (PushMap.lift_choose_compOver (p.existsUnique_offMap r)
    ((p.precomp n).existsUnique_offMap r) n.right.torsor rfl ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))))

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The isomorphism of the bundles that are induced along a homomorphism. -/
theorem Push.inducedRestriction_precomp (p : t.Push c Z E₁) (n : E₀ ⟶ E₁) :
    (inducedRestriction j ((p.precomp n).toPushed r)).hom =
      (inducedRestriction j (p.toPushed r)).hom ≫ ((inducedFunctor X j).map n.right).torsor.hom :=
  inducedRestriction_comp j _ n.right.torsor ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))) (p.toPushed_precomp r n)

end TypePush

end MainEquivalence
