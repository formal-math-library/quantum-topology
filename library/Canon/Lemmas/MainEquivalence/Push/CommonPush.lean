import Canon.Lemmas.MainEquivalence.Push.Composites
import Canon.Lemmas.MainEquivalence.Push.HasUniversalPush

/-!
# A push as a base change and its own push

Let `V₀` be the push of a bundle `V` along a section of a line. Then the base change of `V₀` to the
family of `V` is also the push of `V`, and it is pushed on by other cocharacters.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.CocycleMap.lift`: lifts to base changes.
* `MainEquivalence.TypePush.overFamily`: the push over the family.
* `MainEquivalence.TypePush.exists_commonPush`: if the bundles of the type of the composite have a
  universal one, then so do those of the type of the second push.
* `MainEquivalence.TypePush.exists_commonPush_over`: all pushes to this bundle are over the family.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace AlgebraicGeometry.SchemeTorsor.CocycleMap

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {Y Y' Y₁ : Over B}
  {E : SchemeTorsor G Y'} {κ : E.tot ⊗ G ⟶ G'} {q : Y' ⟶ Y} {F : SchemeTorsor G' Y}
  {T : SchemeTorsor G' Y₁} {g : Y₁ ⟶ Y}

/-- The lift of a map equivariant along a cocycle to a base change. -/
def lift (t : E.CocycleMap κ q F) (m : MapOver g T F) (q₁ : Y' ⟶ Y₁) (hq : q₁ ≫ g = q) :
    E.CocycleMap κ q₁ T where
  hom := m.isPullback.lift t.hom (E.proj ≫ q₁) (by rw [t.hom_proj, Category.assoc, hq])
  hom_proj := m.isPullback.lift_snd _ _ _
  act_hom := by
    apply m.isPullback.hom_ext
    · rw [Category.assoc, m.isPullback.lift_fst, t.act_hom, Category.assoc, m.act_hom,
        comp_lift_assoc]
      simp
    · rw [Category.assoc, m.isPullback.lift_snd, Category.assoc, T.act_proj,
        CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, m.isPullback.lift_snd,
        reassoc_of% E.act_proj]

theorem lift_comp (t : E.CocycleMap κ q F) (m : MapOver g T F) (q₁ : Y' ⟶ Y₁) (hq : q₁ ≫ g = q) :
    (t.lift m q₁ hq).hom ≫ m.hom = t.hom :=
  m.isPullback.lift_fst _ _ _

end AlgebraicGeometry.SchemeTorsor.CocycleMap

namespace MainEquivalence.TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' c₀' c₁' : Contraction M} {V V₀ W : BunPoint X M}

section Family

variable (t : TypePush c' V V₀)

/-- The push of a bundle over its family, a base change of the given one. -/
abbrev target : BunPoint X M :=
  ⟨V.algebra, V₀.torsor.pullback (X ◁ (algSpec (.of k)).map t.base.op)⟩

/-- The map to the base change. -/
def toTarget : V₀ ⟶ t.target :=
  ⟨t.base, .ofPullback _ _⟩

/-- **The push over the family.** -/
def overFamily : TypePush c' V t.target :=
  ⟨t.line, t.sec, 𝟙 _, t.map.lift (.ofPullback _ _) _
    ((congrArg (· ≫ _) (whiskerLeft_algSpec_id X _)).trans (Category.id_comp _))⟩

/-- The section, as a base change of itself. -/
def sectionMap : t.SectionMap t.sec :=
  ⟨𝟙 _, .idMap t.line (whiskerLeft_algSpec_id X _), Category.id_comp _⟩

variable {t}

/-- The functions are the same over the family. -/
theorem IsPullbackFunction.overFamily {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra} (hψ : t.IsPullbackFunction c ψ ψ₀) :
    t.overFamily.IsPullbackFunction c ψ fun E => ψ₀ ((StructuredArrow.map t.toTarget).obj E) := by
  refine fun A B p => hψ A ((StructuredArrow.map t.toTarget).obj B) ⟨p.base, ?_, p.map, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (t.base ≫ ·) p.map_comp_base).trans ?_)
    exact congrArg (t.base ≫ ·) (Category.id_comp _)
  · have h₁ : B.toType ≫ t.toTarget.torsor.hom =
        BundlesOfType.toType (V := V₀) ((StructuredArrow.map t.toTarget).obj B) :=
      Category.assoc _ _ _
    refine (congrArg (p.map.hom ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ t.toTarget.torsor.hom) p.hom_toType).trans
      ((Category.assoc _ _ _).trans ?_)
    exact congrArg (t.pairMap A ≫ ·) (t.map.lift_comp (.ofPullback _ _) _
      ((congrArg (· ≫ _) (whiskerLeft_algSpec_id X _)).trans (Category.id_comp _)))

end Family

/-- **The common push.** If the bundle `V` is pushed to `W` and has a universal push for a
composite, then `W` has one for the second factor. -/
theorem exists_commonPush (h : c₁'.IsComposite c' c₀') {t : TypePush c' V W} [IsIso t.base]
    (hu : t.HasUniversalPush π c₁') :
    ∃ (V₁ : BunPoint X M) (t₀ : TypePush c₀' W V₁) (r₀ : t₀.SectionMap t.sec)
      (l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line)
      (E₁ : BundlesOfType X π V₁), r₀.base ≫ t.base = 𝟙 _ ∧ IsIso t₀.base ∧
      l.hom ≫ t₀.sec.toFun = t.sec.toFun ∧ IsIso E₁.hom.map ∧
      IsFreeAtlas (BundlesOfType.toAlgebra X π V₁) E₁ := by
  let f := inv t.base
  have hid {A : CommAlgCat.{u} k} {a : A ⟶ A} (ha : a = 𝟙 A) :
      X ◁ (algSpec (.of k)).map a.op = 𝟙 _ := ha ▸ whiskerLeft_algSpec_id X A
  have hl := (whiskerLeft_algSpec_comp X f t.base).trans (hid (IsIso.inv_hom_id t.base))
  -- the line over the push, and the push along it
  let y := MapOver.ofPullback t.line (X ◁ (algSpec (.of k)).map f.op)
  let s := t.sec.pullback (X ◁ (algSpec (.of k)).map f.op)
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₀' s W.torsor)
  let t₀ : TypePush c₀' W ⟨W.algebra, T⟩ := ⟨_, s, 𝟙 _, { τ with
    hom_proj := τ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) }⟩
  let l := y.lift (.idMap t.line rfl) (X ◁ (algSpec (.of k)).map t.base.op) hl
  have hls : l.hom ≫ s.toFun = t.sec.toFun :=
    (MapOver.lift_hom_fst_assoc y (.idMap t.line rfl) _ hl _).trans (Category.id_comp _)
  -- the universal push of the type is a base change of the composite
  obtain ⟨V₁, t₁, r, E, -, hr, hE, hF⟩ := hu
  let V' : BunPoint X M := ⟨W.algebra, V.torsor.pullback (X ◁ (algSpec (.of k)).map f.op)⟩
  let n' : V ⟶ V' := ⟨f, .ofPullback _ _⟩
  have hf' : X ◁ (algSpec (.of k)).map f.op ≫ X ◁ (algSpec (.of k)).map r.base.op =
      X ◁ (algSpec (.of k)).map f.op := by
    rw [hr]
    exact (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _)).trans (Category.comp_id _)
  have hs : (r.line.lift y _ hf').hom ≫ t₁.sec.toFun = s.toFun := by
    rw [← r.comp_toFun, MapOver.lift_hom_fst_assoc]
    rfl
  have hi := hid (IsIso.hom_inv_id t.base)
  obtain ⟨m, -⟩ := ((t.baseChange n' y rfl).map.trans h (.idMap _ hi) (Category.id_comp _) τ
    ((Category.comp_id _).trans hi)).existsUnique_mapOver
      (t₁.baseChange n' (r.line.lift y _ hf') hs).map
  let g : V₁ ⟶ ⟨W.algebra, T⟩ := ⟨t₁.base ≫ f, m⟩
  obtain ⟨E', β, hP, hE'⟩ := E.exists_baseChange g
  exact ⟨_, t₀, ⟨f, y, rfl⟩, l, E', IsIso.inv_hom_id t.base, inferInstance, hls,
    hP.isIso_inr_of_isIso, hF.of_baseChange g hE'⟩

/-- **The common push, over the family.** All pushes to its universal bundle are over the family. -/
theorem exists_commonPush_over (h : c₁'.IsComposite c' c₀') {t : TypePush c' V W} [IsIso t.base]
    {f : V.algebra ⟶ W.algebra} (hf : f ≫ t.base = 𝟙 _) (hu : t.HasUniversalPush π c₁') :
    ∃ (V₁ : BunPoint X M) (t₀ : TypePush c₀' W V₁) (r₀ : t₀.SectionMap t.sec)
      (l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line)
      (hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun) (E₁ : BundlesOfType X π V₁)
      (g : E₁.right.algebra ⟶ V.algebra), IsIso t₀.base ∧ r₀.base = f ∧
      IsFreeAtlas (BundlesOfType.toAlgebra X π V₁) E₁ ∧ E₁.hom.map ≫ g ≫ r₀.base = t₀.base ∧
      E₁.hom.map ≫ g ≫ 𝟙 _ = (t.trans h t₀ l hl).base ∧
      (∀ {c₀ : Contraction P} {E : BundlesOfType X π W} (p : t₀.Push c₀ E E₁),
        g ≫ r₀.base ≫ E.hom.map = p.base) ∧
      ∀ {c₁ : Contraction P} {E : BundlesOfType X π V} (p : (t.trans h t₀ l hl).Push c₁ E E₁),
        g ≫ 𝟙 _ ≫ E.hom.map = p.base := by
  obtain ⟨V₁, t₀, r₀, l, E₁, hr₀, ht₀, hl, hE₁, hE₁'⟩ := exists_commonPush h hu
  have hf' : r₀.base = f := by rw [← cancel_mono t.base, hf, hr₀]
  have hb : t.base ≫ r₀.base = 𝟙 _ := by rw [← cancel_mono t.base, Category.assoc, hr₀]; simp
  let a : V₁.algebra ⟶ E₁.right.algebra := E₁.hom.map
  have ha : IsIso a := hE₁
  have e : a ≫ inv a ≫ t₀.base ≫ t.base = t₀.base ≫ t.base := IsIso.hom_inv_id_assoc _ _
  have e₀ : a ≫ (inv a ≫ t₀.base ≫ t.base) ≫ r₀.base = t₀.base := by
    rw [← Category.assoc, e, Category.assoc, hb, Category.comp_id]
  refine ⟨V₁, t₀, r₀, l, hl, E₁, inv a ≫ t₀.base ≫ t.base, ht₀, hf', hE₁', e₀, ?_,
    fun {c₀ E} p => ?_, fun {c₁ E} p => ?_⟩
  · exact (congrArg (a ≫ ·) (Category.comp_id _)).trans e
  · refine (cancel_epi a).1 ((?_ : _ = t₀.base ≫ E.hom.map).trans p.map_comp_base.symm)
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ E.hom.map) ((Category.assoc _ _ _).trans e₀)))
  · refine (cancel_epi a).1 ((?_ : _ = (t₀.base ≫ t.base) ≫ E.hom.map).trans p.map_comp_base.symm)
    exact (congrArg (fun x => a ≫ _ ≫ x) (Category.id_comp E.hom.map)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.hom.map) e))

end MainEquivalence.TypePush

end
