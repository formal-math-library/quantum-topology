import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.EmptyBaseTorsor
import Canon.ClassicalLanglands.TorsorMap

/-!
# Torsors on a scheme cut into open pieces

Let finitely many open immersions cover a scheme and have disjoint images.  Then torsors on the
pieces come from one torsor on the scheme, and a map of torsors out of such a torsor is the same as
maps out of its pieces.

## Main results

* `SatakeTheory.Factorisation.exists_torsor_of_pieces`
* `SatakeTheory.Factorisation.mapOver_eq_of_pieces`, `exists_mapOver_of_pieces`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (IsOpenPair IsBaseChange)

namespace SatakeTheory.Factorisation

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B} {α : Type}
  {V : α → Over B} (j : ∀ a, V a ⟶ Y)

/-- Open immersions into a scheme over the base that cover it and have disjoint images. -/
structure IsPieces : Prop where
  /-- Each piece is open. -/
  isOpenImmersion : ∀ a, IsOpenImmersion (j a).left
  /-- The pieces cover. -/
  covers : ∀ y : Y.left, ∃ a z, (j a).left z = y
  /-- The pieces do not meet. -/
  eq_of_apply_eq : ∀ {a b z z'}, (j a).left z = (j b).left z' → a = b

variable {j} (hj : IsPieces j)

include hj in
/-- The inverse images of pieces are pieces. -/
theorem IsPieces.of_isPullback {Y' : Over B} {g : Y' ⟶ Y} {V' : α → Over B}
    {j' : ∀ a, V' a ⟶ Y'} {g' : ∀ a, V' a ⟶ V a}
    (h : ∀ a, IsPullback (j' a) (g' a) g (j a)) : IsPieces j' where
  isOpenImmersion a := MorphismProperty.of_isPullback ((h a).map (Over.forget B)).flip
    (hj.isOpenImmersion a)
  covers y := by
    obtain ⟨a, z, hz⟩ := hj.covers (g.left y)
    obtain ⟨w, hw, -⟩ :=
      Scheme.exists_preimage_of_isPullback ((h a).map (Over.forget B)) y z hz.symm
    exact ⟨a, w, hw⟩
  eq_of_apply_eq {a b z z'} e := by
    have key : ∀ c (w : (V' c).left), (j c).left ((g' c).left w) = g.left ((j' c).left w) :=
      fun c w => by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← (h c).w, Over.comp_left,
          Scheme.Hom.comp_apply]
    exact hj.eq_of_apply_eq ((key a z).trans ((congrArg g.left e).trans (key b z').symm))

/-- The open cover by the pieces. -/
abbrev IsPieces.cover : Y.left.OpenCover :=
  Scheme.Cover.mkOfCovers α (fun a => (V a).left) (fun a => (j a).left) hj.covers hj.isOpenImmersion

include hj in
/-- Maps out of a scheme agree when they agree on its pieces. -/
theorem IsPieces.hom_ext {Z : Over B} {f g : Y ⟶ Z} (h : ∀ a, j a ≫ f = j a ≫ g) : f = g :=
  Over.OverMorphism.ext (hj.cover.hom_ext _ _ fun a => congrArg CommaMorphism.left (h a))

include hj in
/-- Maps on the pieces come from one map. -/
theorem IsPieces.exists_desc {Z : Over B} (f : ∀ a, V a ⟶ Z) :
    ∃ g : Y ⟶ Z, ∀ a, j a ≫ g = f a := by
  let F : ∀ a, hj.cover.X a ⟶ Z.left := fun a => (f a).left
  have hF : ∀ a b, pullback.fst (hj.cover.f a) (hj.cover.f b) ≫ F a =
      pullback.snd _ _ ≫ F b := fun a b => by
    have := hj.isOpenImmersion a
    have := hj.isOpenImmersion b
    by_cases hab : a = b
    · subst hab
      show pullback.fst (j a).left (j a).left ≫ (f a).left = _
      rw [fst_eq_snd_of_mono_eq]
      rfl
    · have : IsEmpty ↥(pullback (hj.cover.f a) (hj.cover.f b)) := ⟨fun z => hab (hj.eq_of_apply_eq
        (z := pullback.fst (hj.cover.f a) (hj.cover.f b) z)
        (z' := pullback.snd (hj.cover.f a) (hj.cover.f b) z)
        (by
          show hj.cover.f a _ = hj.cover.f b _
          rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]))⟩
      exact isInitialOfIsEmpty.hom_ext _ _
  let g := hj.cover.glueMorphisms F hF
  have hg : g ≫ Z.hom = Y.hom := hj.cover.hom_ext _ _ fun a =>
    (Scheme.Cover.ι_glueMorphisms_assoc _ F hF a Z.hom).trans
      ((Over.w (f a)).trans (Over.w (j a)).symm)
  exact ⟨Over.homMk g hg, fun a => Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms _ F hF a)⟩

variable {P : SchemeTorsor G Y} {Pp : ∀ a, SchemeTorsor G (V a)}
  (q : ∀ a, MapOver (j a) (Pp a) P)

include hj in
/-- The inverse images of the pieces are pieces of a torsor. -/
theorem IsPieces.torsor : IsPieces fun a => (q a).hom :=
  hj.of_isPullback fun a => (q a).isPullback

include hj q in
/-- Maps of torsors agree when they agree on the pieces. -/
theorem mapOver_eq_of_pieces {Y' : Over B} {g : Y ⟶ Y'} {Q : SchemeTorsor G Y'}
    {m m' : MapOver g P Q} (h : ∀ a, (q a).hom ≫ m.hom = (q a).hom ≫ m'.hom) : m = m' :=
  MapOver.ext ((hj.torsor q).hom_ext h)

include hj in
/-- **Maps out of the pieces of a torsor come from one map of torsors.** -/
theorem exists_mapOver_of_pieces {Y' : Over B} (g : Y ⟶ Y') {Q : SchemeTorsor G Y'}
    (m : ∀ a, MapOver (j a ≫ g) (Pp a) Q) :
    ∃ f : MapOver g P Q, ∀ a, (q a).hom ≫ f.hom = (m a).hom := by
  obtain ⟨F, hF⟩ := (hj.torsor q).exists_desc fun a => (m a).hom
  have hact : IsPieces fun a => lift (fst (Pp a).tot G ≫ (q a).hom) (snd (Pp a).tot G) :=
    (hj.torsor q).of_isPullback fun a => isPullback_map_fst (q a).hom G
  have hp : F ≫ Q.proj = P.proj ≫ g := (hj.torsor q).hom_ext fun a => by
    rw [reassoc_of% (hF a), (m a).isPullback.w, reassoc_of% (q a).isPullback.w]
  have ha : P.act ≫ F = lift (fst _ _ ≫ F) (snd _ _) ≫ Q.act := hact.hom_ext fun a => by
    rw [← reassoc_of% (q a).act_hom, hF a, (m a).act_hom, comp_lift_assoc]
    simp [hF a]
  exact ⟨⟨F, isPullback_of_equivariant F hp ha, ha⟩, hF⟩

include hj in
/-- **Torsors on the pieces come from one torsor.** -/
theorem exists_torsor_of_pieces [Finite α] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (Pp : ∀ a, SchemeTorsor G (V a)) :
    ∃ P : SchemeTorsor G Y, ∀ a, Nonempty (MapOver (j a) (Pp a) P) := by
  classical
  have := hj.isOpenImmersion
  have : Fintype α := Fintype.ofFinite α
  suffices key : ∀ (s : Finset α) {W : Over B} (w : W ⟶ Y), IsOpenImmersion w.left →
      (∀ y, (∃ z, w.left z = y) ↔ ∃ a ∈ s, ∃ z, (j a).left z = y) →
      ∃ P : SchemeTorsor G W, ∀ a ∈ s, ∀ v : V a ⟶ W, v ≫ w = j a →
        Nonempty (MapOver v (Pp a) P) by
    obtain ⟨P, hP⟩ := key Finset.univ (𝟙 Y) (inferInstanceAs (IsOpenImmersion (𝟙 Y.left))) fun y =>
      ⟨fun _ => (hj.covers y).imp fun a h => ⟨Finset.mem_univ a, h⟩, fun _ => ⟨y, rfl⟩⟩
    exact ⟨P, fun a => hP a (Finset.mem_univ a) (j a) (Category.comp_id _)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact fun w _ _ => ⟨SchemeTorsor.trivial G _, fun a ha =>
      absurd ha (Finset.notMem_empty a)⟩
  | @insert a s has ih =>
    intro W w hw hrange
    let O : Y.left.Opens := ⟨{y | ∃ b ∈ s, ∃ z, (j b).left z = y}, by
      rw [show {y | ∃ b ∈ s, ∃ z, (j b).left z = y} = ⋃ b ∈ s, Set.range (j b).left by ext; simp]
      exact isOpen_biUnion fun b _ => (hj.isOpenImmersion b).base_open.isOpen_range⟩
    have hO : Set.range O.ι ⊆ Set.range w.left := by
      rintro _ ⟨⟨y, b, hb, hy⟩, rfl⟩
      exact (hrange y).2 ⟨b, Finset.mem_insert_of_mem hb, hy⟩
    have ha : Set.range (j a).left ⊆ Set.range w.left := fun y hy =>
      (hrange y).2 ⟨a, Finset.mem_insert_self a s, hy⟩
    let W₁ : Over B := Over.mk (O.ι ≫ Y.hom)
    let w₁ : W₁ ⟶ Y := Over.homMk O.ι rfl
    have : IsOpenImmersion w₁.left := inferInstanceAs (IsOpenImmersion O.ι)
    let v₁ : W₁ ⟶ W := Over.homMk (IsOpenImmersion.lift w.left O.ι hO)
      (by rw [← Over.w w, IsOpenImmersion.lift_fac_assoc]; rfl)
    let v₂ : V a ⟶ W := Over.homMk (IsOpenImmersion.lift w.left (j a).left ha)
      (by rw [← Over.w w, IsOpenImmersion.lift_fac_assoc, Over.w])
    have e₁ : v₁ ≫ w = w₁ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hO)
    have e₂ : v₂ ≫ w = j a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ ha)
    have e₁' : ∀ z, w.left (v₁.left z) = w₁.left z := fun z => by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e₁]
    have e₂' : ∀ z, w.left (v₂.left z) = (j a).left z := fun z => by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e₂]
    have hpair : IsOpenPair v₁ v₂ := by
      have hv₁ : IsOpenImmersion (v₁.left ≫ w.left) := by
        rw [← Over.comp_left, e₁]; infer_instance
      have hv₂ : IsOpenImmersion (v₂.left ≫ w.left) := by
        rw [← Over.comp_left, e₂]; infer_instance
      refine ⟨IsOpenImmersion.of_comp _ w.left, IsOpenImmersion.of_comp _ w.left, fun x => ?_⟩
      obtain ⟨b, hb, z, hz⟩ := (hrange (w.left x)).1 ⟨x, rfl⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Or.inr ⟨z, w.left.isOpenEmbedding.injective ((e₂' z).trans hz)⟩
      · exact Or.inl ⟨⟨w.left x, b, hb, z, hz⟩, w.left.isOpenEmbedding.injective (e₁' _)⟩
    obtain ⟨P₁, hP₁⟩ := ih w₁ inferInstance fun y =>
      ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    have : IsEmpty (pullback v₁ v₂).left := ⟨fun z => by
      obtain ⟨b, hb, y, hy⟩ := ((pullback.fst v₁ v₂).left z).2
      have : (j b).left y = (j a).left ((pullback.snd v₁ v₂).left z) := by
        rw [← e₂', ← Scheme.Hom.comp_apply (pullback.snd v₁ v₂).left v₂.left, ← Over.comp_left,
          ← pullback.condition, Over.comp_left, Scheme.Hom.comp_apply, e₁']
        exact hy
      exact has (hj.eq_of_apply_eq this ▸ hb)⟩
    let R := (Pp a).pullback (pullback.snd v₁ v₂)
    obtain ⟨r⟩ := LanglandsSpectral.exists_mapOver_of_isEmpty P₁ R (pullback.fst v₁ v₂)
    obtain ⟨P, q₁, q₂, h₁, h₂, -⟩ := IsBaseChange.exists_glue
      (⟨r.isPullback, r.act_hom⟩ : IsBaseChange R P₁ _ r.hom)
      (BeilinsonDrinfeldGrassmannian.isBaseChange_pullbackFst (Pp a) (pullback.snd v₁ v₂))
      (IsPullback.of_hasPullback v₁ v₂) hpair
    refine ⟨P, fun b hb v hv => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · obtain rfl : v = v₂ := Over.OverMorphism.ext ((cancel_mono w.left).1
        (congrArg CommaMorphism.left (hv.trans e₂.symm)))
      exact ⟨⟨q₂, h₂.isPullback, h₂.act⟩⟩
    · have hb' : Set.range (j b).left ⊆ Set.range w₁.left := fun y hy =>
        ⟨⟨y, b, hb, hy⟩, rfl⟩
      let v' : V b ⟶ W₁ := Over.homMk (IsOpenImmersion.lift w₁.left (j b).left hb')
        (by rw [← Over.w w₁, IsOpenImmersion.lift_fac_assoc, Over.w])
      have e' : v' ≫ w₁ = j b := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hb')
      obtain ⟨m⟩ := hP₁ b hb v' e'
      have ev : v' ≫ v₁ = v := Over.OverMorphism.ext ((cancel_mono w.left).1
        (congrArg CommaMorphism.left (((Category.assoc _ _ _).trans (e₁ ▸ e')).trans hv.symm)))
      exact ⟨m.compOver ⟨q₁, h₁.isPullback, h₁.act⟩ ev⟩

end SatakeTheory.Factorisation

end
