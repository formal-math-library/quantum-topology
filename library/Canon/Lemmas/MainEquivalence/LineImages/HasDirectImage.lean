import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.MainEquivalence.Kernels.CommonPart
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor

/-!
# Direct images of objects carried by a part

Let `z : P ⥤ Y` be restriction to a part, `A` the objects of `P` that are carried by this part, and
`q : B ⥤ P` a pullback.  A functor `R : Y ⥤ B` is the direct image of the part if every object `M`
of `A` has a natural universal arrow to `q (R (z M))`.

## Main definitions and results

* `CategoryTheory.ObjectProperty.HasDirectImage`: the condition.
* `CategoryTheory.ObjectProperty.HasDirectImage.comp`: direct images in two steps.
* `CategoryTheory.ObjectProperty.HasDirectImage.nonempty_iso_baseChange`: base change.
* `CategoryTheory.ObjectProperty.HasDirectImage.nonempty_iso_tensorRight`: the projection formula.
-/

open CategoryTheory Functor MonoidalCategory SatakeTheory.OneLabel

namespace CategoryTheory.ObjectProperty

variable {P Y B D : Type*} [Category* P] [Category* Y] [Category* B] [Category* D]

/-- **The direct image of a part**: the objects `M` with the property `A` have natural universal
arrows to the objects `q (R (z M))`. -/
def HasDirectImage (A : ObjectProperty P) (z : P ⥤ Y) (q : B ⥤ P) (R : Y ⥤ B) : Prop :=
  ∃ η : A.ι ⟶ (A.ι ⋙ z ⋙ R) ⋙ q, ∀ M, q.IsUniversalArrowTo (η.app M)

namespace HasDirectImage

variable {A : ObjectProperty P} {z : P ⥤ Y} {q : B ⥤ P} {R R' : Y ⥤ B}

/-- The arrows for a family of objects. -/
theorem exists_natTrans (h : A.HasDirectImage z q R) {M : D ⥤ P} (hM : ∀ F, A (M.obj F)) :
    ∃ η : M ⟶ (M ⋙ z ⋙ R) ⋙ q, ∀ F, q.IsUniversalArrowTo (η.app F) := by
  obtain ⟨η, hη⟩ := h
  exact ⟨whiskerLeft (A.lift M hM) η, fun F => hη _⟩

/-- **Universal arrows of families of objects.** -/
theorem nonempty_iso (h : A.HasDirectImage z q R) {M : D ⥤ P} (hM : ∀ F, A (M.obj F)) {N : D ⥤ B}
    {η : M ⟶ N ⋙ q} (hη : ∀ F, q.IsUniversalArrowTo (η.app F)) : Nonempty (N ≅ M ⋙ z ⋙ R) := by
  obtain ⟨ζ, hζ⟩ := h.exists_natTrans hM
  obtain ⟨i, -⟩ := IsUniversalArrowTo.exists_natIso (Iso.refl M) hη hζ
  exact ⟨i⟩

/-- The direct image is unique. -/
theorem unique (h : A.HasDirectImage z q R) (h' : A.HasDirectImage z q R')
    (hz : IsEquivalenceOnto z A ⊤) : Nonempty (R ≅ R') := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hz.exists_lift (C := 𝟭 Y) fun _ => trivial
  obtain ⟨η, hη⟩ := h.exists_natTrans hE
  obtain ⟨i⟩ := h'.nonempty_iso hE hη
  exact ⟨(leftUnitor R).symm ≪≫ isoWhiskerRight e.symm R ≪≫ i ≪≫ isoWhiskerRight e R' ≪≫
    leftUnitor R'⟩

/-- The direct image up to isomorphism. -/
theorem of_iso (h : A.HasDirectImage z q R) (e : R ≅ R') : A.HasDirectImage z q R' := by
  obtain ⟨η, hη⟩ := h
  exact ⟨η ≫ whiskerRight (isoWhiskerLeft (A.ι ⋙ z) e).hom q, fun M =>
    (IsUniversalArrowTo.postcomp_iff _ _).2 (hη M)⟩

/-- The direct image for an isomorphic pullback. -/
theorem of_iso_pullback {q' : B ⥤ P} (h : A.HasDirectImage z q R) (e : q ≅ q') :
    A.HasDirectImage z q' R := by
  obtain ⟨η, hη⟩ := h
  exact ⟨η ≫ whiskerLeft (A.ι ⋙ z ⋙ R) e.hom, fun M =>
    (IsUniversalArrowTo.comp_iso_iff e _).2 (hη M)⟩

/-- **Direct images in two steps.**  Let `w` be restriction to a base change, with `p` becoming
`p'`.  If universal arrows to `p` start the direct image of the part there, and their targets are
carried by a part with a direct image, then the composite is the direct image. -/
theorem comp {Q V W : Type*} [Category* Q] [Category* V] [Category* W] {q : B ⥤ Q} {p : Q ⥤ P}
    [p.IsRightAdjoint] {z : Q ⥤ V} {w : P ⥤ W} {p' : V ⥤ W} {z' : W ⥤ Y} (e : p ⋙ w ≅ z ⋙ p')
    {A : ObjectProperty P} {A' : ObjectProperty Q} {C : ObjectProperty W} {R : Y ⥤ V} {R' : V ⥤ B}
    (h : C.HasDirectImage z' p' R) (h' : A'.HasDirectImage z q R') (hA : ∀ M, A M → C (w.obj M))
    (hp : ∀ {M N} (u : M ⟶ p.obj N), A M → p.IsUniversalArrowTo u →
      A' N ∧ p'.IsUniversalArrowTo (w.map u ≫ e.hom.app N)) :
    A.HasDirectImage (w ⋙ z') (q ⋙ p) (R ⋙ R') := by
  let adj := Adjunction.ofIsRightAdjoint p
  let N : A.FullSubcategory ⥤ Q := A.ι ⋙ p.leftAdjoint
  let u : A.ι ⟶ N ⋙ p := whiskerLeft A.ι adj.unit
  have hu (M) : p.IsUniversalArrowTo (u.app M) := adj.isUniversalArrowTo_unit _
  obtain ⟨η, hη⟩ := h'.exists_natTrans (M := N) fun M => (hp _ M.property (hu M)).1
  obtain ⟨i⟩ := h.nonempty_iso (M := A.ι ⋙ w) (N := N ⋙ z) (fun M => hA _ M.property)
    (η := whiskerRight u w ≫ whiskerLeft N e.hom) fun M => (hp _ M.property (hu M)).2
  refine ⟨u ≫ whiskerRight η p ≫ whiskerRight (isoWhiskerRight i R').hom (q ⋙ p), fun M => ?_⟩
  have h₁ := (IsUniversalArrowTo.comp_iff (G := q) (hu M) (η.app M)).2 (hη M)
  have h₂ := (IsUniversalArrowTo.postcomp_iff (G := q ⋙ p)
    ((isoWhiskerRight i R').hom.app M) _).2 h₁
  rwa [Category.assoc] at h₂

/-- A part whose objects are all restrictions has a direct image. -/
theorem _root_.CategoryTheory.ObjectProperty.exists_hasDirectImage [q.IsRightAdjoint]
    (hz : IsEquivalenceOnto z A ⊤) : ∃ R, A.HasDirectImage z q R := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hz.exists_lift (C := 𝟭 Y) fun _ => trivial
  obtain ⟨i, -⟩ := hz.existsUnique_isoWhiskerRight (F := A.ι) (F' := (A.ι ⋙ z) ⋙ E)
    (fun M => M.property) (fun _ => hE _) (isoWhiskerLeft (A.ι ⋙ z) e).symm
  let adj := Adjunction.ofIsRightAdjoint q
  exact ⟨E ⋙ q.leftAdjoint, whiskerLeft A.ι adj.unit ≫
    whiskerRight (isoWhiskerRight i q.leftAdjoint).hom q, fun M =>
      (IsUniversalArrowTo.postcomp_iff _ _).2 (adj.isUniversalArrowTo_unit _)⟩

/-- **The direct image of a part depends on the part only.**  If the category that contains it is
mapped to another one that contains the same part, both give the same direct image. -/
theorem of_comp {T W : Type*} [Category* T] [Category* W] [q.IsRightAdjoint] {p : P ⥤ T}
    [p.IsRightAdjoint] {w : T ⥤ W} {p' : Y ⥤ W} {s : W ⥤ Y} (e : p ⋙ w ≅ z ⋙ p')
    {A' : ObjectProperty T} {C : ObjectProperty W} (hC : C.HasDirectImage s p' (𝟭 Y))
    (hz : IsEquivalenceOnto z A ⊤) (hA : ∀ M, A' M → C (w.obj M))
    (hp : ∀ {M N} (u : M ⟶ p.obj N), A' M → p.IsUniversalArrowTo u →
      A N ∧ p'.IsUniversalArrowTo (w.map u ≫ e.hom.app N))
    (hw : IsEquivalenceOnto (w ⋙ s) A' ⊤) (h : A'.HasDirectImage (w ⋙ s) (q ⋙ p) R) :
    A.HasDirectImage z q R := by
  obtain ⟨R', h'⟩ := exists_hasDirectImage (q := q) hz
  obtain ⟨i⟩ := (comp e hC h' hA hp).unique h hw
  exact h'.of_iso ((leftUnitor R').symm ≪≫ i)

/-- **Objects carried by a section.**  If morphisms out of the objects of `A` are seen on the image
of a section of `q`, then restriction to the section is their direct image. -/
theorem of_section {A : ObjectProperty P} {z : P ⥤ B} (e : q ⋙ z ≅ 𝟭 B)
    (hA : ∀ M, A M → ∀ X, Function.Bijective (z.map : (M ⟶ X) → _)) :
    A.HasDirectImage z q (𝟭 B) := by
  obtain ⟨η, hη, -⟩ := SatakeTheory.MainEquivalence.exists_universal_commonPart (u := 𝟭 B) (a := 𝟭 B)
    (b := q) (q := z) e.symm (G := A.ι) (M := A.ι ⋙ z) (fun M => hA _ M.property)
    (fun _ _ => Function.bijective_id) (Iso.refl _) (N := A.ι ⋙ z) (𝟙 _) fun M X =>
      ⟨fun f g h => by simpa using h, fun f => ⟨f, by simp⟩⟩
  exact ⟨η, hη⟩

/-- **Direct images commute with base change.** -/
theorem nonempty_iso_baseChange {P' Y' B' : Type*} [Category* P'] [Category* Y'] [Category* B']
    {A' : ObjectProperty P'} {z' : P' ⥤ Y'} {q' : B' ⥤ P'} {R' : Y' ⥤ B'}
    (h : A.HasDirectImage z q R) (h' : A'.HasDirectImage z' q' R') (hz : IsEquivalenceOnto z A ⊤)
    {a : P ⥤ P'} {b : B ⥤ B'} {c : Y ⥤ Y'} (i : a ⋙ z' ≅ z ⋙ c) (j : q ⋙ a ≅ b ⋙ q')
    (hA : ∀ M, A M → A' (a.obj M)) (hu : ∀ {M N} (u : M ⟶ q.obj N),
      q.IsUniversalArrowTo u → q'.IsUniversalArrowTo (a.map u ≫ j.hom.app N)) :
    Nonempty (R ⋙ b ≅ c ⋙ R') := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hz.exists_lift (C := 𝟭 Y) fun _ => trivial
  obtain ⟨η, hη⟩ := h.exists_natTrans hE
  obtain ⟨l⟩ := h'.nonempty_iso (M := E ⋙ a) (N := (E ⋙ z ⋙ R) ⋙ b) (fun F => hA _ (hE F))
    (η := whiskerRight η a ≫ whiskerLeft (E ⋙ z ⋙ R) j.hom) fun F => hu _ (hη F)
  exact ⟨isoWhiskerRight e.symm (R ⋙ b) ≪≫ l ≪≫ isoWhiskerLeft E (isoWhiskerRight i R') ≪≫
    isoWhiskerRight e (c ⋙ R')⟩

/-- **The projection formula**: direct images of pullbacks are products with the direct image of the
unit. -/
theorem nonempty_iso_tensorRight [MonoidalCategory P] [MonoidalCategory Y] [MonoidalCategory B]
    [z.Monoidal] [q.Monoidal] (h : A.HasDirectImage z q R) (hz : IsEquivalenceOnto z A ⊤)
    (hA : ∀ N J, A J → A (q.obj N ⊗ J))
    (hq : ∀ {J K} {κ : J ⟶ q.obj K}, q.IsUniversalArrowTo κ → ∀ N,
      q.IsUniversalArrowTo (q.obj N ◁ κ ≫ LaxMonoidal.μ q N K)) :
    Nonempty (q ⋙ z ⋙ R ≅ tensorRight (R.obj (𝟙_ Y))) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := hz.exists_lift (C := 𝟭 Y) fun _ => trivial
  obtain ⟨η, hη⟩ := h.exists_natTrans hE
  let J := E.obj (𝟙_ Y)
  let κ : J ⟶ q.obj (R.obj (𝟙_ Y)) := η.app (𝟙_ Y) ≫ q.map (R.map (e.hom.app (𝟙_ Y)))
  have hκ : q.IsUniversalArrowTo κ := (IsUniversalArrowTo.postcomp_iff _ _).2 (hη _)
  let ζ : q ⋙ tensorRight J ⟶ tensorRight (R.obj (𝟙_ Y)) ⋙ q :=
    whiskerLeft q ((tensoringRight _).map κ) ≫ (Monoidal.commTensorRight q (R.obj (𝟙_ Y))).hom
  obtain ⟨i⟩ := h.nonempty_iso (M := q ⋙ tensorRight J) (fun N => hA N J (hE _)) (η := ζ)
    fun N => hq hκ N
  let a : (q ⋙ tensorRight J) ⋙ z ≅ q ⋙ z :=
    isoWhiskerLeft q ((Monoidal.commTensorRight z J).symm ≪≫
      isoWhiskerLeft z ((tensoringRight _).mapIso (e.app (𝟙_ Y)) ≪≫ rightUnitorNatIso _))
  exact ⟨isoWhiskerRight a.symm R ≪≫ i.symm⟩

/-- **The direct image of a part from that of all objects**, by an extension of the objects on the
part. -/
theorem of_extension {F : P ⥤ B} (hF : (⊤ : ObjectProperty P).HasDirectImage (𝟭 P) q F)
    (hz : IsEquivalenceOnto z A ⊤) {W : Y ⥤ P} (hW : ∀ M, A (W.obj M)) (e : W ⋙ z ≅ 𝟭 Y)
    (i : W ⋙ F ≅ R) : A.HasDirectImage z q R := by
  obtain ⟨η, hη⟩ := hF.exists_natTrans (M := A.ι) fun _ => trivial
  obtain ⟨j, -⟩ := hz.existsUnique_isoWhiskerRight (F := A.ι) (F' := (A.ι ⋙ z) ⋙ W)
    (fun M => M.property) (fun _ => hW _) (isoWhiskerLeft (A.ι ⋙ z) e).symm
  let l : A.ι ⋙ 𝟭 P ⋙ F ≅ A.ι ⋙ z ⋙ R :=
    isoWhiskerRight j F ≪≫ isoWhiskerLeft (A.ι ⋙ z) i
  exact ⟨η ≫ whiskerRight l.hom q, fun M => (IsUniversalArrowTo.postcomp_iff _ _).2 (hη M)⟩

end HasDirectImage

end CategoryTheory.ObjectProperty
