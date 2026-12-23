import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.AlgebraicGeometry.SubalgebraBaseChange
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Maps of torsors over an algebra come from subalgebras of finite type

Let `Y` be quasi-compact and quasi-separated over the spectrum of a subalgebra `S₀` of `A` of finite
type. A map between the inverse images over `A` of two torsors on `Y` comes from a larger subalgebra
of finite type.

## Main result

* `AlgebraicGeometry.SchemeTorsor.exists_subalgebra_mapOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite ReducedPoints

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

/-- The map to the spectrum of a subalgebra of finite type. -/
abbrev subalgebraMap (S : FGSubalgebra A) : (algSpec (CommRingCat.of k)).obj (op A) ⟶
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S.1)) :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S.1.val).op

/-- The map of spectra of an inclusion of subalgebras. -/
abbrev inclusionMap {S T : FGSubalgebra A} (h : S ≤ T) :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k T.1)) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S.1)) :=
  (algSpec (CommRingCat.of k)).map ((diagram A).map (homOfLE h)).op

theorem subalgebraMap_comp {S T : FGSubalgebra A} (h : S ≤ T) :
    subalgebraMap T ≫ inclusionMap h = subalgebraMap S :=
  ((algSpec (CommRingCat.of k)).map_comp _ _).symm

theorem inclusionMap_comp {S T T' : FGSubalgebra A} (h : S ≤ T) (h' : T ≤ T') :
    inclusionMap h' ≫ inclusionMap h = inclusionMap (h.trans h') :=
  ((algSpec (CommRingCat.of k)).map_comp _ _).symm

section Maps

variable {S₀ : FGSubalgebra A} {Z Z' Q B : Over (Spec (CommRingCat.of k))} [CompactSpace Z.left]
  {π : Z ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S₀.1))} {u : Z' ⟶ Z}
  {v : Z' ⟶ (algSpec (CommRingCat.of k)).obj (op A)} (h : IsPullback u v π (subalgebraMap S₀))
  {f : Q ⟶ B}

include h

/-- Maps out of a base change to an algebra come from a subalgebra of finite type. -/
theorem exists_subalgebra_overHom [QuasiSeparatedSpace Z.left] [LocallyOfFinitePresentation f.left]
    {g : Z ⟶ B} {a : Z' ⟶ Q} (ha : a ≫ f = u ≫ g) :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), ∀ {W : Over (Spec (CommRingCat.of k))} {w : W ⟶ Z}
      {π' : W ⟶ _} (_ : IsPullback w π' π (inclusionMap hT)), ∃ b : W ⟶ Q, b ≫ f = w ≫ g ∧
        ∀ r : Z' ⟶ W, r ≫ w = u → r ≫ π' = v ≫ subalgebraMap T → r ≫ b = a := by
  have h' : IsPullback u.left v.left π.left (Scheme.valSpec S₀) := h.map (Over.forget _)
  obtain ⟨T, hT, hb⟩ := Scheme.exists_subalgebra_hom h' a.left (congrArg Over.Hom.left ha)
  refine ⟨T, hT, fun {W w π'} hW => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hb (hW.map (Over.forget _))
  have hb₀ : b ≫ Q.hom = W.hom := by
    rw [← Over.w f, ← Over.w w, ← Over.w g]
    exact congrArg (· ≫ B.hom) hb
  exact ⟨Over.homMk b hb₀, Over.OverMorphism.ext hb, fun r hr hr' => Over.OverMorphism.ext
    (hb' r.left (congrArg Over.Hom.left hr) (congrArg Over.Hom.left hr'))⟩

/-- Maps that agree on the base change to an algebra agree on one to a subalgebra of finite type. -/
theorem exists_subalgebra_overHom_eq [LocallyOfFiniteType f.left] {a a' : Z ⟶ Q}
    (ha : a ≫ f = a' ≫ f) (e : u ≫ a = u ≫ a') :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), ∀ {W : Over (Spec (CommRingCat.of k))} {w : W ⟶ Z}
      {π' : W ⟶ _} (_ : IsPullback w π' π (inclusionMap hT)), w ≫ a = w ≫ a' := by
  have h' : IsPullback u.left v.left π.left (Scheme.valSpec S₀) := h.map (Over.forget _)
  obtain ⟨T, hT, hb⟩ := Scheme.exists_subalgebra_hom_eq (f := f.left) h' a.left a'.left
    (congrArg Over.Hom.left ha) rfl (congrArg Over.Hom.left e)
  exact ⟨T, hT, fun hW => Over.OverMorphism.ext (hb (hW.map (Over.forget _)))⟩

end Maps

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom] {S₀ : FGSubalgebra A}
  {Y YA : Over (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors for an affine group on a quasi-compact and quasi-separated base are so. -/
theorem compactSpace_tot [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    (P : SchemeTorsor G Y) : CompactSpace P.tot.left ∧ QuasiSeparatedSpace P.tot.left ∧
      CompactSpace (P.tot ⊗ G).left := by
  have h₁ : IsAffineHom P.proj.left := P.isAffineHom_proj
  have : CompactSpace P.tot.left := QuasiCompact.compactSpace_of_compactSpace P.proj.left
  have : QuasiSeparatedSpace P.tot.left := quasiSeparatedSpace_of_quasiSeparated P.proj.left
  have h₂ : IsAffineHom (fst P.tot G).left :=
    MorphismProperty.pullback_fst (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
      ‹IsAffineHom G.hom›
  exact ⟨inferInstance, inferInstance,
    QuasiCompact.compactSpace_of_compactSpace (fst P.tot G).left⟩

variable [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
  {π : Y ⟶ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S₀.1))} {u : YA ⟶ Y}
  {v : YA ⟶ (algSpec (CommRingCat.of k)).obj (op A)} {P Q : SchemeTorsor G Y}
  {X : SchemeTorsor G YA}

/-- **Maps of torsors over an algebra come from a subalgebra of finite type.** -/
theorem exists_subalgebra_mapOver (h : IsPullback u v π (subalgebraMap S₀)) (a : MapOver u X P)
    (b : MapOver u X Q) :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), ∀ {W : Over (Spec (CommRingCat.of k))} {w : W ⟶ Y}
      {π' : W ⟶ _} (_ : IsPullback w π' π (inclusionMap hT)) {R : SchemeTorsor G W}
      (c : MapOver w R P), ∃ d : MapOver w R Q, ∀ {r : YA ⟶ W} (t : MapOver r X R),
        t.hom ≫ c.hom = a.hom → r ≫ π' = v ≫ subalgebraMap T → t.hom ≫ d.hom = b.hom := by
  obtain ⟨_, _, -⟩ := compactSpace_tot P
  have : LocallyOfFinitePresentation Q.proj.left := Q.locallyOfFinitePresentation
  obtain ⟨T₁, hT₁, hb⟩ := exists_subalgebra_overHom (f := Q.proj) (g := P.proj)
    (a.isPullback.paste_vert h) (b.isPullback.w.trans a.isPullback.w.symm)
  -- the map, over `T₁`
  let q := pullback.fst π (inclusionMap hT₁)
  let c₁ : MapOver q (P.pullback q) P := .ofPullback P q
  obtain ⟨b₁, hb₁, hb₁'⟩ := hb (c₁.isPullback.paste_vert (IsPullback.of_hasPullback π _))
  let r₁ : YA ⟶ Limits.pullback π (inclusionMap hT₁) := pullback.lift u (v ≫ subalgebraMap T₁)
    (by rw [Category.assoc, subalgebraMap_comp, h.w])
  have hr₁ : r₁ ≫ q = u := pullback.lift_fst _ _ _
  have hr₁' : r₁ ≫ pullback.snd _ _ = v ≫ subalgebraMap T₁ := pullback.lift_snd _ _ _
  let t₁ := c₁.lift a r₁ hr₁
  have ht₁ : t₁.hom ≫ b₁ = b.hom := hb₁' _ (MapOver.lift_hom_fst _ _ _ _) (by
    rw [reassoc_of% t₁.isPullback.w, hr₁', Category.assoc])
  -- it respects the actions over a larger subalgebra
  have hq : IsAffineHom q.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback π (inclusionMap hT₁)).map (Over.forget _)).flip
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : CompactSpace (Limits.pullback π (inclusionMap hT₁)).left :=
    QuasiCompact.compactSpace_of_compactSpace q.left
  have : QuasiSeparatedSpace (Limits.pullback π (inclusionMap hT₁)).left :=
    quasiSeparatedSpace_of_quasiSeparated q.left
  obtain ⟨-, -, _⟩ := compactSpace_tot (P.pullback q)
  have hr : IsPullback r₁ v (pullback.snd π (inclusionMap hT₁)) (subalgebraMap T₁) :=
    .of_right (by rwa [hr₁, subalgebraMap_comp]) hr₁' (IsPullback.of_hasPullback _ _)
  have e₁ := c₁.isPullback.w
  have e₂ := t₁.act_hom
  have e₃ := b.act_hom
  obtain ⟨T₂, hT₂, he⟩ := exists_subalgebra_overHom_eq (f := Q.proj)
    ((isPullback_map_fst t₁.hom G).paste_vert (t₁.isPullback.paste_vert hr))
    (a := (P.pullback q).act ≫ b₁) (a' := lift (fst _ _ ≫ b₁) (snd _ _) ≫ Q.act)
    (by
      rw [Category.assoc, hb₁, Category.assoc, Q.act_proj, lift_fst_assoc, Category.assoc, hb₁, e₁,
        reassoc_of% (P.pullback q).act_proj])
    (by
      rw [← reassoc_of% e₂, ht₁, e₃, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, ht₁])
  refine ⟨T₂, hT₁.trans hT₂, fun {W w π'} hW R c => ?_⟩
  let g : W ⟶ Limits.pullback π (inclusionMap hT₁) := pullback.lift w (π' ≫ inclusionMap hT₂)
    (by rw [Category.assoc, inclusionMap_comp, hW.w])
  have hg : g ≫ q = w := pullback.lift_fst _ _ _
  have hg' : g ≫ pullback.snd _ _ = π' ≫ inclusionMap hT₂ := pullback.lift_snd _ _ _
  have hgW : IsPullback g π' (pullback.snd π (inclusionMap hT₁)) (inclusionMap hT₂) :=
    .of_right (by rwa [hg, inclusionMap_comp]) hg' (IsPullback.of_hasPullback _ _)
  let c₂ := c₁.lift c g hg
  have hc₂ : c₂.hom ≫ c₁.hom = c.hom := MapOver.lift_hom_fst _ _ _ _
  have hd := he ((isPullback_map_fst c₂.hom G).paste_vert (c₂.isPullback.paste_vert hgW))
  have hd₁ : (c₂.hom ≫ b₁) ≫ Q.proj = R.proj ≫ w := by
    rw [Category.assoc, hb₁, reassoc_of% hc₂, c.isPullback.w]
  have hd₂ : R.act ≫ c₂.hom ≫ b₁ = lift (fst _ _ ≫ c₂.hom ≫ b₁) (snd _ _) ≫ Q.act := by
    rw [reassoc_of% c₂.act_hom, hd, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
  refine ⟨⟨c₂.hom ≫ b₁, isPullback_of_equivariant _ hd₁ hd₂, hd₂⟩, fun {r} t ht hr' => ?_⟩
  refine (Category.assoc _ _ _).symm.trans (hb₁' _ ((Category.assoc _ _ _).trans
    ((congrArg (t.hom ≫ ·) hc₂).trans ht)) ?_)
  rw [Category.assoc, reassoc_of% c₂.isPullback.w, hg', reassoc_of% t.isPullback.w,
    reassoc_of% hr', subalgebraMap_comp, Category.assoc]

end AlgebraicGeometry.SchemeTorsor

end
