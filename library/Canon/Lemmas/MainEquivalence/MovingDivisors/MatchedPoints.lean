import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.ModificationPairs

/-!
# Matching points of bundles

Let the restrictions of two bundles to a part of the product of a curve with an affine scheme have
an arrow between them. Points of the bundles match if the arrow takes one to the other where they
lie over the part. So a modification of a bundle can come from such an arrow.

## Main definitions

* `MainEquivalence.PartialBundle.Matches`: points that match.
* `MainEquivalence.PartialBundle.MatchesModification`: modifications with bundles that match.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence.PartialBundle

/-- A point on one side of a square. -/
theorem comp_eq_of_square {C : Type*} [Category* C] {T W A A' B D D' : C} {b : B ⟶ A} {r : A ⟶ A'}
    {a' : A' ⟶ D'} {a : A ⟶ D} {m : D ⟶ D'} (h : r ≫ a' = a ≫ m) {z : T ⟶ B} {w : T ⟶ W}
    {x : W ⟶ D} (h' : z ≫ b ≫ a = w ≫ x) : z ≫ (b ≫ r) ≫ a' = w ≫ x ≫ m := by
  rw [Category.assoc, h, ← Category.assoc w, ← h']
  simp only [Category.assoc]

/-- Points on one side of two squares. -/
private theorem comp_eq_of_squares {C : Type*} [Category* C] {T A A₁ A₂ B B₁ B₂ D E : C}
    {b : B ⟶ A} {s : A ⟶ A₁} {s' : A₁ ⟶ A₂} {d : A₂ ⟶ D} {d' : A ⟶ D} {t : B ⟶ B₁} {t' : B₁ ⟶ B₂}
    {e : B₂ ⟶ E} {e' : B ⟶ E} {c : B₁ ⟶ A₁} {b' : B₂ ⟶ A₂} (h₁ : s ≫ s' ≫ d = d')
    (h₂ : t ≫ t' ≫ e = e')
    (h₃ : b ≫ s = t ≫ c) (h₄ : c ≫ s' = t' ≫ b') (y : T ⟶ B) {z : T ⟶ E} {w : T ⟶ D}
    (h : ∀ y' : T ⟶ B₂, y' ≫ e = z → y' ≫ b' ≫ d = w) (hy : y ≫ e' = z) : y ≫ b ≫ d' = w := by
  subst h₁ h₂
  rw [reassoc_of% h₃, reassoc_of% h₄]
  simpa using h (y ≫ t ≫ t') (by simpa using hy)

/-- A point on one side of an isomorphism onto a part. -/
theorem comp_eq_of_mono_section {C : Type*} [Category* C] {T W A B D E : C} {r : W ⟶ A} {m : A ⟶ B}
    {n : B ⟶ A} {a : A ⟶ D} {b : B ⟶ E} [Mono b] {d : W ⟶ D} {e : W ⟶ E} (h : m ≫ n = 𝟙 A)
    (hd : r ≫ a = d) (he : e = r ≫ m ≫ b) {z : T ⟶ B} {w : T ⟶ W} (hz : z ≫ b = w ≫ e) :
    z ≫ n ≫ a = w ≫ d := by
  obtain rfl : z = w ≫ r ≫ m := (cancel_mono b).1 (by simp only [hz, he, Category.assoc])
  simp only [Category.assoc, reassoc_of% h, hd]

/-- A composite of three maps of torsors. -/
theorem comp_compOver_hom {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y₁ Y₂ Y₃ Y₄ : Over B}
    {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂} {P₃ : SchemeTorsor G Y₃}
    {P₄ : SchemeTorsor G Y₄} {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃} {h : Y₃ ⟶ Y₄} {d : Y₁ ⟶ Y₄}
    (s : MapOver f P₁ P₂) (t : MapOver g P₂ P₃) (r : MapOver h P₃ P₄) (w : (f ≫ g) ≫ h = d) :
    s.hom ≫ t.hom ≫ r.hom = ((s.comp t).compOver r w).hom :=
  (Category.assoc _ _ _).symm

section General

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U X G : Over (Spec k)} [GrpObj G]
  {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {P Q P' Q' : BunPoint X G}
  {f : S ⟶ P.algebra} {g : S ⟶ Q.algebra} {f' : S ⟶ P'.algebra} {g' : S ⟶ Q'.algebra}
  {W : Over (Spec k)}

variable (v P f) in
/-- The restriction of a bundle maps to the bundle. -/
def restrictionFst : (restriction (p := p) v P f).torsor.tot ⟶ P.torsor.tot :=
  P.torsor.pullbackFst _

variable (v) in
theorem restrictionMap_restrictionFst (m : P ⟶ P') (h : f ≫ m.map = f') :
    (restrictionMap (p := p) v m h).torsor.hom ≫ restrictionFst v P f =
      restrictionFst v P' f' ≫ m.torsor.hom :=
  comp_eq_comp_of_heq (restrictionMap_hom_fst v m h) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

variable (v P f) in
theorem isPullback_restrictionFst : IsPullback (restrictionFst (p := p) v P f)
    (restriction (p := p) v P f).torsor.proj P.torsor.proj (familyPullbackToCurve v f) :=
  P.torsor.isPullback_pullbackFst _

/-- An arrow of bundles takes one point to another, along maps of their spaces. -/
def TakesTo {A B : PartialBundle p G} (β : A ⟶ B) {E F : Over (Spec k)} (r : A.torsor.tot ⟶ E)
    (s : B.torsor.tot ⟶ F) (x : W ⟶ E) (y : W ⟶ F) : Prop :=
  ∀ ⦃T : Over (Spec k)⦄ (w : T ⟶ W) (z : T ⟶ B.torsor.tot), z ≫ s = w ≫ y →
    z ≫ β.torsor.hom ≫ r = w ≫ x

/-- Points of two bundles *match* if an arrow between the restrictions of the bundles to a part
takes one to the other where they lie over the part. -/
def Matches (β : restriction (p := p) v P f ⟶ restriction v Q g) (x : W ⟶ P.torsor.tot)
    (y : W ⟶ Q.torsor.tot) : Prop :=
  TakesTo β (restrictionFst v P f) (restrictionFst v Q g) x y

variable {β : restriction (p := p) v P f ⟶ restriction v Q g} {x : W ⟶ P.torsor.tot}
  {y : W ⟶ Q.torsor.tot}

theorem Matches.comp (h : Matches β x y) {W' : Over (Spec k)} (w : W' ⟶ W) :
    Matches β (w ≫ x) (w ≫ y) := fun _ w' z hz =>
  (h (w' ≫ w) z (hz.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)

/-- An arrow from a restriction of a bundle with a map to the first one. -/
theorem Matches.comp_left (h : Matches β x y) (μ : P' ⟶ P) (hf : f' ≫ μ.map = f) :
    Matches (restrictionMap v μ hf ≫ β) (x ≫ μ.torsor.hom) y := fun _ w z hz =>
  (congrArg (fun m => z ≫ m ≫ restrictionFst v P' f') (comp_torsor_hom _ _)).trans
    (comp_eq_of_square (restrictionMap_restrictionFst (p := p) v μ hf) (h w z hz))

/-- The base of a point that matches another one. -/
theorem comp_restrictionFst_proj {T : Over (Spec k)}
    (z : T ⟶ (restriction (p := p) v Q g).torsor.tot) :
    (z ≫ β.torsor.hom ≫ restrictionFst v P f) ≫ P.torsor.proj =
      (z ≫ restrictionFst v Q g) ≫ Q.torsor.proj ≫ X ◁ (algSpec k).map β.map.op := by
  have h₁ := (isPullback_restrictionFst (p := p) v P f).w
  have h₂ := (isPullback_restrictionFst (p := p) v Q g).w
  have h₃ := β.torsor.isPullback.w
  have h₄ := familyPullbackMap_toCurve (p := p) v β.map β.base_map
  have h₅ : familyPullbackMap p β.map β.base_map ≫ familyPullbackToCurve v f =
      familyPullbackToCurve v g ≫ X ◁ (algSpec k).map β.map.op :=
    comp_eq_comp_of_heq h₄ rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% h₃, h₅, Category.assoc, reassoc_of% h₂]

/-- An arrow between bundles with maps to the given ones. -/
theorem Matches.of_comp_eq {β' : restriction (p := p) v P' f' ⟶ restriction v Q' g'} {μ : P ⟶ P'}
    {ν : Q ⟶ Q'} {x : W ⟶ P'.torsor.tot} {y : W ⟶ Q'.torsor.tot}
    (h : Matches β (x ≫ μ.torsor.hom) (y ≫ ν.torsor.hom)) (hf : f ≫ μ.map = f')
    (hg : g ≫ ν.map = g') (hβ : restrictionMap v μ hf ≫ β' = β ≫ restrictionMap v ν hg)
    (hxy : x ≫ P'.torsor.proj = y ≫ Q'.torsor.proj ≫ X ◁ (algSpec k).map β'.map.op) :
    Matches β' x y := fun _ w z hz => by
  have h₁ := restrictionMap_restrictionFst (p := p) v μ hf
  have h₂ := restrictionMap_restrictionFst (p := p) v ν hg
  have h₃ : β'.torsor.hom ≫ (restrictionMap (p := p) v μ hf).torsor.hom =
      (restrictionMap (p := p) v ν hg).torsor.hom ≫ β.torsor.hom :=
    congrArg (fun m => m.torsor.hom) hβ
  have h₄ := h w (z ≫ (restrictionMap (p := p) v ν hg).torsor.hom) (by
    rw [Category.assoc, h₂, reassoc_of% hz])
  refine μ.torsor.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← h₁, reassoc_of% h₃, Category.assoc, ← h₄, Category.assoc]
  · rw [comp_restrictionFst_proj, hz, Category.assoc, Category.assoc, hxy]

/-- Points that match the same one are equal if they lie over the part. -/
theorem Matches.eq_of_comp_toCurve {y' : W ⟶ Q.torsor.tot} (h : Matches β x y) (h' : Matches β x y')
    {t : W ⟶ familyPullback p g} (hy : y ≫ Q.torsor.proj = t ≫ familyPullbackToCurve v g)
    (hy' : y' ≫ Q.torsor.proj = t ≫ familyPullbackToCurve v g) : y = y' := by
  let c := isPullback_restrictionFst (p := p) v Q g
  have h₁ := h (𝟙 _) (c.lift y t hy) ((c.lift_fst _ _ _).trans (Category.id_comp _).symm)
  have h₂ := h' (𝟙 _) (c.lift y' t hy') ((c.lift_fst _ _ _).trans (Category.id_comp _).symm)
  have h₃ := (c.lift_snd _ _ hy).trans (c.lift_snd _ _ hy').symm
  have h₄ : c.lift y t hy = c.lift y' t hy' := by
    refine β.torsor.isPullback.hom_ext ((isPullback_restrictionFst (p := p) v P f).hom_ext ?_ ?_) h₃
    · rw [Category.assoc, Category.assoc, h₁, h₂]
    · rw [Category.assoc, Category.assoc, β.torsor.isPullback.w, reassoc_of% h₃]
  exact (c.lift_fst _ _ hy).symm.trans ((congrArg (· ≫ _) h₄).trans (c.lift_fst _ _ hy'))

section Extend

variable {R : CommAlgCat.{u} k} {i : S ⟶ R} {U' : Over (Spec k)} {p' : U' ⟶ (algSpec k).obj (op R)}
  {q : U' ⟶ U} (hq : IsPullback q p' p ((algSpec k).map i.op)) {f₁ : R ⟶ P.algebra}
  {g₁ : R ⟶ Q.algebra}

/-- A bundle on the inverse image of a part, as one on the part, maps to it. -/
def extendFst (A : PartialBundle p' G) : (A.extend hq).torsor.tot ⟶ A.torsor.tot :=
  A.torsor.pullbackFst (familyPullbackLift hq A.base)

theorem extendRestriction_extendFst (hf : i ≫ f₁ = f) : (extendRestriction hq v P hf).torsor.hom ≫
    extendFst hq (restriction (q ≫ v) P f₁) ≫ restrictionFst (q ≫ v) P f₁ = restrictionFst v P f :=
  comp_eq_of_heq (toBaseExtension_hom_fst hq v P.torsor hf) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl

theorem extendMap_extendFst {A B : PartialBundle p' G} (m : A ⟶ B) :
    (extendMap hq m).torsor.hom ≫ extendFst hq A = extendFst hq B ≫ m.torsor.hom :=
  comp_eq_comp_of_heq (extendTorsor_hom_fst hq m) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- An arrow on the inverse image of a part over an extension of the parameters. -/
theorem Matches.extend {β' : restriction (p := p') (q ≫ v) P f₁ ⟶ restriction (q ≫ v) Q g₁}
    (h : Matches β' x y) (hf : i ≫ f₁ = f) (hg : i ≫ g₁ = g)
    (hβ : extendRestriction hq v P hf ≫ β = extendMap hq β' ≫ extendRestriction hq v Q hg) :
    Matches β x y := fun _ w z hz =>
  comp_eq_of_squares (extendRestriction_extendFst (v := v) hq hf)
    (extendRestriction_extendFst (v := v) hq hg)
    ((comp_torsor_hom _ _).symm.trans ((congrArg (fun m => m.torsor.hom) hβ).trans
      (comp_torsor_hom _ _))) (extendMap_extendFst hq β') z (fun z' hz' => h w z' hz') hz

end Extend

/-- The map of restrictions of the bundles of a pair off the points matches the arrow of the
pair. -/
theorem matches_offMapOfPart [IsSeparated X.hom] {I : Type u} [Fintype I]
    {x : I → ((algSpec k).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
    (hc : c ≫ lift v p = graphsComplementι x) [IsIso c]
    {m : restriction (p := p) v Q g ⟶ restriction v P f} (hm : β ≫ m = 𝟙 _) :
    Matches β (P.torsor.pullbackFst _) (offMapOfPart c hc m).hom := fun _ w z hz => by
  have := isIso_offToPart c hc g
  have : Mono (familyPullbackToCurve (p := p) v g) :=
    (IsIso.eq_inv_comp _).2 (offToPart_toCurve c hc g) ▸ mono_comp _ _
  have := (isPullback_restrictionFst (p := p) v Q g).mono_fst_of_mono
  have h : m.torsor.hom ≫ β.torsor.hom = 𝟙 _ :=
    (comp_torsor_hom β m).symm.trans (congrArg (fun z => z.torsor.hom) hm)
  exact comp_eq_of_mono_section (b := restrictionFst v Q g) h
    ((MapOver.restrict_hom_fst (MapOver.idMap P.torsor rfl) (offToPart c hc f)
      ((offToPart_toCurve c hc _).trans (Category.comp_id _).symm)).trans (Category.comp_id _))
    (.symm (comp_comp_eq_of_heq (comp_compOver_hom _ m.torsor (.ofPullback Q.torsor _) _)
      rfl rfl rfl rfl .rfl .rfl .rfl .rfl))
    (comp_eq_comp_of_heq hz rfl rfl rfl rfl .rfl .rfl .rfl .rfl)

variable [IsSeparated X.hom] {I : Type u} [Fintype I]

/-- The bundles of a modification match an arrow. -/
def MatchesModification (β : restriction (p := p) v P f ⟶ restriction v Q g) {C : HeckePoint X G I}
    (a : P ⟶ (heckeSource X G I).obj C) (b : Q ⟶ (heckeModified X G I).obj C) : Prop :=
  Matches β (C.source.pullbackFst (graphsComplementι C.points) ≫ a.torsor.hom)
    (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ b.torsor.hom)

variable {C C' : HeckePoint X G I}
  {a : P ⟶ (heckeSource X G I).obj C} {b : Q ⟶ (heckeModified X G I).obj C}

/-- Maps of modifications. -/
theorem MatchesModification.comp (h : MatchesModification β a b) (η : C ⟶ C') :
    MatchesModification β (a ≫ (heckeSource X G I).map η) (b ≫ (heckeModified X G I).map η) := by
  let r := ((HeckePoint.Hom.source η).restrict _ (graphsComplementMap_ι _ _ _
    (HeckePoint.Hom.points_eq η))).hom
  have h₁ : r ≫ C.source.pullbackFst (graphsComplementι C.points) =
      C'.source.pullbackFst (graphsComplementι C'.points) ≫ (HeckePoint.Hom.source η).hom :=
    MapOver.restrict_hom_fst _ _ _
  have h₂ := HeckePoint.Hom.modification_comm η
  have h₃ := Matches.comp h r
  rw [← Category.assoc r, h₁, ← Category.assoc C.modification.hom.hom, ← Category.assoc r, ← h₂,
    Category.assoc, Category.assoc, Category.assoc] at h₃
  exact h₃

/-- An arrow from a restriction of a bundle with a map to the first one. -/
theorem MatchesModification.comp_left (h : MatchesModification β a b) (μ : P' ⟶ P)
    (hf : f' ≫ μ.map = f) : MatchesModification (restrictionMap v μ hf ≫ β) (μ ≫ a) b := by
  have h₁ := Matches.comp_left h μ hf
  rw [Category.assoc] at h₁
  exact h₁

/-- The base of a modification. -/
theorem source_proj_eq {C : HeckePoint X G I} {a : P ⟶ (heckeSource X G I).obj C}
    {b : Q ⟶ (heckeModified X G I).obj C} {i : P.algebra ⟶ Q.algebra} (h : a.map = i ≫ b.map) :
    (C.source.pullbackFst (graphsComplementι C.points) ≫ a.torsor.hom) ≫ P.torsor.proj =
      (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) ≫ b.torsor.hom) ≫
        Q.torsor.proj ≫ X ◁ (algSpec k).map i.op := by
  have h₁ : X ◁ (algSpec k).map a.map.op = (X ◁ (algSpec k).map b.map.op) ≫
      X ◁ (algSpec k).map i.op := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, h]
  have h₂ : a.torsor.hom ≫ P.torsor.proj = C.source.proj ≫ X ◁ (algSpec k).map a.map.op :=
    a.torsor.isPullback.w
  have h₃ : b.torsor.hom ≫ Q.torsor.proj = C.target.proj ≫ X ◁ (algSpec k).map b.map.op :=
    b.torsor.isPullback.w
  rw [Category.assoc, h₂, h₁, Category.assoc, Category.assoc, reassoc_of% h₃,
    SchemeTorsor.pullbackFst_proj_assoc, SchemeTorsor.pullbackFst_proj_assoc,
    SchemeTorsor.Hom.hom_proj_assoc]

/-- An arrow between bundles with maps to the given ones. -/
theorem MatchesModification.of_comp_eq {β' : restriction (p := p) v P' f' ⟶ restriction v Q' g'}
    {a : P' ⟶ (heckeSource X G I).obj C} {b : Q' ⟶ (heckeModified X G I).obj C} {μ : P ⟶ P'}
    {ν : Q ⟶ Q'} (h : MatchesModification β (μ ≫ a) (ν ≫ b)) (hf : f ≫ μ.map = f')
    (hg : g ≫ ν.map = g') (hβ : restrictionMap v μ hf ≫ β' = β ≫ restrictionMap v ν hg)
    (hab : a.map = β'.map ≫ b.map) : MatchesModification β' a b :=
  Matches.of_comp_eq (μ := μ) (ν := ν) (by
    have h₁ : MatchesModification β (μ ≫ a) (ν ≫ b) := h
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact h₁) hf hg hβ (source_proj_eq hab)

/-- **The modification of a pair** of bundles that agree on the part. -/
theorem matchesModification_heckePointOfPart {x : I → ((algSpec k).obj (op S) ⟶ X)}
    (c : graphsComplement x ⟶ U) (hc : c ≫ lift v p = graphsComplementι x) [IsIso c]
    {m : restriction (p := p) v Q g ⟶ restriction v P f} (hm : β ≫ m = 𝟙 _) :
    MatchesModification (C := heckePointOfPart c hc m) β (𝟙 P) (toModified c hc m) := by
  have h := matches_offMapOfPart c hc hm
  rw [← heckePointOfPart_modification] at h
  exact (congrArg (fun x => Matches β x _) (Category.comp_id (P.torsor.pullbackFst _))).mpr h

end General

end MainEquivalence.PartialBundle

end
