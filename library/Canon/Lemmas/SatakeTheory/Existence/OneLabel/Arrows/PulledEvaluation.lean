import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.MappedTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionArrows

/-!
# Evaluations on faces

Let the points of a space over the operations of a part of a diagram come from those of a second
space along a map.  Then an evaluation on the first space, at the places of the part, is the
pullback of an evaluation on the second one, up to an isomorphism that keeps the projections, and
these isomorphisms compose.

## Main definitions and results

* `SatakeTheory.PlacedPoints.IsFace`: the maps of spaces.
* `SatakeTheory.PlacedPoints.Evaluation.IsRestriction`: isomorphisms that keep the projections.
* `SatakeTheory.PlacedPoints.Evaluation.existsUnique_isRestriction`: there is one.
* `SatakeTheory.PlacedPoints.Evaluation.IsRestriction.hom_app_comp`: they compose.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {J J' J'' O : Type w} [Category.{0} J] [Category.{0} J'] [Category.{0} J'']
  [Category.{0} O] {D : J ⥤ O} (q : J' ⥤ J) (q' : J'' ⥤ J')

/-- Objects over values of a part of a diagram are objects over values of the diagram. -/
def Placed.along {𝒳 : Type u₁} [Category.{v₁} 𝒳] (D : J ⥤ O) (P : 𝒳 ⥤ O) :
    Placed (q ⋙ D) P ⥤ Placed D P where
  obj x := ⟨q.obj x.place, x.obj, x.obj_eq⟩
  map f := ⟨q.map f.place, f.hom, f.isHomLift⟩
  map_id _ := Placed.Hom.ext (q.map_id _) rfl
  map_comp f g := Placed.Hom.ext (q.map_comp f.place g.place) rfl

variable {π : O ⥤ FinPtd.{w}} {B E W K K' K'' : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B} {a'' : K'' ⟶ B}

namespace PlacedPoints

/-- Objects over the diagram are sections over its objects. -/
theorem bijective_ofSection : Function.Bijective
    fun t : (σ : ComposableArrows J 0) × {s : partPoints ω (σ ⋙ D) ⟶ E //
      IsCorrespondenceSection ω β p (σ ⋙ D) s} => ofSection t.1 t.2.2 := by
  refine ⟨fun t t' h => ?_, fun x => ?_⟩
  · have h' := (vertex_ofSection t.1 t.2.2).symm.trans
      ((congrArg vertex h).trans (vertex_ofSection t'.1 t'.2.2))
    obtain ⟨σ, s⟩ := t
    obtain ⟨σ', s'⟩ := t'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Subtype.mk.inj h')
    obtain rfl : σ = σ' := h₂
    obtain rfl : s = s' := eq_of_heq (Sigma.mk.inj h₁).2
    rfl
  · obtain ⟨σ, s, hs, h⟩ := exists_simplexOf_eq (vertex x)
    exact ⟨⟨σ, s, hs⟩, vertex_injective ((vertex_ofSection σ hs).trans h)⟩

variable (H : PlacedPoints D ω β a) (H' : PlacedPoints (q ⋙ D) ω β a')
  (H'' : PlacedPoints (q' ⋙ q ⋙ D) ω β a'')

/-- A map of spaces from which the points over the operations of a part of a diagram come. -/
structure IsFace (f : K ⟶ K') : Prop where
  base : f ≫ a' = a
  points : K ◁ nerveMap (Operation.along q (D ⋙ π)) ≫ H.points = f ▷ _ ≫ H'.points

variable {H H' H''} {f : K ⟶ K'} {f' : K' ⟶ K''}

/-- These maps compose. -/
theorem IsFace.comp (h : IsFace q H H' f) (h' : IsFace q' H' H'' f') :
    IsFace (q' ⋙ q) H H'' (f ≫ f') where
  base := by rw [Category.assoc, h'.base, h.base]
  points := by
    have e : K ◁ nerveMap (Operation.along (q' ⋙ q) (D ⋙ π)) =
        K ◁ nerveMap (Operation.along q' (q ⋙ D ⋙ π)) ≫ K ◁ nerveMap (Operation.along q (D ⋙ π)) :=
      MonoidalCategory.whiskerLeft_comp K (nerveMap (Operation.along q' (q ⋙ D ⋙ π)))
        (nerveMap (Operation.along q (D ⋙ π)))
    rw [e, Category.assoc, h.points]
    exact (whisker_exchange_assoc ..).trans ((congrArg (f ▷ _ ≫ ·) h'.points).trans
      (MonoidalCategory.comp_whiskerRight_assoc ..).symm)

variable [Quasicategory B] {hq : IsCoCartesianFamily p}

/-- The values on the first space are pullbacks of those on the second. -/
theorem IsFace.values_eq (h : IsFace q H H' f) {n : ℕ} {σ : ComposableArrows J' n}
    {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E} (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s) :
    SubOperation.along q (D ⋙ π) σ ⋙ (H.values hq (σ := σ ⋙ q) hs).functor =
      (H'.values hq hs).functor ⋙ sectionsFunctor p f h.base := by
  have e : K ◁ nerveMap (SubOperation.along q (D ⋙ π) σ) ≫
      K ◁ nerveMap (SubOperation.toOperation (σ ⋙ q)) =
        K ◁ nerveMap (SubOperation.toOperation σ) ≫ K ◁ nerveMap (Operation.along q (D ⋙ π)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  have hω : (K ◁ nerveMap (SubOperation.along q (D ⋙ π) σ) ≫ H.path (σ ⋙ q)) ≫ ω =
      snd _ _ ≫ nerveMap (SubOperation.along (q ⋙ D) π σ) ≫
        nerveMap (SubOperation.toOperation (σ ⋙ q ⋙ D)) := by
    rw [Category.assoc, H.path_toOperation, whiskerLeft_snd_assoc]
    rfl
  have hβ : (K ◁ nerveMap (SubOperation.along q (D ⋙ π) σ) ≫ H.path (σ ⋙ q)) ≫ β =
      fst _ _ ≫ a := by
    rw [Category.assoc, H.path_base, whiskerLeft_fst_assoc]
  refine (valuesAlong_comp hs (SubOperation.along D π (σ ⋙ q)) (H.path (σ ⋙ q))
    (H.path_toOperation (σ ⋙ q)) (H.path_base (σ ⋙ q)) (SubOperation.along q (D ⋙ π) σ) hω
      hβ).symm.trans (valuesAlong_whiskerRight hs _ _ (H'.path_toOperation σ) (H'.path_base σ) f
        h.base ?_ hω hβ)
  rw [path, path, ← Category.assoc (K ◁ nerveMap (SubOperation.along q (D ⋙ π) σ)), e,
    Category.assoc, h.points]
  exact (whisker_exchange_assoc ..).symm

namespace Evaluation

/-- An isomorphism of an evaluation on the first space with the pullback of one on the second that
keeps the projections. -/
def IsRestriction (h : IsFace q H H' f) (V : H.Evaluation hq) (V' : H'.Evaluation hq)
    (θ : Placed.along q D _ ⋙ V.functor ≅ V'.functor ⋙ sectionsFunctor p f h.base) : Prop :=
  ∀ ⦃σ : ComposableArrows J' 0⦄ ⦃s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E⦄
    (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s)
    (b : Fin ((q ⋙ D ⋙ π).obj (σ.obj 0)).card),
    θ.hom.app (ofSection σ hs) ≫ (sectionsFunctor p f h.base).map (V'.proj hs b) =
      V.proj (σ := σ ⋙ q) hs b ≫ eqToHom
        (Functor.congr_obj (h.values_eq (hq := hq) q hs) (PartValues.position 0 b))

variable (h : IsFace q H H' f) (V : H.Evaluation hq) (V' : H'.Evaluation hq)

section

variable {σ : ComposableArrows J' 0} {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s)

/-- The projections of a pulled-back evaluation. -/
abbrev pulledProj (b : Fin ((D ⋙ π).obj ((σ ⋙ q).obj 0)).card) :
    (sectionsFunctor p f h.base).obj (V'.functor.obj (ofSection σ hs)) ⟶
      (H.values hq (σ := σ ⋙ q) hs).functor.obj (PartValues.position 0 b) :=
  (sectionsFunctor p f h.base).map (V'.proj hs b) ≫ eqToHom
    (Functor.congr_obj (h.values_eq (hq := hq) q hs) (PartValues.position 0 b)).symm

theorem isLevelTuple_pulledProj :
    (H.values hq (σ := σ ⋙ q) hs).IsLevelTuple 0 (pulledProj q h V' hs) :=
  (V'.isLevelTuple hs).map (sectionsOperatorMap hq f h.base) (h.values_eq q hs)

end

variable {q h V V'} in
/-- The isomorphism takes the projections of the pullback to those of the evaluation. -/
theorem IsRestriction.hom_app_pulledProj {θ} (hθ : IsRestriction q h V V' θ)
    {σ : ComposableArrows J' 0} {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s)
    (b : Fin ((D ⋙ π).obj ((σ ⋙ q).obj 0)).card) :
    θ.hom.app (ofSection σ hs) ≫ pulledProj q h V' hs b = V.proj (σ := σ ⋙ q) hs b := by
  rw [← Category.assoc, hθ hs b]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
    (Category.comp_id _))

/-- The values of the evaluation are isomorphic to those of the pullback. -/
theorem exists_components :
    ∃ i : ∀ x : PlacedSections (q ⋙ D) ω β p, V.functor.obj ((Placed.along q D _).obj x) ≅
        (sectionsFunctor p f h.base).obj (V'.functor.obj x),
      ∀ {σ : ComposableArrows J' 0} {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E}
        (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s),
        (H.values hq (σ := σ ⋙ q) hs).IsLevelMap (le_refl 0) (V.proj (σ := σ ⋙ q) hs)
          (pulledProj q h V' hs) (i (ofSection σ hs)).hom := by
  choose i hi using fun t : (σ : ComposableArrows J' 0) × {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E //
      IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s} =>
    (V.isLevelTuple (σ := t.1 ⋙ q) t.2.2).exists_iso (isOperatorCategory_sectionsIndex hq a)
      (isLevelTuple_pulledProj q h V' t.2.2)
  let e := Equiv.ofBijective _ (bijective_ofSection (D := q ⋙ D) (ω := ω) (β := β) (p := p))
  let F (x : PlacedSections (q ⋙ D) ω β p) := V.functor.obj ((Placed.along q D _).obj x) ≅
    (sectionsFunctor p f h.base).obj (V'.functor.obj x)
  refine ⟨Equiv.piCongrLeft F e i, fun {σ s} hs => ?_⟩
  exact Eq.mpr (congrArg (fun i : F (ofSection σ hs) => (H.values hq (σ := σ ⋙ q) hs).IsLevelMap
    (le_refl 0) (V.proj (σ := σ ⋙ q) hs) (pulledProj q h V' hs) i.hom)
      (Equiv.piCongrLeft_apply_apply F e i ⟨σ, s, hs⟩)) (hi ⟨σ, s, hs⟩)

/-- Such isomorphisms commute with the arrows of sections. -/
theorem map_ofEdge_comp (i : ∀ x : PlacedSections (q ⋙ D) ω β p,
      V.functor.obj ((Placed.along q D _).obj x) ≅
        (sectionsFunctor p f h.base).obj (V'.functor.obj x))
    (hi : ∀ {σ : ComposableArrows J' 0} {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E}
      (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s),
      (H.values hq (σ := σ ⋙ q) hs).IsLevelMap (le_refl 0) (V.proj (σ := σ ⋙ q) hs)
        (pulledProj q h V' hs) (i (ofSection σ hs)).hom)
    {σ : ComposableArrows J' 1} {s : partPoints ω (σ ⋙ q ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ q ⋙ D) s) :
    V.functor.map (ofEdge (σ ⋙ q) hs) ≫
        (i (ofSection (σ.whiskerLeft (edgeFace 0).monotone.functor)
          (hs.restrict ω β p (edgeFace 0)))).hom =
      (i (ofSection (σ.whiskerLeft (edgeFace 1).monotone.functor)
        (hs.restrict ω β p (edgeFace 1)))).hom ≫
          (sectionsFunctor p f h.base).map (V'.functor.map (ofEdge σ hs)) := by
  have hP := isOperatorCategory_sectionsIndex hq a
  let G := sectionsFunctor p f h.base
  let A := H.values hq (σ := σ ⋙ q) hs
  let τ (j : Fin 2) := σ.whiskerLeft (edgeFace j).monotone.functor
  have hτ (j : Fin 2) := hs.restrict ω β p (edgeFace j)
  have e (j : Fin 2) := H.values_restrict hq (σ := σ ⋙ q) hs (edgeFace j)
  have h₀ := (hi (σ := τ 0) (hτ 0)).comp_eqToHom (e 0)
  have h₁ := (hi (σ := τ 1) (hτ 1)).comp_eqToHom (e 1)
  have t₀ := (isLevelTuple_pulledProj q h V' (σ := τ 0) (hτ 0)).comp_eqToHom (e 0)
  have t₁ := (V.isLevelTuple (σ := τ 1 ⋙ q) (hτ 1)).comp_eqToHom (e 1)
  have k₀ : A.IsLevelMap (le_refl 1) _ _ _ := ⟨h₀.isHomLift, h₀.exists_input⟩
  have k₁ : A.IsLevelMap (le_refl 0) _ _ _ := ⟨h₁.isHomLift, h₁.exists_input⟩
  have u₀ : A.IsLevelTuple 1 _ := ⟨t₀.obj_eq, t₀.isOperatorTuple⟩
  have u₁ : A.IsLevelTuple 0 _ := ⟨t₁.obj_eq, t₁.isOperatorTuple⟩
  have key {T x y : SectionsHo p a'} {z z' : SectionsHo p a} (u : T ⟶ x) (e₁ : x = y)
      (e₂ : G.obj y = z) (e₃ : G.obj x = z') (e₄ : z' = z) :
      G.map (u ≫ eqToHom e₁) ≫ eqToHom e₂ = (G.map u ≫ eqToHom e₃) ≫ eqToHom e₄ := by
    subst e₁ e₃ e₄
    simp
  exact (PartValues.existsUnique_isLevelMap hP (Fin.zero_le 1) u₁ u₀).unique
    ((V.isLevelMap (σ := σ ⋙ q) hs).comp hP u₁ k₀)
    (k₁.comp hP u₁ (((V'.isLevelMap hs).map (sectionsOperatorMap hq f h.base)
      (h.values_eq (hq := hq) q hs)).congr (fun b => key _ _ _ _ _) fun b => key _ _ _ _ _))

/-- **An evaluation restricts to evaluations on faces**, in one way. -/
theorem existsUnique_isRestriction [Quasicategory (correspondenceFamily ω β p)] :
    ∃! θ, IsRestriction q h V V' θ := by
  obtain ⟨i, hi⟩ := exists_components q h V V'
  refine ⟨NatIso.ofComponents i fun {x y} φ => hom_induction (P := fun {x y} φ =>
    V.functor.map ((Placed.along q D _).map φ) ≫ (i y).hom =
      (i x).hom ≫ (sectionsFunctor p f h.base).map (V'.functor.map φ))
      (fun _ _ hs => map_ofEdge_comp q h V V' i hi hs) φ, fun _ _ hs b => ?_, fun θ hθ => ?_⟩
  · rw [← (hi hs).comp_proj b]
    exact ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (eqToHom_trans _ _)).trans (Category.comp_id _)))).symm).trans (Category.assoc _ _ _).symm
  · refine Iso.ext (NatTrans.ext (funext fun x => ?_))
    obtain ⟨⟨σ, s, hs⟩, rfl⟩ := bijective_ofSection.2 x
    have t := isLevelTuple_pulledProj q h V' hs
    exact t.isOperatorTuple.hom_ext (isOperatorCategory_sectionsIndex hq a) t.obj_eq fun b =>
      (hθ.hom_app_pulledProj hs b).trans ((hi hs).comp_proj b).symm

variable {q q' h V V'} {h' : IsFace q' H' H'' f'} {V'' : H''.Evaluation hq}

/-- **Restrictions compose.** -/
theorem IsRestriction.hom_app_comp {θ θ' θ''} (hθ : IsRestriction q h V V' θ)
    (hθ' : IsRestriction q' h' V' V'' θ') (hθ'' : IsRestriction (q' ⋙ q) (h.comp q q' h') V V'' θ'')
    (x : PlacedSections (q' ⋙ q ⋙ D) ω β p) :
    θ''.hom.app x = θ.hom.app ((Placed.along q' (q ⋙ D) _).obj x) ≫
      (sectionsFunctor p f h.base).map (θ'.hom.app x) ≫ eqToHom (Functor.congr_obj
        (sectionsFunctor_comp p f' h'.base f h.base) (V''.functor.obj x)) := by
  obtain ⟨⟨σ, s, hs⟩, rfl⟩ := bijective_ofSection.2 x
  have t := isLevelTuple_pulledProj (q' ⋙ q) (h.comp q q' h') V'' hs
  refine t.isOperatorTuple.hom_ext (isOperatorCategory_sectionsIndex hq a) t.obj_eq fun b =>
    (hθ''.hom_app_pulledProj hs b).trans ?_
  have key {F : SectionsHo p a'' ⥤ SectionsHo p a} {G : SectionsHo p a' ⥤ SectionsHo p a}
      {G' : SectionsHo p a'' ⥤ SectionsHo p a'} (e : G' ⋙ G = F) {x y : SectionsHo p a''}
      (u : x ⟶ y) {x' y' : SectionsHo p a'} (t : x' ⟶ G'.obj x) (e' : G'.obj y = y')
      {z : SectionsHo p a} (e₁ : F.obj y = z) (e₂ : G.obj y' = z) :
      (G.map t ≫ eqToHom (Functor.congr_obj e x)) ≫ F.map u ≫ eqToHom e₁ =
        G.map (t ≫ G'.map u ≫ eqToHom e') ≫ eqToHom e₂ := by
    subst e e' e₂
    simp
  refine (hθ.hom_app_pulledProj (σ := σ ⋙ q') hs b).symm.trans (Eq.trans ?_
    (Category.assoc _ _ _).symm)
  refine congrArg (θ.hom.app _ ≫ ·) (Eq.trans ?_ (key (sectionsFunctor_comp p f' h'.base f h.base)
    (V''.proj hs b) (θ'.hom.app (ofSection σ hs)) (Functor.congr_obj
      (h'.values_eq (hq := hq) q' hs) (PartValues.position 0 b)).symm _ (Functor.congr_obj
        (h.values_eq (hq := hq) q (σ := σ ⋙ q') hs) (PartValues.position 0 b)).symm).symm)
  exact congrArg (fun u => (sectionsFunctor p f h.base).map u ≫ _)
    (hθ'.hom_app_pulledProj hs b).symm

end Evaluation

end PlacedPoints

end SatakeTheory
