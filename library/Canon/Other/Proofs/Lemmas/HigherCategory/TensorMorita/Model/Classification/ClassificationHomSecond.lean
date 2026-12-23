import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHom

/-!
# Morphisms of morphisms of a classification in the second direction

The classification in the first direction of a space of morphisms maps to the space of morphisms
of the classification in the second direction. Between two morphisms this is a bijection, so the
space of 2-morphisms maps to that of the classification by a natural weak equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.MultiSimplicialSpace

open MultiSimplex

/-- The vertices along a direction only depend on the other indices. -/
theorem isIso_directionVertices_map {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{u} n)
    {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') (h : ∀ j, j ≠ i → IsIso (u.unop j)) :
    IsIso ((directionVertices i X).map u) := by
  have he : ∀ {p q : SimplexCategory} (e : p = q), IsIso (eqToHom e) := fun _ ↦ inferInstance
  have hc : ∀ {p p' q q' : SimplexCategory} (e : p = p') (f : p' ⟶ q) (e' : q = q') [IsIso f],
      IsIso (eqToHom e ≫ f ≫ eqToHom e') := fun _ _ _ _ ↦ inferInstance
  have : IsIso ((directionFunctors i).map u.unop) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun a ↦ ?_
    refine (isIso_pi_iff _).2 fun j ↦ ?_
    change IsIso (dite (j = i) _ _)
    by_cases hj : j = i
    · exact (congrArg IsIso (dif_pos hj)).mpr (he _)
    · have := h j hj
      exact (congrArg IsIso (dif_neg hj)).mpr (hc _ _ _)
  have : IsIso (NatTrans.op ((directionFunctors i).map u.unop)) :=
    (NatIso.op (asIso ((directionFunctors i).map u.unop))).isIso_hom
  change IsIso (SimplicialSpace.levelVerticesMap
    (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map u.unop)) X))
  infer_instance

/-- Restriction of simplices of maps along a map of shapes restricts prisms. -/
theorem prismOfSimplex_pre {A B S : SSet.{u}} (g : A ⟶ B) {p : SimplexCategoryᵒᵖ}
    (σ : ((ihom B).obj S).obj p) :
    prismOfSimplex (((MonoidalClosed.pre g).app S).app p σ) =
      g ▷ SSet.stdSimplex.{u}.obj p.unop ≫ prismOfSimplex σ := by
  rw [prismOfSimplex, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]

/-- The prism of a degenerate constant map is constant. -/
theorem prism_map_const {A S S' : SSet.{u}} (F : S ⟶ S') (o : S _⦋0⦌) {l : SimplexCategoryᵒᵖ}
    (f : op ⦋0⦌ ⟶ l) :
    prismOfSimplex (((ihom A).obj S').map f
      (((ihom A).map F).app _ (ihomVertex (SSet.const (X := A) o)))) =
      SSet.const (F.app _ o) := by
  rw [prismOfSimplex_restrict, prismOfSimplex_map, prismOfSimplex, ihomVertex,
    Equiv.symm_apply_apply, uncurry_curry, SSet.comp_const, SSet.const_comp, SSet.comp_const]

/-- Restriction of a prism to an end of the interval. -/
theorem atTime_comp {S L : SSet.{u}} (i t : Fin 2) (ht : t = 1 - i)
    (u : (Δ[1] : SSet.{u}) ⊗ L ⟶ S) (o : S _⦋0⦌)
    (h : SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L ≫ u = SSet.const o) :
    SSet.atTime t L ≫ u = SSet.const o := by
  have hδ : SSet.stdSimplex.isTerminalObj₀.from L ≫ SSet.stdSimplex.map (SimplexCategory.δ i) =
      SSet.const (X := L) (SSet.stdSimplex.obj₀Equiv.symm t) := by
    subst ht
    fin_cases i
    · exact (congrArg (_ ≫ ·) SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
    · exact (congrArg (_ ≫ ·) SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
  have := congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫ ·) h
  simpa only [CartesianMonoidalCategory.lift_whiskerRight_assoc, hδ, SSet.comp_const] using this

/-- An injective map whose values contain the morphisms between two images is bijective on
morphisms. -/
theorem bijective_mapHom {m : ℕ} {Y Z : MultiSimplicialSpace.{u} (m + 1)} (F : Y ⟶ Z)
    (hF : ∀ k l, Function.Injective ((F.app k).app l)) (a b : Y.Object)
    (k : (MultiSimplex m)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (h : ∀ σ : ((Hom (a.map F) (b.map F)).obj k).obj l,
      ∃ τ, ((sliceMap F (op ⦋1⦌)).app k).app l τ = σ.1) :
    Function.Bijective (((mapHom F a b).app k).app l) := by
  refine ⟨fun σ τ e ↦ Subtype.ext (hF _ l (congrArg Subtype.val e)), fun σ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := h σ
  have key : ∀ (i : Fin 2) (z : Y.Object),
      ((Z.slice.map (SimplexCategory.δ i).op).app k).app l σ.1 ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex (z.map F) k.unop)).obj l →
      ((Y.slice.map (SimplexCategory.δ i).op).app k).app l τ ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex z k.unop)).obj l := by
    intro i z hz
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, hF _ l ?_⟩
    have e₁ : ((sliceMap F (op ⦋0⦌)).app k).app l
        (((Y.slice.map (SimplexCategory.δ i).op).app k).app l τ) =
        ((Z.slice.map (SimplexCategory.δ i).op).app k).app l σ.1 := by
      rw [← hτ]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) l) τ
    have e₂ : ((sliceMap F (op ⦋0⦌)).app k).app l
        (((Y.slice.obj (op ⦋0⦌)).obj k).map f.op (objectSimplex z k.unop)) =
        ((Z.slice.obj (op ⦋0⦌)).obj k).map f.op (objectSimplex (z.map F) k.unop) :=
      (NatTrans.naturality_apply ((sliceMap F (op ⦋0⦌)).app k) f.op _).trans
        (congrArg _ (map_degenerate F z _))
    exact e₂.trans (hf.trans e₁.symm)
  exact ⟨⟨τ, key 1 a σ.2.1, key 0 b σ.2.2⟩, Subtype.ext hτ⟩

variable {n : ℕ} (X : MultiSimplicialSpace.{u} (n + 2)) (x y : X.Object)

/-- The vertices along the first direction of the morphisms among those along the second. -/
noncomputable def secondVertices : directionVertices 0 (Hom x y) ⟶
    ((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).op ⋙ directionVertices 1 X :=
  directionVerticesMap 0 (homι x y) ≫
    Functor.whiskerRight (directionSecondIso X ⦋1⦌).hom
      ((Functor.whiskeringRight _ _ _).obj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))

variable {X}

theorem secondVertices_app_injective (k : (MultiSimplex (n + 1))ᵒᵖ) (a : SimplexCategoryᵒᵖ) :
    Function.Injective (((secondVertices X x y).app k).app a) := fun _ _ h ↦
  Subtype.ext (((isIso_iff_bijective _).1
    (inferInstance : IsIso ((((directionSecondIso X ⦋1⦌).hom.app k).app a).app (op ⦋0⦌)))).1 h)

private abbrev endIndex (b : SimplexCategory) (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (MultiSimplex (n + 2))ᵒᵖ :=
  op ((cons (n + 1)).obj (b, k.unop))

/-- The restriction to an end of the first direction. -/
noncomputable abbrev endVertices (X : MultiSimplicialSpace.{u} (n + 2)) (i : Fin 2)
    (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (directionVertices 1 X).obj (endIndex ⦋1⦌ k) ⟶ (directionVertices 1 X).obj (endIndex ⦋0⦌ k) :=
  (directionVertices 1 X).map
    ((cons (n + 1)).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
      (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop))).op

/-- The vertices of the morphisms are those with degenerate ends. -/
theorem range_secondVertices (k : (MultiSimplex (n + 1))ᵒᵖ) {a : SimplexCategoryᵒᵖ}
    (s : ((directionVertices 1 X).obj (endIndex ⦋1⦌ k)).obj a) :
    (∃ s', ((secondVertices X x y).app k).app a s' = s) ↔
      (endVertices X 1 k).app a s =
          degenerate x ((directionFunctor 1 (endIndex ⦋0⦌ k).unop).obj a.unop) ∧
        (endVertices X 0 k).app a s =
          degenerate y ((directionFunctor 1 (endIndex ⦋0⦌ k).unop).obj a.unop) := by
  obtain ⟨s₀, rfl⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((((directionSecondIso X ⦋1⦌).hom.app k).app a).app (op ⦋0⦌)))).2 s
  let w : op ((cons (n + 1)).obj (⦋0⦌, (directionFunctor 0 k.unop).obj a.unop)) ⟶
      op ((directionFunctor 1 (endIndex ⦋0⦌ k).unop).obj a.unop) :=
    (Pi.isoMk fun j ↦ Fin.cases (Iso.refl ⦋0⦌)
      (fun i ↦ Fin.cases (Iso.refl a.unop) (fun l ↦ Iso.refl (k.unop l.succ)) i) j).inv.op
  have : IsIso w := by
    dsimp only [w]
    infer_instance
  have key : ∀ (i : Fin 2) (z : X.Object),
      (endVertices X i k).app a ((((directionSecondIso X ⦋1⦌).hom.app k).app a).app _ s₀) =
          degenerate z ((directionFunctor 1 (endIndex ⦋0⦌ k).unop).obj a.unop) ↔
        ((X.slice.map (SimplexCategory.δ i).op).app
          (op ((directionFunctor 0 k.unop).obj a.unop))).app _ s₀ =
          objectSimplex z ((directionFunctor 0 k.unop).obj a.unop) := by
    intro i z
    have e : (((directionSecondIso X ⦋1⦌).hom.app k).app a) ≫
        X.map (((directionFunctors 1).map ((cons (n + 1)).map (X := (⦋0⦌, k.unop))
          (Y := (⦋1⦌, k.unop)) (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop)))).app a.unop).op =
        (X.slice.map (SimplexCategory.δ i).op).app
            (op ((directionFunctor 0 k.unop).obj a.unop)) ≫ X.map w := by
      change X.map _ ≫ X.map _ = X.map _ ≫ X.map _
      refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
      refine (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases with
        | zero => rfl
        | succ l => rfl
    have hs := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) s₀
    have hw : (X.map w).app _ (objectSimplex z ((directionFunctor 0 k.unop).obj a.unop)) =
        degenerate z ((directionFunctor 1 (endIndex ⦋0⦌ k).unop).obj a.unop) :=
      map_degenerate_self z w.unop
    rw [← hw]
    refine ⟨fun h ↦ ((isIso_iff_bijective _).1
      (inferInstance : IsIso ((X.map w).app (op ⦋0⦌)))).1 (hs.symm.trans h), fun h ↦ ?_⟩
    exact hs.trans (congrArg ((X.map w).app _) h)
  rw [key 1 x, key 0 y]
  constructor
  · rintro ⟨s', hs'⟩
    rw [← ((isIso_iff_bijective _).1
      (inferInstance : IsIso ((((directionSecondIso X ⦋1⦌).hom.app k).app a).app (op ⦋0⦌)))).1 hs']
    exact (mem_homSubcomplex_vertex_iff x y _ _).1 s'.2
  · exact fun h ↦ ⟨⟨s₀, (mem_homSubcomplex_vertex_iff x y _ _).2 h⟩, rfl⟩

/-- The morphisms are constant on the ends. -/
theorem secondVertices_endVertices (i : Fin 2) (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (secondVertices X x y).app k ≫ endVertices X i k =
      SSet.const (X := (directionVertices 0 (Hom x y)).obj k)
        (objectVertex 1 (![y, x] i) (endIndex ⦋0⦌ k)) := by
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h := (range_secondVertices x y k _).1 ⟨s, rfl⟩
  refine Eq.trans ?_ (map_degenerate_self (![y, x] i) _).symm
  fin_cases i
  · exact h.2
  · exact h.1

/-- A map into vertices along the second direction with degenerate ends is one into the
morphisms. -/
theorem exists_secondVertices_lift {W : SSet.{u}} (k : (MultiSimplex (n + 1))ᵒᵖ)
    (u : W ⟶ (directionVertices 1 X).obj (endIndex ⦋1⦌ k))
    (h : ∀ i : Fin 2, u ≫ endVertices X i k =
      SSet.const (X := W) (objectVertex 1 (![y, x] i) (endIndex ⦋0⦌ k))) :
    ∃ v, v ≫ (secondVertices X x y).app k = u := by
  have hex : ∀ a (w : W.obj a), ∃ s', ((secondVertices X x y).app k).app a s' = u.app a w :=
    fun a w ↦ (range_secondVertices x y k _).2
      ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app (h 1) a) w).trans
          (map_degenerate_self x _),
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h 0) a) w).trans
          (map_degenerate_self y _)⟩
  refine ⟨{ app := fun a ↦ ↾fun w ↦ (hex a w).choose
            naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_ }, ?_⟩
  · refine secondVertices_app_injective x y k b ((hex b _).choose_spec.trans ?_)
    refine (NatTrans.naturality_apply u g w).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply ((secondVertices X x y).app k) g _).symm
    exact congrArg _ (hex a w).choose_spec.symm
  · exact SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (hex a w).choose_spec

section

variable [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] in
/-- Vanishing above the second direction, of an index with a given value first. -/
theorem zeroAbove_cons (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    zeroAbove 1 ((cons (n + 1)).obj (a, k)) = (cons (n + 1)).obj (a, zeroAbove 0 k) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ l => rfl

/-- The collapse above the second direction, of an index with a given value first. -/
theorem toZeroAbove_cons (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    toZeroAbove 1 ((cons (n + 1)).obj (a, k)) ≫ eqToHom (zeroAbove_cons a k) =
      ((Functor.curry.obj (cons (n + 1))).obj a).map (toZeroAbove 0 k) := by
  funext j
  change toZeroAbove 1 _ j ≫ (eqToHom (zeroAbove_cons a k)) j = _
  cases j using Fin.cases with
  | zero =>
    refine ((congrArg (· ≫ _) (dif_neg (Fin.not_lt_zero _))).trans
      ((congrArg (_ ≫ ·) (Functor.eqToHom_proj (zeroAbove_cons a k) _)).trans
        (eqToHom_trans _ _))).trans ?_
    rfl
  | succ j => cases j using Fin.cases with
    | zero =>
      have h : ¬ (1 : Fin (n + 2)) < Fin.succ 0 := lt_irrefl _
      refine ((congrArg (· ≫ _) (dif_neg h)).trans
        ((congrArg (_ ≫ ·) (Functor.eqToHom_proj (zeroAbove_cons a k) _)).trans
          (eqToHom_trans _ _))).trans ?_
      rfl
    | succ l =>
      have : Subsingleton (k l.succ ⟶
          zeroAbove 0 k l.succ) := by
        rw [show zeroAbove 0 k l.succ = ⦋0⦌ from if_pos (Fin.succ_pos l)]
        infer_instance
      exact @Subsingleton.elim _ this _ _

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] in
/-- Objects along the first direction of the morphisms are objects along the second. -/
theorem directionObjects_le_preimage_secondVertices (k : (MultiSimplex (n + 1))ᵒᵖ) :
    directionObjects 0 (Hom x y) k ≤
      (directionObjects 1 X (endIndex ⦋1⦌ k)).preimage ((secondVertices X x y).app k) := by
  rintro l _ ⟨s, hs, rfl⟩
  let K := (Functor.curry.obj (cons (n + 1))).obj ⦋1⦌
  let w : op (K.obj (zeroAbove 0 k.unop)) ⟶ op (zeroAbove 1 (endIndex ⦋1⦌ k).unop) :=
    (eqToHom (zeroAbove_cons ⦋1⦌ k.unop)).op
  let t := ((secondVertices X x y).app (op (zeroAbove 0 k.unop))).app l s
  refine ⟨((directionVertices 1 X).map w).app l t,
    SSet.core_le_preimage ((directionVertices 1 X).map w) l
      (SSet.core_le_preimage ((secondVertices X x y).app (op (zeroAbove 0 k.unop))) l hs), ?_⟩
  have e : w ≫ (toZeroAbove 1 (endIndex ⦋1⦌ k).unop).op = (K.map (toZeroAbove 0 k.unop)).op :=
    Quiver.Hom.unop_inj (toZeroAbove_cons ⦋1⦌ k.unop)
  have h₁ : ((directionVertices 1 X).map (toZeroAbove 1 (endIndex ⦋1⦌ k).unop).op).app l
      (((directionVertices 1 X).map w).app l t) =
      ((directionVertices 1 X).map (K.map (toZeroAbove 0 k.unop)).op).app l t := by
    rw [← e, Functor.map_comp]
    rfl
  exact h₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((secondVertices X x y).naturality (toZeroAbove 0 k.unop).op) l) s).symm

private theorem prism_classifyObject (z : X.Object) (k : (MultiSimplex (n + 1))ᵒᵖ)
    {l : SimplexCategoryᵒᵖ} (f : l.unop ⟶ ⦋0⦌) :
    prismOfSimplex (((ihom (SSet.stdSimplex.{u}.obj (k.unop 0))).obj
      ((directionVertices 1 X).obj (endIndex ⦋0⦌ k))).map f.op
        (degenerate (classifyObject 1 z) (endIndex ⦋0⦌ k).unop).1) =
      SSet.const (objectVertex 1 z (endIndex ⦋0⦌ k)) := by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop 0)
  let o := objectVertex 1 z (endIndex ⦋0⦌ k)
  refine (congrArg (fun w ↦ prismOfSimplex (p := l) (((ihom A).obj _).map f.op w))
    (degenerate_classifyObject_val 1 z (endIndex ⦋0⦌ k).unop)).trans ?_
  refine (prismOfSimplex_restrict (A := A) (S := (directionVertices 1 X).obj (endIndex ⦋0⦌ k))
    (p := op ⦋0⦌) (p' := l) f.op (ihomVertex (SSet.const o))).trans ?_
  rw [show prismOfSimplex (p := op ⦋0⦌) (ihomVertex (SSet.const (X := A) o)) =
      fst _ _ ≫ SSet.const o by rw [prismOfSimplex, ihomVertex, Equiv.symm_apply_apply,
        uncurry_curry]]
  rw [SSet.comp_const, SSet.comp_const]

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)] in
private theorem prism_face (i : Fin 2) (k : (MultiSimplex (n + 1))ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects 1 X (endIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0)) : SSet.{u}).obj l) :
    prismOfSimplex ((((classify 1 X).slice.map (SimplexCategory.δ i).op).app k).app l σ).1 =
      prismOfSimplex σ.1 ≫ endVertices X i k := by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop 0)
  change prismOfSimplex (((ihom A).map (endVertices X i k)).app l
      (((MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 (k.unop 0)))).app _).app l σ.1)) = _
  rw [prismOfSimplex_map]
  erw [SSet.stdSimplex.map_id, MonoidalClosed.pre_id]
  rfl

/-- The classification of the morphisms among the morphisms of the classification, on
simplices of maps. -/
theorem secondVertices_mem_homSubcomplex (k : (MultiSimplex (n + 1))ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : ((ihom (SSet.stdSimplex.{u}.obj (k.unop 0))).obj
      ((directionVertices 1 X).obj (endIndex ⦋1⦌ k))).obj l)
    (hσ : σ ∈ (pinnedMaps (directionObjects 1 X (endIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0))).obj l)
    (h : ∀ i : Fin 2, prismOfSimplex σ ≫ endVertices X i k =
      SSet.const (objectVertex 1 (![y, x] i) (endIndex ⦋0⦌ k))) :
    (⟨σ, hσ⟩ : (pinnedMaps (directionObjects 1 X (endIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0)) : SSet.{u}).obj l) ∈
        (homSubcomplex (classifyObject 1 x) (classifyObject 1 y) k.unop).obj l := by
  have key : ∀ (i : Fin 2),
      (((classify 1 X).slice.map (SimplexCategory.δ i).op).app k).app l ⟨σ, hσ⟩ ∈
        (SSet.Subcomplex.ofSimplex
          (objectSimplex (classifyObject 1 (![y, x] i)) k.unop)).obj l := by
    intro i
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const _ _ 0, Subtype.ext (prismOfSimplex_injective ?_)⟩
    exact (prism_classifyObject (![y, x] i) k _).trans
      ((h i).symm.trans (prism_face i k ⟨σ, hσ⟩).symm)
  exact ⟨key 1, key 0⟩

variable [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)]

/-- The map of simplices of maps given by the vertices of the morphisms. -/
private noncomputable abbrev secondMaps (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (ihom (SSet.stdSimplex.{u}.obj (k.unop 0))).obj ((directionVertices 0 (Hom x y)).obj k) ⟶
      (ihom (SSet.stdSimplex.{u}.obj (k.unop 0))).obj
        ((directionVertices 1 X).obj (endIndex ⦋1⦌ k)) :=
  (ihom _).map ((secondVertices X x y).app k)

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
private theorem secondMaps_pinned (k : (MultiSimplex (n + 1))ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects 0 (Hom x y) k)
      (SSet.stdSimplex.{u}.obj (k.unop 0)) : SSet.{u}).obj l) :
    (secondMaps x y k).app l σ.1 ∈ (pinnedMaps (directionObjects 1 X (endIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0))).obj l :=
  by
  let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop 0)
  let S := (directionVertices 0 (Hom x y)).obj k
  let T := (directionVertices 1 X).obj (endIndex ⦋1⦌ k)
  refine (mem_pinnedMaps_iff (S := T) (directionObjects 1 X (endIndex ⦋1⦌ k)) A _).2 fun p ↦ ?_
  have h : (evalVertex p S).app l σ.1 ∈ (directionObjects 0 (Hom x y) k).obj l :=
    (mem_pinnedMaps_iff (S := S) (directionObjects 0 (Hom x y) k) A σ.1).1 σ.2 p
  have e : (evalVertex p T).app l (((ihom A).map ((secondVertices X x y).app k)).app l σ.1) =
      ((secondVertices X x y).app k).app l ((evalVertex p S).app l σ.1) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (ihom_map_evalVertex ((secondVertices X x y).app k) p) l) σ.1
  have h' := directionObjects_le_preimage_secondVertices x y k l h
  rw [SSet.Subcomplex.preimage_obj, Set.mem_preimage, ← e] at h'
  exact h'

/-- The classification of the morphisms in the first direction, into the morphisms of the
classification in the second. -/
noncomputable def classifyHomSecond :
    classify 0 (Hom x y) ⟶ Hom (classifyObject 1 x) (classifyObject 1 y) where
  app k :=
    { app := fun l ↦ ↾fun σ ↦ ⟨⟨(secondMaps x y k).app l σ.1, secondMaps_pinned x y k σ⟩,
        secondVertices_mem_homSubcomplex x y k _ _ fun i ↦ by
          refine (congrArg (· ≫ endVertices X i k) (prismOfSimplex_map _ σ.1)).trans ?_
          rw [Category.assoc, secondVertices_endVertices, SSet.comp_const]
          rfl⟩
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext
        (NatTrans.naturality_apply (secondMaps x y k) g σ.1)) }
  naturality k k' u := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun σ ↦ Subtype.ext (Subtype.ext (by
      let K := (Functor.curry.obj (cons (n + 1))).obj ⦋1⦌
      let A' : SSet.{u} := SSet.stdSimplex.{u}.obj (k'.unop 0)
      change ((ihom A').map ((secondVertices X x y).app k')).app l
          (((ihom A').map ((directionVertices 0 (Hom x y)).map u)).app l
            (((MonoidalClosed.pre (SSet.stdSimplex.map (u.unop 0))).app _).app l σ.1)) =
        ((ihom A').map ((directionVertices 1 X).map (K.map u.unop).op)).app l
          (((MonoidalClosed.pre (SSet.stdSimplex.map (u.unop 0))).app _).app l
            (((ihom _).map ((secondVertices X x y).app k)).app l σ.1))
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        ((MonoidalClosed.pre (SSet.stdSimplex.map (u.unop 0))).naturality
          ((secondVertices X x y).app k)) l) σ.1
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (ihom A').map ((secondVertices X x y).naturality u)) l)
          (((MonoidalClosed.pre (SSet.stdSimplex.map (u.unop 0))).app _).app l σ.1)
      rw [Functor.map_comp, Functor.map_comp] at h₂
      exact h₂.trans (congrArg (((ihom A').map _).app l) h₁.symm)))

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
theorem classifyHomSecond_app_injective (k : (MultiSimplex (n + 1))ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((classifyHomSecond x y).app k).app l) := fun σ τ h ↦ by
  have : Mono ((secondVertices X x y).app k) := by
    have : ∀ a, Mono (((secondVertices X x y).app k).app a) := fun a ↦
      (mono_iff_injective _).2 (secondVertices_app_injective x y k a)
    exact NatTrans.mono_of_mono_app _
  refine Subtype.ext (prismOfSimplex_injective ((cancel_mono ((secondVertices X x y).app k)).1 ?_))
  have h' : ((secondMaps x y k).app l σ.1) = (secondMaps x y k).app l τ.1 :=
    congrArg (fun z : ((Hom (classifyObject 1 x) (classifyObject 1 y)).obj k).obj l ↦ z.1.1) h
  exact (prismOfSimplex_map _ σ.1).symm.trans
    ((congrArg prismOfSimplex h').trans (prismOfSimplex_map _ τ.1))

omit [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
/-- A morphism of the classification is constant at the objects on the two ends. -/
theorem prism_endVertices_of_mem (k : (MultiSimplex (n + 1))ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : (pinnedMaps (directionObjects 1 X (endIndex ⦋1⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0)) : SSet.{u}).obj l)
    (h : σ ∈ (homSubcomplex (classifyObject 1 x) (classifyObject 1 y) k.unop).obj l) (i : Fin 2) :
    prismOfSimplex σ.1 ≫ endVertices X i k =
      SSet.const (objectVertex 1 (![y, x] i) (endIndex ⦋0⦌ k)) := by
  refine (prism_face i k σ).symm.trans ?_
  let pr : (pinnedMaps (directionObjects 1 X (endIndex ⦋0⦌ k))
      (SSet.stdSimplex.{u}.obj (k.unop 0)) : SSet.{u}).obj l →
      (SSet.stdSimplex.{u}.obj (k.unop 0) ⊗ SSet.stdSimplex.{u}.obj l.unop ⟶
        (directionVertices 1 X).obj (endIndex ⦋0⦌ k)) := fun z ↦ prismOfSimplex z.1
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
    (show (((classify 1 X).slice.map (SimplexCategory.δ i).op).app k).app l σ ∈
      (SSet.Subcomplex.ofSimplex (objectSimplex (classifyObject 1 (![y, x] i)) k.unop)).obj l by
        fin_cases i
        · exact h.2
        · exact h.1)
  exact (congrArg pr hf).symm.trans (prism_classifyObject (![y, x] i) k f)

private theorem exists_face_eq (i : Fin 2) (z : (Hom x y).Object) (k : (MultiSimplex n)ᵒᵖ)
    {l : SimplexCategoryᵒᵖ}
    (σ : ((Hom (classifyObject 1 x) (classifyObject 1 y)).obj (edgeIndex k)).obj l)
    (h : (((Hom (classifyObject 1 x) (classifyObject 1 y)).slice.map
        (SimplexCategory.δ i).op).app k).app l σ ∈ (SSet.Subcomplex.ofSimplex
          (objectSimplex (Object.map (classifyHomSecond x y) (classifyObject 0 z)) k.unop)).obj l) :
    ∃ f : l.unop ⟶ ⦋0⦌, ((ihom (Δ[0] : SSet.{u})).obj _).map f.op
        (((ihom (Δ[0] : SSet.{u})).map ((secondVertices X x y).app
          (op ((cons n).obj (⦋0⦌, k.unop))))).app _ (ihomVertex (SSet.const (X := (Δ[0] : SSet.{u}))
            (objectVertex 0 z (op ((cons n).obj (⦋0⦌, k.unop))))))) =
      ((ihom (Δ[0] : SSet.{u})).map ((directionVertices 1 X).map
        (((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).map ((cons n).map (X := (⦋0⦌, k.unop))
          (Y := (⦋1⦌, k.unop)) (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop)))).op)).app l
        (((MonoidalClosed.pre (SSet.stdSimplex.map (SimplexCategory.δ i))).app _).app l σ.1.1) := by
  let e₀ : (MultiSimplex (n + 1))ᵒᵖ := op ((cons n).obj (⦋0⦌, k.unop))
  let g : edgeIndex k ⟶ e₀ :=
    ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
      (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop))).op
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  refine ⟨f, ?_⟩
  have e₁ : ((Hom (classifyObject 1 x) (classifyObject 1 y)).obj e₀).map f.op
      (((classifyHomSecond x y).app e₀).app _ (degenerate (classifyObject 0 z) e₀.unop)) =
        ((Hom (classifyObject 1 x) (classifyObject 1 y)).map g).app l σ :=
    (congrArg _ (map_degenerate (classifyHomSecond x y) (classifyObject 0 z) e₀.unop)).trans hf
  refine (congrArg (fun w ↦ ((ihom (Δ[0] : SSet.{u})).obj _).map f.op
    (((ihom (Δ[0] : SSet.{u})).map ((secondVertices X x y).app e₀)).app _ w))
      (degenerate_classifyObject_val 0 z e₀.unop).symm).trans ?_
  exact congrArg (fun w : ((Hom (classifyObject 1 x) (classifyObject 1 y)).obj e₀).obj l ↦
    w.1.1) e₁

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
private theorem isIso_endMap (i : Fin 2) (k : (MultiSimplex n)ᵒᵖ) :
    IsIso ((directionVertices 1 X).map (((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).map
      ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
        (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop)))).op) :=
  isIso_directionVertices_map 1 X _ fun j hj ↦ by
    cases j using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
    | succ j => cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => exact inferInstanceAs (IsIso (𝟙 (k.unop j)))

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
private theorem endMap_secondVertices (i : Fin 2) (z : (Hom x y).Object)
    (k : (MultiSimplex n)ᵒᵖ) :
    ((secondVertices X x y).app (op ((cons n).obj (⦋0⦌, k.unop)))).app _
        (objectVertex 0 z (op ((cons n).obj (⦋0⦌, k.unop)))) =
      ((directionVertices 1 X).map (((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).map
        ((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
          (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop)))).op).app _
        (((secondVertices X x y).app (edgeIndex k)).app _ (objectVertex 0 z (edgeIndex k))) :=
  (congrArg _ (directionVertices_map_objectVertex 0 z
      (((cons n).map (X := (⦋0⦌, k.unop)) (Y := (⦋1⦌, k.unop))
        (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop))).op)).symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((secondVertices X x y).naturality _) _) _)

omit [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]
  [∀ k, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj k)] in
/-- A map whose image under an isomorphism is constant on an end is constant there. -/
private theorem atTime_of_comp_isIso {S S' L : SSet.{u}} (G : S ⟶ S') [IsIso G] (i t : Fin 2)
    (ht : t = 1 - i) (u : (Δ[1] : SSet.{u}) ⊗ L ⟶ S) (o : S _⦋0⦌)
    (h : (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L ≫ u) ≫ G = SSet.const (G.app _ o)) :
    SSet.atTime t L ≫ u = SSet.const o := by
  refine (cancel_mono G).1 ?_
  rw [Category.assoc, SSet.const_comp]
  exact atTime_comp i t ht _ _ ((Category.assoc _ _ _).symm.trans h)

/-- A morphism of the classification between two morphisms is constant at them on the ends. -/
theorem atTime_prism_of_mem (i t : Fin 2) (ht : t = 1 - i) (z : (Hom x y).Object)
    (k : (MultiSimplex n)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
    (σ : ((Hom (classifyObject 1 x) (classifyObject 1 y)).obj (edgeIndex k)).obj l)
    (h : (((Hom (classifyObject 1 x) (classifyObject 1 y)).slice.map
        (SimplexCategory.δ i).op).app k).app l σ ∈ (SSet.Subcomplex.ofSimplex
          (objectSimplex (Object.map (classifyHomSecond x y) (classifyObject 0 z)) k.unop)).obj l) :
    SSet.atTime t (SSet.stdSimplex.{u}.obj l.unop) ≫ prismOfSimplex σ.1.1 =
      SSet.const (((secondVertices X x y).app (edgeIndex k)).app _
        (objectVertex 0 z (edgeIndex k))) := by
  obtain ⟨f, e₂⟩ := exists_face_eq x y i z k σ h
  have := isIso_endMap (X := X) i k
  refine atTime_of_comp_isIso ((directionVertices 1 X).map
    (((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).map ((cons n).map (X := (⦋0⦌, k.unop))
      (Y := (⦋1⦌, k.unop)) (Prod.mkHom (SimplexCategory.δ i) (𝟙 k.unop)))).op)
    i t ht (prismOfSimplex σ.1.1) _ ?_
  refine Eq.trans ?_ (congrArg SSet.const (endMap_secondVertices x y i z k))
  exact ((congrArg prismOfSimplex e₂).trans ((prismOfSimplex_map _ _).trans
    (congrArg (· ≫ _) (prismOfSimplex_pre (SSet.stdSimplex.map (SimplexCategory.δ i))
        σ.1.1)))).symm.trans
      (prism_map_const _ _ f.op)

/-- Between morphisms the classification in the second direction has just the morphisms of the
classification of the space of morphisms. -/
theorem bijective_mapHom_classifyHomSecond (M N : (Hom x y).Object)
    (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Bijective (((mapHom (classifyHomSecond x y) (classifyObject 0 M)
      (classifyObject 0 N)).app k).app l) := by
  let k₁ : (MultiSimplex (n + 1))ᵒᵖ := edgeIndex k
  refine bijective_mapHom _ (classifyHomSecond_app_injective x y) _ _ k l fun σ ↦ ?_
  let s : ((ihom (Δ[1] : SSet.{u})).obj ((directionVertices 1 X).obj (endIndex ⦋1⦌ k₁))).obj l :=
    σ.1.1.1
  have hsides : ∀ i : Fin 2, prismOfSimplex s ≫ endVertices X i k₁ =
      SSet.const (objectVertex 1 (![y, x] i) (endIndex ⦋0⦌ k₁)) :=
    prism_endVertices_of_mem x y k₁ σ.1.1 σ.1.2
  obtain ⟨v, hv⟩ := exists_secondVertices_lift x y k₁ (prismOfSimplex s) hsides
  obtain ⟨τ, hτ⟩ := prismOfSimplex_surjective (A := (Δ[1] : SSet.{u})) (p := l) v
  have hτs : (secondMaps x y k₁).app l τ = s := prismOfSimplex_injective (by
    exact (prismOfSimplex_map _ τ).trans ((congrArg (· ≫ _) hτ).trans hv))
  have hpin : τ ∈ (pinnedMaps (directionObjects 0 (Hom x y) k₁) (Δ[1] : SSet.{u})).obj l := by
    refine mem_pinnedMaps_of_endsMaps M N k τ ((mem_endsMaps_iff _ _ _).2 fun t ↦ ?_)
    have : Mono ((secondVertices X x y).app k₁) := by
      have : ∀ a, Mono (((secondVertices X x y).app k₁).app a) := fun a ↦
        (mono_iff_injective _).2 (secondVertices_app_injective x y k₁ a)
      exact NatTrans.mono_of_mono_app _
    rw [← cancel_mono ((secondVertices X x y).app k₁), Category.assoc, hτ, hv, SSet.const_comp]
    refine (atTime_prism_of_mem x y (1 - t) t (by fin_cases t <;> decide)
      (![M, N] t) k σ.1 (by fin_cases t; exacts [σ.2.1, σ.2.2])).trans (congrArg SSet.const ?_)
    fin_cases t <;> rfl
  exact ⟨(⟨τ, hpin⟩ : ((classify 0 (Hom x y)).obj k₁).obj l), Subtype.ext (Subtype.ext hτs)⟩

variable (M N : (Hom x y).Object) (hH : IsInjectivelyFibrant (Hom x y))

/-- Morphisms between two morphisms, mapped to the classification in the second direction. -/
noncomputable def homHomToClassify : Hom M N ⟶
    Hom ((classifyObject 0 M).map (classifyHomSecond x y))
      ((classifyObject 0 N).map (classifyHomSecond x y)) :=
  homToClassify M N hH ≫ mapHom (classifyHomSecond x y) (classifyObject 0 M) (classifyObject 0 N)

/-- Morphisms between two morphisms are weakly equivalent to those of the classification in the
second direction. -/
theorem isLevelwiseWeakEquivalence_homHomToClassify
    (hS : ∀ k, SimplicialSpace.IsSegalSpace ((Hom x y).slice.flip.obj k)) :
    IsLevelwiseWeakEquivalence (homHomToClassify x y M N hH) := fun k ↦ by
  have : ∀ l, IsIso (((mapHom (classifyHomSecond x y) (classifyObject 0 M)
      (classifyObject 0 N)).app k).app l) := fun l ↦
    (isIso_iff_bijective _).2 (bijective_mapHom_classifyHomSecond x y M N k l)
  have : IsIso ((mapHom (classifyHomSecond x y) (classifyObject 0 M)
      (classifyObject 0 N)).app k) := NatIso.isIso_of_isIso_app _
  exact (isLevelwiseWeakEquivalence_homToClassify M N hH hS k).comp
    (IsWeakEquivalence.of_isIso _)

end

end Canon.MultiSimplicialSpace