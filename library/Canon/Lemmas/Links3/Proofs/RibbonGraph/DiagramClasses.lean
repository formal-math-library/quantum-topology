/-
The morphisms of the category of isotopy classes of ribbon diagrams.
-/
import Canon.Lemmas.BarNatan.Reparam
import Canon.Lemmas.RibbonGraph.Surface.StackSystem
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightChange
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.IsotopyClass
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.StackSlabs

/-!
# Isotopy classes of ribbon diagrams

The category `Canon.RibbonIsotopyCategory` is presented by ribbon diagrams.  Stacking is a
composition law on their isotopy classes, so these are its morphisms: two diagrams give one
morphism exactly when they are isotopic.

## Main results

* `Published3.Links.DiagramClasses.isIsotopic_of_isStack_assoc`: stacking is associative.
* `Published3.Links.DiagramClasses.mk_eq_mk_iff`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff
open Canon (CouponColour RibbonIsotopyCategory SkeinDiagram SkeinObject)
open Canon.Skein (RibbonPicture)
open RibbonGraphB (StackSystem)

universe u v w

namespace Published3.Links.DiagramClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B C D : SkeinObject V I S}

omit [FiniteDimensional ℝ E] in
/-- Changes of height that agree on the faces and away from them move a diagram alike. -/
theorem exists_map_picture_eq (T : SkeinDiagram A B) : ∃ ε > 0, ∀ f g : ℝ → ℝ,
    Differentiable ℝ f → (∀ t, 0 < deriv f t) → Differentiable ℝ g → (∀ t, 0 < deriv g t) →
    f 0 = g 0 → f 1 = g 1 → EqOn f g (Icc ε (1 - ε)) →
    T.picture.map (Prod.map id f) = (T.picture.map (Prod.map id g) :
      RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) := by
  obtain ⟨η, hη, hη2, M, hM, hdir, hT⟩ := T.exists_picture_eq
  refine ⟨η / 2, half_pos hη, fun f g hf hf' hg hg' h0 h1 h => ?_⟩
  have hi : ∀ {a : ℝ → ℝ} (_ : Differentiable ℝ a) (_ : ∀ t, 0 < deriv a t) {p q : ℝ},
      p ≤ q → a '' Icc p q = Icc (a p) (a q) := fun ha ha' _ _ h =>
    SkeinDiagram.image_Icc_eq ha.continuous (strictMono_of_deriv_pos ha').monotone h
  rw [hT, RibbonPicture.map_union, RibbonPicture.map_union, RibbonPicture.map_union,
    RibbonPicture.map_union, SkeinObject.column_map A hf hf', SkeinObject.column_map B hf hf',
    SkeinObject.column_map A hg hg', SkeinObject.column_map B hg hg', hi hf hf' hη.le,
    hi hg hg' hη.le, hi hf hf' (sub_le_self 1 hη.le), hi hg hg' (sub_le_self 1 hη.le), h0, h1,
    h (show η ∈ _ from ⟨by linarith, by linarith⟩),
    h (show 1 - η ∈ _ from ⟨by linarith, by linarith⟩),
    SkeinDiagram.map_congr (U := Ioo (η / 2) (1 - η / 2)) isOpen_Ioo
      (fun z hz => ⟨by linarith [(hM z hz).1], by linarith [(hM z hz).2]⟩) hdir
      (h.mono Ioo_subset_Icc_self)]

/-- A change of height that carries the lower half and the two upper quarters to the two lower
quarters and the upper half. -/
theorem exists_regroup {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ t, 0 < deriv f t) ∧ (∀ t ≤ 1 / 2, f t = t / 2) ∧
    (∀ t, 1 / 2 + ε ≤ t → t ≤ 3 / 4 → f t = t - 1 / 4) ∧ ∀ t, 3 / 4 + ε ≤ t → f t = 2 * t - 1 := by
  obtain ⟨f, hf, hf', hlow, hup⟩ := BarNatan.Reparam.exists_step (φ := fun t => t / 2) (a := 0)
    (p := 1 / 2) (q := 1 / 2 + ε) (α := 1 / 2) (β := 0) (α' := 1) (β' := -(1 / 4))
    (contDiff_id.div_const 2) (fun t => by
      rw [((hasDerivAt_id' t).div_const 2).deriv]
      norm_num) (fun t _ => by ring) (by norm_num) one_pos (by norm_num) (by linarith)
    fun t ht => by linarith [ht.1]
  obtain ⟨g, hg, hg', hlow', hup'⟩ := BarNatan.Reparam.exists_step (a := 1 / 2 + ε) (p := 3 / 4)
    (q := 3 / 4 + ε) (α' := 2) (β' := -1) hf hf' hup one_pos two_pos (by linarith) (by linarith)
    fun t ht => by linarith [ht.1]
  refine ⟨g, hg, hg', fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩
  · rw [hlow' t (by linarith), hlow t ht]
  · rw [hlow' t ht', hup t ht]
    ring
  · rw [hup' t ht]
    ring

variable [T2Space S]

omit [FiniteDimensional ℝ E] in
/-- **Stacking is associative** up to isotopy. -/
theorem isIsotopic_of_isStack_assoc {T₁ : SkeinDiagram A B} {T₂ : SkeinDiagram B C}
    {T₃ : SkeinDiagram C D} {T₁₂ : SkeinDiagram A C} {T₂₃ : SkeinDiagram B D}
    {U U' : SkeinDiagram A D} (h₁₂ : T₁.IsStack T₂ T₁₂) (h : T₁₂.IsStack T₃ U)
    (h₂₃ : T₂.IsStack T₃ T₂₃) (h' : T₁.IsStack T₂₃ U') : U.IsIsotopic U' := by
  obtain ⟨ε₁, hε₁, e₁⟩ := exists_map_picture_eq T₁
  obtain ⟨ε₂, hε₂, e₂⟩ := exists_map_picture_eq T₂
  obtain ⟨ε₃, hε₃, e₃⟩ := exists_map_picture_eq T₃
  obtain ⟨f, hf, hf', f₁, f₂, f₃⟩ := exists_regroup
    (ε := min (min ε₂ ε₃) (1 / 2) / 4) (by positivity)
    (by linarith [min_le_right (min ε₂ ε₃) (1 / 2)])
  have m₂ : min (min ε₂ ε₃) (1 / 2) ≤ ε₂ := (min_le_left _ _).trans (min_le_left _ _)
  have m₃ : min (min ε₂ ε₃) (1 / 2) ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have m : min (min ε₂ ε₃) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h0 : f 0 = 0 := by rw [f₁ 0 (by norm_num)]; norm_num
  have h1 : f 1 = 1 := by rw [f₃ 1 (by linarith)]; norm_num
  refine Relation.EqvGen.symm _ _ ((U'.isIsotopic_changeHeight hf hf' h0 h1).trans _ _ _
    (SkeinDiagram.isIsotopic_of_picture_eq ?_))
  -- the changes of height of the three diagrams
  have hc : ∀ {a b : ℝ → ℝ}, Differentiable ℝ a → Differentiable ℝ b →
      ∀ P : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ),
      ((P.map (Prod.map id a) : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)).map
        (Prod.map id b) : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) =
          P.map (Prod.map id (b ∘ a)) := fun ha hb P =>
    RibbonPicture.map_map P (mdifferentiable_id.prodMap ha.mdifferentiable)
      (mdifferentiable_id.prodMap hb.mdifferentiable)
  have hp : ∀ {a b : ℝ → ℝ}, Differentiable ℝ a → Differentiable ℝ b → (∀ t, 0 < deriv a t) →
      (∀ t, 0 < deriv b t) → ∀ t, 0 < deriv (b ∘ a) t := fun ha hb ha' hb' t => by
    rw [deriv_comp t (hb _) (ha t)]
    exact mul_pos (hb' _) (ha' _)
  set low : ℝ → ℝ := fun t => t / 2 with hlow
  set up : ℝ → ℝ := fun t => (t + 1) / 2 with hup
  have dl : ∀ t, HasDerivAt low (1 / 2) t := fun t => (hasDerivAt_id' t).div_const 2
  have du : ∀ t, HasDerivAt up (1 / 2) t := fun t =>
    ((hasDerivAt_id' t).add_const (1 : ℝ)).div_const 2
  have Dl : Differentiable ℝ low := fun t => (dl t).differentiableAt
  have Du : Differentiable ℝ up := fun t => (du t).differentiableAt
  have Df : Differentiable ℝ f := hf.differentiable (by simp)
  have Pl : ∀ t, 0 < deriv low t := fun t => by rw [(dl t).deriv]; norm_num
  have Pu : ∀ t, 0 < deriv up t := fun t => by rw [(du t).deriv]; norm_num
  change U.picture = (T₁₂.picture.map (Prod.map id low)).union
    (T₃.picture.map (Prod.map id up)) at h
  change T₁₂.picture = (T₁.picture.map (Prod.map id low)).union
    (T₂.picture.map (Prod.map id up)) at h₁₂
  change U'.picture = (T₁.picture.map (Prod.map id low)).union
    (T₂₃.picture.map (Prod.map id up)) at h'
  change T₂₃.picture = (T₂.picture.map (Prod.map id low)).union
    (T₃.picture.map (Prod.map id up)) at h₂₃
  have f34 : f (3 / 4) = 1 / 2 := by rw [f₂ _ (by linarith) le_rfl]; norm_num
  rw [SkeinDiagram.picture_changeHeight, h, h₁₂, h', h₂₃]
  simp only [RibbonPicture.map_union, hc Dl Dl, hc Dl Du, hc Du Du, hc Du Dl, hc Dl Df,
    hc (Du.comp Dl) Df, hc (Du.comp Du) Df]
  rw [e₁ (f ∘ low) (low ∘ low) (Df.comp Dl) (hp Dl Df Pl hf') (Dl.comp Dl) (hp Dl Dl Pl Pl)
      (f₁ _ (by norm_num [low])) (f₁ _ (by norm_num [low]))
      fun t ht => f₁ _ (show t / 2 ≤ 1 / 2 by linarith [ht.2]),
    e₂ (f ∘ up ∘ low) (low ∘ up) (Df.comp (Du.comp Dl)) (hp (Du.comp Dl) Df (hp Dl Du Pl Pu) hf')
      (Dl.comp Du) (hp Du Dl Pu Pl) (by simp [up, low, f₁]) (by norm_num [up, low, f34])
      fun t ht => (f₂ ((t / 2 + 1) / 2) (by linarith [ht.1]) (by linarith [ht.2])).trans
        (show (t / 2 + 1) / 2 - 1 / 4 = (t + 1) / 2 / 2 by ring),
    e₃ (f ∘ up ∘ up) up (Df.comp (Du.comp Du)) (hp (Du.comp Du) Df (hp Du Du Pu Pu) hf') Du Pu
      (by norm_num [up, f34]) (by norm_num [up, h1])
      fun t ht => (f₃ (((t + 1) / 2 + 1) / 2) (by linarith [ht.1])).trans
        (show 2 * (((t + 1) / 2 + 1) / 2) - 1 = (t + 1) / 2 by ring)]
  refine Prod.ext ?_ ?_ <;> simp only [RibbonPicture.union, RibbonPicture.ribbons,
    RibbonPicture.coupons, union_assoc]

variable (I S V) in
/-- Ribbon diagrams with isotopy, stacks and vertical lines. -/
abbrev system : StackSystem where
  Obj := SkeinObject V I S
  Dia := SkeinDiagram
  Iso := SkeinDiagram.IsIsotopic
  IsStack := SkeinDiagram.IsStack
  IsUnit := SkeinDiagram.IsVerticalLines

omit [FiniteDimensional ℝ E] in
/-- Stacks of isotopic diagrams are isotopic. -/
theorem isIsotopic_of_isStack {T T₁ : SkeinDiagram A B} {T' T₁' : SkeinDiagram B C}
    {U U₁ : SkeinDiagram A C} (h : T.IsStack T' U) (h₁ : T₁.IsStack T₁' U₁) (hT : T.IsIsotopic T₁)
    (hT' : T'.IsIsotopic T₁') : U.IsIsotopic U₁ := by
  obtain ⟨U₂, hU, h₂⟩ := h.exists_isIsotopic hT hT'
  exact hU.trans _ _ _ (SkeinDiagram.isIsotopic_of_picture_eq (Eq.trans h₂ (Eq.symm h₁)))

variable (I S V) in
/-- Stacking is a composition law on the isotopy classes of ribbon diagrams. -/
theorem laws : (system I S V).Laws where
  exists_isStack T T' := T.exists_isStack T'
  exists_isUnit A := ⟨_, SkeinDiagram.isVerticalLines_lines A⟩
  isStack_unique h h' := .rel _ _ (isIsotopic_of_isStack h h' (.refl _) (.refl _))
  isStack_congr_left r h h' := .rel _ _ (isIsotopic_of_isStack h h' r (.refl _))
  isStack_congr_right r h h' := .rel _ _ (isIsotopic_of_isStack h h' (.refl _) r)
  isStack_assoc h₁₂ h h₂₃ h' := .rel _ _ (isIsotopic_of_isStack_assoc h₁₂ h h₂₃ h')
  isUnit_unique h h' := .rel _ _ (SkeinDiagram.isIsotopic_of_picture_eq (Eq.trans h (Eq.symm h')))
  isUnit_isStack {A B L T U} hL h := by
    obtain ⟨U', hU', h'⟩ := T.exists_isIsotopic_lines_isStack
    exact .rel _ _ ((isIsotopic_of_isStack h h' (SkeinDiagram.isIsotopic_of_picture_eq
      (Eq.trans hL (SkeinDiagram.isVerticalLines_lines A).symm)) (.refl _)).trans _ _ _ hU'.symm)
  isStack_isUnit {A B L T U} hL h := by
    obtain ⟨U', hU', h'⟩ := T.exists_isIsotopic_isStack_lines
    exact .rel _ _ ((isIsotopic_of_isStack h h' (.refl _) (SkeinDiagram.isIsotopic_of_picture_eq
      (Eq.trans hL (SkeinDiagram.isVerticalLines_lines B).symm))).trans _ _ _ hU'.symm)

variable {𝒟 : Type*} [Category 𝒟] (o : SkeinObject V I S → 𝒟)
  (c : ∀ {A B : SkeinObject V I S}, SkeinDiagram A B → (o A ⟶ o B))

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Morphisms given by ribbon diagrams that respect isotopy, stacks and vertical lines form a
functor. -/
theorem exists_functor (hi : ∀ {A B} {T T' : SkeinDiagram A B}, T.IsIsotopic T' → c T = c T')
    (hs : ∀ {A B C} {T : SkeinDiagram A B} {T' : SkeinDiagram B C} {U : SkeinDiagram A C},
      T.IsStack T' U → c T ≫ c T' = c U)
    (hl : ∀ {A} {T : SkeinDiagram A A}, T.IsVerticalLines → c T = 𝟙 (o A)) :
    ∃ F : RibbonIsotopyCategory V I S ⥤ 𝒟, (∀ A, F.obj (RibbonIsotopyCategory.obj A) = o A) ∧
      ∀ {A B} (T : SkeinDiagram A B), HEq (F.map (RibbonIsotopyCategory.mk T)) (c T) := by
  let P : Paths (SkeinObject V I S) ⥤ 𝒟 := Paths.lift { obj := o, map := fun T => c T }
  have hP : ∀ {A B} (T : SkeinDiagram A B), P.map (SkeinDiagram.pathOf T) = c T := fun T =>
    Paths.lift_toPath (V := SkeinObject V I S) { obj := o, map := fun T => c T } T
  refine ⟨CategoryTheory.Quotient.lift _ P fun A B p q r => ?_, fun _ => rfl, fun T =>
    heq_of_eq (hP T)⟩
  cases r with
  | isotopy h => rw [hP, hP, hi h]
  | @stack X Y Z T T' U h =>
    exact (P.map_comp _ _).trans ((congrArg₂ (fun (f : o X ⟶ o Y) (g : o Y ⟶ o Z) => f ≫ g) (hP T)
      (hP T')).trans ((hs h).trans (hP U).symm))
  | identity h => rw [hP, hl h, P.map_id]; rfl

/-- **The morphisms are isotopy classes**: two diagrams give one morphism exactly when they are
isotopic. -/
theorem mk_eq_mk_iff {T T' : SkeinDiagram A B} :
    RibbonIsotopyCategory.mk T = RibbonIsotopyCategory.mk T' ↔ T.IsIsotopic T' := by
  refine ⟨fun h => ?_, RibbonIsotopyCategory.mk_eq_mk⟩
  obtain ⟨F, -, hF⟩ := exists_functor (system I S V).obj (fun T => (system I S V).homMk T)
    (fun h => StackSystem.homMk_eq_of_iso (S := system I S V) h)
    (fun h => StackSystem.homMk_comp_homMk (S := system I S V) h)
    fun h => StackSystem.homMk_eq_id (S := system I S V) h
  have := (StackSystem.homMk_eq_homMk_iff (laws I S V) T T').1
    (eq_of_heq ((hF T).symm.trans ((heq_of_eq (congrArg F.map h)).trans (hF T'))))
  exact (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)).1 this

end Published3.Links.DiagramClasses
