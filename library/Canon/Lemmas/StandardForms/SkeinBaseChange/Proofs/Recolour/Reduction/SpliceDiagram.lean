/-
The diagrams that are put on the middles of ribbons.
-/
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.CouponCount
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Pair
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.SpliceExpr

/-!
# Diagrams for the middles of ribbons

Two colours of a ribbon joined by maps with scalar composites give, with a sign, one colour by
pairs. In such colours the middle of a ribbon is replaced by a coupon, or by a zigzag in which
the cap or the cup is a coupon, so that all signs at the new coupon are positive; in each of the
two colours the new diagram has the value of a straight ribbon.

## Main definitions

* `StandardForms.SkeinBaseChange.signedPair`: the pair of colours with a sign.
* `StandardForms.SkeinBaseChange.middleScalar`: the scalar of the top base of the new coupon.
* `StandardForms.SkeinBaseChange.IsMiddle`: what is asked of the new diagram.

## Main results

* `StandardForms.SkeinBaseChange.exists_middle`: the new diagrams exist.
* `StandardForms.SkeinBaseChange.IsMiddle.exists_leg`: every ribbon of such a diagram ends at
  the coupon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

section Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured points of a coupon with its legs are not at half height. -/
theorem coupon_height_ne {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.coupon X Y f).figure.1) : z.1.2.2 ≠ 1 / 2 := by
  rcases hz with (hz | hz) | hz
  · obtain ⟨j, s, hs, x, -, y, -, w, rfl⟩ := (mem_iSup_legFigure_iff _ _).1 hz
    simp only [leg, Bool.false_eq_true, if_false]
    intro h
    linarith [hs.2]
  · obtain ⟨j, s, hs, x, -, y, -, w, rfl⟩ := (mem_iSup_legFigure_iff _ _).1 hz
    simp only [leg, if_true]
    intro h
    linarith [hs.1]
  · exact hz.elim

/-- **No loose ribbon in a middle.** A diagram between two single points that is horizontal at
one place at most has no annulus; if moreover the two points differ in colour, or no ribbon is at
half height, every ribbon ends at a coupon. -/
theorem exists_leg_of_pointsIn {a b : C × Bool}
    (Λ : RibbonGraphB.Diagram (boundary (.of a)) (boundary (.of b))) {K : Set C} {p : ℝ × ℝ × ℝ}
    (hP : PointsIn Λ.figure K {p})
    (hsep : a.1 ≠ b.1 ∨ ∀ z ∈ Λ.figure.1, z.1.2.2 ≠ 1 / 2) (r : Fin Λ.graph.ribbons) :
    Λ.colouring.ribbon r ∈ K ∧ ∃ e c top, (r, e) ∈ Λ.graph.legs c top := by
  have hd : Differentiable ℝ (Λ.strand r) := (Λ.strand_contDiff r).differentiable (by simp)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((Λ.strand r s,
      (1 * outward (Λ.graph.dir r)) • deriv (Λ.strand r) s,
      (1 : ℝ) • Λ.framing r s + (0 : ℝ) • deriv (Λ.strand r) s, Λ.colouring.ribbon r) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ Λ.figure.1 :=
    fun s hs => ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(hP _ (hmem 0 h0)).1, ?_⟩
  set h : ℝ → ℝ := fun s => (Λ.strand r s).2.2 with hh
  have hder : ∀ s, HasDerivAt h (deriv (Λ.strand r) s).2.2 s := fun s =>
    ((hd s).hasDerivAt.snd).snd
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1, deriv h s = 0 → Λ.strand r s = p := fun s hs hz => by
    refine mem_singleton_iff.1 ((hP _ (hmem s hs)).2 ?_)
    rw [(hder s).deriv] at hz
    simp only [Prod.smul_snd, hz, smul_zero]
  have han : Λ.graph.annular r = false := by
    refine Bool.eq_false_iff.2 fun han => ?_
    have hper : Function.Periodic h 1 := fun s => by
      simp only [hh, (Λ.annular_periodic r han).1 s]
    have hc : Continuous h := (hd.continuous.snd).snd
    obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc.continuousOn
    obtain ⟨s₂, hs₂, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hc.continuousOn
    have hle : ∀ s, h s₂ ≤ h s ∧ h s ≤ h s₁ := fun s => by
      obtain ⟨t, ht, he⟩ := hper.exists_mem_Ico₀ one_pos s
      rw [he]
      exact ⟨hmin (Ico_subset_Icc_self ht), hmax (Ico_subset_Icc_self ht)⟩
    have e₁ := hflat s₁ hs₁
      (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => (hle s).2))
    have e₂ := hflat s₂ hs₂
      (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => (hle s).1))
    have hconst : h = fun _ => p.2.2 := funext fun s => by
      have := hle s
      simp only [hh, e₁, e₂] at this ⊢
      exact le_antisymm this.2 this.1
    have hall : ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand r s = p := fun s hs =>
      hflat s hs (by rw [hconst, deriv_const'])
    rcases (Λ.strand_injective r r 0 (1 / 2) h0 (by norm_num)
      ((hall 0 h0).trans (hall _ (by norm_num)).symm)).2 with h' | ⟨-, h'⟩
    · norm_num at h'
    · norm_num at h'
  by_contra hleg
  push Not at hleg
  obtain ⟨t₀, x₀, hx₀, hc₀, -, hp₀, -⟩ := Λ.free_end (r, false) ⟨han, hleg false⟩
  obtain ⟨t₁, x₁, hx₁, hc₁, -, hp₁, -⟩ := Λ.free_end (r, true) ⟨han, hleg true⟩
  have hne : t₀ ≠ t₁ := by
    rintro rfl
    obtain rfl : x₀ = x₁ := by
      cases t₀ <;> simp only [Bool.false_eq_true, if_false, if_true, boundary, point,
        mem_singleton_iff] at hx₀ hx₁ <;> exact hx₀.trans hx₁.symm
    rcases (Λ.strand_injective r r _ _ (level_mem_Icc false) (level_mem_Icc true)
      (hp₀.trans hp₁.symm)).2 with h' | ⟨h', -⟩
    · simp [level] at h'
    · simp [han] at h'
  rcases hsep with hab | hhalf
  · have hc := hc₀.symm.trans hc₁
    cases t₀ <;> cases t₁ <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, if_false,
      if_true, boundary, point, mem_singleton_iff] at hne hx₀ hx₁ <;> subst hx₀ hx₁
    exacts [hab hc, hab hc.symm]
  · obtain ⟨s, hs, hse⟩ : ∃ s ∈ Icc (0 : ℝ) 1, h s = 1 / 2 := by
      have e₀ : h 0 = level t₀ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hp₀
      have e₁ : h 1 = level t₁ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hp₁
      have hc : ContinuousOn h (uIcc 0 1) := ((hd.continuous.snd).snd).continuousOn
      have hv : (1 / 2 : ℝ) ∈ uIcc (h 0) (h 1) := by
        rw [e₀, e₁]
        cases t₀ <;> cases t₁ <;> simp [level, uIcc] at hne ⊢ <;> norm_num
      obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc hc hv
      exact ⟨s, by rwa [uIcc_of_le zero_le_one] at hs, hse⟩
    exact hhalf _ (hmem s hs) hse

end Diagram

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]

/-- Two colours joined by maps with scalar composites, with a sign. -/
def signedPair {X Y : C} (u : X ⟶ Y) (v : Y ⟶ X) (s : k) (huv : u ≫ v = s • 𝟙 X)
    (hvu : v ≫ u = s • 𝟙 Y) (σ : Bool) : ColourPair C k :=
  ⟨X, Y, u, v, s, [σ], huv, hvu⟩

/-- The scalar of the top base of the coupon that replaces the middle of a ribbon whose halves
have the signs `σ₀` below and `σ₁` above. -/
def middleScalar (s : k) (σ₀ σ₁ : Bool) : k :=
  if σ₀ = σ₁ then s else if σ₀ then 1 else s * s

variable [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An expression in colours by pairs fit for the middle of a ribbon: one coupon, which is
scaled, has positive signs, the scalar `x` on top and the scalar `s` of its own; the points have
the colours of the two ends and are horizontal at one place at most, and the two ends differ in
colour or no point is at half height. -/
structure IsMiddle (s x : k) {P Q : ColourPair C k} {d : Bool}
    (D : RibbonDiagramB (ColourPair C k) (.of (P, d)) (.of (Q, d))) : Prop where
  exists_arrow : ∃ κ a, D.figure.2 = {(κ, a)} ∧ ColourPair.IsScaled a ∧ ColourPair.IsAllUp a ∧
    a.right.scalar = x ∧ a.hom.weight = s
  exists_pointsIn : ∃ p, PointsIn D.figure {P, Q} {p}
  separated : P ≠ Q ∨ ∀ z ∈ D.figure.1, z.1.2.2 ≠ 1 / 2

/-- Every ribbon of a diagram drawn as a middle ends at the coupon and has the colour of one of
the two halves. -/
theorem IsMiddle.exists_leg {s x : k} {P Q : ColourPair C k} {d : Bool}
    {D : RibbonDiagramB (ColourPair C k) (.of (P, d)) (.of (Q, d))} (h : IsMiddle s x D)
    {Λ : RibbonGraphB.Diagram (boundary (.of (P, d))) (boundary (.of (Q, d)))}
    (hΛ : Λ.figure = D.figure) (r : Fin Λ.graph.ribbons) :
    Λ.colouring.ribbon r ∈ ({P, Q} : Set (ColourPair C k)) ∧
      ∃ e c top, (r, e) ∈ Λ.graph.legs c top := by
  obtain ⟨p, hp⟩ := h.exists_pointsIn
  exact exists_leg_of_pointsIn Λ (hΛ ▸ hp) (hΛ ▸ h.separated) r

/-- The coupons of a diagram drawn as a middle all have the colour of the coupon of the
expression, and there is just one. -/
theorem IsMiddle.exists_coupon {s x : k} {P Q : ColourPair C k} {d : Bool}
    {D : RibbonDiagramB (ColourPair C k) (.of (P, d)) (.of (Q, d))} (h : IsMiddle s x D)
    {Λ : RibbonGraphB.Diagram (boundary (.of (P, d))) (boundary (.of (Q, d)))}
    (hΛ : Λ.figure = D.figure) : Λ.graph.coupons = 1 ∧ ∀ c,
      ColourPair.IsScaled (Arrow.mk (Λ.colouring.coupon c)) ∧
        ColourPair.IsAllUp (Arrow.mk (Λ.colouring.coupon c)) ∧
        (Arrow.mk (Λ.colouring.coupon c)).right.scalar = x ∧
        (Arrow.mk (Λ.colouring.coupon c)).hom.weight = s := by
  obtain ⟨κ, a, hfig, ha⟩ := h.exists_arrow
  have h2 : Λ.couponFigure = {(κ, a)} := (congrArg Prod.snd hΛ).trans hfig
  refine ⟨by rw [← Λ.ncard_couponFigure, h2, ncard_singleton], fun c => ?_⟩
  have hc : Arrow.mk (Λ.colouring.coupon c) = a :=
    congrArg Prod.snd (mem_singleton_iff.1 (h2 ▸ mem_range_self c :
      (unitSquare.domRestrict (Λ.plaque c), Arrow.mk (Λ.colouring.coupon c)) ∈ ({(κ, a)} : Set _)))
  rw [hc]
  exact ha

section Middle

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (u : X ⟶ Y) (v : Y ⟶ X) (s : k)
  (huv : u ≫ v = s • 𝟙 X) (hvu : v ≫ u = s • 𝟙 Y)

/-- The middle of a ribbon that keeps its sense: a coupon coloured by identities. -/
theorem exists_middle_straight (d : Bool) :
    ∃ D : RibbonDiagramB (ColourPair C k) (.of (signedPair u v s huv hvu d, d))
        (.of (signedPair u v s huv hvu d, d)),
      IsMiddle s (middleScalar s d d) D ∧
      (∃ D₁ : RibbonDiagramB C (.of (X, d)) (.of (X, d)), eval θ D₁ = 𝟙 _ ∧
        D₁.figure = mapSpaceFigure (ColourPair.fst C k) D.figure) ∧
      ∃ D₂ : RibbonDiagramB C (.of (Y, d)) (.of (Y, d)), eval θ D₂ = 𝟙 _ ∧
        D₂.figure = mapSpaceFigure (ColourPair.snd C k) D.figure := by
  set P := signedPair u v s huv hvu d with hP
  set f : signedObj (P, d) ⟶ signedObj (P, d) := ⟨𝟙 _, 𝟙 _, (signedObj (P, d)).scalar⟩ with hf
  have harr : Arrow.mk ((rowIso (FreeMonoidalCategory.of (P, d))).hom ≫ f ≫
      (rowIso (FreeMonoidalCategory.of (P, d))).inv) = Arrow.mk f :=
    congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))
  have hs : (signedObj (P, d)).scalar = s := by cases d <;> rfl
  have hsigns : ∀ b ∈ (signedObj (P, d)).signs, b = true := by
    cases d
    · exact fun b hb => List.mem_singleton.1 (hb : b ∈ [true])
    · exact fun b hb => List.mem_singleton.1 (hb : b ∈ [true])
  refine ⟨RibbonDiagramB.coupon (.of (P, d)) (.of (P, d)) f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f, ?_, ?_, ⟨hsigns, hsigns⟩,
      hs.trans (by simp [middleScalar]), hs⟩
    · simp only [RibbonDiagramB.figure, Prod.snd_sup, sup_eq_union, Prod.snd_iSup, iSup_eq_iUnion,
        legFigure_snd, iUnion_empty, empty_union]
      exact congrArg (fun a => ({(unitSquare.domRestrict RibbonDiagramB.square, a)} : Set _)) harr
    · change _ ≫ 𝟙 _ ≫ _ = _ • 𝟙 _
      rw [Category.id_comp]
      exact (signedObj (P, d)).bwd_fwd
  · refine ⟨0, fun z hz => ?_⟩
    have h := pointsIn_coupon (X := .of (P, d)) (Y := .of (P, d)) f (K := {P, P})
      (by simp [ends]) z hz
    exact ⟨h.1, fun hf => (h.2 hf).elim⟩
  · exact Or.inr fun z hz =>
      coupon_height_ne (X := .of (P, d)) (Y := .of (P, d)) f hz
  · refine ⟨RibbonDiagramB.coupon (.of (X, d)) (.of (X, d)) (𝟙 _), eval_coupon _ _ _ _,
      mapSpaceFigure_coupon (ColourPair.fst C k) (X := .of (P, d)) (Y := .of (P, d)) ?_⟩
    refine (congrArg _ harr).trans ?_
    cases d <;> exact (congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id _))).symm
  · refine ⟨RibbonDiagramB.coupon (.of (Y, d)) (.of (Y, d)) (𝟙 _), eval_coupon _ _ _ _,
      mapSpaceFigure_coupon (ColourPair.snd C k) (X := .of (P, d)) (Y := .of (P, d)) ?_⟩
    refine (congrArg _ harr).trans ?_
    cases d <;> exact (congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- The middle of a ribbon between two top bases: a zigzag with an evaluation as a coupon. -/
theorem exists_middle_cap :
    ∃ D : RibbonDiagramB (ColourPair C k) (.of (signedPair u v s huv hvu true, true))
        (.of (signedPair u v s huv hvu false, true)),
      IsMiddle s (middleScalar s true false) D ∧
      (∃ D₁ : RibbonDiagramB C (.of (X, true)) (.of (X, true)), eval θ D₁ = 𝟙 _ ∧
        D₁.figure = mapSpaceFigure (ColourPair.fst C k) D.figure) ∧
      ∃ D₂ : RibbonDiagramB C (.of (Y, true)) (.of (Y, true)), eval θ D₂ = 𝟙 _ ∧
        D₂.figure = mapSpaceFigure (ColourPair.snd C k) D.figure := by
  set A := signedPair u v s huv hvu true with hA
  set B := signedPair u v s huv hvu false with hB
  set f : Bᘁ ⊗ A ⟶ 𝟙_ (ColourPair C k) := ⟨ε_ X Xᘁ, ε_ Y Yᘁ, s⟩ with hf
  refine ⟨capSplice A B f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := figure_capSplice_snd A B f
    refine ⟨κ, Arrow.mk f, hκ, ?_, ⟨fun b hb => ?_, fun b hb => (List.not_mem_nil hb).elim⟩,
      (show (1 : k) = middleScalar s true false by simp [middleScalar]), rfl⟩
    · change (uᘁ ⊗ₘ v) ≫ ε_ X Xᘁ ≫ 𝟙 _ = s • ε_ Y Yᘁ
      rw [Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc,
        rightAdjointMate_comp_evaluation, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        hvu, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    · change b ∈ [true, true] at hb
      simpa using hb
  · obtain ⟨p, hp⟩ := figure_capSplice_point A B f
    exact ⟨p, hp⟩
  · refine Or.inl fun h => ?_
    simpa [hA, hB, signedPair] using congrArg ColourPair.signs h
  · exact ⟨capSplice X X (ε_ X Xᘁ), eval_capSplice θ X,
      mapSpaceFigure_capSplice (ColourPair.fst C k) (A := A) (B := B) (f := f) rfl⟩
  · exact ⟨capSplice Y Y (ε_ Y Yᘁ), eval_capSplice θ Y,
      mapSpaceFigure_capSplice (ColourPair.snd C k) (A := A) (B := B) (f := f) rfl⟩

/-- The middle of a ribbon between two bottom bases: a zigzag with a coevaluation as a coupon. -/
theorem exists_middle_cup :
    ∃ D : RibbonDiagramB (ColourPair C k) (.of (signedPair u v s huv hvu false, true))
        (.of (signedPair u v s huv hvu true, true)),
      IsMiddle s (middleScalar s false true) D ∧
      (∃ D₁ : RibbonDiagramB C (.of (X, true)) (.of (X, true)), eval θ D₁ = 𝟙 _ ∧
        D₁.figure = mapSpaceFigure (ColourPair.fst C k) D.figure) ∧
      ∃ D₂ : RibbonDiagramB C (.of (Y, true)) (.of (Y, true)), eval θ D₂ = 𝟙 _ ∧
        D₂.figure = mapSpaceFigure (ColourPair.snd C k) D.figure := by
  set A := signedPair u v s huv hvu false with hA
  set B := signedPair u v s huv hvu true with hB
  set f : 𝟙_ (ColourPair C k) ⟶ B ⊗ Aᘁ := ⟨η_ X Xᘁ, η_ Y Yᘁ, s⟩ with hf
  refine ⟨cupSplice A B f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨κ, hκ⟩ := figure_cupSplice_snd A B f
    refine ⟨κ, Arrow.mk f, hκ, ?_, ⟨fun b hb => (List.not_mem_nil hb).elim, fun b hb => ?_⟩,
      (show s * s = middleScalar s false true by simp [middleScalar]), rfl⟩
    · change 𝟙 _ ≫ η_ X Xᘁ ≫ (u ⊗ₘ vᘁ) = s • η_ Y Yᘁ
      rw [Category.id_comp, MonoidalCategory.tensorHom_def', ← Category.assoc,
        coevaluation_comp_rightAdjointMate, Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, hvu, MonoidalLinear.smul_whiskerRight,
        Linear.comp_smul, MonoidalCategory.id_whiskerRight, Category.comp_id]
    · change b ∈ [true, true] at hb
      simpa using hb
  · obtain ⟨p, hp⟩ := figure_cupSplice_point A B f
    exact ⟨p, hp⟩
  · refine Or.inl fun h => ?_
    simpa [hA, hB, signedPair] using congrArg ColourPair.signs h
  · exact ⟨cupSplice X X (η_ X Xᘁ), eval_cupSplice θ X,
      mapSpaceFigure_cupSplice (ColourPair.fst C k) (A := A) (B := B) (f := f) rfl⟩
  · exact ⟨cupSplice Y Y (η_ Y Yᘁ), eval_cupSplice θ Y,
      mapSpaceFigure_cupSplice (ColourPair.snd C k) (A := A) (B := B) (f := f) rfl⟩

/-- **Middles exist** for halves with one sign when it is that of the boundary, and for halves
with two signs when the boundary points up. -/
theorem exists_middle {σ₀ σ₁ d : Bool} (h : (σ₀ = d ∧ σ₁ = d) ∨ (d = true ∧ σ₀ ≠ σ₁)) :
    ∃ D : RibbonDiagramB (ColourPair C k) (.of (signedPair u v s huv hvu σ₀, d))
        (.of (signedPair u v s huv hvu σ₁, d)),
      IsMiddle s (middleScalar s σ₀ σ₁) D ∧
      (∃ D₁ : RibbonDiagramB C (.of (X, d)) (.of (X, d)), eval θ D₁ = 𝟙 _ ∧
        D₁.figure = mapSpaceFigure (ColourPair.fst C k) D.figure) ∧
      ∃ D₂ : RibbonDiagramB C (.of (Y, d)) (.of (Y, d)), eval θ D₂ = 𝟙 _ ∧
        D₂.figure = mapSpaceFigure (ColourPair.snd C k) D.figure := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
  · exact exists_middle_straight θ u v s huv hvu _
  · cases σ₀ <;> cases σ₁
    exacts [absurd rfl hne, exists_middle_cup θ u v s huv hvu, exists_middle_cap θ u v s huv hvu,
      absurd rfl hne]

end Middle

end StandardForms.SkeinBaseChange

end
