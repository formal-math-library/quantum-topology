/-
Dots of diagrams made by insertion.
-/
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Models.StatementNotions.DotSlide.Cut

/-!
# Dots pass through insertions

A dot of the inserted diagram, seen through the ball in which it is inserted, is a dot of the
composite, and so is a dot of the outer diagram.  The value of the composite on the label of the
dot is then that of the outer diagram on the value of the inner one, the dot staying with the
diagram it lies on; a label of even homological degree passes the others without sign.

## Main results

* `Lasagna.Diagram.exists_isDottedOn_inner`, `Lasagna.Diagram.exists_isDottedOn_outer`: the dots.
* `Lasagna.Theory.of_evaluate_eq_of_dot_inner`, `Lasagna.Theory.of_evaluate_eq_of_dot_outer`:
  their values.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace Lasagna

namespace DotSlide

/-- A dot of the inserted diagram, among the balls of the composite. -/
def dotFirst (ι₁ ι₂ : Type) : Option ι₁ ⊕ ι₂ ≃ Option (ι₁ ⊕ ι₂) where
  toFun
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  invFun
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  left_inv := by rintro ((_ | a) | b) <;> rfl
  right_inv := by rintro (_ | a | b) <;> rfl

/-- A dot of the outer diagram, among the balls of the composite. -/
def dotSecond (ι₁ ι₂ : Type) : ι₁ ⊕ Option ι₂ ≃ Option (ι₁ ⊕ ι₂) where
  toFun
    | .inl a => some (.inl a)
    | .inr none => none
    | .inr (some b) => some (.inr b)
  invFun
    | none => .inr none
    | some (.inl a) => .inl a
    | some (.inr b) => .inr (some b)
  left_inv := by rintro (a | _ | b) <;> rfl
  right_inv := by rintro (_ | a | b) <;> rfl

/-- The exchange of the first two balls. -/
def swapDots (ι : Type) : Option (Option ι) ≃ Option (Option ι) where
  toFun
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  invFun
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  left_inv := by rintro (_ | _ | i) <;> rfl
  right_inv := by rintro (_ | _ | i) <;> rfl

/-- The order of a sum, unfolded. -/
theorem sumOrder_lt_iff {α β : Type} [LinearOrder α] [LinearOrder β] {a b : α ⊕ β} :
    @LT.lt _ (sumOrder α β).toPartialOrder.toPreorder.toLT a b ↔
      Sum.Lex (· < ·) (· < ·) a b :=
  Iff.rfl

/-- The order of an option on values. -/
theorem optionOrder_some_lt_iff {α : Type} [LinearOrder α] {a b : α} :
    @LT.lt _ (optionOrder α).toPartialOrder.toPreorder.toLT (some a) (some b) ↔ a < b :=
  WithBot.coe_lt_coe

/-- The element `none` is first. -/
theorem optionOrder_none_lt {α : Type} [LinearOrder α] (a : α) :
    @LT.lt _ (optionOrder α).toPartialOrder.toPreorder.toLT none (some a) :=
  WithBot.bot_lt_coe a

/-- Nothing comes before `none`. -/
theorem optionOrder_not_lt_none {α : Type} [LinearOrder α] (a : Option α) :
    ¬@LT.lt _ (optionOrder α).toPartialOrder.toPreorder.toLT a none :=
  WithBot.not_lt_bot a

/-- A dot of the inserted diagram stays first. -/
theorem strictMono_dotFirst (ι₁ ι₂ : Type) [LinearOrder ι₁] [LinearOrder ι₂] :
    @StrictMono (Option ι₁ ⊕ ι₂) (Option (ι₁ ⊕ ι₂))
      (@sumOrder (Option ι₁) ι₂ (optionOrder ι₁) _).toPartialOrder.toPreorder
      (@optionOrder (ι₁ ⊕ ι₂) (sumOrder ι₁ ι₂)).toPartialOrder.toPreorder (dotFirst ι₁ ι₂) := by
  intro x y h
  have h' := (@sumOrder_lt_iff _ _ (optionOrder ι₁) _ _ _).1 h
  rcases x with (_ | a) | c <;> rcases y with (_ | a') | c'
  · exact absurd (Sum.lex_inl_inl.1 h') (optionOrder_not_lt_none _)
  · exact @optionOrder_none_lt _ (sumOrder ι₁ ι₂) _
  · exact @optionOrder_none_lt _ (sumOrder ι₁ ι₂) _
  · exact absurd (Sum.lex_inl_inl.1 h') (optionOrder_not_lt_none _)
  · exact (@optionOrder_some_lt_iff _ (sumOrder ι₁ ι₂) _ _).2
      (sumOrder_lt_iff.2 (.inl (optionOrder_some_lt_iff.1 (Sum.lex_inl_inl.1 h'))))
  · exact (@optionOrder_some_lt_iff _ (sumOrder ι₁ ι₂) _ _).2 (sumOrder_lt_iff.2 (.sep _ _))
  · exact absurd h' Sum.lex_inr_inl
  · exact absurd h' Sum.lex_inr_inl
  · exact (@optionOrder_some_lt_iff _ (sumOrder ι₁ ι₂) _ _).2
      (sumOrder_lt_iff.2 (.inr (Sum.lex_inr_inr.1 h')))

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}
  {D : Diagram (fun b : Option ι => b.elim roundUnknot L) T}

/-- A surface of a diagram misses the interiors of its balls. -/
theorem notMem_image_ball {x : Space} (hx : x ∈ E₀.surface.carrier) (i : ι) :
    x ∉ (E₀.ball i).toFun '' ball 0 1 := fun hxb => by
  obtain ⟨p, -, rfl⟩ := (E₀.inter_image' i).subset ⟨hx, image_mono ball_subset_closedBall hxb⟩
  exact (E₀.ball i).sphereMap_notMem_image_ball p hxb

/-- The surface of a diagram crosses a dot ball along the round unknot. -/
theorem crosses_of_isDottedOn (h : E₀.IsDottedOn D) :
    E₀.surface.Crosses (D.ball none) roundUnknot := by
  obtain ⟨hc, hf, hn⟩ := D.crosses' none
  refine ⟨?_, fun v hv => ?_, fun v hv => (h.normal.subset (hn hv)).1⟩
  · refine Subset.antisymm ?_ fun y hy =>
      ⟨(h.carrier.subset (hc.superset hy).1).1, image_subset_range _ _ hy⟩
    rintro _ ⟨hy, q, rfl⟩
    exact hc.subset ⟨h.carrier.superset ⟨hy, (D.ball none).sphereMap_notMem_image_ball q⟩, q, rfl⟩
  · obtain ⟨a, ha, hq⟩ := hf v hv
    exact ⟨a, ha, (h.frames.subset hq).1⟩

variable {ι₁ : Type} [Finite ι₁] {L₁ : ι₁ → SphereLink} {K : SphereLink} {D₁ : Diagram L₁ K}
  {F₁ : Diagram (fun b : Option ι₁ => b.elim roundUnknot L₁) K}
  {b : Ball (Manifold.Orientation.euclidean 4)} {S₂ : SurfaceInSpace}

/-- A dot of an inserted surface leaves the union. -/
theorem isUnionAlong_dot (hu : Surface.IsUnionAlong b S₂ D₁.surface E₀.surface)
    (hS₂ : ∀ x ∈ S₂.carrier, x ∉ b.toFun '' ball 0 1) (h : D₁.IsDottedOn F₁)
    (hF : E₀.IsDottedOn D)
    (hb : EqOn (D.ball none).toFun (b.toFun ∘ (F₁.ball none).toFun) (closedBall 0 1)) :
    Surface.IsUnionAlong b S₂ F₁.surface D.surface := by
  set ψ := (F₁.ball none).toFun
  set B : Set Space := (D.ball none).toFun '' ball 0 1
  have hB : B = b.toFun '' (ψ '' ball 0 1) := by
    rw [← image_comp]
    exact image_congr fun x hx => hb (ball_subset_closedBall hx)
  have hψ : ψ '' ball 0 1 ⊆ ball 0 1 :=
    (image_mono ball_subset_closedBall).trans (F₁.image_subset' none)
  have hout : ∀ x ∈ S₂.carrier, x ∉ B := fun x hx hxB =>
    hS₂ x hx (image_mono hψ (hB.subset hxB))
  have hin : ∀ z ∈ D₁.surface.carrier, b.toFun z ∈ B ↔ z ∈ ψ '' ball 0 1 := fun z hz => by
    obtain ⟨U, -, hU, -, hinj, -⟩ := b.exists_open'
    rw [hB]
    refine ⟨?_, mem_image_of_mem _⟩
    rintro ⟨y, hy, e⟩
    rwa [← hinj (hU (ball_subset_closedBall (hψ hy))) (hU (D₁.carrier_subset' hz)) e]
  obtain ⟨huc, huf, hun⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.carrier, huc, h.carrier, union_sdiff_distrib]
    refine congrArg₂ (· ∪ ·) (Subset.antisymm sdiff_subset fun x hx => ⟨hx, hout x hx⟩) ?_
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, ⟨hz, fun hzψ => hx ((hin z hz).2 hzψ)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzψ⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun hx => hzψ ((hin z hz).1 hx)⟩
  · rw [hF.frames, huf, h.frames]
    ext q
    constructor
    · rintro ⟨hq | ⟨q, hq, rfl⟩, hqB⟩
      · exact Or.inl hq
      · exact Or.inr ⟨q, ⟨hq, fun hz =>
          hqB ((hin _ (D₁.surface.proj_mem_carrier_of_mem_frames hq).1).2 hz)⟩, rfl⟩
    · rintro (hq | ⟨q, ⟨hq, hqψ⟩, rfl⟩)
      · exact ⟨Or.inl hq, hout _ (S₂.proj_mem_carrier_of_mem_frames hq).1⟩
      · exact ⟨Or.inr ⟨q, hq, rfl⟩, fun hz =>
          hqψ ((hin _ (D₁.surface.proj_mem_carrier_of_mem_frames hq).1).1 hz)⟩
  · rw [hF.normal, hun, h.normal]
    ext q
    constructor
    · rintro ⟨hq | ⟨q, hq, rfl⟩, hqB⟩
      · exact Or.inl hq
      · exact Or.inr ⟨q, ⟨hq, fun hz =>
          hqB ((hin _ (D₁.surface.proj_mem_carrier_of_mem_normal hq)).2 hz)⟩, rfl⟩
    · rintro (hq | ⟨q, ⟨hq, hqψ⟩, rfl⟩)
      · exact ⟨Or.inl hq, hout _ (S₂.proj_mem_carrier_of_mem_normal hq)⟩
      · exact ⟨Or.inr ⟨q, hq, rfl⟩, fun hz =>
          hqψ ((hin _ (D₁.surface.proj_mem_carrier_of_mem_normal hq)).1 hz)⟩

/-- A dot of an inserted surface is one of the union. -/
theorem exists_dot_of_isUnionAlong (hu : Surface.IsUnionAlong b S₂ D₁.surface E₀.surface)
    (hS₂ : ∀ x ∈ S₂.carrier, x ∉ b.toFun '' ball 0 1)
    (hfree : b.toFun '' freeRegion D₁ ⊆ freeRegion E₀) (h : D₁.IsDottedOn F₁) :
    ∃ D : Diagram (fun c : Option ι => c.elim roundUnknot L) T, E₀.IsDottedOn D ∧
      EqOn (D.ball none).toFun (b.toFun ∘ (F₁.ball none).toFun) (closedBall 0 1) ∧
      ∀ i, D.ball (some i) = E₀.ball i := by
  obtain ⟨U, hU, hUb, hsm, hinj, hpres, -⟩ := b.exists_open'
  set ψ := F₁.ball none
  have hψF : ψ.image ⊆ freeRegion D₁ := dot_image_subset_freeRegion h.ball_eq
  obtain ⟨χ, hχ⟩ := ψ.exists_image hU ((hψF.trans sdiff_subset).trans
      (ball_subset_closedBall.trans hUb)) hsm hinj (fun x hx _ => hpres x hx)
    fun _ _ _ => BoundarylessManifold.isInteriorPoint
  have himg : χ.image = b.toFun '' ψ.image := by
    rw [Ball.image, Ball.image, hχ, image_comp]
  obtain ⟨huc, huf, hun⟩ := hu
  have hmem : ∀ z ∈ freeRegion D₁, b.toFun z ∈ E₀.surface.carrier ↔ z ∈ D₁.surface.carrier := by
    intro z hz
    rw [huc]
    refine ⟨?_, fun h => Or.inr (mem_image_of_mem _ h)⟩
    rintro (hS | ⟨y, hy, e⟩)
    · exact absurd (mem_image_of_mem b.toFun hz.1) (hS₂ _ hS)
    · rwa [← hinj (hUb (D₁.carrier_subset' hy)) (hUb (ball_subset_closedBall hz.1)) e]
  obtain ⟨hc, hf, hn⟩ := crosses_of_isDottedOn h
  have hsph : χ.sphereMap = b.toFun ∘ ψ.sphereMap :=
    funext fun p => congrFun hχ (p : Space)
  have hψs : ∀ p : sphere (0 : Space) 1, ψ.sphereMap p ∈ freeRegion D₁ := fun p =>
    hψF (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hbd : ∀ z ∈ freeRegion D₁, MDifferentiableAt (𝓡 4) (𝓡 4) b.toFun z := fun z hz =>
    b.mdifferentiableAt_toFun (ball_subset_closedBall hz.1)
  have htm : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
      tangentMap (𝓡 3) (𝓡 4) χ.sphereMap v =
        tangentMap (𝓡 4) (𝓡 4) b.toFun (tangentMap (𝓡 3) (𝓡 4) ψ.sphereMap v) := fun v => by
    rw [hsph]
    exact tangentMap_comp_at v (hbd _ (hψs v.proj)) (ψ.mdifferentiableAt_sphereMap v.proj)
  suffices χ.image ⊆ freeRegion E₀ ∧ χ.image ∩ E₀.surface.carrier = χ.toFun '' flatDisc ∧
      E₀.surface.Crosses χ roundUnknot by
    obtain ⟨D, hD, hDb, hDs⟩ :=
      Diagram.exists_isDottedOn_of_crosses χ this.1 this.2.1 this.2.2
    exact ⟨D, hD, hDb ▸ fun x _ => congrFun hχ x, hDs⟩
  refine ⟨?_, ?_, ?_, fun v hv => ?_, ?_⟩
  · rw [himg]
    exact (image_mono hψF).trans hfree
  · rw [himg, hχ, image_comp]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact mem_image_of_mem _ (h.inter.subset ⟨hz, (hmem z (hψF hz)).1 hy⟩)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz', hzS⟩ := h.inter.superset hz
      exact ⟨mem_image_of_mem _ hz', (hmem z (hψF hz')).2 hzS⟩
  · rw [hsph, image_comp]
    ext y
    constructor
    · rintro ⟨hy, p, rfl⟩
      exact mem_image_of_mem _ (hc.subset ⟨(hmem _ (hψs p)).1 hy, p, rfl⟩)
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(hmem _ (hψs p)).2 (hc.superset (mem_image_of_mem _ hp)).1, p, rfl⟩
  · obtain ⟨a, ha, hq⟩ := hf v hv
    refine ⟨a, ha, huf.superset (Or.inr ⟨_, hq, Prod.ext ?_ (htm v).symm⟩)⟩
    rw [hχ]
    exact (tangentMap_comp_at (⟨v.proj, a⟩ : TangentBundle (𝓡 4) Space) (hbd _ (hψs v.proj))
      (ψ.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact hun.superset (Or.inr ⟨_, hn (mem_image_of_mem _ hv), (htm v).symm⟩)

/-- A label of even homological degree passes the balls of the inserted diagram without sign. -/
theorem koszulSign_dotSecond {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁]
    [LinearOrder ι₂] (d : ι₁ ⊕ Option ι₂ → ℤ × ℤ) (hd : Even (d (.inr none)).1) :
    @koszulSign _ _ _ (@sumOrder ι₁ (Option ι₂) _ (optionOrder ι₂))
      (@optionOrder (ι₁ ⊕ ι₂) (sumOrder ι₁ ι₂)) (dotSecond ι₁ ι₂) d = 1 := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  let := sumOrder ι₁ (Option ι₂)
  let := optionOrder (ι₁ ⊕ ι₂)
  refine koszulSign_eq_one fun i j hij hji => ?_
  have hij' := (@sumOrder_lt_iff _ _ _ (optionOrder ι₂) _ _).1 hij
  rcases i with a | _ | b <;> rcases j with a' | _ | b'
  · exact absurd (Sum.lex_inl_inl.1 hij')
      (Sum.lex_inl_inl.1 (sumOrder_lt_iff.1 (optionOrder_some_lt_iff.1 hji))).asymm
  · exact hd.mul_left _
  · exact absurd (sumOrder_lt_iff.1 (optionOrder_some_lt_iff.1 hji)) Sum.lex_inr_inl
  · exact absurd hij' Sum.lex_inr_inl
  · exact hd.mul_left _
  · exact hd.mul_right _
  · exact absurd hij' Sum.lex_inr_inl
  · exact hd.mul_left _
  · exact absurd (optionOrder_some_lt_iff.1 (Sum.lex_inr_inr.1 hij'))
      (Sum.lex_inr_inr.1 (sumOrder_lt_iff.1 (optionOrder_some_lt_iff.1 hji))).asymm

/-- A label of even homological degree exchanges with the one before it without sign. -/
theorem koszulSign_swapDots {ι : Type} [Fintype ι] [LinearOrder ι]
    (d : Option (Option ι) → ℤ × ℤ) (hd : Even (d (some none)).1) :
    @koszulSign _ _ _ (@optionOrder (Option ι) (optionOrder ι))
      (@optionOrder (Option ι) (optionOrder ι)) (swapDots ι) d = 1 := by
  let := optionOrder ι
  let := optionOrder (Option ι)
  refine koszulSign_eq_one fun i j hij hji => ?_
  rcases i with _ | _ | a <;> rcases j with _ | _ | b
  · exact absurd hij (optionOrder_not_lt_none _)
  · exact hd.mul_left _
  · exact absurd (optionOrder_some_lt_iff.1 hji) (optionOrder_not_lt_none _)
  · exact absurd hij (optionOrder_not_lt_none _)
  · exact hd.mul_right _
  · exact hd.mul_right _
  · exact absurd hij (optionOrder_not_lt_none _)
  · exact hd.mul_left _
  · exact absurd (optionOrder_some_lt_iff.1 (optionOrder_some_lt_iff.1 hij))
      (optionOrder_some_lt_iff.1 (optionOrder_some_lt_iff.1 hji)).asymm

/-- The union left by a dot on the outer surface. -/
theorem isUnionAlong_outer {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K T : SphereLink} {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    {F₂ : Diagram (fun b : Option (Option ι₂) =>
      b.elim roundUnknot fun i : Option ι₂ => i.elim K L₂) T}
    {F : Diagram (fun b : Option (ι₁ ⊕ ι₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T}
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₂.IsDottedOn F₂)
    (hF : D.IsDottedOn F) (hb : EqOn (F.ball none).toFun (F₂.ball none).toFun (closedBall 0 1)) :
    Surface.IsUnionAlong (F₂.ball (some none)) F₂.surface D₁.surface F.surface := by
  obtain ⟨huc, huf, hun⟩ := hins.2.2
  set B : Set Space := (F₂.ball none).toFun '' ball 0 1
  have hB : (F.ball none).toFun '' ball 0 1 = B :=
    image_congr fun x hx => hb (ball_subset_closedBall hx)
  have hφ : (F₂.ball none).image ⊆ freeRegion D₂ := dot_image_subset_freeRegion h.ball_eq
  have hout : ∀ z ∈ D₁.surface.carrier, (D₂.ball none).toFun z ∉ B := fun z hz hzB =>
    (hφ (image_mono ball_subset_closedBall hzB)).2
      (mem_iUnion.2 ⟨none, mem_image_of_mem _ (D₁.carrier_subset' hz)⟩)
  have hd : ∀ v : TangentBundle (𝓡 4) Space, v.proj ∈ closedBall (0 : Space) 1 →
      tangentMap (𝓡 4) (𝓡 4) (F₂.ball (some none)).toFun v =
        tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun v := fun v hv =>
    tangentMap_eq_of_eqOn_closedBall (h.ball_eq none) hv
      ((F₂.ball (some none)).mdifferentiableAt_toFun hv) ((D₂.ball none).mdifferentiableAt_toFun hv)
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.carrier, huc, h.carrier, hB, union_sdiff_distrib,
      image_congr fun z hz => h.ball_eq none (D₁.carrier_subset' hz)]
    refine congrArg₂ (· ∪ ·) rfl (Subset.antisymm sdiff_subset ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem _ hz, hout z hz⟩
  · have hp := fun q hq => D₁.surface.proj_mem_carrier_of_mem_frames (p := q) hq
    rw [hF.frames, huf, h.frames, hB, image_congr fun q hq =>
      show Prod.map (tangentMap (𝓡 4) (𝓡 4) (F₂.ball (some none)).toFun)
          (tangentMap (𝓡 4) (𝓡 4) (F₂.ball (some none)).toFun) q =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun)
          (tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun) q from
        Prod.ext (hd _ (D₁.carrier_subset' (hp q hq).1)) (hd _ (D₁.carrier_subset' (hp q hq).2))]
    ext q
    constructor
    · rintro ⟨hq | hq, hqB⟩
      exacts [Or.inl ⟨hq, hqB⟩, Or.inr hq]
    · rintro (hq | ⟨q, hq, rfl⟩)
      exacts [⟨Or.inl hq.1, hq.2⟩, ⟨Or.inr ⟨q, hq, rfl⟩, hout _ (hp q hq).1⟩]
  · have hp := fun q hq => D₁.surface.proj_mem_carrier_of_mem_normal (v := q) hq
    rw [hF.normal, hun, h.normal, hB,
      image_congr fun q hq => hd q (D₁.carrier_subset' (hp q hq))]
    ext q
    constructor
    · rintro ⟨hq | hq, hqB⟩
      exacts [Or.inl ⟨hq, hqB⟩, Or.inr hq]
    · rintro (hq | ⟨q, hq, rfl⟩)
      exacts [⟨Or.inl hq.1, hq.2⟩, ⟨Or.inr ⟨q, hq, rfl⟩, hout _ (hp q hq)⟩]

end DotSlide

/-- A diagram with its balls renamed, the links given up to equality. -/
theorem Diagram.exists_rename {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink}
    {L' : ι' → SphereLink} {T : SphereLink} (D : Diagram L T) (e : ι' ≃ ι)
    (h : ∀ i, L' i = L (e i)) :
    ∃ D' : Diagram L' T, (∀ i, D'.ball i = D.ball (e i)) ∧ D'.surface = D.surface := by
  obtain rfl : L' = fun i => L (e i) := funext h
  exact ⟨D.reindex e, fun _ => rfl, rfl⟩

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']
  {R : Type} [CommRing R] {N : ℕ}

/-- Renamed balls cost the sign of the renaming. -/
theorem Theory.of_evaluate_eq_of_renamed (A : Theory.{0} R N) {L : ι → SphereLink}
    {L' : ι' → SphereLink} {T : SphereLink} (D : Diagram L T) (D' : Diagram L' T) (e : ι ≃ ι')
    (hb : ∀ i, EqOn (D'.ball (e i)).toFun (D.ball i).toFun (closedBall 0 1))
    (hS : D'.surface.carrier = D.surface.carrier ∧ D'.surface.frames = D.surface.frames ∧
      D'.surface.normal = D.surface.normal)
    (hL : ∀ i, L' (e i) = L i) {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ} (hd : ∀ i, d' (e i) = d i)
    {v : ∀ i, A.space (L i) (d i)} {v' : ∀ i, A.space (L' i) (d' i)}
    (hv : ∀ i, HEq (v' (e i)) (v i)) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d') (A.evaluate D' d' v') =
      (koszulSign e d : ℤ) •
        DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  refine A.of_evaluate_eq_of_isCarriedTo D D' (f := Diffeomorph.refl _ _ ∞) (e := e)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨?_, ?_, ?_, fun i => ?_, fun i p => (hb i (sphere_subset_closedBall p.2)).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) fun i => Theory.of_eq_of_transport_refl (hL i) (hd i) (hv i) _ _
  · simpa [Diffeomorph.coe_refl] using hS.1.symm
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hS.2.1.symm
  · simpa [tangentMap_id, Diffeomorph.coe_refl] using hS.2.2.symm
  · simp only [Diffeomorph.coe_refl, image_id]
    exact ((hb i).image_eq).symm
  · rw [hL i]
    exact (L i).isMappedTo_refl

section Insertion

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Diagram L₁ K} {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Diagram (Sum.elim L₁ L₂) T}
  {F₁ : Diagram (fun b : Option ι₁ => b.elim roundUnknot L₁) K}
  {F₂ : Diagram (fun b : Option (Option ι₂) =>
    b.elim roundUnknot fun i : Option ι₂ => i.elim K L₂) T}

/-- **A dot of the inserted diagram** is one of the composite. -/
theorem Diagram.exists_isDottedOn_inner
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₁.IsDottedOn F₁) :
    ∃ F : Diagram (fun b : Option (ι₁ ⊕ ι₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T,
      D.IsDottedOn F ∧
      EqOn (F.ball none).toFun ((D₂.ball none).toFun ∘ (F₁.ball none).toFun) (closedBall 0 1) := by
  suffices (D₂.ball none).toFun '' DotSlide.freeRegion D₁ ⊆ DotSlide.freeRegion D by
    obtain ⟨F, hF, hb, -⟩ := DotSlide.exists_dot_of_isUnionAlong hins.2.2
      (fun x hx => DotSlide.notMem_image_ball hx none) this h
    exact ⟨F, hF, hb⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨D₂.image_subset' none (mem_image_of_mem _ (ball_subset_closedBall hz.1)), fun hzU => ?_⟩
  obtain ⟨j | j, y, hy, e⟩ := mem_iUnion.1 hzU
  · obtain ⟨U, -, hU, -, hinj, -⟩ := (D₂.ball none).exists_open'
    rw [hins.1 j y hy] at e
    have hy' : (D₁.ball j).toFun y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ball_subset_closedBall (D₁.image_subset' j (mem_image_of_mem _ hy))
    exact hz.2 (mem_iUnion.2
      ⟨j, y, hy, hinj (hU hy') (hU (ball_subset_closedBall hz.1)) e⟩)
  · rw [hins.2.1 j y hy] at e
    exact disjoint_left.1 (D₂.disjoint' (Option.some_ne_none j))
      ⟨y, hy, e⟩ (mem_image_of_mem _ (ball_subset_closedBall hz.1))

/-- **A dot of the outer diagram** is one of the composite. -/
theorem Diagram.exists_isDottedOn_outer
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₂.IsDottedOn F₂) :
    ∃ F : Diagram (fun b : Option (ι₁ ⊕ ι₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T,
      D.IsDottedOn F ∧ F.ball none = F₂.ball none := by
  set φ := F₂.ball none
  have hφ : φ.image ⊆ DotSlide.freeRegion D₂ := DotSlide.dot_image_subset_freeRegion h.ball_eq
  have hoff : ∀ x ∈ φ.image, x ∉ (D₂.ball none).toFun '' D₁.surface.carrier := fun x hx hx' =>
    (hφ hx).2 (mem_iUnion.2 ⟨none, image_mono D₁.carrier_subset' hx'⟩)
  have hiff : ∀ x ∈ φ.image, x ∈ D.surface.carrier ↔ x ∈ D₂.surface.carrier := fun x hx =>
    ⟨fun hx' => (hins.2.2.1.subset hx').resolve_right (hoff x hx),
      fun hx' => hins.2.2.1.superset (Or.inl hx')⟩
  have hsph : ∀ p, φ.sphereMap p ∈ φ.image := fun p =>
    mem_image_of_mem _ (sphere_subset_closedBall p.2)
  obtain ⟨hc, hf, hn⟩ := DotSlide.crosses_of_isDottedOn h
  suffices φ.image ⊆ DotSlide.freeRegion D ∧ φ.image ∩ D.surface.carrier = φ.toFun '' flatDisc ∧
      D.surface.Crosses φ roundUnknot by
    obtain ⟨F, hF, hFb, -⟩ := Diagram.exists_isDottedOn_of_crosses φ this.1 this.2.1 this.2.2
    exact ⟨F, hF, hFb⟩
  refine ⟨fun x hx => ⟨(hφ hx).1, fun hxU => ?_⟩, ?_, ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨j | j, y, hy, rfl⟩ := mem_iUnion.1 hxU
    · rw [hins.1 j y hy] at hx
      exact (hφ hx).2 (mem_iUnion.2 ⟨none, mem_image_of_mem _
        (ball_subset_closedBall (D₁.image_subset' j (mem_image_of_mem _ hy)))⟩)
    · rw [hins.2.1 j y hy] at hx
      exact (hφ hx).2 (mem_iUnion.2 ⟨some j, mem_image_of_mem _ hy⟩)
  · rw [← h.inter]
    ext x
    exact ⟨fun hx => ⟨hx.1, (hiff x hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (hiff x hx.1).2 hx.2⟩⟩
  · rw [← hc]
    ext x
    constructor <;> rintro ⟨hx, p, rfl⟩
    exacts [⟨(hiff _ (hsph p)).1 hx, p, rfl⟩, ⟨(hiff _ (hsph p)).2 hx, p, rfl⟩]
  · obtain ⟨a, ha, hq⟩ := hf v hv
    exact ⟨a, ha, hins.2.2.2.1.superset (Or.inl hq)⟩
  · exact fun v hv => hins.2.2.2.2.superset (Or.inl (hn hv))

variable [LinearOrder ι₁] [LinearOrder ι₂] {R : Type} [CommRing R] {N : ℕ}

/-- The value of the composite on a dot of the inserted diagram is that of the outer diagram on
the value of the inserted diagram on the dot. -/
theorem Theory.of_evaluate_eq_of_dot_inner (A : Theory.{0} R N)
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₁.IsDottedOn F₁)
    {F : Diagram (fun b : Option (ι₁ ⊕ ι₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T}
    (hF : D.IsDottedOn F)
    (hb : EqOn (F.ball none).toFun ((D₂.ball none).toFun ∘ (F₁.ball none).toFun) (closedBall 0 1))
    {p : ℤ × ℤ} (x : A.space roundUnknot p) {d₁ : ι₁ → ℤ × ℤ} (v₁ : ∀ i, A.space (L₁ i) (d₁ i))
    {d₂ : ι₂ → ℤ × ℤ} (v₂ : ∀ i, A.space (L₂ i) (d₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder (ι₁ ⊕ ι₂)
    letI := optionOrder ι₁
    letI := optionOrder ι₂
    DirectSum.of (fun q => A.space T q)
        (F.surface.degree N fun b : Option (ι₁ ⊕ ι₂) => b.elim p (Sum.elim d₁ d₂))
        (A.evaluate F (fun b : Option (ι₁ ⊕ ι₂) => b.elim p (Sum.elim d₁ d₂)) fun b =>
          match b with
          | none => x
          | some (.inl i) => v₁ i
          | some (.inr i) => v₂ i) =
      DirectSum.of (fun q => A.space T q)
        (D₂.surface.degree N fun i : Option ι₂ =>
          i.elim (F₁.surface.degree N fun b : Option ι₁ => b.elim p d₁) d₂)
        (A.evaluate D₂ (fun i : Option ι₂ =>
            i.elim (F₁.surface.degree N fun b : Option ι₁ => b.elim p d₁) d₂) fun i =>
          match i with
          | none => A.evaluate F₁ (fun b : Option ι₁ => b.elim p d₁) fun b =>
            match b with
            | none => x
            | some j => v₁ j
          | some j => v₂ j) := by
  let := optionOrder ι₁
  let := optionOrder ι₂
  let := sumOrder ι₁ ι₂
  let := optionOrder (ι₁ ⊕ ι₂)
  let := sumOrder (Option ι₁) ι₂
  obtain ⟨G, hGb, hGS⟩ := F.exists_rename
    (L' := Sum.elim (fun b : Option ι₁ => b.elim roundUnknot L₁) L₂) (DotSlide.dotFirst ι₁ ι₂)
    (by rintro ((_ | a) | b) <;> rfl)
  have hi : IsInsertion F₁ D₂.ball D₂.surface G.ball G.surface := by
    refine ⟨?_, fun j y hy => ?_, ?_⟩
    · rintro (_ | j) y hy <;> rw [hGb]
      · exact hb hy
      · refine (hF.ball_eq (.inl j) hy).trans ((hins.1 j y hy).trans ?_)
        rw [h.ball_eq j hy]
    · rw [hGb]
      exact (hF.ball_eq (.inr j) hy).trans (hins.2.1 j y hy)
    · rw [hGS]
      exact DotSlide.isUnionAlong_dot hins.2.2 (fun x hx => DotSlide.notMem_image_ball hx none)
        h hF hb
  refine Eq.trans ?_ (A.evaluate_comp' F₁ D₂ G hi (fun b : Option ι₁ => b.elim p d₁) d₂
    (fun b => match b with
      | none => x
      | some j => v₁ j) v₂)
  refine (A.of_evaluate_eq_of_renamed G F (DotSlide.dotFirst ι₁ ι₂) (fun i y _ => by rw [hGb])
    ⟨by rw [hGS], by rw [hGS], by rw [hGS]⟩ ?_ ?_ ?_).trans
    (by rw [koszulSign_of_strictMono (DotSlide.strictMono_dotFirst ι₁ ι₂), Units.val_one, one_smul])
  · rintro ((_ | a) | b) <;> rfl
  · rintro ((_ | a) | b) <;> rfl
  · rintro ((_ | a) | b) <;> exact HEq.rfl

/-- The value of the composite on a dot of the outer diagram, its label of even homological
degree, is that of the dotted outer diagram on the value of the inserted one. -/
theorem Theory.of_evaluate_eq_of_dot_outer (A : Theory.{0} R N)
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (h : D₂.IsDottedOn F₂)
    {F : Diagram (fun b : Option (ι₁ ⊕ ι₂) => b.elim roundUnknot (Sum.elim L₁ L₂)) T}
    (hF : D.IsDottedOn F)
    (hb : EqOn (F.ball none).toFun (F₂.ball none).toFun (closedBall 0 1))
    {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) {d₁ : ι₁ → ℤ × ℤ}
    (v₁ : ∀ i, A.space (L₁ i) (d₁ i)) {d₂ : ι₂ → ℤ × ℤ} (v₂ : ∀ i, A.space (L₂ i) (d₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder (ι₁ ⊕ ι₂)
    letI := optionOrder ι₂
    letI := optionOrder (Option ι₂)
    DirectSum.of (fun q => A.space T q)
        (F.surface.degree N fun b : Option (ι₁ ⊕ ι₂) => b.elim p (Sum.elim d₁ d₂))
        (A.evaluate F (fun b : Option (ι₁ ⊕ ι₂) => b.elim p (Sum.elim d₁ d₂)) fun b =>
          match b with
          | none => x
          | some (.inl i) => v₁ i
          | some (.inr i) => v₂ i) =
      DirectSum.of (fun q => A.space T q)
        (F₂.surface.degree N fun b : Option (Option ι₂) =>
          b.elim p fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
        (A.evaluate F₂ (fun b : Option (Option ι₂) =>
            b.elim p fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂) fun b =>
          match b with
          | none => x
          | some none => A.evaluate D₁ d₁ v₁
          | some (some j) => v₂ j) := by
  let := optionOrder ι₂
  let := optionOrder (Option ι₂)
  let := sumOrder ι₁ ι₂
  let := optionOrder (ι₁ ⊕ ι₂)
  let := sumOrder ι₁ (Option ι₂)
  obtain ⟨G₂, hG₂b, hG₂S⟩ := F₂.exists_rename
    (L' := fun i : Option (Option ι₂) => i.elim K fun b : Option ι₂ => b.elim roundUnknot L₂)
    (DotSlide.swapDots ι₂) (by rintro (_ | _ | j) <;> rfl)
  obtain ⟨G, hGb, hGS⟩ := F.exists_rename
    (L' := Sum.elim L₁ fun b : Option ι₂ => b.elim roundUnknot L₂) (DotSlide.dotSecond ι₁ ι₂)
    (by rintro (a | _ | b) <;> rfl)
  have hi : IsInsertion D₁ G₂.ball G₂.surface G.ball G.surface := by
    refine ⟨fun j y hy => ?_, ?_, ?_⟩
    · rw [hGb, hG₂b]
      refine (hF.ball_eq (.inl j) hy).trans ((hins.1 j y hy).trans (Eq.symm ?_))
      exact h.ball_eq none (ball_subset_closedBall (D₁.image_subset' j (mem_image_of_mem _ hy)))
    · rintro (_ | j) y hy <;> rw [hGb, hG₂b]
      · exact hb hy
      · exact (hF.ball_eq (.inr j) hy).trans ((hins.2.1 j y hy).trans (h.ball_eq (some j) hy).symm)
    · rw [hGS, hG₂b, hG₂S]
      exact DotSlide.isUnionAlong_outer hins h hF hb
  have hF₂ := A.of_evaluate_eq_of_renamed (d := fun i : Option (Option ι₂) =>
      i.elim (D₁.surface.degree N d₁) fun b : Option ι₂ => b.elim p d₂)
    (d' := fun b : Option (Option ι₂) =>
      b.elim p fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
    (v := fun i => match i with
      | none => A.evaluate D₁ d₁ v₁
      | some none => x
      | some (some j) => v₂ j)
    (v' := fun b => match b with
      | none => x
      | some none => A.evaluate D₁ d₁ v₁
      | some (some j) => v₂ j)
    G₂ F₂ (DotSlide.swapDots ι₂) (fun i y _ => by rw [hG₂b])
    ⟨by rw [hG₂S], by rw [hG₂S], by rw [hG₂S]⟩ (by rintro (_ | _ | j) <;> rfl)
    (by rintro (_ | _ | j) <;> rfl) (by rintro (_ | _ | j) <;> exact HEq.rfl)
  rw [DotSlide.koszulSign_swapDots _ hp, Units.val_one, one_smul] at hF₂
  refine Eq.trans ?_ ((A.evaluate_comp' D₁ G₂ G hi d₁ (fun b : Option ι₂ => b.elim p d₂) v₁
    fun b => match b with
      | none => x
      | some j => v₂ j).trans (Eq.trans ?_ hF₂.symm))
  · refine (A.of_evaluate_eq_of_renamed G F (DotSlide.dotSecond ι₁ ι₂) (fun i y _ => by rw [hGb])
      ⟨by rw [hGS], by rw [hGS], by rw [hGS]⟩ ?_ ?_ ?_).trans
      (by rw [DotSlide.koszulSign_dotSecond (Sum.elim d₁ fun b : Option ι₂ => b.elim p d₂) hp,
        Units.val_one, one_smul])
    · rintro (a | _ | b) <;> rfl
    · rintro (a | _ | b) <;> rfl
    · rintro (a | _ | b) <;> exact HEq.rfl
  · congr 2
    funext i
    rcases i with _ | _ | j <;> rfl

end Insertion

end Lasagna

end
