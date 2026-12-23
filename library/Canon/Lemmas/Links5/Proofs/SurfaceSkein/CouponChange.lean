/-
Ribbon diagrams of a surface with other parameters on their coupons.
-/
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureFamily

/-!
# Ribbon diagrams of a surface with other parameters on their coupons

The square of a coupon may be given other parameters that fix its corners and its places and keep
the directions there.  The new diagram is isotopic to the old one, since the changes of parameter of
the square are isotopic to the identity.

## Main definitions and results

* `Links5.SurfaceSkein.reparamCoupons`: a ribbon graph with other parameters on its coupons.
* `Links5.SurfaceSkein.exists_isIsotopic_coupons`: the diagram with other parameters on its coupons
  is isotopic to the old one.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour EmbeddedRibbonGraph IsSquareDiffeo
  IsSquareIsotopic TangleEnd differential paramSquare)

section Graph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The ribbon graph `T` with the parameters `R` on its coupons. -/
def reparamCoupons (T : EmbeddedRibbonGraph κ Coupon I M) (R : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ)
    (hR : ∀ c, IsSquareDiffeo (range (T.label c).portPoint) (R c)) :
    EmbeddedRibbonGraph κ Coupon I M :=
  have him : ∀ c, (T.coupon c ∘ R c) '' Icc (0 : ℝ × ℝ) 1 = T.coupon c '' Icc (0 : ℝ × ℝ) 1 :=
    fun c => (image_comp _ _ _).trans (congrArg _ (hR c).bijOn.image_eq)
  { T with
    coupon := fun c => T.coupon c ∘ R c
    smooth_coupon := fun c => (T.smooth_coupon c).comp (contMDiff_iff_contDiff.2 (hR c).smooth)
    immersed_coupon := fun c p hp v w hvw => by
      have hd := (hR c).smooth.differentiable (by simp)
      exact (hR c).injective_fderiv p hp (T.immersed_coupon c _ ((hR c).bijOn.mapsTo hp)
        ((T.differential_coupon_comp c hd p v).symm.trans
          (hvw.trans (T.differential_coupon_comp c hd p w))))
    injOn_coupon := fun x hx y hy hxy => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.injOn_coupon (x₁ := (x.1, R x.1 x.2))
        (x₂ := (y.1, R y.1 y.2)) ((hR x.1).bijOn.mapsTo hx) ((hR y.1).bijOn.mapsTo hy) hxy)
      obtain ⟨c, p⟩ := x
      obtain ⟨c', q⟩ := y
      obtain rfl : c = c' := h1
      exact Prod.ext rfl ((hR c).bijOn.injOn hx hy h2)
    loop_notMem_coupon := fun i s c => (him c).symm ▸ T.loop_notMem_coupon i s c
    edge_notMem_coupon := fun i t ht c => (him c).symm ▸ T.edge_notMem_coupon i t ht c
    end_notMem_coupon := fun i b e h c => (him c).symm ▸ T.end_notMem_coupon i b e h c
    attached := fun i b c p hx => by
      obtain ⟨h1, h2, hat, a, d, ha, had, hv, hn⟩ := T.attached i b c p hx
      have hp : R c ((T.label c).portPoint p) = (T.label c).portPoint p :=
        (hR c).fixed (.inr ⟨p, rfl⟩)
      obtain ⟨δ, hδ, hδe⟩ := (hR c).axis _ ⟨p, rfl⟩
      obtain ⟨α, hα, hαe⟩ := (hR c).horizontal_axis ⟨p, rfl⟩
      have hd := fun w => T.differential_coupon_comp c ((hR c).smooth.differentiable (by simp))
        ((T.label c).portPoint p) w
      rw [hp] at hd
      let D : ℝ × ℝ →L[ℝ] E := differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) ((T.label c).portPoint p)
      refine ⟨h1, h2, hat.trans (congrArg (T.coupon c) hp.symm), a / δ, d / α, ?_, ?_, ?_, ?_⟩
      · exact (div_pos ha hδ).trans_eq (by split <;> ring)
      · calc a / δ * (d / α) = (a * d) / (δ * α) := by ring
          _ < 0 := div_neg_of_neg_of_pos had (mul_pos hδ hα)
      · rw [hd, hδe, show ((0, δ) : ℝ × ℝ) = δ • ((0 : ℝ), (1 : ℝ)) by simp]
        refine hv.trans ?_
        show a • D (0, 1) = (a / δ) • D (δ • ((0 : ℝ), (1 : ℝ)))
        rw [map_smul, smul_smul, div_mul_cancel₀ _ hδ.ne']
      · rw [hd, hαe, show ((α, 0) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) by simp]
        refine hn.trans ?_
        show d • D (1, 0) = (d / α) • D (α • ((1 : ℝ), (0 : ℝ)))
        rw [map_smul, smul_smul, div_mul_cancel₀ _ hα.ne'] }

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- The changes of parameter of all coupons of a diagram. -/
abbrev CouponChange (T : SkeinDiagram X Y) : Type :=
  {R : Fin T.graph.numCoupons → ℝ × ℝ → ℝ × ℝ //
    ∀ c, IsSquareDiffeo (range (T.graph.label c).portPoint) (R c)}

namespace CouponChange

variable {T : SkeinDiagram X Y}

/-- The diagram with other parameters on its coupons. -/
def diagram (R : CouponChange T) : SkeinDiagram X Y where
  graph := reparamCoupons T.graph R.1 R.2
  free_end := T.free_end
  collar := by
    obtain ⟨η, h0, h1, h⟩ := T.collar
    refine ⟨η, h0, h1, Prod.ext (congrArg Prod.fst h :) ?_⟩
    have h2 : {c ∈ T.picture.coupons | ∃ p, c.1 p ∈ {z : S × ℝ | z.2 ∉ Ioo η (1 - η)}} = ∅ :=
      (congrArg Prod.snd h).trans (empty_union _)
    refine Eq.trans (eq_empty_of_forall_notMem ?_) (empty_union _).symm
    rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    exact (h2 ▸ ⟨⟨c, rfl⟩, ⟨R.1 c p, (R.2 c).bijOn.mapsTo p.2⟩, hp⟩ :
      ((fun q : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c q), T.graph.label c) ∈ (∅ : Set _))

/-- The diagram has the strands, the labels and the colours of the old one. -/
theorem hasPieces (R : CouponChange T) : R.diagram.graph.HasPieces T.graph T.graph.loop T.graph.edge
    fun c => T.graph.coupon c ∘ R.1 c :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The picture depends only on the parameters on the squares. -/
theorem picture_eq {R R' : CouponChange T} (h : ∀ c, EqOn (R.1 c) (R'.1 c) paramSquare) :
    R.diagram.picture = R'.diagram.picture :=
  Canon.EmbeddedRibbonGraph.HasPieces.ofGraph_eq (T := R'.diagram.graph)
    (R.hasPieces.congr (fun _ _ => rfl) (fun _ _ _ => rfl) fun c _ hp =>
      congrArg (T.graph.coupon c) (h c hp))

open Classical in
/-- A change of parameter of one coupon in place of the given one. -/
def update (R : CouponChange T) (c : Fin T.graph.numCoupons) {f : ℝ × ℝ → ℝ × ℝ}
    (hf : IsSquareDiffeo (range (T.graph.label c).portPoint) f) : CouponChange T :=
  ⟨Function.update R.1 c f, fun d => by
    rcases eq_or_ne d c with rfl | hd
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hd]
      exact R.2 d⟩

/-- Diagrams whose parameters on one coupon are isotopic and agree on the others are isotopic. -/
theorem isIsotopic_of_isSquareIsotopic [T2Space S] {c : Fin T.graph.numCoupons}
    {a b : ℝ × ℝ → ℝ × ℝ} (h : IsSquareIsotopic (range (T.graph.label c).portPoint) a b) :
    ∀ {R R' : CouponChange T}, (∀ d ≠ c, R.1 d = R'.1 d) → EqOn (R.1 c) a paramSquare →
      EqOn (R'.1 c) b paramSquare → R.diagram.IsIsotopic R'.diagram := by
  have heq : ∀ {a : ℝ × ℝ → ℝ × ℝ} {R R' : CouponChange T}, (∀ d ≠ c, R.1 d = R'.1 d) →
      EqOn (R.1 c) a paramSquare → EqOn (R'.1 c) a paramSquare →
        R.diagram.picture = R'.diagram.picture := fun {a R R'} hd h h' => picture_eq fun d => by
    rcases eq_or_ne d c with rfl | hdc
    exacts [h.trans h'.symm, hd d hdc ▸ eqOn_refl _ _]
  induction h with
  | rel a b h =>
    intro R R' hd ha hb
    obtain ⟨f, hf, hfd, h0, h1⟩ := h
    have hfam : SkeinDiagram.IsPictureFamily X Y fun s => (R.update c (hfd s)).diagram.picture := by
      refine ⟨T, fun i q => T.graph.loop i q.2, fun i q => T.graph.edge i q.2,
        fun d q => T.graph.coupon d ((R.update c (hfd q.1)).1 d q.2),
        ⟨fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
          fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
          fun d => (T.graph.smooth_coupon d).comp ?_, fun s => ⟨_, (R.update c (hfd s)).hasPieces⟩⟩,
        fun s U hU => Canon.EmbeddedRibbonGraph.HasPieces.ofGraph_eq
          (T := (R.update c (hfd s)).diagram.graph) hU⟩
      refine contMDiff_iff_contDiff.2 ?_
      rcases eq_or_ne d c with rfl | hdc
      · simpa [update] using hf
      · simp only [update, Function.update_of_ne hdc]
        exact (R.2 d).smooth.comp contDiff_snd
    refine hfam.isIsotopic (heq (a := a) (fun d hdc => ?_) ha ?_)
      (heq (a := b) (fun d hdc => ?_) hb ?_)
    · simp [update, Function.update_of_ne hdc]
    · simpa [update] using h0
    · simp [update, Function.update_of_ne hdc, hd d hdc]
    · simpa [update] using h1
  | refl a => exact fun hd ha hb => SkeinDiagram.isIsotopic_of_picture_eq (heq hd ha hb)
  | symm a b _ ih => exact fun hd ha hb => .symm _ _ (ih (fun d h => (hd d h).symm) hb ha)
  | trans a m b h _ ih ih' =>
    intro R R' hd ha hb
    obtain ⟨m', hm, he⟩ := (Canon.IsSquareIsotopic.agrees_iff h).1 ⟨R.1 c, R.2 c, ha⟩
    refine .trans _ (R.update c hm).diagram _ (ih (fun d hdc => ?_) ha ?_)
      (ih' (fun d hdc => ?_) ?_ hb)
    · simp [update, Function.update_of_ne hdc]
    · simpa [update] using he
    · simp [update, Function.update_of_ne hdc, hd d hdc]
    · simpa [update] using he

/-- **A diagram with other parameters on its coupons is isotopic to the old one.** -/
theorem isIsotopic [T2Space S] (R : CouponChange T) : T.IsIsotopic R.diagram := by
  classical
  suffices ∀ (s : Finset (Fin T.graph.numCoupons)) (Q : CouponChange T), (∀ c ∉ s, Q.1 c = id) →
      T.IsIsotopic Q.diagram from
    this Finset.univ R fun c hc => absurd (Finset.mem_univ c) hc
  intro s
  induction s using Finset.induction with
  | empty =>
    intro Q hQ
    refine SkeinDiagram.isIsotopic_of_picture_eq (Eq.symm ?_)
    refine Canon.EmbeddedRibbonGraph.HasPieces.ofGraph_eq (T := T.graph)
      (Q.hasPieces.congr (fun _ _ => rfl) (fun _ _ _ => rfl) fun c p _ => ?_)
    simp [hQ c (Finset.notMem_empty c)]
  | insert c s _ ih =>
    intro Q hQ
    have hid : IsSquareDiffeo (range (T.graph.label c).portPoint) id :=
      { smooth := contDiff_id
        bijOn := bijOn_id _
        injective_fderiv := fun p _ => by rw [fderiv_id]; exact fun v w e => e
        fixed := fun _ _ => rfl
        mem_side := (T.graph.label c).mem_side_portPoint
        axis := fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩ }
    refine .trans _ _ _ (ih (Q.update c hid) fun d hd => ?_)
      (.symm _ _ (isIsotopic_of_isSquareIsotopic (Q.2 c).isSquareIsotopic_id
        (fun d hdc => ?_) (eqOn_refl _ _) ?_))
    · rcases eq_or_ne d c with rfl | hdc
      · simp [update]
      · simpa [update, Function.update_of_ne hdc] using hQ d (by simp [hdc, hd])
    · simp [update, Function.update_of_ne hdc]
    · simp [update, eqOn_refl]

end CouponChange

/-- **Other parameters on the coupons** of a diagram give a diagram that is isotopic to it. -/
theorem exists_isIsotopic_coupons [T2Space S] {T : SkeinDiagram X Y}
    {R : Fin T.graph.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (T.graph.label c).portPoint) (R c)) :
    ∃ T₁ : SkeinDiagram X Y, T.IsIsotopic T₁ ∧
      T₁.graph.HasPieces T.graph T.graph.loop T.graph.edge fun c => T.graph.coupon c ∘ R c :=
  ⟨_, CouponChange.isIsotopic ⟨R, hR⟩, CouponChange.hasPieces ⟨R, hR⟩⟩

end Links5.SurfaceSkein

end
