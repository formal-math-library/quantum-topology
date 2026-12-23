/-
Composites with the parts moved by an isotopy.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Shift
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Elements
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Composites with the parts moved by an isotopy

An isotopy of the manifold of a composite, supported off the graphs of both parts, moves these
parts.  The same coloured cobordism is then composed of them, if the isotopy moves the thickened
arcs along themselves only.

## Main results

* `Supplements.GraphHQFT.exists_moved`: the composite.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
open HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

theorem range_comp_inter {A B Y Z : Type*} {D : Y → Z} (hD : Injective D) {f : A → Y} {g : B → Y}
    {E : Type*} {l : E → Y} (h : range f ∩ range g = range l) :
    range (D ∘ f) ∩ range (D ∘ g) = range (D ∘ l) := by
  rw [range_comp, range_comp, range_comp, ← image_inter hD, h]

theorem range_comp_union {A B Y Z : Type*} {D : Y → Z} (hD : Surjective D) {f : A → Y} {g : B → Y}
    (h : range f ∪ range g = univ) : range (D ∘ f) ∪ range (D ∘ g) = univ := by
  rw [range_comp, range_comp, ← image_union, h, image_univ_of_surjective hD]

section Maps

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h h' : Q.mapClass.Rep}

/-- Tracks differ by the same element for homotopic maps, if their ends are fixed. -/
theorem differsBy_of_homotopicRel {A : Set ↥Q.graph.supportᶜ} (H : h.1.1.HomotopicRel h'.1.1 A)
    {q : Q.Point} (hq : q.1 ∈ A) {w' : ↥Q.graph.supportᶜ} (hw : w' ∈ A)
    {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {a : G} (ha : GGraph.DiffersBy φ h' g γ' γ a) :
    GGraph.DiffersBy φ h g γ' γ a := by
  have h₁ : GGraph.DiffersBy φ h h' γ' γ' 1 := by
    refine ⟨(H.fst_eq_snd hw).symm, ?_⟩
    have aux : ∀ {y z z' : X} (e : z = z') (β : Path.Homotopic.Quotient y z'),
        (β.cast rfl e).trans (β.symm.cast e rfl) = .refl y := by
      rintro y z _ rfl β
      simp
    have h₂ : GGraph.image h γ' = (GGraph.image h' γ').cast rfl (H.fst_eq_snd hw) :=
      (map_eq_of_fixed H hq hw (h.1.2 _ q.2).symm rfl (h'.1.2 _ q.2).symm (H.fst_eq_snd hw)
        γ').trans (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm
    rw [h₂, aux]
    exact map_one φ
  exact one_mul a ▸ DiffersBy.comp h₁ ha

/-- A part whose embedding is followed by a map that moves the arcs along themselves. -/
theorem isPart_comp {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
    {D : Q.space.W → Q.space.W} (hD : MapsTo D ((𝓡∂ (2 + 1)).interior Q.space.W)
      ((𝓡∂ (2 + 1)).interior Q.space.W))
    (hc : ∀ c, ∀ p ∈ box, D (Q.graph.coupon (coupon c) p) = Q.graph.coupon (coupon c) p)
    (ha : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
      D (Q.graph.arc (arc r) (p.1, t, p.2.2)) = Q.graph.arc (arc r) p ∧ (t = p.2.1 ∨
        ∃ e, P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
          j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W ∧
            |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2))
    (hm : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = D (j w) →
      h'.1.1 w' = g.1.1 w) : GGraph.IsPart g h' (D ∘ j) arc coupon := by
  refine ⟨F.1, fun c p hp => ?_, fun r p hp => ?_, hm⟩
  · rw [← hc c p hp]
    exact congrArg D (F.2.1 c hp)
  · obtain ⟨t, ht, h, H⟩ := ha r p hp
    obtain ⟨t', ht', h', H'⟩ := F.2.2.1 r (p.1, t, p.2.2) ⟨hp.1, ht, hp.2.2⟩
    refine ⟨t', ht', h.symm.trans (congrArg D h'), ?_⟩
    rcases H with rfl | ⟨e, h₁, h₂, h₃, h₄⟩
    · exact H'.imp_right fun ⟨e, h₁, h₂, h₃⟩ => ⟨e, h₁, hD h₂, h₃⟩
    · refine .inr ⟨e, h₁, hD h₂, h₃, ?_⟩
      rcases H' with rfl | ⟨e', -, -, h₅, h₆⟩
      · exact h₄
      · obtain rfl : e = e' := by
          have h₄ := abs_lt.1 h₄
          have h₅ := abs_lt.1 h₅
          cases e <;> cases e' <;> norm_num [level] at h₄ h₅ ⊢ <;> linarith
        exact h₆

end Maps

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- The points that the tracks of a coloured graph join. -/
def trackEnds (Q : GGraph X x) : Set ↥Q.graph.supportᶜ :=
  Subtype.val ⁻¹' (basePoints Q ∪ copies Q)

/-- A part of a coloured graph, with another embedding and a homotopic map. -/
def movePart {P Q : ColouredXGraph S φ} {h h' : Q.mapClass.Rep} {j j' : P.space.W → Q.space.W}
    (F : P.Part Q h j) (hj : IsClosedEmbedding j')
    (hs : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j')
    (ho : P.space.orientation.IsPreserving Q.space.orientation j')
    (hb : KeepsBoundary j') (hp : MapsTo j' P.points Q.points)
    (H : GGraph.IsPart F.map h' j' F.arc F.coupon)
    (hh : h.1.1.HomotopicRel h'.1.1 (trackEnds Q.toXGraph)) : P.Part Q h' j' :=
  have hd : ∀ {q : Q.Point} {s : Q.graph.Stratum} (γ' : Q.Track q s) {p : P.Point}
      {s' : P.graph.Stratum} (γ : P.Track p s') {a : G},
      GGraph.DiffersBy φ h' F.map γ' γ a → GGraph.DiffersBy φ h F.map γ' γ a :=
    fun {q s} _ {_ _} _ {_} ha => differsBy_of_homotopicRel hh (.inl q.2) (.inr ⟨s, rfl⟩) ha
  { isClosedEmbedding := hj
    contMDiff := hs
    isPreserving := ho
    keepsBoundary := hb
    mapsTo_points := hp
    map := F.map
    arc := F.arc
    coupon := F.coupon
    isPart := H
    colourIso {_ _} γ' {_ _} γ hr a ha := F.colourIso γ' γ hr a (hd γ' γ ha)
    colourIso_detour {_ _ _} β γ' γ'' hγ {_ _} γ hr a b hb ha hba :=
      F.colourIso_detour β γ' γ'' hγ γ hr a b hb (hd γ' γ ha) (hd γ'' γ hba)
    colourIso_detour' {_ _} γ' {_ _ _} β γ γ'' hγ hr a b hb ha hab :=
      F.colourIso_detour' γ' β γ γ'' hγ hr a b hb (hd γ' γ'' ha) (hd γ' γ hab)
    hom_eq {_ _ _} γ' γ a ha := F.hom_eq γ' γ a (hd γ' γ ha) }

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (K : P.Composite R Q) {Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W}

theorem isPreserving_toFun {W : HQFT.Cobordism.{0} 2} (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W) :
    W.orientation.IsPreserving W.orientation (Ψ.toFun 1) :=
  (HQFT.ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
    (Manifold.Orientation.preserves_of_diffeomorph_family _ Ψ.diffeo Ψ.contMDiff_toFun
      Ψ.diffeo_zero 1)

/-- The manifold is glued from both parts after the move. -/
def moveGluing (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W) :
    XCobordism.Gluing P.bare R.bare Q.bare
      ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, P.isPreserving_seam R,
        P.image_basepoints_seam R, fun _ => rfl⟩ where
  j₀ := Ψ.toFun 1 ∘ K.j₀
  j₁ := Ψ.toFun 1 ∘ K.j₁
  isClosedEmbedding₀ := (Ψ.diffeo 1).toHomeomorph.isClosedEmbedding.comp K.isClosedEmbedding₀
  isClosedEmbedding₁ := (Ψ.diffeo 1).toHomeomorph.isClosedEmbedding.comp K.isClosedEmbedding₁
  contMDiff₀ := (Ψ.contMDiff 1).comp K.contMDiff₀
  contMDiff₁ := (Ψ.contMDiff 1).comp K.contMDiff₁
  isPreserving₀ := (isPreserving_toFun Ψ).comp K.isPreserving₀
    (fun _ => (Ψ.contMDiff 1).mdifferentiableAt (by simp))
    fun _ => K.contMDiff₀.mdifferentiableAt (by simp)
  isPreserving₁ := (isPreserving_toFun Ψ).comp K.isPreserving₁
    (fun _ => (Ψ.contMDiff 1).mdifferentiableAt (by simp))
    fun _ => K.contMDiff₁.mdifferentiableAt (by simp)
  glue m := congrArg (Ψ.toFun 1) (K.glue m)
  range_inter := range_comp_inter (Ψ.diffeo 1).injective K.range_inter
  range_union := range_comp_union (Ψ.diffeo 1).surjective K.range_union
  base₀ := K.base₀
  base₁ := K.base₁
  incl₀_comp m := (congrArg (Ψ.toFun 1) (K.incl₀_comp m)).trans
    (Ψ.fixed_of_mem_boundary 1 (Q.space.range_union.subset (.inl ⟨_, rfl⟩)))
  incl₁_comp m := (congrArg (Ψ.toFun 1) (K.incl₁_comp m)).trans
    (Ψ.fixed_of_mem_boundary 1 (Q.space.range_union.subset (.inr ⟨_, rfl⟩)))
  charMap₀ _ := rfl
  charMap₁ _ := rfl

/-- The isotopy `Ψ` fixes the graphs of both parts, with the ends of the tracks and the coupons, and
moves the thickened arcs along themselves only. -/
structure IsClear (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W) : Prop where
  graphs : Disjoint Ψ.support (bothGraphs K)
  ends : Disjoint Ψ.support (basePoints Q.toXGraph ∪ copies Q.toXGraph)
  coupon : ∀ c, (∀ a, (K.junction a).coupon ≠ c) → ∀ p ∈ box,
    Ψ.toFun 1 (Q.graph.coupon c p) = Q.graph.coupon c p
  arc : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    Ψ.toFun 1 (Q.graph.arc r (p.1, t, p.2.2)) = Q.graph.arc r p ∧ (t = p.2.1 ∨ ∃ a top e,
      (r, e) ∈ Q.graph.legs (K.junction a).coupon top ∧ |p.2.1 - level e| < 1 / 2 ∧
        |t - level e| < 1 / 2)

variable {K} (hΨ : IsClear K Ψ)

include hΨ

/-- The map that is put together from those of both parts, after the move. -/
theorem IsClear.exists_rep : ∃ h : Q.mapClass.Rep,
    K.gluedMap.1.1.HomotopicRel h.1.1 (trackEnds Q.toXGraph) ∧
      (∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
        (w' : Q.space.W) = Ψ.toFun 1 (K.j₀ (w : P.space.W)) → h.1.1 w' = K.part₀.map.1.1 w) ∧
      ∀ (w : ↥R.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
        (w' : Q.space.W) = Ψ.toFun 1 (K.j₁ (w : R.space.W)) → h.1.1 w' = K.part₁.map.1.1 w := by
  obtain ⟨g, hg⟩ := exists_isWhole K
  have hoff : ∀ t, ∀ w ∉ Q.graph.support, Ψ.invFun t w ∉ bothGraphs K := fun t w hw h =>
    hw (bothGraphs_subset K ((Ψ.right_inv t w).symm.trans
      (Ψ.fixed t _ (disjoint_right.1 hΨ.graphs h)) ▸ h))
  let H : C(I × ↥Q.graph.supportᶜ, X) :=
    ⟨fun p => g ⟨Ψ.invFun p.1 p.2, hoff _ _ p.2.2⟩, g.continuous.comp
      ((Ψ.contMDiff_invFun.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩
  let f : C(↥Q.graph.supportᶜ, X) := H.comp ⟨fun w => (1, w), by fun_prop⟩
  let T : K.gluedMap.1.1.HomotopyRel f (trackEnds Q.toXGraph) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left w := (congrArg g (Subtype.ext (Ψ.invFun_zero _))).trans (hg.apply w)
      map_one_left w := rfl
      prop' t w hw := (congrArg g (Subtype.ext (Ψ.inv_fixed _ (disjoint_right.1 hΨ.ends hw)))).trans
        (hg.apply w) }
  refine ⟨GGraph.movedRep K.gluedMap T (preimage_mono subset_union_left), ⟨T⟩, fun w w' h => ?_,
    fun w w' h => ?_⟩
  · refine Eq.trans (congrArg g (Subtype.ext ?_)) (hg.left w)
    exact (congrArg (Ψ.invFun 1) h).trans (Ψ.left_inv 1 _)
  · refine Eq.trans (congrArg g (Subtype.ext ?_)) (hg.right w)
    exact (congrArg (Ψ.invFun 1) h).trans (Ψ.left_inv 1 _)

theorem IsClear.apply_eq {w : Q.space.W} (hw : w ∈ bothGraphs K) : Ψ.toFun 1 w = w :=
  Ψ.fixed 1 _ (disjoint_right.1 hΨ.graphs hw)

/-- A part after the move. -/
def IsClear.part {P : ColouredXGraph S φ} {j : P.space.W → Q.space.W}
    (F : P.Part Q.toColouredXGraph K.gluedMap j) (hF : ∀ a c, (K.junction a).coupon ≠ F.coupon c)
    (hF' : ∀ a top r e, (F.arc r, e) ∈ Q.graph.legs (K.junction a).coupon top →
      P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
        j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W) {h : Q.mapClass.Rep}
    (hh : K.gluedMap.1.1.HomotopicRel h.1.1 (trackEnds Q.toXGraph))
    (hm : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
      (w' : Q.space.W) = Ψ.toFun 1 (j w) → h.1.1 w' = F.map.1.1 w) :
    P.Part Q.toColouredXGraph h (Ψ.toFun 1 ∘ j) :=
  movePart F ((Ψ.diffeo 1).toHomeomorph.isClosedEmbedding.comp F.isClosedEmbedding)
    ((Ψ.contMDiff 1).comp F.contMDiff)
    ((isPreserving_toFun Ψ).comp F.isPreserving
      (fun _ => (Ψ.contMDiff 1).mdifferentiableAt (by simp))
      fun _ => F.contMDiff.mdifferentiableAt (by simp))
    (fun w hw => by
      have h : Ψ.toFun 1 (j w) = j w :=
        (Ψ.diffeo 1).injective (Ψ.fixed_of_mem_boundary 1 hw)
      rw [comp_apply, h] at hw ⊢
      obtain ⟨h₁, h₂⟩ := F.keepsBoundary w hw
      exact ⟨fun v hv => mem_of_eq_of_mem (Ψ.fixed_of_mem_boundary 1 (h₁ hv)) (h₁ hv), h₂⟩)
    (fun p hp => by
      rw [comp_apply, Ψ.fixed 1 _ (disjoint_right.1 hΨ.ends (.inl (.inr (F.mapsTo_points hp))))]
      exact F.mapsTo_points hp)
    (isPart_comp F.isPart (fun w hw => by
        rw [← ModelWithCorners.compl_boundary] at hw ⊢
        exact fun h => hw ((Ψ.diffeo 1).injective (Ψ.fixed_of_mem_boundary 1 h) ▸ h))
      (fun c => hΨ.coupon _ fun a => hF a c)
      (fun r p hp => by
        obtain ⟨t, ht, h, H⟩ := hΨ.arc (F.arc r) p hp
        refine ⟨t, ht, h, H.imp_right ?_⟩
        rintro ⟨a, top, e, he, h⟩
        exact ⟨e, (hF' a top r e he).1, (hF' a top r e he).2, h⟩) hm) hh

/-- A curve that begins in the graph of one of the parts is not moved near its start. -/
theorem IsClear.eventuallyEq {c : ℝ → Q.space.W} (hc : ContinuousAt c 0) (h₀ : c 0 ∈ bothGraphs K) :
    (fun z => Ψ.toFun 1 (c z)) =ᶠ[𝓝 0] c := by
  filter_upwards [hc.eventually (Ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds
    (disjoint_right.1 hΨ.graphs h₀))] with z hz using Ψ.fixed 1 _ hz

omit hΨ in
theorem velocity_congr {W : HQFT.Cobordism.{0} 2} {c d : ℝ → W.W} (h : c =ᶠ[𝓝 0] d) :
    velocity c = velocity d :=
  congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) h.mfderiv_eq

omit hΨ in
theorem continuousAt_rise {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (r : Fin Γ.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt (Γ.rise (.inl r) (1 / 2, t)) 0 :=
  ((Γ.continuousOn_thick (.inl r)).comp (f := fun z : ℝ => (1 / 2, t, z)) (by fun_prop)
    fun z hz => ⟨by norm_num, ht, hz⟩).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

/-- **The same coloured cobordism is composed of the moved parts.** -/
theorem exists_moved : ∃ K' : P.Composite R Q, K'.j₀ = Ψ.toFun 1 ∘ K.j₀ ∧
    K'.j₁ = Ψ.toFun 1 ∘ K.j₁ := by
  obtain ⟨h, hh, h₀, h₁⟩ := hΨ.exists_rep
  have hc₀ : ∀ a c, (K.junction a).coupon ≠ K.part₀.coupon c := fun a c h =>
    Sum.inl_ne_inr (K.bijective_coupon.1 (a₁ := .inl a) (a₂ := .inr (.inl c)) h)
  have hc₁ : ∀ a c, (K.junction a).coupon ≠ K.part₁.coupon c := fun a c h =>
    Sum.inl_ne_inr (K.bijective_coupon.1 (a₁ := .inl a) (a₂ := .inr (.inr c)) h)
  have hi : ∀ a : M.marks, K.j₀ (P.target.toFun a) ∈ (𝓡∂ (2 + 1)).interior Q.space.W := fun a => by
    obtain ⟨U, -, hU, -, -, H⟩ := Q.graph.isThick_coupon (K.junction a).coupon
    rw [← ModelWithCorners.compl_boundary, ← (K.junction a).coupon_mid]
    exact fun h => ((H _ ⟨hU (by norm_num [box]), by simp [within]⟩).2.1.1 h).elim
      fun e he => he.1.elim
  have ha₀ : ∀ a top r e, (K.part₀.arc r, e) ∈ Q.graph.legs (K.junction a).coupon top →
      P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
        K.j₀ (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W := by
    intro a top r e he
    cases top
    · rw [(K.junction a).legs_bottom, List.mem_singleton, Prod.ext_iff] at he
      obtain rfl := K.bijective_arc.1.comp Sum.inl_injective he.1
      obtain rfl := he.2
      have h : P.target.toFun a = P.graph.tip (P.target.tip a) := P.target.apply_mark a
      exact ⟨(congrArg (· ∈ (𝓡∂ (2 + 1)).boundary _) h).mp (P.target.mem_boundary a),
        (congrArg (fun w => K.j₀ w ∈ (𝓡∂ (2 + 1)).interior _) h).mp (hi a)⟩
    · rw [(K.junction a).legs_top, List.mem_singleton, Prod.ext_iff] at he
      exact (Sum.inl_ne_inr (K.bijective_arc.1 (a₁ := .inl r) (a₂ := .inr _) he.1)).elim
  have ha₁ : ∀ a top r e, (K.part₁.arc r, e) ∈ Q.graph.legs (K.junction a).coupon top →
      R.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary R.space.W ∧
        K.j₁ (R.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W := by
    intro a top r e he
    cases top
    · rw [(K.junction a).legs_bottom, List.mem_singleton, Prod.ext_iff] at he
      exact (Sum.inr_ne_inl (K.bijective_arc.1 (a₁ := .inr r) (a₂ := .inl _) he.1)).elim
    · rw [(K.junction a).legs_top, List.mem_singleton, Prod.ext_iff] at he
      obtain rfl := K.bijective_arc.1.comp Sum.inr_injective he.1
      obtain rfl := he.2
      have h : R.source.toFun a = R.graph.tip (R.source.tip a) := R.source.apply_mark a
      exact ⟨(congrArg (· ∈ (𝓡∂ (2 + 1)).boundary _) h).mp (R.source.mem_boundary a),
        (congrArg (fun w => K.j₁ w ∈ (𝓡∂ (2 + 1)).interior _) h).mp (K.glue_apply a ▸ hi a)⟩
  let F₀ := hΨ.part K.part₀ hc₀ ha₀ hh h₀
  let F₁ := hΨ.part K.part₁ hc₁ ha₁ hh h₁
  have hd : ∀ {P : GGraph X x} {g : P.mapClass.Rep} {q : Q.Point} {s : Q.graph.Stratum}
      {γ' : Q.Track q s} {p : P.Point} {w : ↥P.graph.supportᶜ}
      {γ : Path.Homotopic.Quotient p.1 w} {a : G}, GGraph.DiffersBy φ h g γ' γ a →
        GGraph.DiffersBy φ K.gluedMap g γ' γ a :=
    fun {_ _ q s _ _ _ _ _} ha => differsBy_of_homotopicRel hh (.inl q.2) (.inr ⟨s, rfl⟩) ha
  have hp : Ψ.toFun 1 '' Q.points = Q.points := (image_congr fun q hq =>
    Ψ.fixed 1 q (disjoint_right.1 hΨ.ends (.inl (.inr hq)))).trans (image_id _)
  refine ⟨{
    toManifoldGluing := moveGluing K Ψ
    gluedMap := h
    part₀ := F₀
    part₁ := F₁
    map_eq := fun w w' e => K.map_eq w w' ((Ψ.diffeo 1).injective e)
    junction := fun a =>
      { coupon := (K.junction a).coupon
        coupon_mid := (K.junction a).coupon_mid.trans (hΨ.apply_eq ?_).symm
        legs_bottom := (K.junction a).legs_bottom
        legs_top := (K.junction a).legs_top
        bottom_eq := fun t ht => ?_
        top_eq := fun t ht => ?_
        hom_eq := fun {_} γ {_} γ₀ h₀ {_} γ₁ h₁ {_} ρ b hb₀ hb₁ =>
          (K.junction a).hom_eq γ γ₀ h₀ γ₁ h₁ ρ b (fun l => hd (hb₀ l)) fun l => hd (hb₁ l) }
    bijective_arc := K.bijective_arc
    bijective_coupon := K.bijective_coupon
    points_eq := ?_
    source_eq := ?_
    target_eq := ?_ }, rfl, rfl⟩
  · exact .inl ⟨_, (P.target.mem_marks a).2 a.2, rfl⟩
  · obtain ⟨t', ht', h₁, h₂⟩ := (K.junction a).bottom_eq t ht
    have he := hΨ.eventuallyEq (K.isClosedEmbedding₀.continuous.continuousAt.comp
      (continuousAt_rise P.graph (P.target.tip a).1 ht')) (.inl ⟨_, .inr (mem_iUnion.2
        ⟨_, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩), rfl⟩)
    exact ⟨t', ht', h₁.trans he.eq_of_nhds.symm,
      (congrArg (SameRay ℝ _) (velocity_congr he)).mpr h₂⟩
  · obtain ⟨t', ht', h₁, h₂⟩ := (K.junction a).top_eq t ht
    have he := hΨ.eventuallyEq (K.isClosedEmbedding₁.continuous.continuousAt.comp
      (continuousAt_rise R.graph (R.source.tip a).1 ht')) (.inr ⟨_, .inr (mem_iUnion.2
        ⟨_, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩), rfl⟩)
    exact ⟨t', ht', h₁.trans he.eq_of_nhds.symm,
      (congrArg (SameRay ℝ _) (velocity_congr he)).mpr h₂⟩
  · obtain ⟨p, hp', h⟩ := K.points_eq
    exact ⟨Ψ.toFun 1 '' p, (image_mono hp').trans (image_comp (Ψ.toFun 1) _ _).superset,
      hp.symm.trans ((congrArg (Ψ.toFun 1 '' ·) h).trans ((image_union _ _ _).trans
        (congrArg (· ∪ _) ((image_union _ _ _).trans (congrArg₂ (· ∪ ·)
          (image_comp (Ψ.toFun 1) _ _).symm (image_comp (Ψ.toFun 1) _ _).symm)))))⟩
  · have H := ColouredSurface.EndIso.carries_refl_iff.1 K.source_eq
    refine ColouredSurface.EndIso.carries_refl_iff.2 ⟨fun m => ?_, fun γ f ⟨hr, ha, hf⟩ =>
      H.2 γ f ⟨hr, hd ha, hf⟩⟩
    exact (Ψ.fixed_of_mem_boundary 1 (Q.source.mem_boundary m)).symm.trans
      (congrArg (Ψ.toFun 1) (H.1 m))
  · have H := ColouredSurface.EndIso.carries_refl_iff.1 K.target_eq
    refine ColouredSurface.EndIso.carries_refl_iff.2 ⟨fun m => ?_, fun γ f ⟨hr, ha, hf⟩ =>
      H.2 γ f ⟨hr, hd ha, hf⟩⟩
    exact (Ψ.fixed_of_mem_boundary 1 (Q.target.mem_boundary m)).symm.trans
      (congrArg (Ψ.toFun 1) (H.1 m))

end Supplements.GraphHQFT

end
