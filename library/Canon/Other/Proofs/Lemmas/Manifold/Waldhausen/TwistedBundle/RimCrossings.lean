import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceMatch
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Conditions
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NullRim
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Each rim crosses the seam four times or more

The colours alternate along a rim. If it does not cross the seam, it is null in its colour, as
the slab holds a disc for it, and so in the paint. If it crosses twice and the band is boundary
incompressible, the two arcs are homotopic in the paint, with the same conclusion.

## Main results

* `Canon.Carving.IsTransverse.four_le_crossings_of_incompressible`
-/

noncomputable section

open Set Metric Function Topology
open scoped Real unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The disc. -/
private abbrev Disc : Type := closedBall (0 : E2) 1

private instance : SimplyConnectedSpace Disc :=
  have := (convex_closedBall (0 : E2) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  SimplyConnectedSpace.ofContractible Disc

namespace Carving

private theorem continuous_rimPt : Continuous rimPt :=
  continuous_circleToDisc.comp Circle.exp.continuous

private theorem rimPt_eq_iff {θ θ' : ℝ} : rimPt θ = rimPt θ' ↔ Circle.exp θ = Circle.exp θ' :=
  ⟨fun h => injective_circleToDisc h, fun h => congrArg circleToDisc h⟩

private theorem rimPt_add_two_pi (θ : ℝ) : rimPt (θ + 2 * π) = rimPt θ :=
  rimPt_eq_iff.2 (Circle.exp_add_two_pi θ)

private theorem exists_rimPt_eq {u : Disc} (hu : ‖(u : E2)‖ = 1) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 2 * π), rimPt θ = u := by
  obtain ⟨z, rfl⟩ := range_circleToDisc.ge hu
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨toIcoMod Real.two_pi_pos a t, toIcoMod_mem_Ico _ _ _, by
    rw [rimPt, ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]⟩

private theorem segment_mem_uIcc (a b : ℝ) (t : I) : Path.segment a b t ∈ uIcc a b := by
  rw [← segment_eq_uIcc, ← Path.range_segment]
  exact mem_range_self t

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- The middle rim as a loop parametrised by the angle. -/
private def rimMap (K : Carving W) (i : Fin K.numSlabs) : C(ℝ, K.paint) :=
  ⟨fun θ => ⟨K.slab i (rimPt θ, bandMiddle),
      (K.slabsInBody'.mem_iff i _).2 (norm_rimPt θ)⟩,
    ((K.slabsInBody.isEmbedding i).continuous.comp
      (continuous_rimPt.prodMk continuous_const)).subtype_mk _⟩

omit [T2Space W] in
private theorem rimMap_add_two_pi (i : Fin K.numSlabs) (θ : ℝ) :
    K.rimMap i (θ + 2 * π) = K.rimMap i θ := by
  simp only [rimMap, ContinuousMap.coe_mk, rimPt_add_two_pi]

/-- The middle rim is no trivial loop in the paint. -/
private theorem not_homotopic_refl_rimLoop (i : Fin K.numSlabs) (a : ℝ) :
    ¬ ((((Path.segment a (a + 2 * π)).map (K.rimMap i).continuous).cast rfl
      (rimMap_add_two_pi i a).symm).Homotopic (Path.refl (K.rimMap i a))) := fun h => by
  set p := ((Path.segment a (a + 2 * π)).map (K.rimMap i).continuous).cast rfl
    (rimMap_add_two_pi i a).symm
  have hp : ∀ t : I, p.circleCurve (Circle.exp (2 * π * t)) = K.rimMap i (a + 2 * π * t) :=
    fun t => (p.circleCurve_exp t).trans
      (congrArg (K.rimMap i) (by simp [Path.segment, AffineMap.lineMap_apply_module]; ring))
  refine not_nullhomotopic_rim (j := i) (γ := p.circleCurve) ?_ ?_ ?_
  · intro z w e
    obtain ⟨s, rfl⟩ := surjective_exp_two_pi z
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi w
    rw [hp, hp] at e
    have := rimPt_eq_iff.1
      (congrArg Prod.fst ((K.slabsInBody.isEmbedding i).injective (congrArg Subtype.val e)))
    rw [Circle.exp_add, Circle.exp_add] at this
    exact mul_left_cancel this
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
      show (p.circleCurve (Circle.exp (2 * π * t)) : W) ∈ _
      rw [hp]
      exact ⟨(_, _), ⟨norm_rimPt _, rfl⟩, rfl⟩
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_rimPt_eq (u := u) hu a
      have ht : (θ - a) / (2 * π) ∈ Icc (0 : ℝ) 1 := by
        rw [mem_Icc, le_div_iff₀ Real.two_pi_pos, div_le_one Real.two_pi_pos]
        constructor <;> linarith [hθ.1, hθ.2]
      refine ⟨Circle.exp (2 * π * ((⟨_, ht⟩ : I) : ℝ)), ?_⟩
      show (p.circleCurve _ : W) = _
      rw [hp, show a + 2 * π * ((θ - a) / (2 * π)) = θ by field_simp; ring,
        show s = bandMiddle from hs]
      rfl
  · have e : (Path.refl (K.rimMap i a)).circleCurve = ContinuousMap.const Circle (K.rimMap i a) :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
        simp [Path.circleCurve_exp]
    exact ⟨K.rimMap i a, e ▸ homotopic_circleCurve h⟩

omit [T2Space W] in
/-- Paths on a middle rim with common ends are homotopic in the body. -/
private theorem homotopic_body (i : Fin K.numSlabs) {x y : K.body} (p q : Path x y)
    (f g : I → Disc) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ t, (p t : W) = K.slab i (f t, bandMiddle))
    (hq : ∀ t, (q t : W) = K.slab i (g t, bandMiddle)) : p.Homotopic q := by
  let D : C(Disc, K.body) := ⟨fun w => ⟨K.slab i (w, bandMiddle),
    K.slabsInBody.range_subset i (mem_range_self _)⟩,
    ((K.slabsInBody.isEmbedding i).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have he : ∀ t, g t = f t → q t = p t := fun t e => Subtype.ext (by rw [hp, hq, e])
  have hi : ∀ {u v : Disc}, (K.slab i (u, bandMiddle)) = K.slab i (v, bandMiddle) → u = v :=
    fun e => congrArg Prod.fst ((K.slabsInBody.isEmbedding i).injective e)
  have h0 : g 0 = f 0 := hi (by rw [← hp, ← hq, p.source, q.source])
  have h1 : g 1 = f 1 := hi (by rw [← hp, ← hq, p.target, q.target])
  let P : Path (f 0) (f 1) := ⟨⟨f, hf⟩, rfl, rfl⟩
  let Q : Path (f 0) (f 1) := ⟨⟨g, hg⟩, h0, h1⟩
  have h := ((SimplyConnectedSpace.paths_homotopic P Q).map D).pathCast
    (Subtype.ext ((congrArg Subtype.val p.source).symm.trans (hp 0)) : x = D (f 0))
    (Subtype.ext ((congrArg Subtype.val p.target).symm.trans (hp 1)) : y = D (f 1))
  convert h using 1
  · exact Path.ext (funext fun t => Subtype.ext (hp t))
  · exact Path.ext (funext fun t => Subtype.ext (hq t))

/-- A middle rim is in no colour that is injective. -/
private theorem false_of_colour (i : Fin K.numSlabs) {X : Set W} (hinj : IsPi1Injective X)
    (hXp : X ⊆ K.paint) (hXb : X ⊆ K.body)
    (h : ∀ θ ∈ Icc (0 : ℝ) (0 + 2 * π), K.slab i (rimPt θ, bandMiddle) ∈ X) : False := by
  let G := K.rimMap i
  set x : X := ⟨_, h 0 ⟨le_rfl, by linarith [Real.two_pi_pos]⟩⟩ with hx
  let f : I → Disc := fun t => rimPt (Path.segment 0 (0 + 2 * π) t)
  have hf : Continuous f := continuous_rimPt.comp (Path.segment 0 (0 + 2 * π)).continuous
  have hm : ∀ t, K.slab i (f t, bandMiddle) ∈ X := fun t => h _ (by
    exact uIcc_of_le (by linarith [Real.two_pi_pos] : (0 : ℝ) ≤ 0 + 2 * π) ▸
      segment_mem_uIcc 0 (0 + 2 * π) t)
  let p : Path x x := ⟨⟨fun t => ⟨_, hm t⟩, ((K.slabsInBody.isEmbedding i).continuous.comp
      (hf.prodMk continuous_const)).subtype_mk _⟩,
    Subtype.ext (by simp [x, f]),
    Subtype.ext (by simp [x, f, (by simpa using rimPt_add_two_pi 0 : rimPt (2 * π) = _)])⟩
  have hW := (homotopic_body i (p.map (continuous_inclusion hXb)) (Path.refl _) f
    (fun _ => f 0) hf continuous_const (fun _ => rfl) fun _ => by
      show (x : W) = _
      simp [x, f]).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K.body, W))
  have hX : p.Homotopic (Path.refl x) := Path.Homotopic.Quotient.exact
    (hinj.quotient_map_injective _ _ (Path.Homotopic.Quotient.eq.2 hW))
  exact not_homotopic_refl_rimLoop i 0
    (hX.map (⟨Set.inclusion hXp, continuous_inclusion _⟩ : C(X, K.paint)))

/-- A rim whose two arcs between crossings are of different colours would be trivial in the paint
if the band is boundary incompressible. -/
private theorem false_of_two_arcs (hinjO : IsPi1Injective K.outer)
    (hbi : K.IsBoundaryIncompressible) (i : Fin K.numSlabs) {a b : ℝ} (hab : a ≤ b)
    (hba : b ≤ a + 2 * π) (ha : rimPt a ∈ K.crossings i) (hb : rimPt b ∈ K.crossings i)
    (hO : ∀ θ ∈ Icc a b, K.slab i (rimPt θ, bandMiddle) ∈ K.outer)
    (hB : ∀ θ ∈ Icc b (a + 2 * π), K.slab i (rimPt θ, bandMiddle) ∈ K.bandSides) : False := by
  let f : I → ℝ := fun t => Path.segment a b t
  let g : I → ℝ := fun t => Path.segment (a + 2 * π) b t
  have hf : Continuous f := (Path.segment a b).continuous
  have hg : Continuous g := (Path.segment (a + 2 * π) b).continuous
  have hfm : ∀ t, f t ∈ Icc a b := fun t => uIcc_of_le hab ▸ segment_mem_uIcc a b t
  have hgm : ∀ t, g t ∈ Icc b (a + 2 * π) := fun t =>
    uIcc_of_ge hba ▸ segment_mem_uIcc (a + 2 * π) b t
  have hsO : ∀ {w}, w ∈ K.seam → w ∈ K.outer := fun h => seam_subset_outer h
  have hsB : ∀ {w}, w ∈ K.seam → w ∈ K.bandSides := fun h => seam_subset_bandSides h
  set m := bandMiddle
  set x := K.slab i (rimPt a, m) with hx_def
  set y := K.slab i (rimPt b, m) with hy_def
  have hxs : x ∈ K.seam := ha.2
  have hys : y ∈ K.seam := hb.2
  have hc : ∀ {e : I → ℝ}, Continuous e → Continuous fun t => K.slab i (rimPt (e t), m) :=
    fun he => (K.slabsInBody.isEmbedding i).continuous.comp
      ((continuous_rimPt.comp he).prodMk continuous_const)
  have hf0 : K.slab i (rimPt (f 0), m) = x := by simp [f, x]
  have hf1 : K.slab i (rimPt (f 1), m) = y := by simp [f, y]
  have hg0 : K.slab i (rimPt (g 0), m) = x := by simp [g, x, rimPt_add_two_pi]
  have hg1 : K.slab i (rimPt (g 1), m) = y := by simp [g, y]
  let αb : Path (⟨x, seam_subset_body hxs⟩ : K.body) ⟨y, seam_subset_body hys⟩ :=
    ⟨⟨fun t => ⟨_, outer_subset_body (hO _ (hfm t))⟩, (hc hf).subtype_mk _⟩,
      Subtype.ext hf0, Subtype.ext hf1⟩
  let γb : Path (⟨x, seam_subset_body hxs⟩ : K.body) ⟨y, seam_subset_body hys⟩ :=
    ⟨⟨fun t => ⟨_, K.bandSides_subset_body (hB _ (hgm t))⟩, (hc hg).subtype_mk _⟩,
      Subtype.ext hg0, Subtype.ext hg1⟩
  let αo : Path (⟨x, hsO hxs⟩ : K.outer) ⟨y, hsO hys⟩ :=
    ⟨⟨fun t => ⟨_, hO _ (hfm t)⟩, (hc hf).subtype_mk _⟩, Subtype.ext hf0, Subtype.ext hf1⟩
  let γs : Path (⟨x, hsB hxs⟩ : K.bandSides) ⟨y, hsB hys⟩ :=
    ⟨⟨fun t => ⟨_, hB _ (hgm t)⟩, (hc hg).subtype_mk _⟩, Subtype.ext hg0, Subtype.ext hg1⟩
  have hbody := homotopic_body i αb γb _ _ (continuous_rimPt.comp hf)
    (continuous_rimPt.comp hg) (fun _ => rfl) fun _ => rfl
  obtain ⟨η, hη, hηγ⟩ := hbi x y (hsB hxs) (hsB hys) (seam_subset_body hxs) (seam_subset_body hys)
    hxs hys γs αb γb (fun t => hO _ (hfm t)) (fun _ => rfl) hbody
  let ηo : Path (⟨x, hsO hxs⟩ : K.outer) ⟨y, hsO hys⟩ :=
    ⟨⟨fun t => ⟨η t, hsO (hη t)⟩,
      (continuous_subtype_val.comp η.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val η.source :), Subtype.ext (congrArg Subtype.val η.target :)⟩
  -- the two are homotopic in the outer colour
  have hout : αo.Homotopic ηo := by
    refine Path.Homotopic.Quotient.exact (hinjO.quotient_map_injective _ _
      (Path.Homotopic.Quotient.eq.2 ?_))
    have h1 := hbody.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K.body, W))
    have h2 := hηγ.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K.bandSides, W))
    exact h1.trans h2.symm
  let iO : C(K.outer, K.paint) := ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  let iB : C(K.bandSides, K.paint) := ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
  have hpaint : (αo.map iO.continuous).Homotopic (γs.map iB.continuous) :=
    (hout.map iO).trans (hηγ.map iB)
  -- so the rim is trivial
  refine not_homotopic_refl_rimLoop i a ?_
  set G := K.rimMap i
  have hG : G (a + 2 * π) = G a := rimMap_add_two_pi i a
  have hseg : ((Path.segment a (a + 2 * π)).map G.continuous).Homotopic
      (((Path.segment a b).trans (Path.segment (a + 2 * π) b).symm).map G.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map G
  refine (hseg.pathCast rfl hG.symm).trans ?_
  have heq : ((((Path.segment a b).trans (Path.segment (a + 2 * π) b).symm).map
      G.continuous).cast rfl hG.symm) = ((αo.map iO.continuous).trans
        (γs.map iB.continuous).symm).cast (Subtype.ext rfl) (Subtype.ext rfl) := by
    refine Path.ext (funext fun t => ?_)
    show G (((Path.segment a b).trans (Path.segment (a + 2 * π) b).symm) t) =
      ((αo.map iO.continuous).trans (γs.map iB.continuous).symm) t
    rw [Path.trans_apply, Path.trans_apply]
    split <;> rfl
  rw [heq]
  exact ((Path.Homotopic.hcomp hpaint (.refl _)).trans
    (Path.Homotopic.trans_symm (γs.map iB.continuous))).pathCast _ _

/-- When both colours are injective and the band is boundary incompressible, each rim crosses the
seam four times or more. -/
theorem IsTransverse.four_le_crossings_of_incompressible (ht : K.IsTransverse)
    (hinjO : IsPi1Injective K.outer) (hinjB : IsPi1Injective K.bandSides)
    (hbi : K.IsBoundaryIncompressible) (i : Fin K.numSlabs) : 4 ≤ (K.crossings i).ncard := by
  classical
  set g : ℝ → W := fun θ => K.slab i (rimPt θ, bandMiddle)
  have hg : Continuous g := (K.slabsInBody.isEmbedding i).continuous.comp
    (continuous_rimPt.prodMk continuous_const)
  -- an interval free of crossings has one colour
  have hint : ∀ a b, a < b → (∀ θ ∈ Ioo a b, rimPt θ ∉ K.crossings i) →
      (∀ θ ∈ Icc a b, g θ ∈ K.outer) ∨ ∀ θ ∈ Icc a b, g θ ∈ K.bandSides := fun a b hab hfree =>
    (ht.arc_colour i hab hfree).symm.imp (fun h θ hθ => h θ hθ _) fun h θ hθ => h θ hθ _
  -- at a crossing the colour changes
  have hadj : ∀ X, (X = K.outer ∨ X = K.bandSides) → ∀ a p b, a < p → p < b →
      rimPt p ∈ K.crossings i → ¬ ∀ θ ∈ Icc a b, g θ ∈ X := by
    intro X hX a p b hap hpb hp hall
    have h := ht.not_both i hap hpb hp
    have hall' : ∀ θ ∈ Icc a b, ∀ s, K.slab i (rimPt θ, s) ∈ X := fun θ hθ s =>
      (ht.slab_mem_colour_iff hX i _ s bandMiddle).2 (hall θ hθ)
    rcases hX with rfl | rfl
    exacts [h.2 hall', h.1 hall']
  have hper : ∀ θ, g (θ + 2 * π) = g θ := fun θ => by simp only [g, rimPt_add_two_pi]
  have hπ := Real.two_pi_pos
  by_contra hlt
  push Not at hlt
  -- without crossings the rim is null in its colour
  rcases (K.crossings i).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · rcases hint 0 (0 + 2 * π) (by linarith) (fun θ _ h => h0.le h) with h | h
    · exact false_of_colour i hinjO subset_union_left K.outer_subset_body h
    · exact false_of_colour i hinjB subset_union_right K.bandSides_subset_body h
  obtain ⟨a, -, rfl⟩ := exists_rimPt_eq (u := u₀) hu₀.1 0
  -- the other crossings as angles after the first
  set P : Set ℝ := {θ ∈ Ioo a (a + 2 * π) | rimPt θ ∈ K.crossings i} with hP
  have hinjP : InjOn rimPt P := fun θ hθ θ' hθ' e =>
    Circle.exp_injOn_Ico (a := a) (by linarith) (Ioo_subset_Ico_self hθ.1)
      (Ioo_subset_Ico_self hθ'.1) (rimPt_eq_iff.1 e)
  have hmaps : MapsTo rimPt P (K.crossings i \ {rimPt a}) := fun θ hθ => ⟨hθ.2, fun e =>
    hθ.1.1.ne' (Circle.exp_injOn_Ico (a := a) (by linarith) (Ioo_subset_Ico_self hθ.1)
      ⟨le_rfl, by linarith⟩ (rimPt_eq_iff.1 e))⟩
  have hfin : (K.crossings i \ {rimPt a}).Finite := (ht.finite_crossings i).sdiff
  have hPf : P.Finite := Set.Finite.of_injOn hmaps hinjP hfin
  have hcard : P.ncard ≤ 2 := by
    have h1 := ncard_le_ncard_of_injOn rimPt hmaps hinjP hfin
    have h2 := ncard_sdiff_singleton_add_one hu₀ (ht.finite_crossings i)
    omega
  have hfree : ∀ l r, a ≤ l → r ≤ a + 2 * π → (∀ θ ∈ P, θ ≤ l ∨ r ≤ θ) →
      ∀ θ ∈ Ioo l r, rimPt θ ∉ K.crossings i := fun l r hl hr hno θ hθ hc =>
    (hno θ ⟨⟨hl.trans_lt hθ.1, hθ.2.trans_le hr⟩, hc⟩).elim hθ.1.not_ge hθ.2.not_ge
  -- around the first crossing
  have hwrap : ∀ X, (X = K.outer ∨ X = K.bandSides) → ∀ l r, a ≤ l → l < a + 2 * π → a < r →
      (∀ θ ∈ Icc l (a + 2 * π), g θ ∈ X) → ¬ ∀ θ ∈ Icc a r, g θ ∈ X := by
    intro X hX l r hl hl' hr h1 h2
    refine hadj X hX (l - 2 * π) a r (by linarith) hr hu₀ fun θ hθ => ?_
    rcases le_total θ a with hle | hle
    · rw [← hper]
      exact h1 _ ⟨by linarith [hθ.1], by linarith⟩
    · exact h2 _ ⟨hle, hθ.2⟩
  have hmid : ∀ X, (X = K.outer ∨ X = K.bandSides) → ∀ l p r, l < p → p < r → p ∈ P →
      (∀ θ ∈ Icc l p, g θ ∈ X) → ¬ ∀ θ ∈ Icc p r, g θ ∈ X := by
    intro X hX l p r hl hr hp h1 h2
    refine hadj X hX l p r hl hr hp.2 fun θ hθ => ?_
    rcases le_total θ p with hle | hle
    exacts [h1 _ ⟨hθ.1, hle⟩, h2 _ ⟨hle, hθ.2⟩]
  rcases P.eq_empty_or_nonempty with hP0 | hP0
  · have hf := hint a (a + 2 * π) (by linarith)
      (hfree _ _ le_rfl le_rfl fun θ hθ => (hP0.le hθ).elim)
    rcases hf with h | h
    · exact hwrap _ (.inl rfl) a (a + 2 * π) le_rfl (by linarith) (by linarith) h h
    · exact hwrap _ (.inr rfl) a (a + 2 * π) le_rfl (by linarith) (by linarith) h h
  obtain ⟨b, hb, hbmin⟩ := hPf.exists_minimalFor id P hP0
  have hbmin : ∀ θ ∈ P, b ≤ θ := fun θ hθ => (le_total b θ).elim id fun h => hbmin hθ h
  obtain ⟨c, hc, hcmax⟩ := hPf.exists_maximalFor id P hP0
  have hcmax : ∀ θ ∈ P, θ ≤ c := fun θ hθ => (le_total θ c).elim id fun h => hcmax hθ h
  have hA := hint a b hb.1.1 (hfree _ _ le_rfl hb.1.2.le fun θ hθ => .inr (hbmin θ hθ))
  have hC := hint c (a + 2 * π) hc.1.2
    (hfree _ _ hc.1.1.le le_rfl fun θ hθ => .inl (hcmax θ hθ))
  rcases (hbmin c hc).eq_or_lt with rfl | hbc
  · -- two crossings
    rcases hA with hA | hA <;> rcases hC with hC | hC
    · exact hmid _ (.inl rfl) a b _ hb.1.1 hb.1.2 hb hA hC
    · exact false_of_two_arcs hinjO hbi i hb.1.1.le hb.1.2.le hu₀ hb.2 hA hC
    · refine false_of_two_arcs hinjO hbi i (a := b) (b := a + 2 * π) hb.1.2.le
        (by linarith [hb.1.1]) hb.2 ((rimPt_add_two_pi a).symm ▸ hu₀) hC fun θ hθ => ?_
      have := hA (θ - 2 * π) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rwa [← hper, sub_add_cancel] at this
    · exact hmid _ (.inr rfl) a b _ hb.1.1 hb.1.2 hb hA hC
  -- three crossings
  have hP2 : ∀ θ ∈ P, θ = b ∨ θ = c := fun θ hθ => by
    by_contra! hne
    have h3 : ({b, c, θ} : Set ℝ) ⊆ P := by simp [insert_subset_iff, hb, hc, hθ]
    have := ncard_le_ncard h3 hPf
    rw [ncard_eq_three.2 ⟨b, c, θ, hbc.ne, hne.1.symm, hne.2.symm, rfl⟩] at this
    omega
  have hB := hint b c hbc (hfree _ _ hb.1.1.le hc.1.2.le fun θ hθ =>
    (hP2 θ hθ).imp (fun h => h.le) fun h => h.ge)
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
  all_goals first
    | exact hmid _ (.inl rfl) a b c hb.1.1 hbc hb hA hB
    | exact hmid _ (.inr rfl) a b c hb.1.1 hbc hb hA hB
    | exact hmid _ (.inl rfl) b c _ hbc hc.1.2 hc hB hC
    | exact hmid _ (.inr rfl) b c _ hbc hc.1.2 hc hB hC
    | exact hwrap _ (.inl rfl) c b hc.1.1.le hc.1.2 hb.1.1 hC hA
    | exact hwrap _ (.inr rfl) c b hc.1.1.le hc.1.2 hb.1.1 hC hA

end Carving

end Canon

end
