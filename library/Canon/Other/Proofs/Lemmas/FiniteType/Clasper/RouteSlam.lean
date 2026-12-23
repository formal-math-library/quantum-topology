import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteBend

/-!
# A slam of the new edges across a route

A route at the leaf of a model gets a slam of the two new edges: the lifted bundle and the line
beside the arm pass the ovals at the node on the inner side, and with the map of the model alone
they give knots of the types that the bent lines give with the map followed after the slam.

## Main definitions

* `Canon.Clasper.RouteData.IsSlamGraph`: distances from the node over which the crossings and the
  line beside the arm are drawn;
* `Canon.Clasper.RouteData.clampLift`: the lift which puts the crossings at such distances.

## Main results

* `Canon.Clasper.RouteData.exists_slam`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs slabConj toSlab ofSlab SameType IsArcs)
open ClasperModels (starEdge starEdge_apply starChart starChart_succ starClasper nodeTurn_one
  nodeTurn_two)
open ClaspModel (clamp clamp_props contDiff_clamp)

/-- A map that fixes what lies outside the chart of the slab may be moved from the map to the
arcs, if it carries the image of each arc to the image of the new one. -/
theorem _root_.Canon.PlaneMotion.SameType.slide {C S : Set ℂ} {lo hi : ℝ} (hlo : lo < hi)
    {ψ ψ' f : V → V} {A : ℂ → ℝ → V} {c₀ c₁ : ℂ → ℝ → V}
    (h : SameType C S ψ' (slabConj lo hi (ψ ∘ f)) A (chartArcs lo hi c₀))
    (hB : IsArcs C S (chartArcs lo hi c₁)) {Z : Set V} (hZ : IsClosed Z)
    (hZC : ∀ p ∈ Z, shadow p ∈ C ∧ p 2 ∈ Icc lo hi) (hψ : ContDiffOn ℝ ∞ ψ Zᶜ)
    (hinj : InjOn ψ Zᶜ) (hd : ∀ x ∈ Zᶜ, Injective (fderiv ℝ ψ x))
    (hfix : ∀ p, ¬(shadow p ∈ C ∧ p 2 ∈ Icc lo hi) → f p = p)
    (himg : ∀ q ∈ S, f '' (c₀ q '' Icc lo hi) = c₁ q '' Icc lo hi)
    (hav : ∀ q ∈ S, ∀ u ∈ Icc lo hi, c₁ q u ∉ Z) :
    SameType C S ψ' (slabConj lo hi ψ) A (chartArcs lo hi c₁) := by
  refine ⟨h.left, hB, fun K hK => ?_⟩
  obtain ⟨K₀, K₁, e₀, e₁, ht⟩ := h.isotopicNear K hK
  obtain ⟨h1, h2, h3⟩ := PlaneMotion.slabConj_props hlo hψ hinj hd hZ
  have hw := sub_pos.2 hlo
  have himgC : ∀ c : ℂ → ℝ → V, ∀ q, chartArcs lo hi c q '' Icc 0 1 =
      ofSlab lo hi '' (c q '' Icc lo hi) := fun c q => by
    have : (fun z => lo + (hi - lo) * z) '' Icc (0 : ℝ) 1 = Icc lo hi := by
      ext u
      refine ⟨?_, fun hu => ⟨(u - lo) / (hi - lo), ⟨div_nonneg (by linarith [hu.1]) hw.le,
        (div_le_one hw).2 (by linarith [hu.2])⟩, by
          show lo + (hi - lo) * ((u - lo) / (hi - lo)) = u
          rw [mul_div_cancel₀ _ hw.ne', add_sub_cancel]⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    rw [← this, image_image, image_image]
    rfl
  have hout : ∀ p ∉ PlaneMotion.slab C,
      ¬(shadow (toSlab lo hi p) ∈ C ∧ toSlab lo hi p 2 ∈ Icc lo hi) := fun p hp hm => by
    obtain ⟨m1, m2⟩ := hm
    refine hp ⟨by simpa using m1, ?_⟩
    simp only [PlaneMotion.toSlab_apply_two, mem_Icc] at m2
    exact ⟨by nlinarith [m2.1], by nlinarith [m2.2]⟩
  have hfix' : ∀ p ∉ PlaneMotion.slab C, slabConj lo hi f p = p := fun p hp => by
    simp only [slabConj, comp_apply, hfix _ (hout p hp), PlaneMotion.ofSlab_toSlab hlo]
  set U : Set V := (toSlab lo hi ⁻¹' Z)ᶜ
  have hU : IsOpen U := (hZ.preimage PlaneMotion.contDiff_toSlab.continuous).isOpen_compl
  obtain ⟨K₂, e₂⟩ := Knot.exists_curve_eq_comp hU h1 h2 h3 (hK.replace hB) <| by
    rw [hK.range_replace]
    refine union_subset (fun p hp hm => hout p hp.2 (hZC _ hm)) (iUnion₂_subset fun q hq => ?_)
    rw [himgC, image_subset_iff]
    rintro _ ⟨u, hu, rfl⟩ hm
    simp only [mem_preimage, PlaneMotion.toSlab_ofSlab hlo] at hm
    exact hav q hq u hu hm
  refine ⟨K₀, K₂, e₀, e₂, ht.trans ?_⟩
  have hcomp : slabConj lo hi (ψ ∘ f) = slabConj lo hi ψ ∘ slabConj lo hi f := funext fun p => by
    simp only [slabConj, comp_apply, PlaneMotion.toSlab_ofSlab hlo]
  replace e₁ := e₁.trans (congrArg (· ∘ _) hcomp)
  obtain ⟨t, hnot⟩ := hK.exists_notMem
  have ev₁ : K₁.curve =ᶠ[𝓝 t] slabConj lo hi ψ ∘ K.curve := by
    rw [e₁]
    filter_upwards [hK.replaceCurve_eventuallyEq (chartArcs lo hi c₀) hnot,
      K.contDiff_curve.continuous.continuousAt.eventually
        ((PlaneMotion.isClosed_slab hK.isClosed).isOpen_compl.mem_nhds hnot)] with s hs hs'
    simp only [comp_apply, PlaneMotion.MeetsInLines.replace_curve, hs, hfix' _ hs']
  have ev₂ : K₂.curve =ᶠ[𝓝 t] slabConj lo hi ψ ∘ K.curve := by
    rw [e₂]
    filter_upwards [hK.replaceCurve_eventuallyEq (chartArcs lo hi c₁) hnot] with s hs
    simp only [comp_apply, PlaneMotion.MeetsInLines.replace_curve, hs]
  refine .of_range_eq ?_ (s₀ := t) (t₀ := t)
    (ev₁.eq_of_nhds.trans ev₂.eq_of_nhds.symm) (by rw [ev₁.deriv_eq, ev₂.deriv_eq])
  rw [e₁, e₂, comp_assoc, range_comp, range_comp _ (hK.replace hB).curve, range_comp,
    hK.range_replace, hK.range_replace, image_union, image_iUnion₂]
  congr 2
  · exact (image_congr fun p hp => hfix' p hp.2).trans (image_id' _)
  · refine iUnion₂_congr fun q hq => ?_
    rw [himgC, himgC, ← himg q hq, image_image, image_image _ f]
    refine image_congr fun p _ => ?_
    simp only [slabConj, comp_apply, PlaneMotion.toSlab_ofSlab hlo]

/-- An open set about the two ovals at the node with their discs, inside the new pieces, off the
hairpin and near the planes of the ovals. -/
theorem exists_nodeSlam_nhds :
    ∃ O : Set V, IsOpen O ∧ O ⊆ interior growPieces ∧ Disjoint hairpin O ∧
      (∀ p ∈ O, |p 0| < 3 / 2 ∧ (|p 1| < 3 / 2 ∨ |p 2| < 3 / 2)) ∧
      ∀ j : Fin 2, starEdge j.succ '' (ClaspModel.leftOval ∪ ovalDisc true) ⊆ O := by
  have c := fun i => (UnknotTube.contDiff_coord i).continuous
  set A : Set V := {p | |p 0| < 3 / 2 ∧
    (p 1 ∈ Ioo (-2 : ℝ) 23 ∧ |p 2| < 3 / 2 ∨ p 2 ∈ Ioo (-2 : ℝ) 23 ∧ |p 1| < 3 / 2)}
  have hA : IsOpen A :=
    (isOpen_lt (c 0).abs continuous_const).inter
      (((isOpen_Ioo.preimage (c 1)).inter (isOpen_lt (c 2).abs continuous_const)).union
        ((isOpen_Ioo.preimage (c 2)).inter (isOpen_lt (c 1).abs continuous_const)))
  have hsub : A ⊆ growPieces := fun p hp => by
    have key : ∀ j : Fin 2, ∀ w ∈ Ioo (-2 : ℝ) 23, ∀ a b : ℝ, |a| < 3 / 2 → |b| < 3 / 2 →
        nodeTurn j.succ !₂[w, a, b] ∈ growPieces := by
      intro j w hw a b ha hb
      obtain ⟨a1, a2⟩ := abs_lt.1 ha
      obtain ⟨b1, b2⟩ := abs_lt.1 hb
      rcases lt_or_ge w 6 with h6 | h6
      · exact .inl (mem_iUnion.2 ⟨j.succ, !₂[w, a, b],
          ⟨⟨by simp; linarith [hw.1], by simp; linarith⟩,
            ⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩, rfl⟩)
      refine .inr (mem_iUnion.2 ⟨j, ?_⟩)
      rcases le_or_gt w 16 with h16 | h16
      · refine .inr ⟨!₂[w - 10, a, b], ClasperModels.mem_edgeRegion.2 ?_, ?_⟩
        · exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
            by simp; linarith, by simp; linarith⟩
        · rw [starEdge_apply]
          simp
      · refine .inl ⟨!₂[20 - w, b, a], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        rotate_left 6
        · rw [starChart_succ]
          simp
        all_goals simp
        all_goals linarith [hw.2]
    obtain ⟨h0, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hp
    · convert key 0 _ h1 (p 2) (p 0) h2 h0 using 1
      ext i; fin_cases i <;> simp [nodeTurn_one]
    · convert key 1 _ h2 (p 0) (p 1) h0 h1 using 1
      ext i; fin_cases i <;> simp [nodeTurn_two]
  refine ⟨A \ hairpin, hA.sdiff isCompact_hairpin.isClosed,
    interior_maximal (sdiff_subset.trans hsub) (hA.sdiff isCompact_hairpin.isClosed),
    disjoint_sdiff_right, fun p hp => ⟨hp.1.1, hp.1.2.elim (fun h => .inr h.2) fun h => .inl h.2⟩,
    fun j => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, fun hh => ?_⟩
  · rcases hx with hx | ⟨h2, ⟨h0, h0'⟩, h1⟩
    · rw [← oval_eq.1] at hx
      obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := (oval_subset false hx).1
      simp [endCoord, abs_le] at h0 h0' h1 h2
      fin_cases j <;> simp [A, starEdge_apply, nodeTurn_one, nodeTurn_two, abs_lt, h2] <;> grind
    · simp [endCoord, abs_le] at h0 h0' h1 h2
      fin_cases j <;> simp [A, starEdge_apply, nodeTurn_one, nodeTurn_two, abs_lt, h2] <;> grind
  · obtain ⟨⟨g2, -, -⟩, -⟩ := hairpin_bounds hh
    obtain ⟨-, g1, -⟩ := hh
    rcases hx with hx | ⟨h2, ⟨h0, h0'⟩, h1⟩
    · rw [← oval_eq.1] at hx
      obtain ⟨h2, ⟨h0, h0'⟩, h1⟩ := (oval_subset false hx).1
      simp [endCoord] at h0 h0' h1 h2
      fin_cases j <;> simp [starEdge_apply, nodeTurn_one, nodeTurn_two, h2] at g1 g2
      · rw [profile_eq_one (by norm_num)] at g1
        rcases eq_end_of_mem_leftOval (oval_eq.1 ▸ hx) g2 with e | e <;> norm_num [e] at g1
      · linarith [half_le_profile (a := x 1) (by linarith [(abs_le.1 h1).1])]
    · simp [endCoord] at h0 h0' h1 h2
      fin_cases j <;> simp [starEdge_apply, nodeTurn_one, nodeTurn_two, h2] at g1 g2
      · nlinarith [profile_le_one (x 2)]
      · linarith

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

/-- Distances from the node, standing far out, over which the crossings and the line beside the
arm are drawn. -/
structure IsSlamGraph (g : ℝ → ℝ → ℝ) (G : ℝ → ℝ) : Prop where
  contDiff : ∀ a ∈ D.route.I, ContDiff ℝ ∞ (g a)
  eq_dist : ∀ a ∈ D.route.I, ∀ x, 3 / 2 ≤ |x| → g a x = D.dist a
  lt : ∀ a ∈ D.route.I, ∀ a' ∈ D.route.I, a < a' → ∀ x, g a' x < g a x
  contDiff_leaf : ContDiff ℝ ∞ G
  eq_leaf : ∀ u, 3 / 2 ≤ |u| → G u = 18

/-- The lift that puts the crossings at the squeezes of the distances `g`. -/
def clampLift (g : ℝ → ℝ → ℝ) (a x : ℝ) : ℝ :=
  clamp 2 (2 + M.δ) (g a x) - clamp 2 (2 + M.δ) (D.dist a)

variable {D} {g : ℝ → ℝ → ℝ} {G : ℝ → ℝ}

lemma level_add_clampLift (g : ℝ → ℝ → ℝ) {a : ℝ} (ha : a ∈ D.route.I) (x : ℝ) :
    D.route.level a + D.clampLift g a x = clamp 2 (2 + M.δ) (g a x) := by
  rw [D.level_eq a ha, clampLift, add_sub_cancel]

/-- In part lifted, the crossings keep their order and the heights of the box. -/
lemma clampLift_props (h : D.IsSlamGraph g G) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    D.route.IsLift (fun a x => σ * D.clampLift g a x) ∧
      (∀ a ∈ D.route.I, ∀ a' ∈ D.route.I, a < a' → ∀ x,
        D.route.level a' + σ * D.clampLift g a' x < D.route.level a + σ * D.clampLift g a x) ∧
      ∀ a ∈ D.route.I, ∀ x, |D.route.level a + σ * D.clampLift g a x| < 2 + M.δ := by
  have hm := strictMono_clamp (M := M)
  have hlt : ∀ a ∈ D.route.I, ∀ a' ∈ D.route.I, a < a' → ∀ x,
      D.route.level a' + σ * D.clampLift g a' x < D.route.level a + σ * D.clampLift g a x :=
    fun a ha a' ha' haa x => by
      have e := level_add_clampLift g ha x
      have e' := level_add_clampLift g ha' x
      have h1 := hm (h.lt a ha a' ha' haa x)
      have h2 := hm (D.strictAntiOn_dist ha ha' haa)
      rw [← D.level_eq a ha, ← D.level_eq a' ha'] at h2
      rcases eq_or_lt_of_le hσ.1 with rfl | h0
      · simpa
      · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left h2.le
          (sub_nonneg.2 hσ.2)]
  have habs : ∀ a ∈ D.route.I, ∀ x, |D.route.level a + σ * D.clampLift g a x| < 2 + M.δ :=
    fun a ha x => by
      have e := level_add_clampLift g ha x
      obtain ⟨l1, l2⟩ := abs_lt.1 (abs_clamp_lt (M := M) (D.dist a))
      obtain ⟨m1, m2⟩ := abs_lt.1 (abs_clamp_lt (M := M) (g a x))
      rw [← D.level_eq a ha] at l1 l2
      refine abs_lt.2 ?_
      rcases eq_or_lt_of_le hσ.1 with rfl | h0
      · constructor <;> linarith
      · constructor <;> nlinarith [hσ.2]
  refine ⟨⟨fun a ha => ?_, fun a ha => ⟨1 / 2, by norm_num, fun x hx => ?_⟩,
    fun a ha a' ha' x e => ?_, fun a ha x => ?_⟩, hlt, habs⟩
  · exact contDiff_const.mul (((contDiff_clamp (b := 2) (B := 2 + M.δ)).comp (h.contDiff a ha)).sub
      contDiff_const)
  · simp [clampLift, h.eq_dist a ha x (by linarith)]
  · rcases lt_trichotomy a a' with hc | hc | hc
    · exact absurd e.symm (hlt a ha a' ha' hc x).ne
    · exact hc
    · exact absurd e (hlt a' ha' a ha hc x).ne
  · linarith [(abs_lt.1 (habs a ha x)).2, D.hi_lt_top, M.lt_hi]

/-- Drawn between the old distances and `g` on the outer side, the crossings and the line keep
beside the ovals. -/
lemma isBeside_clampLift (h : D.IsSlamGraph g G)
    (hg : ∀ a ∈ D.route.I, ∀ x, 5 ≤ g a x ∧ g a x ≤ D.dist a ∧
      ∀ p ∈ ClaspModel.leftOval, p 1 = x → p 0 + 10 < g a x)
    (hG : ∀ u, 5 ≤ G u ∧ G u ≤ 18 ∧ ∀ p ∈ ClaspModel.leftOval, p 1 = u → p 0 + 10 < G u)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    D.IsBeside (fun a x => σ * D.clampLift g a x) fun u =>
      (1 - σ) * (leafPoint (M := M)).im + σ * clamp 2 (2 + M.δ) (G u) := by
  have hm := strictMono_clamp (M := M)
  have hδ := M.delta_mem
  have htwo : ∀ t, 2 < t → 2 < clamp 2 (2 + M.δ) t := fun t ht => by
    have := hm ht
    rwa [(clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith [hδ.1]) 2).1
      (by norm_num)] at this
  have hmem : ∀ a ∈ D.route.I, ∀ x, D.route.level a + σ * D.clampLift g a x ∈
      Icc (clamp 2 (2 + M.δ) (g a x)) (clamp 2 (2 + M.δ) (D.dist a)) := fun a ha x => by
    have h1 := hm.monotone (hg a ha x).2.1
    rw [D.level_eq a ha, clampLift]
    exact ⟨by nlinarith [hσ.2], by nlinarith [hσ.1]⟩
  have hmemy : ∀ u, (1 - σ) * (leafPoint (M := M)).im + σ * clamp 2 (2 + M.δ) (G u) ∈
      Icc (clamp 2 (2 + M.δ) (G u)) (clamp 2 (2 + M.δ) 18) := fun u => by
    have h1 := hm.monotone (hG u).2.1
    simp only [leafPoint]
    exact ⟨by nlinarith [hσ.2], by nlinarith [hσ.1]⟩
  refine ⟨(clampLift_props h hσ).1, fun a ha x => ?_, fun a ha x => ?_,
    contDiff_const.add (contDiff_const.mul
      ((contDiff_clamp (b := 2) (B := 2 + M.δ)).comp h.contDiff_leaf)),
    fun u hu => ?_, fun u => ?_, fun u => ?_⟩
  · linarith [htwo _ (show 2 < g a x by linarith [(hg a ha x).1]), (hmem a ha x).1]
  · exact LeafModel.notMem_squeezed_starOvals (j := 1) (hg a ha x).2.2 (hg a ha x).1
      (hg a ha x).2.1 (by linarith [(D.dist_mem a ha).2]) (hmem a ha x)
  · simp only [h.eq_leaf u hu, leafPoint]
    ring
  · refine ⟨lt_of_lt_of_le (htwo _ (by linarith [(hG u).1])) (hmemy u).1, ?_⟩
    linarith [(hmemy u).2, (abs_lt.1 (abs_clamp_lt (M := M) 18)).2, hδ.2]
  · exact LeafModel.notMem_squeezed_starOvals (j := 0) (hG u).2.2 (hG u).1 (hG u).2.1
      (by norm_num) (hmemy u)

variable (D)

/-- A slam of the new edges that carries distances on the outer side of the ovals at the node to
distances on the inner side. -/
theorem exists_slamGraphs : ∃ (τ σ : Fin 2 × Bool → Circle × ℂ → V) (χ : V → V) (B : Set V)
    (g₀ g₁ : ℝ → ℝ → ℝ) (G₀ G₁ : ℝ → ℝ),
    (IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ χ ∧ IsCompact B ∧
      B ⊆ interior growPieces ∧ (∀ p ∈ B, p 0 ≤ 2) ∧ Disjoint hairpin B ∧
      (∀ p ∉ B, χ p = p) ∧
      ∀ x, range (τ x) ⊆ B ∧
        coreCircle (τ x) = (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
          (x.1.succ, x.2) hairpin ∧
        ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ x (z, (t : ℂ)) ∈
          (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
            (x.1.succ, x.2) framingPlane) ∧
    (∀ p ∈ B, |p 0| < 3 / 2 ∧ (|p 1| < 3 / 2 ∨ |p 2| < 3 / 2)) ∧
    D.IsSlamGraph g₀ G₀ ∧ D.IsSlamGraph g₁ G₁ ∧
    (∀ a ∈ D.route.I, ∀ x, 5 ≤ g₀ a x ∧ g₀ a x ≤ D.dist a ∧
      ∀ p ∈ ClaspModel.leftOval, p 1 = x → p 0 + 10 < g₀ a x) ∧
    (∀ u, 5 ≤ G₀ u ∧ G₀ u ≤ 18 ∧ ∀ p ∈ ClaspModel.leftOval, p 1 = u → p 0 + 10 < G₀ u) ∧
    (G₁ 0 < -3 / 2 ∧ ∀ a ∈ D.route.I, g₁ a 0 < -3 / 2) ∧
    χ '' edgeGraph 1 G₀ (3 / 2) = edgeGraph 1 G₁ (3 / 2) ∧
    ∀ a ∈ D.route.I, χ '' edgeGraph 2 (g₀ a) (3 / 2) = edgeGraph 2 (g₁ a) (3 / 2) := by
  classical
  obtain ⟨O, hO, hOi, hOh, hOb, hov⟩ := exists_nodeSlam_nhds
  set s := (D.finite_I.image D.dist).toFinset
  set h : ∀ j : Fin 2, Fin (![1, s.card] j) → ℝ :=
    Fin.cons (α := fun j => Fin (![1, s.card] j) → ℝ) (fun _ => 18)
      (Fin.cons (α := fun j => Fin (![s.card] j) → ℝ) (s.orderEmbOfFin rfl) finZeroElim)
  have hmono : ∀ j, StrictMono (h j) := Fin.forall_fin_two.2
    ⟨fun a b hab => absurd hab (Subsingleton.elim (α := Fin 1) a b ▸ lt_irrefl _),
      (s.orderEmbOfFin rfl).strictMono⟩
  have hh : ∀ j k, 12 < h j k := Fin.forall_fin_two.2 ⟨fun _ => show (12 : ℝ) < 18 by norm_num,
    fun k => by
    obtain ⟨a, ha, e⟩ := (D.finite_I.image D.dist).mem_toFinset.1 (s.orderEmbOfFin_mem rfl k)
    exact lt_of_lt_of_eq (by linarith [(D.dist_mem a ha).1]) e⟩
  obtain ⟨τ, σ, χ, B, G₀, G₁, g, ⟨hB, hBO, hfix⟩, hτ, hF, himg⟩ :=
    exists_starSlam hO hov hmono hh (show (1 : ℝ) < 3 / 2 by norm_num)
  have hk : ∀ a ∈ D.route.I, ∃ k, h 1 k = D.dist a := fun a ha => by
    have : D.dist a ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact (D.finite_I.image D.dist).mem_toFinset.2 (mem_image_of_mem _ ha)
    exact this
  choose k hk using hk
  set g₀ : ℝ → ℝ → ℝ := fun a => if ha : a ∈ D.route.I then G₀ 1 (k a ha) else 0
  set g₁ : ℝ → ℝ → ℝ := fun a => if ha : a ∈ D.route.I then G₁ 1 (k a ha) else 0
  have e₀ : ∀ a (ha : a ∈ D.route.I), g₀ a = G₀ 1 (k a ha) := fun a ha => dif_pos ha
  have e₁ : ∀ a (ha : a ∈ D.route.I), g₁ a = G₁ 1 (k a ha) := fun a ha => dif_pos ha
  have hord : ∀ a (ha : a ∈ D.route.I), ∀ a' (ha' : a' ∈ D.route.I), a < a' →
      k a' ha' < k a ha := fun a ha a' ha' haa => (hmono 1).lt_iff_lt.1 (by
    rw [hk a ha, hk a' ha']
    exact D.strictAntiOn_dist ha ha' haa)
  refine ⟨τ, σ, χ, B, g₀, g₁, G₀ 0 (0 : Fin 1),
    G₁ 0 (0 : Fin 1), ⟨g, hB, hBO.trans hOi,
      fun p hp => by linarith [(abs_lt.1 (hOb p (hBO hp)).1).2], hOh.mono_right hBO, hfix,
      fun ⟨j, b⟩ => ⟨(hτ j b).1, ?_, fun z t _ => ?_⟩⟩, fun p hp => hOb p (hBO hp), ?_, ?_,
    fun a ha x => ?_, fun u => ⟨((hF 0).start_mem (0 : Fin 1) u).1,
        ((hF 0).start_mem (0 : Fin 1) u).2,
      (hF 0).start_right (0 : Fin 1) u⟩, ⟨(hF 0).zero_lt (0 : Fin 1), fun a ha => ?_⟩,
    himg 0 (0 : Fin 1), fun a ha => ?_⟩
  · rw [(hτ j b).2.1]
    exact starEdge_image_oval _ _ _ _
  · obtain ⟨x, hx, hb, h0, e⟩ := (hτ j b).2.2 z t
    rw [e]
    exact starEdge_mem_framingPlane _ _ _ _ hx hb h0
  · exact ⟨fun a ha => e₀ a ha ▸ ((hF 1).contDiff _).1,
      fun a ha x hx => by rw [e₀ a ha, ((hF 1).eq_const _ x hx).1, hk a ha],
      fun a ha a' ha' haa x => by
        rw [e₀ a ha, e₀ a' ha']; exact ((hF 1).lt _ _ (hord a ha a' ha' haa) x).1,
      ((hF 0).contDiff (0 : Fin 1)).1, fun u hu => ((hF 0).eq_const (0 : Fin 1) u hu).1⟩
  · exact ⟨fun a ha => e₁ a ha ▸ ((hF 1).contDiff _).2,
      fun a ha x hx => by rw [e₁ a ha, ((hF 1).eq_const _ x hx).2, hk a ha],
      fun a ha a' ha' haa x => by
        rw [e₁ a ha, e₁ a' ha']; exact ((hF 1).lt _ _ (hord a ha a' ha' haa) x).2,
      ((hF 0).contDiff (0 : Fin 1)).2, fun u hu => ((hF 0).eq_const (0 : Fin 1) u hu).2⟩
  · rw [e₀ a ha]
    exact ⟨((hF 1).start_mem _ x).1, hk a ha ▸ ((hF 1).start_mem _ x).2, (hF 1).start_right _ x⟩
  · rw [e₁ a ha]
    exact (hF 1).zero_lt _
  · rw [e₀ a ha, e₁ a ha]
    exact himg 1 (k a ha)

/-- A graph over the middle and the same points outside give the same image. -/
private lemma image_eq_of {f : V → V} {c c' : ℝ → V} {W J : Set ℝ} (hW : W ⊆ J)
    (hmid : f '' (c '' W) = c' '' W) (hout : ∀ u ∈ J \ W, f (c u) = c u ∧ c u = c' u) :
    f '' (c '' J) = c' '' J := by
  rw [← union_sdiff_cancel hW, image_union, image_union, image_union, hmid, image_image]
  exact congrArg _ (image_congr fun u hu => (hout u hu).1.trans (hout u hu).2)

/-- Off the squeezed support of a slam near the planes of the ovals. -/
private lemma notMem_squeezed {B : Set V}
    (hB : ∀ p ∈ B, |p 0| < 3 / 2 ∧ (|p 1| < 3 / 2 ∨ |p 2| < 3 / 2)) {p : V}
    (hp : p ∈ boxSqueeze M.δ '' B) :
    |p 0| < 3 / 2 ∧ (|p 1| < 3 / 2 ∨ |p 2| < 3 / 2) ∧ |p 1| ≤ 2 + M.δ ∧ |p 2| ≤ 2 + M.δ := by
  obtain ⟨o, ho, rfl⟩ := hp
  have hδ := M.delta_mem
  obtain ⟨h0, h12⟩ := hB o ho
  obtain ⟨-, ⟨l1, u1⟩, l2, u2⟩ := ((boxSqueeze_props hδ.1).2.1 o).2
  have h2 := fun t (ht : |t| ≤ (2 : ℝ)) =>
    (clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith [hδ.1]) t).1 ht
  refine ⟨?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have e := (clamp_props (by norm_num) (show (9 / 2 : ℝ) < 9 / 2 + M.δ by linarith [hδ.1])
      (o 0 - 3 / 2)).1 (abs_le.2 ⟨by linarith [(abs_lt.1 h0).1], by linarith [(abs_lt.1 h0).2]⟩)
    simp [boxSqueeze, e, h0]
  · rcases h12 with h | h
    · exact .inl (by simp [boxSqueeze, h2 _ (h.le.trans (by norm_num)), h])
    · exact .inr (by simp [boxSqueeze, h2 _ (h.le.trans (by norm_num)), h])

/-- A slam carries the arcs over the outer distances to those over the inner ones. -/
theorem image_arcs_clampLift {χ : V → V} {B : Set V}
    (hB : ∀ p ∈ B, |p 0| < 3 / 2 ∧ (|p 1| < 3 / 2 ∨ |p 2| < 3 / 2))
    {f : V → V} (hf : ∀ p, f (boxSqueeze M.δ p) = boxSqueeze M.δ (χ p))
    (hfix : ∀ p ∉ boxSqueeze M.δ '' B, f p = p) {g₀ g₁ : ℝ → ℝ → ℝ} {G₀ G₁ : ℝ → ℝ}
    (h₀ : D.IsSlamGraph g₀ G₀) (h₁ : D.IsSlamGraph g₁ G₁)
    (hG : χ '' edgeGraph 1 G₀ (3 / 2) = edgeGraph 1 G₁ (3 / 2))
    (hg : ∀ a ∈ D.route.I, χ '' edgeGraph 2 (g₀ a) (3 / 2) = edgeGraph 2 (g₁ a) (3 / 2))
    {q : ℂ} (hq : q ∈ D.points) :
    f '' (D.arcs 1 (D.clampLift g₀) (fun u => clamp 2 (2 + M.δ) (G₀ u)) q '' Icc D.Lo D.Hi) =
      D.arcs 1 (D.clampLift g₁) (fun u => clamp 2 (2 + M.δ) (G₁ u)) q '' Icc D.Lo D.Hi := by
  classical
  have hδ := M.delta_mem
  have himg : ∀ {i : Fin 3} {H H' : ℝ → ℝ}, χ '' edgeGraph i H (3 / 2) = edgeGraph i H' (3 / 2) →
      f '' (boxSqueeze M.δ '' edgeGraph i H (3 / 2)) =
        boxSqueeze M.δ '' edgeGraph i H' (3 / 2) := fun e => by
    rw [← e, image_image, image_image]
    exact image_congr fun p _ => hf p
  have hle : ∀ {t : ℝ}, t ∈ Icc (-(3 / 2) : ℝ) (3 / 2) → |t| ≤ 2 := fun ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, hrest⟩⟩
  · obtain ⟨a, ha, rfl⟩ := hb
    have hc : ∀ Δ y, D.arcs 1 Δ y ⟨a, D.route.L⟩ = D.route.curve 1 Δ a := fun Δ y =>
      funext fun u => D.arcs_bundle _ _ _ ha u
    rw [hc, hc]
    obtain ⟨c1, c2⟩ := D.route.covers a ha
    obtain ⟨a1, a2⟩ := D.abscissa_mem a (.inr ha)
    set W := {u | u ∈ Icc D.route.Za D.route.Zb ∧ a + D.route.phi u ∈ Icc (-(3 / 2) : ℝ) (3 / 2)}
    have hW : (fun u => a + D.route.phi u) '' W = Icc (-(3 / 2) : ℝ) (3 / 2) := by
      refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hu.2) fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc D.Za_le_Zb
        (continuous_const.add D.route.contDiff_phi.continuous).continuousOn
        (show x ∈ Icc (a + D.route.phi D.route.Za) (a + D.route.phi D.route.Zb) from
          ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact ⟨u, ⟨hu, hx⟩, rfl⟩
    have hpt : ∀ g u, u ∈ W → D.route.curve 1 (D.clampLift g) a u =
        boxSqueeze M.δ (nodeTurn 2 (planePoint (g a (a + D.route.phi u)) (a + D.route.phi u))) :=
      fun g u hu => by
        have hφ : D.route.phi u ≠ 0 := fun e => by linarith [hu.2.1, e ▸ add_zero a]
        refine .trans ?_ (boxSqueeze_nodeTurn hδ.1 1 (hle hu.2)).symm
        rw [← level_add_clampLift g ha]
        ext i
        fin_cases i <;>
          simp [nodeTurn_two, planePoint, D.route.kappa_eq_one u hφ, LeafRoute.bump, hu.1.1,
            hu.1.2, D.route.level_eq a ha u hu.1]
    have hcW : ∀ g, D.route.curve 1 (D.clampLift g) a '' W =
        boxSqueeze M.δ '' edgeGraph 2 (g a) (3 / 2) := fun g => by
      rw [image_congr (hpt g), edgeGraph, ← hW, image_image, image_image]
    refine image_eq_of (fun u hu => ?_) (by rw [hcW, hcW]; exact himg (hg a ha)) ?_
    · obtain ⟨l, r⟩ := D.route.window_subset hu.1
      exact ⟨(D.Lo_lt_zt.trans l).le, (r.trans D.ztop_lt).le⟩
    rintro u ⟨-, hu⟩
    by_cases hw : u ∈ Icc D.route.Za D.route.Zb
    · have hx : 3 / 2 ≤ |a + D.route.phi u| := by
        by_contra hc
        obtain ⟨l, r⟩ := abs_lt.1 (not_le.1 hc)
        exact hu ⟨hw, l.le, r.le⟩
      refine ⟨hfix _ fun hm => ?_, ?_⟩
      · have := (notMem_squeezed hB hm).1
        simp at this
        linarith
      · ext i
        fin_cases i <;>
          simp [LeafRoute.bump, clampLift, h₀.eq_dist a ha _ hx, h₁.eq_dist a ha _ hx]
    · refine ⟨hfix _ fun hm => ?_, ?_⟩
      · obtain ⟨m0, -, -, m2⟩ := notMem_squeezed hB hm
        simp [LeafRoute.bump, hw] at m0 m2
        obtain ⟨l, r⟩ := abs_lt.1 m0
        have := D.route.lt_outside a ha u hw ⟨by linarith, by linarith⟩
        linarith [(abs_le.1 m2).2, D.hi_lt_top, M.lt_hi]
      · ext i
        fin_cases i <;> simp [LeafRoute.bump, hw]
  · have hc : ∀ Δ y, D.arcs 1 Δ y (leafPoint (M := M)) = fun u => !₂[0, y u, u] := fun Δ y =>
      funext fun u => D.arcs_leafPoint _ _ _ u
    rw [hc, hc]
    have hpt : ∀ G : ℝ → ℝ, ∀ u ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
        (!₂[0, clamp 2 (2 + M.δ) (G u), u] : V) =
          boxSqueeze M.δ (nodeTurn 1 (planePoint (G u) u)) := fun G u hu => by
      refine .trans ?_ (boxSqueeze_nodeTurn hδ.1 0 (hle hu)).symm
      ext i
      fin_cases i <;> simp [nodeTurn_one, planePoint]
    have hcW : ∀ G : ℝ → ℝ, (fun u => (!₂[0, clamp 2 (2 + M.δ) (G u), u] : V)) ''
        Icc (-(3 / 2) : ℝ) (3 / 2) = boxSqueeze M.δ '' edgeGraph 1 G (3 / 2) := fun G => by
      rw [image_congr (hpt G), edgeGraph, image_image]
    refine image_eq_of (fun u hu => ?_) (by rw [hcW, hcW]; exact himg hG) ?_
    · have := D.hi_lt_top.trans D.top_lt_zt
      exact ⟨by linarith [hu.1, D.Lo_lt, M.lo_lt, hδ.1],
        by linarith [hu.2, D.zt_le_ztop, D.ztop_lt, M.lt_hi, hδ.1]⟩
    rintro u ⟨-, hu⟩
    have hu' : 3 / 2 ≤ |u| := (not_le.1 fun hc => hu (abs_le.1 hc)).le
    refine ⟨hfix _ fun hm => ?_, by simp [h₀.eq_leaf u hu', h₁.eq_leaf u hu']⟩
    have h18 := (leafPoint_im_mem (M := M)).1
    obtain ⟨-, m1 | m2, -, -⟩ := notMem_squeezed hB hm
    · simp [h₀.eq_leaf u hu', leafPoint] at m1 h18
      linarith [(abs_lt.1 m1).2]
    · simp at m2
      linarith
  · have hpq : ∀ Δ y, D.arcs 1 Δ y q = point q := fun Δ y =>
      funext fun u => by rw [arcs, if_neg hb, if_neg hp]
    rw [hpq, hpq]
    refine image_eq_of (subset_refl _) ?_ fun u hu => absurd hu.1 hu.2
    rw [image_image]
    refine image_congr fun u _ => hfix _ fun hm => ?_
    obtain ⟨m0, -, m1, -⟩ := notMem_squeezed hB hm
    simp [point] at m0 m1
    obtain ⟨l0, r0⟩ := abs_lt.1 m0
    obtain ⟨l1, r1⟩ := abs_le.1 m1
    rcases hrest with hS | ⟨-, e2⟩
    · exact disjoint_left.1 M.others_outside hS
        (.inr ⟨⟨by linarith, by linarith⟩, by linarith [hδ.2]⟩)
    · linarith [e2.2, D.L_lt, hδ.2]

/-- A route takes a slam of the new edges: the bundle lifted across the column below the node and
the line beside the arm drawn round it give, with the map of the model, the knots that the bent
lines give with the map after the slam. -/
theorem exists_slam : ∃ (τ σ : Fin 2 × Bool → Circle × ℂ → V) (χ : V → V) (B : Set V)
    (Δ : ℝ → ℝ → ℝ) (y : ℝ → ℝ),
    IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ χ ∧ IsCompact B ∧
    B ⊆ interior growPieces ∧ (∀ p ∈ B, p 0 ≤ 2) ∧ Disjoint hairpin B ∧ (∀ p ∉ B, χ p = p) ∧
    (∀ x, range (τ x) ⊆ B ∧
      coreCircle (τ x) = (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
        (x.1.succ, x.2) hairpin ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ x (z, (t : ℂ)) ∈
        (starClasper (fun _ => .diskLeaf) fun _ => by decide).halfEdgeImage
          (x.1.succ, x.2) framingPlane) ∧
    D.route.IsLift Δ ∧
    (∀ a ∈ D.route.I, ∀ a' ∈ D.route.I, a < a' → ∀ x,
      D.route.level a' + Δ a' x < D.route.level a + Δ a x) ∧
    (∀ a ∈ D.route.I, (∀ x, 3 / 2 ≤ |x| → Δ a x = 0) ∧ D.route.level a + Δ a 0 < -3 / 2 ∧
      ∀ x, |D.route.level a + Δ a x| < 2 + M.δ) ∧
    (ContDiff ℝ ∞ y ∧ (∀ u, 3 / 2 ≤ |u| → y u = (leafPoint (M := M)).im) ∧ y 0 < -3 / 2 ∧
      ∀ u, |y u| < 2 + M.δ) ∧
    SameType D.C' D.points (slabConj D.Lo D.Hi (M.grownMap χ)) (slabConj D.Lo D.Hi M.psi)
      (chartArcs D.Lo D.Hi D.bentArcs) (chartArcs D.Lo D.Hi (D.arcs 1 Δ y)) := by
  classical
  obtain ⟨τ, σ, χ, B, g₀, g₁, G₀, G₁, ⟨g, hB, hBi, hB2, hBd, hfix, hτ⟩, hBb, h₀, h₁, hg₀, hG₀,
    ⟨hG1, hg1⟩, hG, hgg⟩ := D.exists_slamGraphs
  have hδ := M.delta_mem
  have hm := strictMono_clamp (M := M)
  have hlow : ∀ t, t < -3 / 2 → clamp 2 (2 + M.δ) t < -3 / 2 := fun t ht => by
    have := hm ht
    rwa [(clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith [hδ.1]) (-3 / 2)).1
      (by norm_num [abs_le])] at this
  have hτ' : ∀ x, range (τ x) ⊆ B ∧ coreCircle (τ x) = starEdge x.1.succ '' oval x.2 := fun x =>
    ⟨(hτ x).1, (hτ x).2.1.trans (starEdge_image_oval _ _ _ _).symm⟩
  obtain ⟨hclosed, hψ, hinj, hd, hmaps, hfout⟩ :=
    LeafModel.grownMap_props (M := M) g hB hB2 hBd hfix hτ'
  set f := Function.extend (boxSqueeze M.δ) (boxSqueeze M.δ ∘ χ) id
  obtain ⟨lift₁, lt₁, abs₁⟩ := clampLift_props h₁ (σ := 1) (by simp)
  simp only [one_mul] at lift₁ lt₁ abs₁
  have h52 : ∀ w : ℂ, |w.re| ≤ 3 → |w.im| ≤ 3 → w ∈ D.C' := fun w hr hi =>
    interior_subset (D.rect_subset ⟨⟨by linarith [(abs_le.1 hr).1], by linarith [(abs_le.1 hr).2]⟩,
      by linarith [(abs_le.1 hi).1, D.L_lt], by linarith [(abs_le.1 hi).2]⟩)
  have hlh : D.Lo < -2 - M.δ ∧ 2 + M.δ < D.Hi := ⟨by linarith [D.Lo_lt, M.lo_lt], by
    linarith [M.lt_hi, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  have hcores : ∀ p ∈ M.cores, shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := M.region_subset p (M.cores_subset hp)
    exact ⟨D.C_subset h1, by linarith [D.Lo_lt],
      by linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  have hgrown : ∀ p ∈ M.grownCores, shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi := by
    rintro p (hp | hp)
    · exact hcores p hp
    · obtain ⟨h0, -, -, h2⟩ := LeafModel.squeezed_starOvals_bounds hp
      obtain ⟨o, -, rfl⟩ := hp
      obtain ⟨-, ⟨l1, u1⟩, -⟩ := ((boxSqueeze_props hδ.1).2.1 o).2
      obtain ⟨l2, u2⟩ := abs_lt.1 h2
      exact ⟨h52 _ (by simpa [shadow] using h0.trans (by norm_num)) (by
        simp [shadow, abs_le]; constructor <;> linarith [hδ.2]), by linarith, by linarith⟩
  have hffix : ∀ p, ¬(shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi) → f p = p := fun p hp =>
    hfout p fun hm => by
      obtain ⟨m0, -, m1, m2⟩ := notMem_squeezed hBb hm
      obtain ⟨l2, r2⟩ := abs_le.1 m2
      exact hp ⟨h52 _ (by simpa [shadow] using m0.le.trans (by norm_num))
        (by simpa [shadow] using m1.trans (by linarith [hδ.2])), by linarith, by linarith⟩
  have hgfix : ∀ p, ¬(shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi) → M.grownMap χ p = p :=
    fun p hp => by
      show M.psi (f p) = p
      rw [hffix p hp]
      refine M.psi_eq p fun hm => hp ?_
      obtain ⟨h1, h2, h3⟩ := M.region_subset p hm
      exact ⟨D.C_subset h1, by linarith [D.Lo_lt],
        by linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  -- straighten the bend, then slide the slam from the map to the arcs
  have hbent := D.sameType_bent hclosed hgrown hψ hinj hd hgfix (Δ := D.clampLift g₀)
    (y := fun u => clamp 2 (2 + M.δ) (G₀ u)) fun s hs => isBeside_clampLift h₀ hg₀ hG₀ hs
  have hbeside : D.IsBeside (D.clampLift g₀) fun u => clamp 2 (2 + M.δ) (G₀ u) := by
    simpa using isBeside_clampLift h₀ hg₀ hG₀ (σ := 1) (by simp)
  have himg := fun q (hq : q ∈ D.points) => D.image_arcs_clampLift hBb
    (fun p => (injective_boxSqueeze hδ.1).extend_apply _ _ p) hfout h₀ h₁ hG hgg hq
  have harcs := D.isArcs_arcs (t := 1) (y := fun u => clamp 2 (2 + M.δ) (G₁ u)) (by simp) lift₁
    ((contDiff_clamp (b := 2) (B := 2 + M.δ)).comp h₁.contDiff_leaf)
    (fun u hu => ?_) (fun u => ((abs_clamp_lt (M := M) _).le.trans (by linarith [hδ.2])))
    (fun a ha u hu => ?_) fun a ha e => ?_
  rotate_left
  · show clamp 2 (2 + M.δ) (G₁ u) = _
    rw [h₁.eq_leaf u]
    · rfl
    rcases not_and_or.1 hu with h1 | h1
    · linarith [neg_le_abs u, not_lt.1 h1, hlh.1, hδ.1]
    · linarith [le_abs_self u, not_lt.1 h1, D.hi_lt_top, M.lt_hi, hδ.1]
  · rw [one_mul, D.route.level_eq a ha u hu]
    obtain ⟨l, r⟩ := abs_lt.1 (abs₁ a ha (a + D.route.phi u))
    exact ⟨by linarith, by linarith⟩
  · rw [sub_self, zero_mul, add_zero, level_add_clampLift g₁ ha] at e
    have h0 : G₁ (clamp 2 (2 + M.δ) (g₁ a 0)) = 0 := hm.injective (e.trans
      ((clamp_props (by norm_num) (show (2 : ℝ) < 2 + M.δ by linarith [hδ.1]) 0).1
        (by norm_num)).symm)
    have hv := hlow _ (hg1 a ha)
    rw [h₁.eq_leaf _ (by linarith [neg_le_abs (clamp 2 (2 + M.δ) (g₁ a 0))])] at h0
    norm_num at h0
  refine ⟨τ, σ, χ, B, D.clampLift g₁, fun u => clamp 2 (2 + M.δ) (G₁ u), g, hB, hBi, hB2, hBd,
    hfix, hτ, lift₁, lt₁, fun a ha => ⟨fun x hx => ?_, ?_, abs₁ a ha⟩,
    ⟨(contDiff_clamp (b := 2) (B := 2 + M.δ)).comp h₁.contDiff_leaf, fun u hu => ?_,
      hlow _ hG1, fun u => abs_clamp_lt _⟩, ?_⟩
  · simp [clampLift, h₁.eq_dist a ha x hx]
  · rw [level_add_clampLift g₁ ha]
    exact hlow _ (hg1 a ha)
  · show clamp 2 (2 + M.δ) (G₁ u) = _
    rw [h₁.eq_leaf u hu]
    rfl
  refine hbent.slide (by linarith [hlh.1, hlh.2, hδ.1]) harcs M.isClosed_cores hcores
    M.contDiffOn_psi M.injOn_psi M.injective_fderiv_psi hffix himg
    fun q hq u hu hm => ?_
  obtain ⟨p, ⟨v, hv, rfl⟩, e⟩ := (himg q hq).symm.subset (mem_image_of_mem _ hu)
  refine hmaps ?_ (e.symm ▸ hm)
  rw [mem_compl_iff, D.arcs_eq_slidArcs _ _ q]
  exact D.slidArcs_notMem hbeside (by simp) (by simp) (by simp) (.inl rfl) hq v

end RouteData

end Canon.Clasper
