/-
Straight two-ball diagrams over split unions.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.Lasagna.Transport.MappedLink
import Canon.Lemmas.Lasagna.Twist.Base.SplitDiagram
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightenedSplit
import Canon.Models.EmptyTheory
import Canon.Models.LasagnaBall.Radial
import Canon.Models.RoundAnnulus

/-!
# Straight two-ball diagrams over split unions

Two framed links of the sphere on the two sides of the plane `x₀ = 0` and their union are joined by
a two-ball diagram with straight surface.  An isotopy carries the links near the points `(±1, 0, 0)`
of space; there the rays from the centres of the two balls form a split diagram, and this is
straightened while the isotopy runs back.

## Main results

* `FurtherNotions.FoamAlgebra.exists_convex`: a compact part of a half-space lies in a convex one.
* `FurtherNotions.FoamAlgebra.exists_isStraightSplit_of_sides`: the diagram.
* `FurtherNotions.FoamAlgebra.exists_isStraightSplit_of_isSplitUnion`: the diagram over a split union of
  drawn links.
-/

open Set Function Filter Metric Knot FoamCat Lasagna FurtherTheory.TreeChart Manifold
open scoped ContDiff Topology Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- A compact part of a half-space lies in a convex one, with any point. -/
theorem exists_convex {σ : ℝ} {S : Set R3} (hS : IsCompact S) (hσ : ∀ x ∈ S, 0 < σ * x 0) {z : R3}
    (hz : 0 < σ * z 0) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ z ∈ K ∧ S ⊆ K ∧ ∀ x ∈ K, 0 < σ * x 0 := by
  have hS' := hS.insert z
  obtain ⟨x, hx, hmin⟩ := hS'.exists_isMinOn (insert_nonempty z S)
    (f := fun y : R3 => σ * y 0) (by fun_prop)
  obtain ⟨R, hR⟩ := hS'.isBounded.subset_closedBall 0
  have hsub : insert z S ⊆ closedBall 0 R ∩ {y | σ * x 0 ≤ σ * y 0} := fun y hy => ⟨hR hy, hmin hy⟩
  exact ⟨closedBall 0 R ∩ {y | σ * x 0 ≤ σ * y 0},
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const (by fun_prop)),
    (convex_closedBall 0 R).inter (convex_halfSpace_ge (f := fun y : R3 => σ * y 0)
      ⟨fun x y => by simp [mul_add], fun c x => by simp [mul_left_comm]⟩ _),
    hsub (mem_insert z S), (subset_insert z S).trans hsub, fun y hy =>
      lt_of_lt_of_le (hx.elim (fun h => h ▸ hz) (hσ x)) hy.2⟩

/-- Carrying a link along two diffeomorphisms carries it along their composite. -/
private theorem isMappedTo_diffeomorph_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {K K' K'' : OrientedFramedLink I M}
    {g h : M ≃ₘ^∞⟮I, I⟯ M} (hg : K.IsMappedTo g K') (hh : K'.IsMappedTo h K'') :
    K.IsMappedTo (g.trans h) K'' := by
  have e := tangentMap_comp (h.mdifferentiable (by simp)) (g.mdifferentiable (by simp))
  refine ⟨Eq.trans ?_ hh.1, Eq.trans ?_ hh.2⟩
  · rw [← hg.1, ← image_comp]
    exact congrArg (· '' K.tangents) e
  · rw [← hg.2, ← image_comp]
    exact congrArg (· '' K.framing) e

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : R4) 1

/-- The sign of a side. -/
private def sideSign (b : Bool) : ℝ := if b then 1 else -1

variable {L : Bool → SphereLink} {T : SphereLink}

/-- **Links on the two sides have a straight two-ball diagram** to their union. -/
theorem exists_isStraightSplit_of_sides {S : Bool → Set R3} (hS : ∀ b, IsCompact (S b))
    (hneg : ∀ x ∈ S false, x 0 < 0) (hpos : ∀ x ∈ S true, 0 < x 0)
    (hmem : ∀ b, ∀ p ∈ (L b).carrier, ∃ x ∈ S b, stereoInv x = p)
    (htan : T.tangents = (L false).tangents ∪ (L true).tangents)
    (hfra : T.framing = (L false).framing ∪ (L true).framing) :
    ∃ E : Lasagna.Diagram L T, IsStraightSplit E := by
  -- the points to which the links are carried
  let z : Bool → R3 := fun b => EuclideanSpace.single 0 (sideSign b)
  have hz : ∀ b, 0 < sideSign b * z b 0 := fun b => by cases b <;> simp [z, sideSign]
  choose K hKc hKx hzK hSK hK using fun b => exists_convex (hS b) (σ := sideSign b) (fun x hx => by
    cases b
    exacts [by simpa [sideSign] using hneg x hx, by simpa [sideSign] using hpos x hx]) (hz b)
  have hKneg : ∀ x ∈ K false, x 0 < 0 := fun x hx => by simpa [sideSign] using hK false x hx
  have hKpos : ∀ x ∈ K true, 0 < x 0 := fun x hx => by simpa [sideSign] using hK true x hx
  have hzcap : ∀ b, 1 / 2 < sideSign b * (stereoInv (z b) : R4) 0 := fun b => by
    cases b <;> norm_num [z, sideSign, stereoInv_apply]
  have hcap : ∀ b, IsOpen {x : R3 | 1 / 2 < sideSign b * (stereoInv x : R4) 0} := fun b =>
    isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp
        (continuous_subtype_val.comp continuous_stereoInv)))
  have hO : ∀ b, IsOpen {x : R3 | 0 < sideSign b * x 0} := fun b =>
    isOpen_lt continuous_const (by fun_prop)
  choose ε hε hεz using fun b => Metric.isOpen_iff.1 (hcap b) (z b) (hzcap b)
  choose Θ hΘ hΘ0 hΘK using fun b => exists_supportedFamily_star (z := z b) (A := K b)
    (D := ball (z b) (ε b)) (D₁ := ∅) (H := K b) (U := {x : R3 | 0 < sideSign b * x 0}) (hKc b)
    subset_rfl (hKc b).isClosed ((hKx b).starConvex (hzK b)) isOpen_ball
    ((convex_ball _ _).starConvex (mem_ball_self (hε b))) (mem_ball_self (hε b)) isClosed_empty
    (empty_subset _) (hO b) (hK b)
  have hne : ∀ b, {x : R3 | 0 < sideSign b * x 0} ⊆ {x | x 0 ≠ 0} := fun b x hx h0 => by
    simp [h0] at hx
  have hG' := ((hΘ true).mono (hne true)).comp ((hΘ false).mono (hne false))
  have hG'K : ∀ b, ∀ x ∈ K b, 1 / 2 < sideSign b *
      (stereoInv (Θ true 1 (Θ false 1 x)) : R4) 0 := fun b x hx => by
    have h1 := hεz b (hΘK b x hx).1
    cases b
    · rwa [(hΘ true).eq_of_notMem 1 fun h => ?_]
      have h2 := hK false _ (hΘK false x hx).2
      simp only [sideSign, mem_ofPred_eq, if_true, Bool.false_eq_true, if_false] at h h2
      linarith
    · rwa [(hΘ false).eq_of_notMem 1 fun h => ?_]
      have h2 := hKpos x hx
      simp only [sideSign, mem_ofPred_eq, Bool.false_eq_true, if_false] at h
      linarith
  obtain ⟨G, hG, hGi⟩ := hG'.exists_inverse
  obtain ⟨-, g, -, hgi, hg⟩ := (hG'.mono (subset_univ _)).exists_sphereEnd
  choose h hi hh using fun b => exists_centreShift (c := splitCentre b)
    (by rw [norm_splitCentre]; norm_num)
  choose K₀ hK₀ using fun b => (L b).exists_isMappedTo g
  choose L₀ hL₀ using fun b => (K₀ b).exists_isMappedTo (h b)
  obtain ⟨T₀, hT₀⟩ := T.exists_isMappedTo g
  choose D hD hDb using fun b => Diagram.exists_isRadial (L₀ b) (r := 1 / 2) (by norm_num)
    (by norm_num)
  have hemi : ∀ b, ∀ p ∈ (L₀ b).carrier, InSplitHemisphere b p := fun b p hp => by
    rw [OrientedFramedLink.carrier_eq_image (hL₀ b), OrientedFramedLink.carrier_eq_image (hK₀ b)]
      at hp
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hp
    obtain ⟨x, hx, rfl⟩ := hmem b q hq
    have h1 := hG'K b x (hSK b hx)
    have h2 : ⟪splitCentre b, (stereoInv (Θ true 1 (Θ false 1 x)) : R4)⟫_ℝ =
        sideSign b * (stereoInv (Θ true 1 (Θ false 1 x)) : R4) 0 / 2 := by
      cases b <;> simp [splitCentre, sideSign, EuclideanSpace.inner_single_left] <;> ring
    have h3 : 0 < ⟪splitCentre b, (stereoInv (Θ true 1 (Θ false 1 x)) : R4) - splitCentre b⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_splitCentre, h2]
      linarith
    rw [InSplitHemisphere, hh, inner_smul_right, hg]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 fun h => by simp [h] at h3)) h3
  obtain ⟨E, hE⟩ := exists_isSplit_of_cylinders hh hL₀ hemi D hDb
    (fun b => ((hD b).surface_eq (hDb b)).1) (M := T₀)
    (by rw [← hT₀.1, ← (hK₀ _).1, ← (hK₀ _).1, htan, image_union, union_comm])
    (by rw [← hT₀.2, ← (hK₀ _).2, ← (hK₀ _).2, hfra, image_union, union_comm])
  obtain ⟨E', hE', -⟩ := exists_straightened (EmptyTheory.emptyTheory ℤ 0) hE hKc hKx
    (fun b => ⟨_, hzK b⟩) hKneg hKpos (fun b p hp => (hmem b p hp).imp
      fun x hx => ⟨hSK b hx.1, hx.2⟩) hi hh (.refl _) hG (fun _ _ _ => rfl) .refl (fun _ => rfl)
    hgi.symm (fun x => g.injective ((g.apply_symm_apply _).trans
      (.trans (congrArg stereoInv (hGi 1 x).2.symm) (hg _).symm))) hT₀.symm
    fun b => isMappedTo_diffeomorph_trans (hL₀ b).symm (hK₀ b).symm
  exact ⟨E', hE'⟩

/-- **Split unions of drawn links have straight two-ball diagrams.** -/
theorem exists_isStraightSplit_of_isSplitUnion {X Y Z : DrawnLink} (h : IsSplitUnion X Y Z)
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) : ∃ E : Lasagna.Diagram L T, IsStraightSplit E := by
  have hU := IsPair.tangents_framing ⟨h.2.2.1, ⟨⟨0, h.2.2.2.1.1, h.2.2.2.1.2.1⟩, h.2.2.2.1.2.2⟩,
    h.2.2.2.2.1, h.2.2.2.2.2⟩ hX hY hZ
  have hmem : ∀ {W : DrawnLink} {K : SphereLink}, IsVerticalLink K W.link → ∀ p ∈ K.carrier,
      ∃ x ∈ W.link.carrier, stereoInv x = p := fun {W K} hK p hp => by
    obtain ⟨v, hv, rfl⟩ := hp
    rw [hK.1] at hv
    obtain ⟨i, t, c, -, rfl⟩ := hv
    exact ⟨W.link i t, Link.mem_carrier.2 ⟨i, t, rfl⟩, rfl⟩
  exact exists_isStraightSplit_of_sides
    (S := fun b => bif b then Y.link.carrier else X.link.carrier)
    (fun b => by cases b; exacts [X.link.isCompact_carrier, Y.link.isCompact_carrier]) h.1 h.2.1
    (fun b => by cases b; exacts [hmem hX, hmem hY]) hU.1 hU.2

end FurtherNotions.FoamAlgebra

end
