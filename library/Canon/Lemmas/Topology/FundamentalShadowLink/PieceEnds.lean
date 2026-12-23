/-
A lifted piece among the ends of a cone metric.
-/
import Canon.Lemmas.Hyperbolic.Branched.ModelRegion
import Canon.Lemmas.Hyperbolic.Turnover.SidePoint
import Canon.Lemmas.Topology.FundamentalShadowLink.CuspEnds
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelChart
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceRigidity

/-!
# Developing a piece of the model in a cone metric

Each lifted piece has six ends, the axes or horoballs of its meridians, and they have a centre.
If an isometry carries the holonomies of the meridians to the rotations about the edges of the
tetrahedron of a block model, the tetrahedron develops in the completed cover around the centre,
off the singular set, with the displacements of the meridians of the model.

## Main definition

* `FundamentalShadowLink.IsPlacedPiece`.

## Main results

* `FundamentalShadowLink.exists_isPlacedPiece`: **the piece**.
* `FundamentalShadowLink.IsPlacedPiece.eq_of_near`: placed pieces with two common ends agree near
  their centres.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.Branched HypConvex
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron
open Hyperbolic.Turnover (pairLevel faceThird faceFourth)
open UniformSpace (Completion)
open scoped MatrixGroups

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
  {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → D.Complement}
  (h : IsLiftCover (smoothInclusion e ∘ p)) {hp : IsCoveringMap p} {κ : Type*}
  (P : D.Periphery hp κ) (K : κ → EndData (Completion (LiftedSpace h))) (B : D.BlockModel a)
  (dev : E → Hyperbolic.UpperHalfSpace)

/-- `x₀` is a centre of the six ends of `L`, and `Ψ` places the piece about it: it develops to the
tetrahedron moved by `Φ⁻¹`, is near `x₀` where that is near the image of `x₀`, has on each side of
a triangle a point near the centre, and near an edge is moved by the meridian no further than twice
the level. -/
structure IsPlacedPiece (L : D.PieceLift p)
    (Φ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (x₀ : Completion (LiftedSpace h)) (Ψ : C(OpenPiece, E)) : Prop where
  centre : ∀ k l i, k ≠ l → P.IsIndex L k l i →
    infDist x₀ (K i).carrier ≤ (K i).radius (1 / 20) + 130
  develop : ∀ q, dev (Ψ q) = Φ⁻¹ (B.chart L.vertex q)
  near : ∀ q, dist (LiftedSpace.extend dev x₀) (Φ⁻¹ (B.chart L.vertex q)) ≤ 1000 →
    dist x₀ (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (Ψ q)) ≤ 1000
  side : ∀ i j, i ≠ j → ∃ q, q ∈ triangle i ∧ q ∈ hexagon j ∧
    dist (LiftedSpace.extend dev x₀) (Φ⁻¹ (B.chart L.vertex q)) ≤ 442
  level : ∀ q k l, k ≠ l →
    √(pairLevel ((B.tet L.vertex).unitNormal k) ((B.tet L.vertex).unitNormal l)
      (UpperHalfSpace.sheetVector (B.chart L.vertex q))) < 1 / 20 →
    liftEDist (smoothInclusion e ∘ p) (Ψ q) ((PieceLift.meridian hp L k l).1 (Ψ q)) ≤
      ENNReal.ofReal (2 * √(pairLevel ((B.tet L.vertex).unitNormal k)
        ((B.tet L.vertex).unitNormal l) (UpperHalfSpace.sheetVector (B.chart L.vertex q))))

variable {h P K B dev}

namespace Periphery

omit [CompleteSpace Y] in
/-- A meridian of a piece is not trivial. -/
theorem meridian_ne_one (P : D.Periphery hp κ) (L : D.PieceLift p) {k l : Fin 4} (hkl : k ≠ l) :
    PieceLift.meridian hp L k l ≠ 1 := fun e => by
  obtain ⟨i, hi, -⟩ := P.exists_isIndex L hkl
  refine one_ne_zero (P.zpow_mer_eq_one i 1 ?_)
  rw [zpow_one]
  rcases hi with hi | hi <;> rw [e] at hi
  exacts [hi.symm, inv_eq_one.1 hi.symm]

end Periphery

variable {Φ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {t₁ : ℝ}
  {ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
    dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))
  (hR : P.IsRealisation a (deckHom h) ρ (LiftedSpace.extend dev) (Branched.singularSet h) K t₁)

omit [SimplyConnectedSpace E] in
include h hdev in
/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_dev : IsLocalHomeomorph dev := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => ?_
  have hd := LiftedSpace.isDeveloping_extension (h := h) hdev
  have hq : ((↑) : LiftedSpace h → Completion (LiftedSpace h)) q ∉
      (range ((↑) : LiftedSpace h → Completion (LiftedSpace h)))ᶜ :=
    fun hq => hq (mem_range_self (q : LiftedSpace h))
  obtain ⟨ε, hε, hsub, hiso, himg⟩ := hd.chart _ hq
  set c : E → Completion (LiftedSpace h) := fun z => ((↑) : LiftedSpace h → _) z with hc
  have hce : IsOpenEmbedding c :=
    ⟨(Completion.coe_isometry (α := LiftedSpace h)).isEmbedding, LiftedSpace.isOpen_range_coe⟩
  set U := c ⁻¹' ball (c q) ε
  refine ⟨U, (isOpen_ball.preimage hce.continuous).mem_nhds (mem_ball_self hε), ?_⟩
  have hDc : ∀ z, LiftedSpace.extend dev (c z) = dev z := LiftedSpace.extend_coe hdev
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_congr fun z : U => hDc z.1).1
      (hd.lipschitz.continuous.comp (hce.continuous.comp continuous_subtype_val))
  · intro z w hzw
    refine Subtype.ext (hce.injective (dist_eq_zero.1 ?_))
    rw [← hiso _ z.2 _ w.2, hDc, hDc]
    exact dist_eq_zero.2 hzw
  · intro W hW
    have hcW := hce.isOpenMap _
      ((isOpen_ball.preimage hce.continuous).isOpenEmbedding_subtypeVal.isOpenMap W hW)
    refine isOpen_iff.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hcW (c z.1) ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1
      (isOpen_ball (x := LiftedSpace.extend dev (c q)) (ε := ε)) (LiftedSpace.extend dev (c z.1))
      (himg ▸ mem_image_of_mem _ z.2)
    refine ⟨min r r', lt_min hr hr', fun u hu => ?_⟩
    replace hu : dist u (LiftedSpace.extend dev (c z.1)) < min r r' := by rwa [hDc]
    obtain ⟨y, hy, rfl⟩ := himg.symm.subset (hball (hu.trans_le (min_le_right _ _)))
    rw [hiso y hy _ z.2] at hu
    obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hrW (hu.trans_le (min_le_left _ _))
    exact ⟨w', hw', (hDc _).symm⟩

include hdev hR in
/-- **The piece**: where an isometry carries the meridians of a lifted piece to the rotations of a
block, the block develops around the centre of its ends. -/
theorem exists_isPlacedPiece (L : D.PieceLift p)
    (hΦ : ∀ a b, a ≠ b →
      Φ * ρ (PieceLift.meridian hp L (faceThird a b) (faceFourth a b)) * Φ⁻¹ =
        moebius ((B.tet L.vertex).edgeRotation a b)) :
    ∃ x₀ Ψ, IsPlacedPiece h P K B dev L Φ x₀ Ψ := by
  have hS := hR.isEndSystem
  have hX := hR.isHypBall
  set T := B.tet L.vertex with hTdef
  have hV : IsNearRegular T.vertexGram := B.nearRegular L.vertex
  have hcos : ∀ k l, k ≠ l → 0 ≤ minkowskiPairing (T.unitNormal k) (T.unitNormal l) :=
    fun k l hkl => by
      obtain ⟨σ, h2, h3⟩ := exists_perm_apply_two_three hkl
      have := B.pairing_unitNormal_eq (v := L.vertex) (σ * Equiv.swap 0 2 * Equiv.swap 1 3)
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def] at this
      simp [h2, h3] at this
      rw [hTdef, this]
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · linarith [mul_nonneg Real.pi_pos.le
          (abs_nonneg (a (D.strand L.vertex (strandBetween (σ 0) (σ 1))))), Real.pi_pos]
      · linarith [B.small L.vertex (strandBetween (σ 0) (σ 1)), Real.pi_pos]
  -- the six indices
  have hidx : ∀ a b, ∃ i, a ≠ b → P.IsIndex L (faceThird a b) (faceFourth a b) i := fun a b => by
    obtain ⟨j, hj, -⟩ := P.exists_isIndex L (k := 0) (l := 1) (by decide)
    by_cases hab : a = b
    · exact ⟨j, fun h => absurd hab h⟩
    · exact (P.exists_isIndex L (faceThird_ne_faceFourth hab)).imp fun i hi _ => hi.1
  choose ι' hι using hidx
  set em : Fin 4 → Fin 4 → κ := fun a b => if a ≤ b then ι' a b else ι' b a with hem
  have hemI : ∀ a b, a ≠ b → P.IsIndex L (faceThird a b) (faceFourth a b) (em a b) := by
    intro a b hab
    simp only [hem]
    split_ifs with hle
    · exact hι a b hab
    · obtain ⟨hc, hd⟩ := Hyperbolic.Turnover.faceThird_comm hab
      rw [← hc, ← hd]
      exact (hι b a hab.symm).symm
  have hemS : ∀ a b, em a b = em b a := fun a b => by
    simp only [hem]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_pos h.le, if_neg (not_le.2 h)]
    · rfl
    · rw [if_neg (not_le.2 h), if_pos h.le]
  have hemne : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → em a b ≠ em a c := by
    intro a b c hab hac hbc
    have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ k l m, k ≠ l ∧ k ≠ m ∧ l ≠ m ∧
        (faceThird a b = k ∧ faceFourth a b = l ∨ faceThird a b = l ∧ faceFourth a b = k) ∧
        (faceThird a c = k ∧ faceFourth a c = m ∨ faceThird a c = m ∧ faceFourth a c = k) := by
      decide
    obtain ⟨k, l, m, hkl, hkm, hlm, hb, hc⟩ := key a b c hab hac hbc
    refine Periphery.IsIndex.ne_of_common (P := P) hkl hkm hlm ?_ ?_ (L := L)
    · rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      exacts [hemI a b hab, (hemI a b hab).symm]
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      exacts [hemI a c hac, (hemI a c hac).symm]
  -- the centre
  obtain ⟨x₀, hx₀⟩ := hS.exists_centre hX (e := em)
    (M := fun a b => deckHom h (PieceLift.meridian hp L (faceThird a b) (faceFourth a b)))
    hemS hemne (fun a b hab x => hR.dist_map_meridian (hemI a b hab) x) (fun σ hσ x => by
      obtain ⟨ha, hb⟩ := Hyperbolic.Turnover.faceThird_spec hσ
      have h2 := Hyperbolic.Turnover.faceThird_spec
        (σ := σ * (Equiv.swap 1 2 * Equiv.swap 2 3)) (by simp [hσ, Equiv.Perm.sign_mul])
      have h3 := Hyperbolic.Turnover.faceThird_spec
        (σ := σ * (Equiv.swap 2 3 * Equiv.swap 1 2)) (by simp [hσ, Equiv.Perm.sign_mul])
      simp [Equiv.swap_apply_def] at h2 h3
      rw [ha, hb, h2.1, h2.2, h3.1, h3.2, ← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply,
        ← map_mul, ← map_mul, mul_assoc, PieceLift.meridian_mul, PieceLift.meridian_mul,
        PieceLift.meridian_self, map_one]
      rfl)
  have hx₀' : ∀ k l i, k ≠ l → P.IsIndex L k l i →
      infDist x₀ (K i).carrier ≤ (K i).radius (1 / 20) + 130 := fun k l i hkl hi => by
    obtain ⟨a, b, hab, rfl, rfl⟩ := exists_edge_of_faces hkl
    rw [hi.eq_of_meridian (hemI a b hab) rfl]
    exact hx₀ a b hab
  -- the holonomies
  have hhol : ∀ a b, a ≠ b → Φ * moebius (K (em a b)).hol * Φ⁻¹ = moebius (T.edgeRotation a b) ∨
      Φ * moebius (K (em a b)).hol * Φ⁻¹ = (moebius (T.edgeRotation a b))⁻¹ := fun a b hab => by
    rw [← hR.map_mer, ← hΦ a b hab]
    rcases hemI a b hab with hi | hi <;> rw [hi]
    · exact Or.inl rfl
    · right
      rw [map_inv, conj_inv, inv_inv]
  set t : Finset κ := by
    classical exact Finset.image₂ em Finset.univ Finset.univ |>.filter fun i =>
      ∃ a b, a ≠ b ∧ em a b = i with ht
  have hmem : ∀ i, i ∈ t ↔ ∃ a b, a ≠ b ∧ em a b = i := fun i => by
    classical
    simp only [ht, Finset.mem_filter, Finset.mem_image₂, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun ⟨a, b, hab, h⟩ => ⟨⟨a, b, h⟩, a, b, hab, h⟩⟩
  have hmem' : ∀ a b, a ≠ b → em a b ∈ t := fun a b hab => (hmem _).2 ⟨a, b, hab, rfl⟩
  have hs₂ : ∀ i ∈ t, ∃ j ∈ t, j ≠ i := fun i hi => by
    obtain ⟨a, b, hab, rfl⟩ := (hmem i).1 hi
    obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      clear hab hi
      revert a b
      decide
    exact ⟨em a c, hmem' a c hca.symm, hemne a c b hca.symm hab hcb⟩
  have hx₀t : ∀ i ∈ t, infDist x₀ (K i).carrier ≤ (K i).radius (1 / 20) + 140 := fun i hi => by
    obtain ⟨a, b, hab, rfl⟩ := (hmem i).1 hi
    linarith [hx₀ a b hab]
  obtain ⟨G, hGc, hGD, hGball, hGsing, hGtube⟩ :=
    hS.exists_lift hX hs₂ ⟨_, hmem' 0 1 (by decide)⟩ hx₀t
  have hmaps := hS.mapsTo_body_liftRegion hX hV hcos hhol
    (hemne 0 1 2 (by decide) (by decide) (by decide)) hmem' hx₀t
  have hu : ∀ q, Φ⁻¹ (B.chart L.vertex q) ∈
      liftRegion (LiftedSpace.extend dev) K (LiftedSpace.extend dev x₀) t :=
    fun q => hmaps BlockModel.chart_mem
  have hlevel : ∀ a b, a ≠ b → ∀ q,
      Real.sinh (dist (Φ⁻¹ (B.chart L.vertex q))
          ((K (em a b)).hol • Φ⁻¹ (B.chart L.vertex q)) / 2) =
        √(pairLevel (T.unitNormal (faceThird a b)) (T.unitNormal (faceFourth a b))
          (UpperHalfSpace.sheetVector (B.chart L.vertex q))) := fun a b hab q => by
    rw [sinh_hol_eq hhol hab, IsometryEquiv.apply_inv_self]
  -- the lift avoids the singular set
  have hrange : ∀ q, G (Φ⁻¹ (B.chart L.vertex q)) ∈
      range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) := fun q => by
    by_contra hsing
    obtain ⟨i, hi, hiu, hdis⟩ := hGsing _ (hu q) hsing
    obtain ⟨a, b, hab, rfl⟩ := (hmem i).1 hi
    have hAB := ((hS.isEnd _).disjoint_or).resolve_left hdis
    have h0 := (hS.isEnd _).displacement_mem _ hiu
    rw [hlevel a b hab, hAB, sub_self] at h0
    have h1 : pairLevel (T.unitNormal (faceThird a b)) (T.unitNormal (faceFourth a b))
        (UpperHalfSpace.sheetVector (B.chart L.vertex q)) ≤ 0 := Real.sqrt_eq_zero'.1
          (le_antisymm h0 (Real.sqrt_nonneg _))
    have hne := faceThird_ne_faceFourth hab
    set k := faceThird a b
    set l := faceFourth a b
    have hk : 0 ≤ T.faceCoord (B.chart L.vertex q) k := (BlockModel.chart_mem k).1
    have hl : 0 ≤ T.faceCoord (B.chart L.vertex q) l := (BlockModel.chart_mem l).1
    simp only [pairLevel] at h1
    simp only [TruncatedTetrahedron.faceCoord] at hk hl
    have := mul_nonneg (mul_nonneg (hcos k l hne) hk) hl
    exact hne (q.2.2 k l
      ((BlockModel.faceCoord_chart_eq_zero k).1
        (le_antisymm (show T.faceCoord (B.chart L.vertex q) k ≤ 0 by
          simp only [TruncatedTetrahedron.faceCoord]; nlinarith) hk))
      ((BlockModel.faceCoord_chart_eq_zero l).1
        (le_antisymm (show T.faceCoord (B.chart L.vertex q) l ≤ 0 by
          simp only [TruncatedTetrahedron.faceCoord]; nlinarith) hl)))
  choose ψ' hψ' using hrange
  set c : E → Completion (LiftedSpace h) := fun z => ((↑) : LiftedSpace h → _) z with hc
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OpenPiece → E, ∀ q, c (ψ q) = G (Φ⁻¹ (B.chart L.vertex q)) := ⟨ψ', hψ'⟩
  have hψc : Continuous ψ := by
    refine (show IsEmbedding c from
      (Completion.coe_isometry (α := LiftedSpace h)).isEmbedding).continuous_iff.2 ?_
    simp only [Function.comp_def, hψ]
    exact hGc.comp_continuous ((Φ⁻¹).continuous.comp (B.chart L.vertex).continuous) hu
  refine ⟨x₀, ⟨ψ, hψc⟩, hx₀', fun q => ?_, fun q hq => ?_, fun i j hij => ?_,
    fun q k l hkl hq => ?_⟩
  · show dev (ψ q) = _
    rw [← show LiftedSpace.extend dev (c (ψ q)) = dev (ψ q) from LiftedSpace.extend_coe hdev _,
      hψ, hGD _ (hu q)]
  · show dist x₀ (c (ψ q)) ≤ _
    rw [hψ]
    exact hGball _ (mem_closedBall.2 (by rwa [dist_comm]))
  · obtain ⟨o, s, hs0, hs, -, ho, hlev⟩ := T.exists_centre hV
    obtain ⟨X, hXb, hXj, hXi, hXpos, hXd⟩ := T.exists_side_point hV hs0 hs ho hij
    obtain ⟨q, rfl⟩ := BlockModel.exists_chart_eq (Y := B) hXb fun k l hk hl => by
      rw [show k = j from by_contra fun h => (hXpos k h).ne' hk,
        show l = j from by_contra fun h => (hXpos l h).ne' hl]
    refine ⟨q, (BlockModel.mulVec_chart_eq_zero i).1 hXi,
      (BlockModel.faceCoord_chart_eq_zero j).1 hXj, ?_⟩
    have ho' : dist (Φ⁻¹ o) (LiftedSpace.extend dev x₀) ≤ 433 := by
      refine hS.dist_le_of_sinh_le hX hx₀t (hmem' 0 1 (by decide)) (hmem' 0 2 (by decide))
        (hemne 0 1 2 (by decide) (by decide) (by decide)) ?_ ?_ <;>
      · rw [sinh_hol_eq hhol (by decide), IsometryEquiv.apply_inv_self]
        exact (hlev _ _ (faceThird_ne_faceFourth (by decide))).2
    have h8 : dist o (B.chart L.vertex q) ≤ 8 := by
      by_contra h
      rw [not_le] at h
      have h1 : Real.cosh 8 < Real.cosh (dist o (B.chart L.vertex q)) := Real.cosh_lt_cosh.2 (by
        rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by norm_num)])
      have h2 : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (27 / 10 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
      rw [Real.cosh_eq] at h1
      linarith [Real.exp_pos (-8 : ℝ)]
    have h9 := (Φ⁻¹).dist_eq o (B.chart L.vertex q)
    linarith [dist_triangle (LiftedSpace.extend dev x₀) (Φ⁻¹ o) (Φ⁻¹ (B.chart L.vertex q)),
      dist_comm (Φ⁻¹ o) (LiftedSpace.extend dev x₀)]
  · obtain ⟨a, b, hab, rfl, rfl⟩ := exists_edge_of_faces hkl
    have hE := hS.isEnd (em a b)
    obtain ⟨-, htube⟩ := hGtube _ (hu q) _ (hmem' a b hab) (hE.infDist_le_radius (by norm_num)
      (by rw [hlevel a b hab]; exact hq.le)
      (by linarith [hS.outer_le_forty (em a b), hE.inner_nonneg]))
    have hd : dist (c (ψ q))
        (deckHom h (PieceLift.meridian hp L (faceThird a b) (faceFourth a b)) (c (ψ q))) ≤
        2 * √(pairLevel (T.unitNormal (faceThird a b)) (T.unitNormal (faceFourth a b))
          (UpperHalfSpace.sheetVector (B.chart L.vertex q))) := by
      rw [hR.dist_map_meridian (hemI a b hab), hψ, htube, ← hlevel a b hab]
      linarith [Real.self_le_sinh_iff.2 (div_nonneg
        (dist_nonneg (x := Φ⁻¹ (B.chart L.vertex q))
          (y := (K (em a b)).hol • Φ⁻¹ (B.chart L.vertex q))) zero_le_two)]
    rw [show deckHom h (PieceLift.meridian hp L (faceThird a b) (faceFourth a b)) (c (ψ q)) =
        c ((PieceLift.meridian hp L (faceThird a b) (faceFourth a b)).1 (ψ q)) from deckHom_coe h _ _,
      show dist (c (ψ q)) (c ((PieceLift.meridian hp L (faceThird a b) (faceFourth a b)).1 (ψ q))) =
        (liftEDist (smoothInclusion e ∘ p) (ψ q)
          ((PieceLift.meridian hp L (faceThird a b) (faceFourth a b)).1 (ψ q))).toReal
        from LiftedSpace.dist_coe_coe (ψ q : LiftedSpace h) _] at hd
    exact (ENNReal.le_ofReal_iff_toReal_le (liftEDist_lt_top h _ _).ne (by positivity)).2 hd

namespace IsPlacedPiece

variable {L L' : D.PieceLift p} {Φ' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {x₀ x₀' : Completion (LiftedSpace h)} {Ψ Ψ' : C(OpenPiece, E)}

include hdev hR in
/-- **Agreement**: placed pieces with two common ends agree at a point near a centre that they
develop alike. -/
theorem eq_of_near (hP : IsPlacedPiece h P K B dev L Φ x₀ Ψ) {i j : κ} (hij : i ≠ j)
    (hi : infDist x₀ (K i).carrier ≤ (K i).radius (1 / 20) + 130)
    (hj : infDist x₀ (K j).carrier ≤ (K j).radius (1 / 20) + 130)
    (hi' : infDist x₀' (K i).carrier ≤ (K i).radius (1 / 20) + 130)
    (hj' : infDist x₀' (K j).carrier ≤ (K j).radius (1 / 20) + 130)
    {q : OpenPiece} (hq : dist (LiftedSpace.extend dev x₀) (Φ⁻¹ (B.chart L.vertex q)) ≤ 442)
    {z : E} (hz : dev z = dev (Ψ q))
    (hnear : dist (LiftedSpace.extend dev x₀') (dev z) ≤ 1000 →
      dist x₀' (((↑) : LiftedSpace h → Completion (LiftedSpace h)) z) ≤ 1000) : z = Ψ q := by
  have hS := hR.isEndSystem
  have hX := hR.isHypBall
  have h526 := hS.dist_le_of_near hX hij hi hj (by norm_num) hi' hj'
  have hD : dist (LiftedSpace.extend dev x₀') (LiftedSpace.extend dev x₀) ≤ dist x₀' x₀ := by
    have := (LiftedSpace.isDeveloping_extension (h := h) hdev).lipschitz.dist_le_mul x₀' x₀
    rwa [NNReal.coe_one, one_mul] at this
  have hy := hP.near q (hq.trans (by norm_num))
  have hy' := hnear (by
    rw [hz, hP.develop]
    linarith [dist_triangle (LiftedSpace.extend dev x₀') (LiftedSpace.extend dev x₀)
      (Φ⁻¹ (B.chart L.vertex q))])
  obtain ⟨hiso, -⟩ := hS.ball_of_near hX hij hi hj (ρ := 8000) (by norm_num)
    fun k => by linarith [hS.ten_thousand_lt_radius k]
  replace hy : dist x₀ (((↑) : LiftedSpace h → Completion (LiftedSpace h)) (Ψ q)) ≤ 1000 := hy
  set c : E → Completion (LiftedSpace h) := fun z => ((↑) : LiftedSpace h → _) z with hc
  refine (Completion.coe_injective (LiftedSpace h) (dist_eq_zero.1 ?_) :)
  show dist (c z) (c (Ψ q)) = 0
  rw [← hiso (c z) (by
      rw [mem_ball]; linarith [dist_triangle (c z) x₀' x₀, dist_comm x₀' (c z)]) (c (Ψ q))
      (by rw [mem_ball, dist_comm]; linarith),
    show LiftedSpace.extend dev (c z) = dev z from LiftedSpace.extend_coe hdev _,
    show LiftedSpace.extend dev (c (Ψ q)) = dev (Ψ q) from LiftedSpace.extend_coe hdev _, hz,
    dist_self]

end IsPlacedPiece

end FundamentalShadowLink
