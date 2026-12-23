/-
Plumbed discs of the proofs are families of discs with round plumbings.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Main.CrossingSign
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.TopologicalFour.Tower.FramedPiece
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Plumbed discs

The proofs on towers work with `DiscEmbedding.PlumbedDiscs`, thickened discs in the interior of a
4-manifold whose double points sit in round plumbed squares.  They are the families of tubes of
discs with a plumbing in the sense of `TopologicalFour.Plumbing` whose squares are round.

## Main results

* `Published3.Links.PlumbedDiscs.exists_plumbing`: plumbed discs have a plumbing with the same
  double points, of the same signs.
* `Published3.Links.PlumbedDiscs.exists_plumbedDiscs_iff`: thickened discs are plumbed discs if and
  only if their tubes have a plumbing with round squares.
-/

open Set Metric Function
open scoped Manifold ContDiff
open DiscEmbedding (PlumbedDiscs sheetFlip sheetFlip_sheetFlip sheetFlipEquiv sheetFlipEquiv_apply)
open TopologicalFour (ClosedDisc Plumbing)

noncomputable section

namespace Published3.Links.PlumbedDiscs

/-- The plane of the fibres as `ℂ`. -/
def ofPlane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- An injective smooth map of the plane into the closed unit disc with bijective differentials is
an open embedding into the disc, smooth and regular. -/
theorem isOpenEmbedding_mk {G : EuclideanSpace ℝ (Fin 2) → ℂ} (hG : ContDiff ℝ ∞ G)
    (hi : Injective G) (hb : ∀ a, Bijective (fderiv ℝ G a)) (h1 : ∀ a, ‖G a‖ ≤ 1) :
    Topology.IsOpenEmbedding (fun a => ClosedDisc.mk (G a) (h1 a)) ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (fun a => ClosedDisc.mk (G a) (h1 a)) ∧
      ∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 2) (fun a => ClosedDisc.mk (G a) (h1 a)) a) := by
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (fun a => ClosedDisc.mk (G a) (h1 a)) :=
    ClosedDisc.contMDiff_mk hG.contMDiff h1
  have hopen : IsOpenMap G := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun a => (LinearEquiv.ofBijective (fderiv ℝ G a).toLinearMap
      (hb a)).toContinuousLinearEquiv) fun a =>
    (hG.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  refine ⟨?_, hs, fun a => ?_⟩
  · refine .of_continuous_injective_isOpenMap hs.continuous
      (fun a b h => hi (congrArg ClosedDisc.val h)) fun U hU => ?_
    rw [show (fun a => ClosedDisc.mk (G a) (h1 a)) '' U = ClosedDisc.val ⁻¹' (G '' U) from
      ext fun x => ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, congrArg ClosedDisc.val hx⟩,
        fun ⟨a, ha, hx⟩ => ⟨a, ha, ClosedDisc.ext hx⟩⟩]
    exact (hopen U hU).preimage ClosedDisc.continuous_val
  · have h := mfderiv_comp a (ClosedDisc.contMDiff_val.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (x := a) (by simp))
    rw [show ClosedDisc.val ∘ (fun a => ClosedDisc.mk (G a) (h1 a)) = G from rfl,
      mfderiv_eq_fderiv] at h
    have h2 := (hb a).1
    rw [h] at h2
    exact Injective.of_comp h2

/-- A round disc inside the closed unit disc, of either orientation, extended over the plane. -/
theorem exists_roundDisc {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hc : ‖c‖ + R < 1)
    (σ : Bool) : ∃ g : EuclideanSpace ℝ (Fin 2) → ClosedDisc, Topology.IsOpenEmbedding g ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ g ∧ (∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 2) g a)) ∧
      ∀ a ∈ closedBall 0 1, (g a).val = c + sheetFlip σ (r • ofPlane a) := by
  obtain ⟨φ, hφ, hφi, hφb, hφR, hφr⟩ := FurtherNotions.exists_embedding_ball (0 : ℂ) hr hrR
  let F : ℂ ≃L[ℝ] ℂ := (sheetFlipEquiv σ).toContinuousLinearEquiv
  have hF : ∀ z, F z = sheetFlip σ z := sheetFlipEquiv_apply σ
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    r • ofPlane.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Bijective L :=
    (ofPlane.toLinearEquiv.trans (Units.mk0 r hr.ne' • LinearEquiv.refl ℝ ℂ)).bijective
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun a => c + F (φ (L a))
  have hG : ContDiff ℝ ∞ G := contDiff_const.add (F.contDiff.comp (hφ.comp L.contDiff))
  have hd : ∀ a, Bijective (fderiv ℝ G a) := fun a => by
    have h : HasFDerivAt G ((F : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ φ (L a)).comp L)) a :=
      (F.hasFDerivAt.comp a
        ((hφ.differentiable (by simp) _).hasFDerivAt.comp a L.hasFDerivAt)).const_add c
    rw [h.fderiv]
    exact F.bijective.comp ((hφb _).comp hL)
  have h1 : ∀ a, ‖G a‖ ≤ 1 := fun a => by
    have h2 : ‖F (φ (L a))‖ < R := by
      rw [hF, PlumbedDiscs.norm_sheetFlip]
      exact mem_ball_zero_iff.1 (hφR (mem_range_self _))
    linarith [norm_add_le c (F (φ (L a)))]
  obtain ⟨h2, h3, h4⟩ := isOpenEmbedding_mk hG
    (fun a b h => hL.1 (hφi (F.injective (add_left_cancel h)))) hd h1
  refine ⟨_, h2, h3, h4, fun a ha => ?_⟩
  show c + F (φ (L a)) = _
  rw [hF, hφr (L a)]
  · rfl
  · rw [mem_closedBall_zero_iff] at ha ⊢
    show ‖r • ofPlane a‖ ≤ r
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ha

variable {M ι : Type*}

/-- The tubes of radius `r` of a family of thickened discs. -/
def discTube (h : ι → ℂ × ℂ → M) (r : ℝ) (i : ι) (p : ClosedDisc × EuclideanSpace ℝ (Fin 2)) : M :=
  h i (p.1.val, r • ofPlane p.2)

/-- The first or the second preimage of a double point. -/
def pairPoint (pq : (ι × ℂ) × (ι × ℂ)) (b : Bool) : ι × ℂ := if b then pq.2 else pq.1

/-- The squares of a plumbing of discs are round: they are discs of radius `r` in the plane, both
with the usual orientation or both with the other one. -/
def HasRoundSquares {h : ι → ℂ × ℂ → M} {r : ℝ} (P : Plumbing (discTube h r)) : Prop :=
  ∀ k, ∃ σ : Bool, ∀ b, ∃ c : ℂ, ∀ a ∈ closedBall 0 1,
    (P.chart k b a).val = c + sheetFlip σ (r • ofPlane a)

section Round

variable {h : ι → ℂ × ℂ → M} {r : ℝ} (P : Plumbing (discTube h r))

/-- Every point of the disc of radius `r` is a coordinate in a square. -/
theorem exists_coordinate (hr : 0 < r) (τ : Bool) {u : ℂ} (hu : ‖u‖ ≤ r) :
    ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, r • ofPlane a = sheetFlip τ u := by
  refine ⟨ofPlane.symm (r⁻¹ • sheetFlip τ u), mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, norm_smul, PlumbedDiscs.norm_sheetFlip, norm_inv,
      Real.norm_of_nonneg hr.le]
    exact inv_mul_le_one_of_le₀ hu hr.le
  · rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hr.ne']

/-- The coincidences of the tubes of discs with a plumbing. -/
theorem eq_or_chart_eq {i j : ι} {x y : ClosedDisc} {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ closedBall 0 1) (hw : w ∈ closedBall 0 1)
    (he : h i (x.val, r • ofPlane v) = h j (y.val, r • ofPlane w)) :
    (i = j ∧ x = y ∧ v = w) ∨ ∃ k b, P.sheet k b = i ∧ P.sheet k (!b) = j ∧
      (P.chart k b w).val = x.val ∧ (P.chart k (!b) v).val = y.val := by
  rcases P.eq_or_plumbed ⟨i, x, v⟩ ⟨j, y, w⟩ hv hw he with h1 | ⟨k, b, a, -, a', -, h1, h2⟩
  · exact Or.inl ⟨congrArg Sigma.fst h1,
      congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.1) h1,
      congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.2) h1⟩
  · obtain rfl : v = a' :=
      congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.2) h1
    obtain rfl : w = a :=
      congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.2) h2
    exact Or.inr ⟨k, b, (congrArg Sigma.fst h1).symm, (congrArg Sigma.fst h2).symm,
      (congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.1.val) h1).symm,
      (congrArg (fun s : Σ _ : ι, ClosedDisc × EuclideanSpace ℝ (Fin 2) => s.2.1.val) h2).symm⟩

variable {P} {σ : Fin P.count → Bool} {c : Fin P.count → Bool → ℂ}

/-- The round squares consist of the points at distance at most `r` from the centres. -/
theorem exists_chart_eq (hr : 0 < r) (hc : ∀ k b, ∀ a ∈ closedBall 0 1,
      (P.chart k b a).val = c k b + sheetFlip (σ k) (r • ofPlane a)) (k : Fin P.count) (b : Bool)
    {u : ℂ} (hu : ‖u‖ ≤ r) : ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      r • ofPlane a = sheetFlip (σ k) u ∧ (P.chart k b a).val = c k b + u := by
  obtain ⟨a, ha, hau⟩ := exists_coordinate hr (σ k) hu
  exact ⟨a, ha, hau, by rw [hc k b a ha, hau, sheetFlip_sheetFlip]⟩

/-- Round squares in one disc are more than `2 r` apart. -/
theorem two_mul_lt_norm_sub (hr : 0 < r) (hc : ∀ k b, ∀ a ∈ closedBall 0 1,
      (P.chart k b a).val = c k b + sheetFlip (σ k) (r • ofPlane a))
    {p q : Fin P.count × Bool} (hpq : p ≠ q) (hi : P.sheet p.1 p.2 = P.sheet q.1 q.2) :
    2 * r < ‖c p.1 p.2 - c q.1 q.2‖ := by
  by_contra! hle
  have hm : ‖(2⁻¹ : ℝ) • (c p.1 p.2 - c q.1 q.2)‖ ≤ r := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith
  obtain ⟨a, ha, -, hav⟩ := exists_chart_eq hr hc p.1 p.2
    (u := -((2⁻¹ : ℝ) • (c p.1 p.2 - c q.1 q.2))) (by rwa [norm_neg])
  obtain ⟨a', ha', -, hav'⟩ := exists_chart_eq hr hc q.1 q.2 hm
  refine disjoint_left.1 (P.disjoint_chart hpq) (mem_image_of_mem _ ha) ⟨a', ha', ?_⟩
  refine Sigma.ext hi.symm (heq_of_eq (ClosedDisc.ext (hav'.trans (Eq.trans ?_ hav.symm))))
  module

/-- Round squares lie inside the open disc. -/
theorem norm_add_lt_one (hr : 0 < r) (hc : ∀ k b, ∀ a ∈ closedBall 0 1,
      (P.chart k b a).val = c k b + sheetFlip (σ k) (r • ofPlane a)) (k : Fin P.count) (b : Bool) :
    ‖c k b‖ + r < 1 := by
  obtain ⟨u, hu, huc⟩ : ∃ u : ℂ, ‖u‖ = r ∧ ‖c k b + u‖ = ‖c k b‖ + r := by
    by_cases h0 : c k b = 0
    · exact ⟨r, by simp [hr.le], by simp [h0, hr.le]⟩
    · have h1 := norm_pos_iff.2 h0
      refine ⟨(r / ‖c k b‖) • c k b, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
      · rw [show c k b + (r / ‖c k b‖) • c k b = (1 + r / ‖c k b‖) • c k b by module,
          norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ h1.ne']
  obtain ⟨a, -, -, hav⟩ := exists_chart_eq hr hc k b hu.le
  have hi : (𝓡∂ 2).IsInteriorPoint (P.chart k b a : ClosedDisc) :=
    Manifold.isInteriorPoint_of_continuous_injective (I := 𝓡 2)
      (P.isOpenEmbedding_chart k b).continuous (P.isOpenEmbedding_chart k b).injective
      BoundarylessManifold.isInteriorPoint
  rw [← huc, ← hav]
  exact (ClosedDisc.norm_val_le _).lt_of_ne fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      ((ClosedDisc.isBoundaryPoint_iff _).2 h)

end Round

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The squares at different preimages of double points are disjoint. -/
theorem separated (D : PlumbedDiscs (𝓡∂ 4) M ι) {z z' : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D.pairs)
    (hz' : z' ∈ D.pairs) {b b' : Bool} (hne : (z, b) ≠ (z', b'))
    (hi : (pairPoint z b).1 = (pairPoint z' b').1) :
    2 * D.radius < ‖(pairPoint z b).2 - (pairPoint z' b').2‖ := by
  cases b <;> cases b'
  · exact (D.separated z hz z' hz').1 hi fun h => hne (by rw [h])
  · exact (D.separated z hz z' hz').2.2 hi
  · rw [norm_sub_rev]
    exact (D.separated z' hz' z hz).2.2 hi.symm
  · exact (D.separated z hz z' hz').2.1 hi fun h => hne (by rw [h])

/-- **Plumbed discs have a plumbing**: their tubes of radius `r` are plumbed in the discs of radius
`r` about the preimages of the double points, with the same signs. -/
theorem exists_plumbing (D : PlumbedDiscs (𝓡∂ 4) M ι) {r : ℝ} (hr : 0 < r) (hrD : r < D.radius) :
    ∃ (P : Plumbing (discTube D.toFun r)) (e : Fin P.count ≃ D.pairs), ∀ k b,
      P.sheet k b = (pairPoint (e k).1 b).1 ∧ ∀ a ∈ closedBall 0 1,
        (P.chart k b a).val =
          (pairPoint (e k).1 b).2 + sheetFlip (D.sign (e k)) (r • ofPlane a) := by
  let e : Fin D.pairs.card ≃ D.pairs := D.pairs.equivFin.symm
  have hn : ∀ k b, ‖(pairPoint (e k).1 b).2‖ + D.radius < 1 := fun k b => by
    cases b
    exacts [(D.norm_pairs _ (e k).2).1, (D.norm_pairs _ (e k).2).2]
  choose g h1 h2 h3 h4 using fun k b => exists_roundDisc hr hrD (hn k b) (D.sign (e k))
  have hs : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖r • ofPlane a‖ ≤ r := fun a ha => by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 ha)
  refine ⟨{
    count := D.pairs.card
    sheet := fun k b => (pairPoint (e k).1 b).1
    chart := g
    isOpenEmbedding_chart := h1
    contMDiff_chart := h2
    injective_mfderiv_chart := h3
    disjoint_chart := fun p q hpq => ?_
    tube_eq := fun k a ha b hb => ?_
    eq_or_plumbed := ?_ }, e, fun k b => ⟨rfl, h4 k b⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
    have hc := congrArg (fun s : Σ _ : ι, ClosedDisc => s.2.val) h
    simp only [h4 _ _ a ha, h4 _ _ a' ha'] at hc
    have hsep := separated D (e p.1).2 (e q.1).2 (b := p.2) (b' := q.2)
      (fun he => hpq (Prod.ext (e.injective (Subtype.ext (Prod.ext_iff.1 he).1))
        (Prod.ext_iff.1 he).2)) (congrArg Sigma.fst h).symm
    rw [sub_eq_sub_iff_add_eq_add.2 (by rw [← hc, add_comm] : (pairPoint (e p.1).1 p.2).2 +
        sheetFlip (D.sign (e p.1)) (r • ofPlane a) = sheetFlip (D.sign (e q.1)) (r • ofPlane a') +
          (pairPoint (e q.1).1 q.2).2)] at hsep
    have := norm_sub_le (sheetFlip (D.sign (e q.1)) (r • ofPlane a'))
      (sheetFlip (D.sign (e p.1)) (r • ofPlane a))
    rw [PlumbedDiscs.norm_sheetFlip, PlumbedDiscs.norm_sheetFlip] at this
    linarith [hs a ha, hs a' ha']
  · have h := D.plumbed _ (e k).2 (sheetFlip (D.sign (e k)) (r • ofPlane a)) (r • ofPlane b)
      (by rw [PlumbedDiscs.norm_sheetFlip]; exact (hs a ha).trans_lt hrD) ((hs b hb).trans_lt hrD)
    rw [sheetFlip_sheetFlip] at h
    show D.toFun _ ((g k false a).val, _) = D.toFun _ ((g k true b).val, _)
    rw [h4 k _ a ha, h4 k _ b hb]
    exact h
  · rintro ⟨i, x, v⟩ ⟨j, y, w⟩ hv hw h
    have hx := fun x : ClosedDisc => mem_closedBall_zero_iff.2 x.norm_val_le
    have hri : ∀ v w, r • ofPlane v = r • ofPlane w → v = w := fun v w h =>
      ofPlane.injective (smul_right_injective ℂ hr.ne' h)
    rcases D.eq_cases (hx x) (hx y) ((hs v hv).trans_lt hrD) ((hs w hw).trans_lt hrD) h with
      ⟨rfl, h1, h2⟩ | ⟨z, hz, h⟩
    · exact Or.inl (by rw [ClosedDisc.ext h1, hri v w h2])
    · obtain ⟨k, rfl⟩ : ∃ k, (e k).1 = z := ⟨e.symm ⟨z, hz⟩, by simp⟩
      rcases h with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
      · refine Or.inr ⟨k, false, w, hw, v, hv, ?_, ?_⟩
        · rw [show x = g k false w from ClosedDisc.ext (h1.trans (h4 k false w hw).symm)]
          rfl
        · rw [show y = g k true v from ClosedDisc.ext (h2.trans (h4 k true v hv).symm)]
          rfl
      · refine Or.inr ⟨k, true, w, hw, v, hv, ?_, ?_⟩
        · rw [show x = g k true w from ClosedDisc.ext (h2.trans (h4 k true w hw).symm)]
          rfl
        · rw [show y = g k false v from ClosedDisc.ext (h1.trans (h4 k false v hv).symm)]
          rfl

/-- **Plumbed discs are discs with a round plumbing.**  Thickened discs in the interior of a
4-manifold are those of a family of plumbed discs if and only if their tubes of some radius have a
plumbing with round squares. -/
theorem exists_plumbedDiscs_iff {h : ι → ℂ × ℂ → M} {R : ℝ} (hR : 0 < R)
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h i) (ball 0 2 ×ˢ ball 0 R))
    (hb : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (h i) p))
    (hint : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, h i p ∈ (𝓡∂ 4).interior M) :
    (∃ D : PlumbedDiscs (𝓡∂ 4) M ι, D.toFun = h) ↔
      ∃ r > 0, ∃ P : Plumbing (discTube h r), HasRoundSquares P := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨P, e, hP⟩ := exists_plumbing D (half_pos D.radius_pos) (half_lt_self D.radius_pos)
    exact ⟨_, half_pos D.radius_pos, P, fun k => ⟨_, fun b => ⟨_, (hP k b).2⟩⟩⟩
  · rintro ⟨r, hr, P, hP⟩
    classical
    choose σ c hc using hP
    have hsep : ∀ {p q : Fin P.count × Bool}, p ≠ q → P.sheet p.1 p.2 = P.sheet q.1 q.2 →
        2 * r < ‖c p.1 p.2 - c q.1 q.2‖ := two_mul_lt_norm_sub hr hc
    let f : Fin P.count → (ι × ℂ) × (ι × ℂ) := fun k =>
      ((P.sheet k false, c k false), (P.sheet k true, c k true))
    have hf : Injective f := fun k l hkl => by
      by_contra hne
      have h1 := hsep (p := (k, false)) (q := (l, false)) (fun h => hne (Prod.ext_iff.1 h).1)
        (congrArg (fun z => z.1.1) hkl)
      rw [show c k false = c l false from congrArg (fun z => z.1.2) hkl, sub_self, norm_zero] at h1
      linarith
    have hρ := min_le_left r R
    have hsub : ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (min r R) ⊆ ball 0 2 ×ˢ ball 0 R :=
      prod_mono_right (ball_subset_ball (min_le_right _ _))
    refine ⟨{
      toFun := h
      radius := min r R
      pairs := Finset.univ.image f
      sign := extend f σ fun _ => true
      radius_pos := lt_min hr hR
      contMDiffOn := fun i => (hs i).mono hsub
      bijective_mfderiv := fun i p hp => hb i p (hsub hp)
      mem_interior := fun i p hp => hint i p (hsub hp)
      norm_pairs := fun z hz => ?_
      separated := fun z hz z' hz' => ?_
      plumbed := fun z hz a b ha hb => ?_
      eq_imp := fun i j x hx y hy v w hv hw he => ?_ }, rfl⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨by linarith [norm_add_lt_one hr hc k false],
        by linarith [norm_add_lt_one hr hc k true]⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz'
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
      · linarith [hsep (p := (k, false)) (q := (l, false))
          (fun h => h2 (congrArg f (Prod.ext_iff.1 h).1)) h1]
      · linarith [hsep (p := (k, true)) (q := (l, true))
          (fun h => h2 (congrArg f (Prod.ext_iff.1 h).1)) h1]
      · linarith [hsep (p := (k, false)) (q := (l, true)) (by simp) h1]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hf.extend_apply]
      obtain ⟨a', ha', h1, h2⟩ := exists_chart_eq hr hc k false (u := a) (by linarith)
      obtain ⟨b', hb', h3, h4⟩ := exists_chart_eq hr hc k true (u := sheetFlip (σ k) b)
        (by rw [PlumbedDiscs.norm_sheetFlip]; linarith)
      rw [sheetFlip_sheetFlip] at h3
      have h5 := P.tube_eq k a' ha' b' hb'
      simp only [discTube, h1, h2, h3, h4] at h5
      exact h5
    · obtain ⟨v', hv', h1⟩ := exists_coordinate hr true (u := v) (by linarith)
      obtain ⟨w', hw', h2⟩ := exists_coordinate hr true (u := w) (by linarith)
      change r • ofPlane v' = v at h1
      change r • ofPlane w' = w at h2
      subst h1 h2
      rcases eq_or_chart_eq P (x := ClosedDisc.mk x (mem_closedBall_zero_iff.1 hx))
          (y := ClosedDisc.mk y (mem_closedBall_zero_iff.1 hy)) hv' hw' he with
        ⟨rfl, h3, rfl⟩ | ⟨k, b, rfl, rfl, h3, h4⟩
      · exact Or.inl ⟨rfl, congrArg ClosedDisc.val h3, rfl⟩
      · rw [hc k _ _ hw', ClosedDisc.val_mk] at h3
        rw [hc k _ _ hv', ClosedDisc.val_mk] at h4
        have h5 : ‖x - c k b‖ < min r R := by
          rwa [← h3, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
        have h6 : ‖y - c k (!b)‖ < min r R := by
          rwa [← h4, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
        refine Or.inr ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k), ?_⟩
        cases b
        exacts [Or.inl ⟨rfl, rfl, h5, h6⟩, Or.inr ⟨rfl, rfl, h5, h6⟩]

end Published3.Links.PlumbedDiscs
