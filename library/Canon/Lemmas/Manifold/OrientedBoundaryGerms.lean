/-
Oriented boundaries from product germs across the boundary.
-/
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.LinearAlgebra.Orientation.Prod

/-!
# Oriented boundaries from product germs

Let a manifold `W` with boundary be mapped by `q`, with bijective differentials, into an oriented
manifold `M`, let `H` be a function on `M` which is nonnegative on `W` and zero on its boundary,
and let `j` map an oriented manifold `P` onto the boundary.  If at each point of `P` there is a
germ of a product of the line with a manifold `N` which extends `j`, preserves orientation, and
along which `H` decreases, then `P` is the oriented boundary of `W`, outward normal first.

## Main results

* `Manifold.mfderiv_apply_nonneg_of_boundary_min`: a derivative at a minimum on the boundary.
* `Manifold.Orientation.IsBoundary.of_productGerms`: the criterion.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- At a boundary point where a function takes its smallest value, its differential is
nonnegative on the vectors with nonnegative first coordinate. -/
theorem mfderiv_apply_nonneg_of_boundary_min {f : W → ℝ} {w : W}
    (hf : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f w) (hw : (𝓡∂ (m + 1)).IsBoundaryPoint w)
    (hmin : ∀ w', f w ≤ f w') {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : 0 ≤ v 0) :
    0 ≤ @id ℝ (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f w v) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hw
  have hd := ((mdifferentiableAt_iff _ _).1 hf).2.hasFDerivWithinAt
  have hloc : IsLocalMinOn (writtenInExtChartAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) w f) (range (𝓡∂ (m + 1)))
      (extChartAt (𝓡∂ (m + 1)) w w) := by
    refine Filter.Eventually.of_forall fun y => ?_
    show f ((extChartAt (𝓡∂ (m + 1)) w).symm (extChartAt (𝓡∂ (m + 1)) w w)) ≤
      f ((extChartAt (𝓡∂ (m + 1)) w).symm y)
    rw [extChartAt_to_inv]
    exact hmin _
  have hmem : extChartAt (𝓡∂ (m + 1)) w w + v ∈ range (𝓡∂ (m + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (extChartAt (𝓡∂ (m + 1)) w w + v) 0
    have hw0 : extChartAt (𝓡∂ (m + 1)) w w 0 = 0 := hw.symm
    simp only [PiLp.add_apply, hw0, zero_add]
    exact hv
  have h := hloc.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset
    ((𝓡∂ (m + 1)).convex_range.segment_subset (mem_range_self _) hmem))
  rw [hf.mfderiv]
  exact h

variable [NeZero m] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
  [IsManifold (𝓡 m) ∞ P]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N]

/-- **Product germs along which a function decreases give the boundary orientation.** -/
theorem Orientation.IsBoundary.of_productGerms {oV : Orientation (𝓡 (m + 1)) M} {q : W → M}
    (hq : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) 1 q)
    (hqb : ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) q w)) {H : M → ℝ}
    (hH : MDifferentiable (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H) (hpos : ∀ w, 0 ≤ H (q w))
    {oP : Orientation (𝓡 m) P} {j : P → W} (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) 1 j)
    (hemb : Topology.IsEmbedding j) (hrange : range j = (𝓡∂ (m + 1)).boundary W)
    (hzero : ∀ y, H (q (j y)) = 0) {oN : Orientation (𝓡 m) N}
    (hgerm : ∀ y, ∃ (x : N) (ι : N → P) (E : ℝ × N → M), ι x = y ∧
      MDifferentiableAt (𝓡 m) (𝓡 m) ι x ∧ oN.PreservesAt oP ι x ∧
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) E (0, x) ∧
      (fun x' => E (0, x')) =ᶠ[𝓝 x] q ∘ j ∘ ι ∧
      (lineOrientation.prod oN).PreservesAt oV E (0, x) ∧
      ∃ d < 0, HasDerivAt (fun t => H (E (t, x))) d 0) :
    oP.IsBoundary j (oV.comap q hq hqb) := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  refine IsBoundary.of_forall_exists_basis hj hemb hrange hfr (fun y b hb => ?_)
    fun h0 => absurd h0 (by simp [NeZero.ne m])
  obtain ⟨x, ι, E, rfl, hιd, ⟨A, hA, hAo⟩, hEd, hev, ⟨AE, hAE, hAEo⟩, d, hd, hderiv⟩ := hgerm y
  obtain ⟨Aq, hAq, hAqo⟩ := Orientation.preserves_comap oV q hq hqb (j (ι x))
  have hbd : (𝓡∂ (m + 1)).IsBoundaryPoint (j (ι x)) := by
    have h : j (ι x) ∈ (𝓡∂ (m + 1)).boundary W := hrange ▸ mem_range_self _
    exact h
  -- the frame
  let A' : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := A
  let AE' : (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := AE
  let Aq' : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := Aq
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (EuclideanSpace ℝ (Fin m)) := b
  let b' := b₀.map A'.symm
  have hb' : (b'.orientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m)) _) = oN.toFun x := by
    refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) A').injective ?_
    rw [← Basis.orientation_map, show b'.map A' = b₀ from by ext i; simp [b']]
    exact hb.trans (hAo.symm.trans (Orientation.reindex_finCongr_self _ _))
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let B := (e.prod b').reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin m)))
  have hB : B.orientation = (lineOrientation.prod oN).toFun ((0 : ℝ), x) :=
    (_root_.Orientation.prod_basis_orientation e b').symm.trans
      (congrArg (_root_.Orientation.prod e.orientation) hb')
  let Bm := (B.map AE').reindex (finCongr AE'.finrank_eq)
  let c := Bm.map Aq'.symm
  have hqj : E ((0 : ℝ), x) = q (j (ι x)) := hev.self_of_nhds
  have hBm : (Bm.orientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1))) _) =
      oV.toFun (q (j (ι x))) := by
    rw [← hqj, Basis.orientation_reindex, Basis.orientation_map, hB]
    exact hAEo
  -- its vectors
  have hfirst : (finCongr AE'.finrank_eq).symm (Fin.cast hfr 0) =
      _root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin m))
        (Sum.inl ⟨0, by simp⟩) := by
    apply Fin.ext
    simp [_root_.Orientation.finSumFinrankEquiv]
  have h0 : Aq' (c (Fin.cast hfr 0)) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) E ((0 : ℝ), x) (1, 0) := by
    simp only [c, Bm, B, Basis.map_apply, Basis.reindex_apply, LinearEquiv.apply_symm_apply, hfirst,
      Equiv.symm_apply_apply, Basis.prod_apply]
    refine (hAE _).trans (congrArg _ ?_)
    simp [e]
  have hi : ∀ i, Aq' (c (Fin.cast hfr i.succ)) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) E ((0 : ℝ), x) (0, b' i) := fun i => by
    have : (finCongr AE'.finrank_eq).symm (Fin.cast hfr i.succ) =
        _root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin m)) (Sum.inr i) := by
      apply Fin.ext
      simp [_root_.Orientation.finSumFinrankEquiv, Nat.add_comm]
    simp only [c, Bm, B, Basis.map_apply, Basis.reindex_apply, LinearEquiv.apply_symm_apply, this,
      Equiv.symm_apply_apply, Basis.prod_apply]
    refine (hAE _).trans (congrArg _ ?_)
    simp
  refine ⟨c, ?_, ?_, fun i => ?_⟩
  · refine (_root_.Orientation.map
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) Aq').injective ?_
    refine (Basis.orientation_map c Aq').symm.trans ?_
    rw [show c.map Aq' = Bm from by ext i; simp [c]]
    exact hBm.trans (hAqo.symm.trans (Orientation.reindex_finCongr_self _ _))
  · refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbd, lt_of_not_ge fun hn => ?_⟩
    have hfd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (H ∘ q) (j (ι x)) :=
      (hH _).comp _ ((hq _).mdifferentiableAt one_ne_zero)
    have hnn := mfderiv_apply_nonneg_of_boundary_min hfd hbd
      (fun w' => (hzero _).trans_le (hpos w')) (v := c (Fin.cast hfr 0)) hn
    rw [mfderiv_comp _ (hH _) ((hq _).mdifferentiableAt one_ne_zero)] at hnn
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ => (t, x)) 0 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hc := (hH (E ((0 : ℝ), x))).hasMFDerivAt.comp (0 : ℝ)
      (hEd.hasMFDerivAt.comp (0 : ℝ) hcurve.hasMFDerivAt)
    have hd' := hc.mfderiv.symm.trans hderiv.hasFDerivAt.hasMFDerivAt.mfderiv
    have hd1 : @id ℝ (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H (q (j (ι x)))
        (Aq' (c (Fin.cast hfr 0)))) = d := by
      rw [h0, ← hqj]
      have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ => (t, x)) 0 (1 : ℝ) =
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
        rw [mfderiv_prod_left]
        rfl
      have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd'
      refine Eq.trans ?_ (h2.trans (by simp))
      show _ = mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H (E ((0 : ℝ), x))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) E ((0 : ℝ), x)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ => (t, x)) 0 (1 : ℝ)))
      rw [h1]
      rfl
    refine absurd (hnn.trans_eq ?_) (not_le.2 hd)
    refine Eq.trans ?_ hd1
    exact congrArg (fun u => @id ℝ (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H (q (j (ι x))) u))
      (hAq (c (Fin.cast hfr 0))).symm
  · refine Aq'.injective ((hi i).trans ((?_ : _ = _).trans (hAq _).symm))
    have hjd := (hj (ι x)).mdifferentiableAt one_ne_zero
    have hqd := (hq (j (ι x))).mdifferentiableAt one_ne_zero
    have h := mfderiv_comp x (hqd.comp (ι x) hjd) hιd
    rw [mfderiv_comp (ι x) hqd hjd] at h
    have hleft := mfderiv_comp (I' := 𝓘(ℝ, ℝ).prod (𝓡 m)) x hEd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
        MDifferentiableAt (𝓡 m) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun x' : N => ((0 : ℝ), x')) x)
    have he := (hev.mfderiv_eq (I := 𝓡 m) (I' := 𝓡 (m + 1)))
    rw [show (fun x' => E ((0 : ℝ), x')) = E ∘ (fun x' : N => ((0 : ℝ), x')) from rfl, hleft,
      show q ∘ j ∘ ι = (q ∘ j) ∘ ι from rfl, h, mfderiv_prod_right] at he
    refine (DFunLike.congr_fun he (b' i)).trans ?_
    show mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) q (j (ι x))
      (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j (ι x) (mfderiv (𝓡 m) (𝓡 m) ι x (b' i))) = _
    refine congrArg _ (congrArg _ ((hA _).symm.trans ?_))
    exact A'.apply_symm_apply _

end Manifold

end
