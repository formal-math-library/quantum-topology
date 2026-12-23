/-
Two knot tubes with the same number of tunnels have diffeomorphic neighbourhoods.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Comparison of neighbourhoods of knots with tunnels

In oriented three-manifolds, the closed tubes of two knots with the same number of tunnels are
carried to each other, tunnels included, by a map which is a local diffeomorphism at the points of
the first neighbourhood and injective on it.

## Main results

* `Manifold3.TunnelFilling.exists_map_of_tunnelCharts`: the comparison map.
* `Manifold3.TunnelFilling.isSmoothHandlebody_of_tunnelCharts`: if one neighbourhood is a
  handlebody, so is the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Manifold3.TunnelFilling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E3 M']
  {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1}

/-- A point near an end of a tunnel, in the end coordinates. -/
theorem exists_endMap_eq {η : ℝ} {q : E3} (h : q 0 ^ 2 + q 1 ^ 2 < (η / 4) ^ 2)
    (hη : 0 < η) (h1 : 1 - η / 4 < |q 2|) (h2 : |q 2| < 1 + η / 4) :
    ∃ b u, endMap b u = q ∧ ‖u‖ < η := by
  have hlt : ∀ a c : ℝ, a ^ 2 = q 0 ^ 2 → c ^ 2 = q 1 ^ 2 → ∀ d : ℝ, |d| < η / 4 →
      ‖(WithLp.toLp 2 ![a, c, d] : E3)‖ < η := fun a c ha hc d hd => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' hη]
    have hd2 : d ^ 2 < (η / 4) ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos (by positivity : 0 < η / 4)])
    simp [ha, hc]
    nlinarith
  rcases le_or_gt 0 (q 2) with hz | hz
  · rw [abs_of_nonneg hz] at h1 h2
    refine ⟨true, WithLp.toLp 2 ![q 0, q 1, q 2 - 1], ?_, hlt _ _ rfl rfl _ ?_⟩
    · ext i
      fin_cases i <;> simp [endMap]
    · rw [abs_lt]
      constructor <;> linarith
  · rw [abs_of_neg hz] at h1 h2
    refine ⟨false, WithLp.toLp 2 ![q 0, -q 1, -q 2 - 1], ?_,
      hlt _ _ rfl (neg_sq _) _ ?_⟩
    · ext i
      fin_cases i <;> simp [endMap]
    · rw [abs_lt]
      constructor <;> linarith

/-- The thinned tunnel piece lies in a thin cylinder between the planes `|z| = 1`. -/
theorem thin_tunnelPiece_subset {δ : ℝ} (hδ : 0 < δ) {q : E3} (h : q ∈ thin δ '' tunnelPiece) :
    q 0 ^ 2 + q 1 ^ 2 < δ ^ 2 ∧ |q 2| < 1 := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨?_, by simpa [thin] using hp.2⟩
  have := sq_add_sq_lt_one_of_mem_tunnelPiece hp
  simp [thin]
  nlinarith [pow_pos hδ 2]

/-- A compact set outside the closed tube is outside a slightly larger tube. -/
theorem exists_pos_forall_apply_notMem [T2Space M] (T : Knot.Tube K) {C : Set M}
    (hC : IsCompact C) (hdisj : Disjoint C T.closedTube) :
    ∃ ζ > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < 1 + ζ → T 0 p ∉ C := by
  set B : Set (ℝ × ℂ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hU : IsOpen (T 0 ⁻¹' Cᶜ) := hC.isClosed.isOpen_compl.preimage (T.continuous 0)
  have hBU : B ⊆ T 0 ⁻¹' Cᶜ := fun p hp h =>
    Set.disjoint_left.1 hdisj h
      ((apply_mem_closedTube_iff T p).2 (by simpa [B] using hp.2))
  obtain ⟨ζ, hζ, hsub⟩ := hB.exists_cthickening_subset_open hU hBU
  refine ⟨ζ, hζ, ?_⟩
  rintro ⟨t, w⟩ hw
  have hπ : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set t' : ℝ := t - k * (2 * Real.pi) with ht'
  have hk1 := Int.floor_le (t / (2 * Real.pi))
  have hk2 := Int.lt_floor_add_one (t / (2 * Real.pi))
  rw [le_div_iff₀ hπ] at hk1
  rw [div_lt_iff₀ hπ] at hk2
  have hmem : ((t', w) : ℝ × ℂ) ∈ cthickening ζ B := by
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · exact self_subset_cthickening B ⟨⟨by linarith, by linarith⟩, by simpa using h1⟩
    · have hw0 : 0 < ‖w‖ := one_pos.trans h1
      refine mem_cthickening_of_dist_le ((t', w) : ℝ × ℂ) (t', (‖w‖⁻¹ : ℝ) • w) ζ B
        ⟨⟨by linarith, by linarith⟩, ?_⟩ ?_
      · simp [inv_mul_cancel₀ hw0.ne']
      · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
          show w - (‖w‖⁻¹ : ℝ) • w = (1 - ‖w‖⁻¹) • w by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1.le)), sub_mul,
          one_mul, inv_mul_cancel₀ hw0.ne']
        simp at hw
        linarith
  have h := hsub hmem
  have hper := T.apply_add_int_mul 0 t' k w
  rw [show t' + k * (2 * Real.pi) = t by ring] at hper
  show T 0 (t, w) ∉ C
  rw [hper]
  exact h

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M']

/-- A parametrisation of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tube (T : Knot.Tube K) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (T.contMDiff_self 0) y) (T.mfderiv_self_bijective 0 p)

/-- **The comparison map.**  Closed tubes of knots in oriented manifolds with equally many
tunnels are carried to each other, tunnels included, by an embedding of a neighbourhood. -/
theorem exists_map_of_tunnelCharts [T2Space M] [T2Space M'] {t : ℕ}
    (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (T : Knot.Tube K) (T' : Knot.Tube K') {φ : Fin t → E3 → M} {φ' : Fin t → E3 → M'}
    (hφ : IsTunnelCharts T.closedTube φ) (hφ' : IsTunnelCharts T'.closedTube φ') :
    ∃ H : M' → M,
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ H (T'.closedTube ∪ ⋃ i, φ' i '' tunnelModel) ∧
        InjOn H (T'.closedTube ∪ ⋃ i, φ' i '' tunnelModel) ∧
        H '' (T'.closedTube ∪ ⋃ i, φ' i '' tunnelModel) =
          T.closedTube ∪ ⋃ i, φ i '' tunnelModel := by
  classical
  obtain ⟨A, χ, hAS, hχ, himg, hA⟩ := exists_normal o T hφ
  obtain ⟨A', χ', hAS', hχ', himg', hA'⟩ := exists_normal o' T' hφ'
  rw [union_tunnelModel_eq hφ.2.2, union_tunnelModel_eq hφ'.2.2]
  simp only [← himg, ← himg']
  rw [← hAS] at hχ
  rw [← hAS'] at hχ'
  rw [← hAS, ← hAS', ← union_tunnelModel_eq hχ.2.2, ← union_tunnelModel_eq hχ'.2.2]
  -- near the ends both configurations agree
  obtain ⟨η, hη, hend⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_all.2 fun k => (hA k).and (hA' k))
  set η' : ℝ := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  set δ : ℝ := η' / 8 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Ξ, hΞ⟩ := exists_diffeomorph_squeeze hχ.1 hχ.2.1 hχ.2.2 hδ (by linarith : δ ≤ 1)
  obtain ⟨Ξ', hΞ'⟩ := exists_diffeomorph_squeeze hχ'.1 hχ'.2.1 hχ'.2.2 hδ (by linarith : δ ≤ 1)
  set S := A.closedTube
  set S' := A'.closedTube
  set P := thin δ '' tunnelPiece
  set Cyl : Set E3 := {q | q 0 ^ 2 + q 1 ^ 2 < (η' / 4) ^ 2 ∧ |q 2| < 1 + η' / 4}
  have hPCyl : P ⊆ Cyl := fun q hq => by
    obtain ⟨h0, h1⟩ := thin_tunnelPiece_subset hδ hq
    exact ⟨h0.trans_le (pow_le_pow_left₀ hδ.le (by simp only [δ]; linarith) 2), by linarith⟩
  -- the middles of the tunnels avoid a larger tube
  set Cmid : Set M' := ⋃ i, χ' i '' {q | q 0 ^ 2 + q 1 ^ 2 ≤ (η' / 4) ^ 2 ∧ |q 2| ≤ 1 - η' / 4}
  have hcyl : IsCompact {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ (η' / 4) ^ 2 ∧ |q 2| ≤ 1 - η' / 4} := by
    have hc : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset ?_ fun q hq => ?_
    · exact (isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
        (isClosed_le (hc 2).abs continuous_const)
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
      simp only [Real.norm_eq_abs, sq_abs]
      obtain ⟨h0, h1⟩ := hq
      have : q 2 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (q 2)]
      refine ⟨by norm_num, ?_⟩
      nlinarith
  obtain ⟨ζ, hζ, hζC⟩ := exists_pos_forall_apply_notMem A'
    (C := Cmid) (isCompact_iUnion fun i => hcyl.image (hχ'.1 i).1.contMDiff.continuous) (by
      refine disjoint_iUnion_left.2 fun i => Set.disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ hS
      have h1 : 1 ≤ |q 2| := Set.ext_iff.1 (hχ'.2.2 i) q |>.1 hS
      linarith [hq.2])
  set Vp : Set (ℝ × ℂ) := {p | ‖p.2‖ < 1 + ζ}
  have hVp : IsOpen Vp := isOpen_lt continuous_snd.norm continuous_const
  set Γ : M' → M := fun y => A 0 (invFun (A' 0) y)
  have hΓ : ∀ p, Γ (A' 0 p) = A 0 p := fun p => by
    have h := invFun_eq (f := A' 0) ⟨p, rfl⟩
    obtain ⟨-, hw, k, hk⟩ := A'.injective (s := (invFun (A' 0) (A' 0 p)).1)
      (w := (invFun (A' 0) (A' 0 p)).2) (t := p.1) (w' := p.2) h
    show A 0 (invFun (A' 0) (A' 0 p)) = _
    rw [show invFun (A' 0) (A' 0 p) = (p.1 + k * (2 * Real.pi), p.2) from
      Prod.ext (by simp; linarith) hw, A.apply_add_int_mul]
  -- agreement on the overlaps
  have hagree : ∀ i, ∀ q ∈ Cyl, χ' i q ∈ A' 0 '' Vp → Γ (χ' i q) = χ i q := by
    rintro i q ⟨hq0, hq1⟩ ⟨p, hp, hpq⟩
    have hz : 1 - η' / 4 < |q 2| := not_le.1 fun h =>
      hζC p hp (hpq ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hq0.le, h⟩⟩)
    obtain ⟨b, u, rfl, hu⟩ := exists_endMap_eq hq0 hη' hz hq1
    have hud : dist u 0 < η := by simpa using hu.trans_le (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hend hud (i, b)
    simp only at h1 h2
    rw [← h2, hΓ, h1]
  set H : M' → M := fun y =>
    if y ∈ A' 0 '' Vp then Γ y
    else if h : ∃ i, y ∈ range (χ' i) then χ h.choose (invFun (χ' h.choose) y) else Γ y
  have hHT : ∀ p ∈ Vp, H (A' 0 p) = A 0 p := fun p hp => by
    simp only [H, if_pos (mem_image_of_mem (A' 0) hp), hΓ]
  have hHφ : ∀ i, ∀ q ∈ Cyl, H (χ' i q) = χ i q := fun i q hq => by
    by_cases h : χ' i q ∈ A' 0 '' Vp
    · simp only [H, if_pos h]
      exact hagree i q hq h
    · have hex : ∃ j, χ' i q ∈ range (χ' j) := ⟨i, mem_range_self q⟩
      have hj : hex.choose = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hχ'.2.1 hne) hex.choose_spec (mem_range_self q)
      simp only [H, if_neg h, dif_pos hex, hj, leftInverse_invFun (hχ'.1 i).2 q]
  have hS'V : ∀ y ∈ S', ∃ p ∈ Vp, ‖p.2‖ ≤ 1 ∧ A' 0 p = y := by
    intro y hy
    simp only [S', Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
      mem_closedBall_zero_iff] at hy
    obtain ⟨j, p, hp, rfl⟩ := hy
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨p, show ‖p.2‖ < 1 + ζ by linarith, hp, rfl⟩
  have hcylopen : IsOpen Cyl := by
    have hc : ∀ i : Fin 3, Continuous fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const)
  -- the properties of `H` on the thinned neighbourhood
  have hloc : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ H (S' ∪ ⋃ i, χ' i '' P) := by
    rintro ⟨y, hy | hy⟩
    · obtain ⟨p, hp, -, rfl⟩ := hS'V y hy
      show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (A' 0 p)
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_tube A' p)
        (isLocalDiffeomorph_tube A p) (by
          filter_upwards [hVp.mem_nhds hp] with x hx
          exact hHT x hx)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
      show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (χ' i q)
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq ((hχ'.1 i).1 q) ((hχ.1 i).1 q) (by
        filter_upwards [hcylopen.mem_nhds (hPCyl hq)] with x hx
        exact hHφ i x hx)
  have himgS : H '' S' = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, hp1, rfl⟩ := hS'V y hy
      rw [hHT p hp]
      exact (apply_mem_closedTube_iff A p).2 hp1
    · intro hx
      simp only [S, Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
        mem_closedBall_zero_iff] at hx
      obtain ⟨j, p, hp, rfl⟩ := hx
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨A' 0 p, (apply_mem_closedTube_iff A' p).2 hp, hHT p (show ‖p.2‖ < 1 + ζ by linarith)⟩
  have hout : ∀ i, ∀ q ∈ P, χ i q ∉ S ∧ χ' i q ∉ S' := fun i q hq => by
    have h := (thin_tunnelPiece_subset hδ hq).2
    exact ⟨fun hS => absurd (Set.ext_iff.1 (hχ.2.2 i) q |>.1 hS) (not_le.2 h),
      fun hS => absurd (Set.ext_iff.1 (hχ'.2.2 i) q |>.1 hS) (not_le.2 h)⟩
  have hinj : InjOn H (S' ∪ ⋃ i, χ' i '' P) := by
    rintro a (ha | ha) c (hc | hc) hac
    · obtain ⟨p, hp, -, rfl⟩ := hS'V a ha
      obtain ⟨p', hp', -, rfl⟩ := hS'V c hc
      rw [hHT p hp, hHT p' hp'] at hac
      obtain ⟨-, hw, k, hk⟩ := A.injective (s := p.1) (w := p.2) (t := p'.1) (w' := p'.2) hac
      rw [show p = (p'.1 + k * (2 * Real.pi), p'.2) from Prod.ext (by simp; linarith) hw,
        A'.apply_add_int_mul]
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
      have h : H a ∈ S := himgS ▸ mem_image_of_mem H ha
      rw [hac, hHφ i q (hPCyl hq)] at h
      exact absurd h (hout i q hq).1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 ha
      have h : H c ∈ S := himgS ▸ mem_image_of_mem H hc
      rw [← hac, hHφ i q (hPCyl hq)] at h
      exact absurd h (hout i q hq).1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 ha
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hc
      rw [hHφ i q (hPCyl hq), hHφ j r (hPCyl hr)] at hac
      obtain rfl : i = j := by
        by_contra hne
        exact Set.disjoint_left.1 (hχ.2.1 hne) (mem_range_self q) (hac ▸ mem_range_self r)
      rw [(hχ.1 i).2 hac]
  have himgP : H '' (S' ∪ ⋃ i, χ' i '' P) = S ∪ ⋃ i, χ i '' P := by
    rw [image_union, himgS, image_iUnion]
    congr 1
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun q hq => hHφ i q (hPCyl hq)
  set N' := S' ∪ ⋃ i, χ' i '' tunnelModel
  have hN' : ∀ y ∈ N', Ξ' y ∈ S' ∪ ⋃ i, χ' i '' P := fun y hy => hΞ' ▸ mem_image_of_mem Ξ' hy
  refine ⟨Ξ.symm ∘ H ∘ Ξ', fun y => ?_, fun a ha c hc hac => ?_, ?_⟩
  · exact ((Ξ'.isLocalDiffeomorph (y : M')).comp (𝓡 3) M (hloc ⟨_, hN' y y.2⟩)).comp (𝓡 3) M
      (Ξ.symm.isLocalDiffeomorph _)
  · exact Ξ'.injective (hinj (hN' a ha) (hN' c hc) (Ξ.symm.injective hac))
  · rw [image_comp, image_comp, hΞ', himgP, ← hΞ, image_image]
    simp

/-- If the neighbourhood of one knot with tunnels is a smooth handlebody, so is that of another
knot with as many tunnels. -/
theorem isSmoothHandlebody_of_tunnelCharts [T2Space M] [T2Space M'] {t g : ℕ}
    (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (T : Knot.Tube K) (T' : Knot.Tube K') {φ : Fin t → E3 → M} {φ' : Fin t → E3 → M'}
    (hφ : IsTunnelCharts T.closedTube φ) (hφ' : IsTunnelCharts T'.closedTube φ')
    (h : IsSmoothHandlebody g (T'.closedTube ∪ ⋃ i, φ' i '' tunnelModel)) :
    IsSmoothHandlebody g (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
  obtain ⟨H, hH, hHi, hHe⟩ := exists_map_of_tunnelCharts o o' T T' hφ hφ'
  obtain ⟨f, hf, hfi, hfe⟩ := h
  refine ⟨H ∘ f, fun x => ?_, ?_, ?_⟩
  · exact (hf x).comp (𝓡 3) M (hH ⟨f x, hfe ▸ mem_image_of_mem f x.2⟩)
  · exact hHi.comp hfi (fun x hx => hfe ▸ mem_image_of_mem f hx)
  · rw [image_comp, hfe, hHe]

end Manifold3.TunnelFilling
