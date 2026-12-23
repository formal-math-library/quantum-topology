import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover

/-!
# The cusps of a completed structure

The ends of a deformed structure that are not filled are cusps of the holonomy group: their
developed horoballs are horoballs with the lattice spanned by `1` and the modulus, disjoint from
their other translates. Up to the group the rest of hyperbolic space, with the axes of the filled
ends, is covered by a compact set, as a tube about an axis is compact modulo one translation along
it.

## Main results

* `Canon.DeformedEnd.IsDevelopedEnds.nonempty_cuspCover`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- Without bending a bent translation is a translation in the frame. -/
theorem endHolonomy_eq_frameTranslation {ι : Type*} {k : ι → SL(2, ℂ)} {u : ι → ℂ} {i : ι}
    (hu : u i = 0) (n : ℂ) : endHolonomy k u i n = frameTranslation (k i) n :=
  IsometryEquiv.ext fun p => by
    rw [endHolonomy_apply, hu, bendIso_zero, frameTranslation, toIsometryEquiv_apply, mul_smul,
      mul_smul]

/-- About an axis, a tube is compact modulo any bent translation that moves along the axis. -/
theorem exists_isCompact_tube {c n : ℂ} (hc : c ≠ 0) (hn : (c * n).re ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ w, ratio c w * s ≤ 1 → ∃ j : ℤ, bendIso c (j * n) w ∈ K := by
  set r := (c * n).re
  set R := Real.exp |r| / s / ‖c‖
  refine ⟨(fun x : ℂ × Icc (Real.exp (-|r|)) (Real.exp |r|) =>
    (⟨x.1, x.2, (Real.exp_pos _).trans_le x.2.2.1⟩ : UpperHalfSpace3)) ''
      (closedBall (-c⁻¹) R ×ˢ univ),
    ((isCompact_closedBall _ _).prod isCompact_univ).image
      (continuous_mk continuous_fst (continuous_subtype_val.comp continuous_snd) _),
    fun w hw => ?_⟩
  set t := -Real.log w.height / r
  set q := bendIso c (⌊t⌋ * n) w
  have hh : q.height = Real.exp (-(Int.fract t * r)) := by
    rw [(bendIso_apply _ _ _).2, mul_left_comm, show ((⌊t⌋ : ℂ) * (c * n)).re = ⌊t⌋ * r by
      simp [r]]
    nth_rw 1 [← Real.exp_log w.height_pos]
    rw [← Real.exp_add, ← Int.self_sub_floor, sub_mul,
      show t * r = -Real.log w.height from div_mul_cancel₀ _ hn, neg_sub, sub_neg_eq_add]
  have hmem : q.height ∈ Icc (Real.exp (-|r|)) (Real.exp |r|) := by
    rw [hh, mem_Icc, Real.exp_le_exp, Real.exp_le_exp, ← abs_le, abs_neg, abs_mul, Int.abs_fract]
    exact mul_le_of_le_one_left (abs_nonneg r) (Int.fract_lt_one t).le
  refine ⟨⌊t⌋, (q.base, ⟨q.height, hmem⟩), ⟨?_, trivial⟩, rfl⟩
  have hq : ratio c q * s ≤ 1 := by rwa [ratio_bendIso]
  rw [ratio, div_mul_eq_mul_div, div_le_one q.height_pos] at hq
  rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, le_div_iff₀ (norm_pos_iff.2 hc),
    le_div_iff₀ hs, ← norm_mul, add_mul, inv_mul_cancel₀ hc, mul_comm q.base]
  exact hq.trans hmem.2

namespace IsDevelopedEnds

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g k : ι → SL(2, ℂ)}
  {h H : ι → ℝ} {m l : ι → Γ} {τ T u : ι → ℂ} {D : HyperbolicDevelopingPair Γ}

/-- The holonomy group has a cusp cover whose cusps are the ends that are not filled. -/
theorem nonempty_cuspCover [Finite ι] (hD : IsCuspData Γ g h m l τ)
    (hE : IsDevelopedEnds g τ H D k T u) :
    Nonempty (CuspCover D.holonomy.range {i // u i = 0}) := by
  -- along a filled end some translation of the lattice moves
  have hmove : ∀ i : {i // u i ≠ 0}, ∃ x : ℤ × ℤ, (u i * (x.1 + x.2 * T i)).re ≠ 0 := by
    rintro ⟨i, hi⟩
    by_cases h0 : (u i).re = 0
    · refine ⟨(0, 1), ?_⟩
      simpa [h0, hE.modulus_im_ne_zero i] using fun him => hi (Complex.ext h0 him)
    · exact ⟨(1, 0), by simpa using h0⟩
  choose x hx using hmove
  have htube : ∀ i : {i // u i ≠ 0}, ∃ C : Set UpperHalfSpace3, IsCompact C ∧
      ∀ w, ratio (u i) w * endLevel h H i ≤ 1 →
        ∃ δ : Γ, D.holonomy δ (k i.1 • w) ∈ (k i.1 • ·) '' C := by
    intro i
    obtain ⟨C, hC, hCw⟩ := exists_isCompact_tube i.2 (hx i) (endLevel_pos (H := H) hD i.1)
    refine ⟨C, hC, fun w hw => ?_⟩
    obtain ⟨j, hj⟩ := hCw w hw
    refine ⟨latticeElement m l i.1 (j * (x i).1, j * (x i).2), _, hj, ?_⟩
    rw [holonomy_latticeElement hD hE, endHolonomy_apply, inv_smul_smul]
    push_cast
    rw [mul_add, mul_assoc]
  choose C hC hCw using htube
  obtain ⟨K, hK, hKcov⟩ := exists_isCompact_cover (H := H) hD
  have htub : ∀ (i : {i // u i = 0}) (p : UpperHalfSpace3),
      endLevel h H i < ((k i.1)⁻¹ • p).height →
      ∃ q : UpperHalfSpace3, endLevel h H i < q.height ∧ D.developingMap (g i.1 • q) = p := by
    rintro ⟨i, hi⟩ p hp
    have hmem : p ∈ endTube k u i (endLevel h H i) \ endCore k u i := by
      refine ⟨?_, by simp [endCore_eq_empty hi]⟩
      show ratio (u i) ((k i)⁻¹ • p) * endLevel h H i < 1
      rwa [ratio, hi, zero_mul, zero_add, norm_one, one_div_mul_eq_div,
        div_lt_one ((k i)⁻¹ • p).height_pos]
    rw [endTube_diff_endCore hD hE] at hmem
    obtain ⟨q, hq, rfl⟩ := hmem
    exact ⟨q, hq, hE.developingMap_eq i q ((le_max_right _ _).trans_lt hq)⟩
  refine ⟨{
    frame := fun i => k i.1
    height := fun i => endLevel h H i.1
    first := fun _ => 1
    second := fun i => T i.1
    core := D.developingMap '' K ∪ ⋃ i, (k i.1 • ·) '' C i
    height_pos := fun i => endLevel_pos hD i.1
    linearIndependent := fun i => ?_
    translation_mem := fun i a b => ⟨latticeElement m l i.1 (a, b), ?_⟩
    eq_of_mem := ?_
    isCompact_core := (hK.image D.isLocalHomeomorph.continuous).union
      (isCompact_iUnion fun i => (hC i).image (continuous_const_smul _))
    exists_smul_mem := fun p => ?_ }⟩
  · refine (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha => hE.modulus_im_ne_zero i.1 ?_
    simp [← ha]
  · rw [holonomy_latticeElement hD hE, endHolonomy_eq_frameTranslation i.2, mul_one]
  · rintro i j ⟨_, δ, rfl⟩ p hp hδp
    obtain ⟨q, hq, rfl⟩ := htub i p hp
    obtain ⟨q', hq', hq'e⟩ := htub j _ hδp
    obtain ⟨δ', hδ'⟩ := exists_smul_eq_of_holonomy_developingMap hD hE
      (δ := δ) (p := g j.1 • q') (q := g i.1 • q) hq'e.symm
    obtain ⟨hij, a, b, hab⟩ := hD.eq_of_height_le i.1 j.1 δ' (g i.1 • q)
      (by rw [inv_smul_smul]; exact (le_max_left _ _).trans hq.le)
      (by rw [hδ', inv_smul_smul]; exact (le_max_left _ _).trans hq'.le)
    refine ⟨Subtype.ext hij, a, b, ?_⟩
    show D.holonomy δ = _
    rw [mul_one, ← endHolonomy_eq_frameTranslation i.2, ← holonomy_latticeElement hD hE i.1 (a, b)]
    have hfix : D.holonomy (δ⁻¹ * δ') (D.developingMap (g i.1 • q)) =
        D.developingMap (g i.1 • q) := by
      rw [map_mul, map_inv, IsometryEquiv.mul_apply, ← D.map_smul, hδ', hq'e]
      exact (D.holonomy δ).symm_apply_apply _
    have := holonomy_eq_one_of_apply_eq hD hE hfix
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this, hab]
    rfl
  · -- a point of the tube of a filled end
    have hfilled : ∀ (i : ι) (w : UpperHalfSpace3) (δ : Γ), u i ≠ 0 →
        ratio (u i) w * endLevel h H i ≤ 1 → D.holonomy δ p = k i • w →
        ∃ γ : D.holonomy.range, γ • p ∈ D.developingMap '' K ∪ ⋃ i, (k i.1 • ·) '' C i := by
      intro i w δ hi hw hp
      obtain ⟨δ', hδ'⟩ := hCw ⟨i, hi⟩ w hw
      refine ⟨⟨_, δ' * δ, rfl⟩, .inr (mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩)⟩
      show D.holonomy (δ' * δ) p ∈ _
      rwa [map_mul, IsometryEquiv.mul_apply, hp]
    by_cases hr : p ∈ range D.developingMap
    · obtain ⟨q, rfl⟩ := hr
      obtain ⟨δ, hδ | ⟨i, hi⟩⟩ := hKcov q
      · exact ⟨⟨_, δ, rfl⟩, .inl (.inl ⟨δ • q, hδ, D.map_smul δ q⟩)⟩
      set q' := (g i)⁻¹ • δ • q
      have hlev : endLevel h H i < q'.height := by linarith [endLevel_pos (H := H) hD i]
      have hdev : D.holonomy δ (D.developingMap q) = k i • endModel (τ i) (T i) (u i) q' := by
        rw [← D.map_smul, ← hE.developingMap_eq i q' ((le_max_right _ _).trans_lt hlev),
          smul_inv_smul]
      by_cases hu : u i = 0
      · refine ⟨⟨_, δ, rfl⟩, .inr ⟨⟨i, hu⟩, ?_⟩⟩
        show endLevel h H i < ((k i)⁻¹ • D.holonomy δ (D.developingMap q)).height
        rw [hdev, inv_smul_smul, endModel, bend, hu]
        simpa [shearPoint] using hlev
      · obtain ⟨γ, hγ⟩ := hfilled i _ δ hu (by
          rw [ratio_endModel, one_div_mul_eq_div, div_le_one q'.height_pos]
          exact hlev.le) hdev
        exact ⟨γ, .inl hγ⟩
    · obtain ⟨δ, i, y, hu, rfl⟩ := (notMem_range_developingMap_iff hD hE).1 hr
      obtain ⟨γ, hγ⟩ := hfilled i ((k i)⁻¹ • axisPoint k u i y) δ⁻¹ hu (by
          rw [inv_smul_axisPoint, ratio_of_mem_core (by simp [core, mul_inv_cancel₀ hu]), zero_mul]
          exact zero_le_one)
        (by rw [smul_inv_smul, map_inv, IsometryEquiv.inv_apply_self])
      exact ⟨γ, .inl hγ⟩

end IsDevelopedEnds

end Canon.DeformedEnd

end
