import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin.Classes
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The thick-thin decomposition of a group of finite covolume

Up to the group, a point that some element moves little lies either in a compact neighbourhood of a
piece of one of finitely many axes, or in a horoball of one of finitely many lattices of
translations; the other points meet a compact set up to the group. So a uniformizing group of
Poincaré extensions of finite covolume has a cusp cover.

## Main results

* `Canon.IsUniformizingGroup.exists_centraliserFrame`
* `Canon.IsUniformizingGroup.exists_translation_lattice`
* `Canon.IsUniformizingGroup.exists_cuspCover_of_measure_ne_top`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

namespace UpperHalfSpace3

/-- The displacement of a point by a translation. -/
theorem cosh_dist_translationMatrix_smul (u : ℂ) (q : UpperHalfSpace3) :
    Real.cosh (dist (translationMatrix u • q) q) = 1 + ‖u‖ ^ 2 / (2 * q.height ^ 2) := by
  rw [cosh_dist, sq_dist_toEuclidean, translationMatrix_smul_base, translationMatrix_smul_height,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im]
  ring_nf

/-- The displacement of a point by a dilation. -/
theorem cosh_dist_dilationMatrix_smul (β : ℂˣ) (q : UpperHalfSpace3) :
    Real.cosh (dist (dilationMatrix β • q) q) = 1 +
      (Complex.normSq ((β : ℂ) ^ 2 - 1) * Complex.normSq q.base +
        (Complex.normSq β - 1) ^ 2 * q.height ^ 2) / (2 * Complex.normSq β * q.height ^ 2) := by
  rw [cosh_dist, sq_dist_toEuclidean, dilationMatrix_smul_base, dilationMatrix_smul_height,
    ← map_mul, Complex.normSq_apply (((β : ℂ) ^ 2 - 1) * q.base)]
  simp only [sub_mul, one_mul, Complex.sub_re, Complex.sub_im]
  ring_nf

/-- The displacement of a point by an element given in a frame. -/
theorem dist_conj_smul (g A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    dist (toIsometryEquiv (g * A * g⁻¹) x) x = dist (A • g⁻¹ • x) (g⁻¹ • x) := by
  rw [toIsometryEquiv_apply, mul_smul, mul_smul, ← dist_smul g⁻¹, inv_smul_smul]

end UpperHalfSpace3

namespace IsUniformizingGroup

/-- A non-trivial element is a dilation or the translation by one in a frame in which all elements
commuting with it are dilations or translations. -/
theorem exists_centraliserFrame (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {a : G} (ha : a ≠ 1) :
    ∃ g : SL(2, ℂ),
      (∃ α : ℂˣ, Complex.normSq α ≠ 1 ∧ a.1 = toIsometryEquiv (g * dilationMatrix α * g⁻¹) ∧
        ∀ b : G, Commute b a → ∃ β : ℂˣ, b.1 = toIsometryEquiv (g * dilationMatrix β * g⁻¹)) ∨
      (a.1 = frameTranslation g 1 ∧
        ∀ b : G, Commute b a → ∃ u : ℂ, b.1 = frameTranslation g u) := by
  obtain ⟨A, hA⟩ := hlift a
  obtain ⟨k, hk⟩ := hG.exists_conj_eq_normalForm (hA ▸ a.2) fun h =>
    ha (Subtype.ext (hA.symm.trans h))
  refine ⟨k⁻¹, ?_⟩
  have back : ∀ (c : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (M : SL(2, ℂ)),
      toIsometryEquiv k * c * (toIsometryEquiv k)⁻¹ = toIsometryEquiv M →
      c = toIsometryEquiv (k⁻¹ * M * k⁻¹⁻¹) := fun c M h => by
    rw [map_mul, map_mul, inv_inv, map_inv, ← h]
    group
  have hcomm : ∀ b : G, Commute b a → ∃ B : SL(2, ℂ),
      toIsometryEquiv k * b.1 * (toIsometryEquiv k)⁻¹ = toIsometryEquiv B ∧
      Commute (toIsometryEquiv B)
        (toIsometryEquiv k * toIsometryEquiv A * (toIsometryEquiv k)⁻¹) := fun b hb => by
    obtain ⟨B, hB⟩ := hlift b
    refine ⟨k * B * k⁻¹, by rw [map_mul, map_mul, map_inv, hB], ?_⟩
    rw [map_mul, map_mul, map_inv, hA, hB]
    exact (Commute.conj_iff (toIsometryEquiv k)).2 (hb.map G.subtype)
  rcases hk with ⟨α, hα, hk⟩ | hk
  · refine .inl ⟨α, hα, back _ _ (hA ▸ hk), fun b hb => ?_⟩
    obtain ⟨B, hB, hc⟩ := hcomm b hb
    obtain ⟨β, rfl⟩ := exists_eq_dilationMatrix_of_commute hα (hk ▸ hc)
    exact ⟨β, back _ _ hB⟩
  · refine .inr ⟨back _ _ (hA ▸ hk), fun b hb => ?_⟩
    obtain ⟨B, hB, hc⟩ := hcomm b hb
    obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute (hk ▸ hc)
    exact ⟨w, back _ _ (hB.trans hw)⟩

/-- In a group of finite covolume all translations in the frame of one are the integer combinations
of two independent ones. -/
theorem exists_translation_lattice (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain G s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    {g : SL(2, ℂ)} {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hmem : frameTranslation g w₀ ∈ G) :
    ∃ v w : ℂ, LinearIndependent ℝ ![v, w] ∧
      (∀ m n : ℤ, frameTranslation g (m * v + n * w) ∈ G) ∧
      ∀ u : ℂ, frameTranslation g u ∈ G → ∃ m n : ℤ, u = m * v + n * w := by
  obtain ⟨w₁, hli, hw₁⟩ := hG.exists_independent_translation hlift hs hsf g hw₀ hmem
  obtain ⟨r, hr, hsep⟩ := hG.exists_pos_of_translation g
  have h0 : frameTranslation g 0 = 1 :=
    mul_eq_left.1 ((frameTranslation_mul g 0 0).trans (by rw [add_zero]))
  let S : AddSubgroup ℂ :=
    { carrier := {u | frameTranslation g u ∈ G}
      zero_mem' := show frameTranslation g 0 ∈ G from h0.symm ▸ G.one_mem
      add_mem' := fun {u u'} hu hu' =>
        show frameTranslation g (u + u') ∈ G from frameTranslation_mul g u u' ▸ G.mul_mem hu hu'
      neg_mem' := fun {u} hu => show frameTranslation g (-u) ∈ G by
        have h1 : frameTranslation g (-u) * frameTranslation g u = 1 := by
          rw [frameTranslation_mul, neg_add_cancel, h0]
        rw [eq_inv_of_mul_eq_one_left h1]
        exact G.inv_mem hu }
  set L := AddSubgroup.toIntSubmodule S
  have hsmall : ∀ u : L, ‖(u : ℂ)‖ < r → u = 0 := fun u hu => by
    have h1 : (⟨_, u.2⟩ : G) = 1 := hsep _ _ hu fun p => by
      simp [inv_smul_frameTranslation]
    have h2 := congrArg (fun δ : G => (g⁻¹ • δ.1 (g • (default : UpperHalfSpace3))).base) h1
    simp [inv_smul_frameTranslation, default] at h2
    exact Subtype.ext (show (u : ℂ) = ((0 : L) : ℂ) by rw [ZeroMemClass.coe_zero]; simp [h2])
  have : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [show ({0} : Set L) = (fun u : L => ‖(u : ℂ)‖) ⁻¹' Iio r from Set.ext fun u =>
      ⟨fun h => by simp [mem_singleton_iff.1 h, hr], fun h => mem_singleton_iff.2 (hsmall u h)⟩]
    exact isOpen_Iio.preimage (continuous_norm.comp continuous_subtype_val)
  have : IsZLattice ℝ L := ⟨top_le_iff.1 (by
    rw [← hli.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [hmem, hw₁])⟩
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L
    ((ZLattice.rank ℝ L).trans Complex.finrank_real_complex)
  refine ⟨b 0, b 1, ?_, fun m n => ?_, fun u hu => ?_⟩
  · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h := Fintype.linearIndependent_iff.1 (b.ofZLatticeBasis ℝ L).linearIndependent ![x, y]
      (by simpa [Fin.sum_univ_two] using hxy)
    exact ⟨h 0, h 1⟩
  · have h : (((m • b 0 + n • b 1 : L)) : ℂ) ∈ S := (m • b 0 + n • b 1).2
    simpa [S, AddSubgroup.mem_mk] using h
  · refine ⟨b.repr ⟨u, hu⟩ 0, b.repr ⟨u, hu⟩ 1, ?_⟩
    have h := b.sum_repr ⟨u, hu⟩
    rw [Fin.sum_univ_two] at h
    simpa [-Module.Basis.sum_repr] using (congrArg Subtype.val h).symm

/-- Up to the group, the points that translations in one frame move little lie in a compact set or
above the height at which the translation by one moves points little. -/
theorem exists_compact_of_translation (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain G s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤)
    {g : SL(2, ℂ)} (hmem : frameTranslation g 1 ∈ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ (c : G) (u : ℂ) (x : UpperHalfSpace3), c ≠ 1 → c.1 = frameTranslation g u →
        dist (c.1 x) x < ε → ∃ δ : G, δ.1 x ∈ K ∨
          (√(2 * (Real.cosh ε - 1)))⁻¹ < (g⁻¹ • δ.1 x).height := by
  set H := (√(2 * (Real.cosh ε - 1)))⁻¹
  have hS : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
  have hH : 0 < H := by positivity
  obtain ⟨v, w, hli, hvw, -⟩ := hG.exists_translation_lattice hlift hs hsf one_ne_zero hmem
  obtain ⟨r, hr, hsep⟩ := hG.exists_pos_of_translation g
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  set box := (fun y : (ℝ × ℝ) × Icc (r * H) (max (r * H) H) =>
    g • (⟨y.1.1 * v + y.1.2 * w, y.2, (mul_pos hr hH).trans_le y.2.2.1⟩ : UpperHalfSpace3)) ''
      ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ)
  refine ⟨box, ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image
    ((continuous_const_smul g).comp (continuous_mk (by fun_prop) (by fun_prop) _)),
    fun c u x hc hcu hd => ?_⟩
  set q := g⁻¹ • x with hq
  have hu : r ≤ ‖u‖ := not_lt.1 fun hlt => hc (hsep c u hlt fun p => by
    simp [hcu, inv_smul_frameTranslation])
  have hlow : r * H < q.height := by
    rw [hcu, frameTranslation, dist_conj_smul, ← hq] at hd
    have h1 : Real.cosh (dist (translationMatrix u • q) q) < Real.cosh ε := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε]; exact hd
    rw [cosh_dist_translationMatrix_smul] at h1
    have h2 : ‖u‖ ^ 2 < (Real.cosh ε - 1) * (2 * q.height ^ 2) :=
      (div_lt_iff₀ (by have := q.height_pos; positivity)).1 (by linarith)
    have h3 : H ^ 2 * (2 * (Real.cosh ε - 1)) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
    have h4 : (r * H) ^ 2 < q.height ^ 2 := by
      have h5 : r ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hr.le hu 2
      calc (r * H) ^ 2 ≤ ‖u‖ ^ 2 * H ^ 2 := by rw [mul_pow]; gcongr
        _ < (Real.cosh ε - 1) * (2 * q.height ^ 2) * H ^ 2 := by gcongr
        _ = q.height ^ 2 * (H ^ 2 * (2 * (Real.cosh ε - 1))) := by ring
        _ = q.height ^ 2 := by rw [h3, mul_one]
    exact lt_of_pow_lt_pow_left₀ 2 q.height_pos.le h4
  rcases lt_or_ge H q.height with hhigh | hhigh
  · exact ⟨1, .inr hhigh⟩
  set m := ⌊B.repr q.base 0⌋
  set n := ⌊B.repr q.base 1⌋
  refine ⟨⟨_, hvw (-m) (-n)⟩, .inl ⟨((Int.fract (B.repr q.base 0), Int.fract (B.repr q.base 1)),
    ⟨q.height, hlow.le, le_max_of_le_right hhigh⟩),
    ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      mem_univ _⟩, MulAction.injective g⁻¹ ?_⟩⟩
  simp only [inv_smul_smul, inv_smul_frameTranslation, ← hq]
  ext1
  · rw [translationMatrix_smul_base]
    conv_rhs => rw [← B.sum_repr q.base]
    simp [Fin.sum_univ_two, B, Complex.real_smul, ← Int.self_sub_floor, m, n]
    ring
  · simp

/-- Up to the group, the points that dilations in one frame move little lie in a compact set. -/
theorem exists_compact_of_dilation (hG : IsUniformizingGroup G X) {g : SL(2, ℂ)} {a : G} {α : ℂˣ}
    (hα : Complex.normSq α ≠ 1) (haα : a.1 = toIsometryEquiv (g * dilationMatrix α * g⁻¹))
    (hcent : ∀ c : G, Commute c a → ∃ β : ℂˣ, c.1 = toIsometryEquiv (g * dilationMatrix β * g⁻¹))
    (ε : ℝ) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ (c : G) (x : UpperHalfSpace3), c ≠ 1 → Commute c a → dist (c.1 x) x < ε →
        ∃ δ : G, δ.1 x ∈ K := by
  wlog hL : 1 < Complex.normSq α generalizing a α
  · have hlt := lt_of_le_of_ne (not_lt.1 hL) hα
    have h1 : 1 < Complex.normSq (α⁻¹ : ℂˣ) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact one_lt_inv_iff₀.2 ⟨Complex.normSq_pos.2 α.ne_zero, hlt⟩
    obtain ⟨K, hK, h⟩ := this (a := a⁻¹) (α := α⁻¹) h1.ne' (by
      rw [Subgroup.coe_inv, haα, ← map_inv]
      congr 1
      rw [show ∀ D : SL(2, ℂ), (g * D * g⁻¹)⁻¹ = g * D⁻¹ * g⁻¹ from fun D => by group]
      exact congrArg (fun D : SL(2, ℂ) => g * D * g⁻¹)
        (map_inv (MonoidHom.mk' dilationMatrix dilationMatrix_mul) α).symm)
      (fun c hc => hcent c (by simpa using hc.inv_right)) h1
    exact ⟨K, hK, fun c x hc hca hd => h c x hc hca.inv_right hd⟩
  set L := Complex.normSq (α : ℂ)
  set o := g • (default : UpperHalfSpace3) with ho
  -- only finitely many elements occur, and each moves little only points near the axis
  set F := {c : G | c ≠ 1 ∧ Commute c a ∧ dist (c.1 o) o ≤ ε}
  have hF : F.Finite := by
    have := hG.properlyDiscontinuous
    exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) (K := {o})
      (L := Metric.closedBall o ε)
      isCompact_singleton (isCompact_closedBall _ _)).subset
      fun c hc => ⟨_, ⟨o, rfl, rfl⟩, Metric.mem_closedBall.2 hc.2.2⟩
  have hcone : ∀ c : G, c ≠ 1 → Commute c a → ∃ R : ℝ, 0 ≤ R ∧ ∀ x, dist (c.1 x) x < ε →
      c ∈ F ∧ Complex.normSq (g⁻¹ • x).base ≤ R * (g⁻¹ • x).height ^ 2 := by
    intro c hc hca
    obtain ⟨β, hβ⟩ := hcent c hca
    set l := Complex.normSq (β : ℂ)
    have hl0 : 0 < l := Complex.normSq_pos.2 β.ne_zero
    have hl : l ≠ 1 := fun h => hc (hG.eq_one_of_smul_eq c o (by
      show c.1 o = o
      rw [hβ, ho, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]
      congr 1
      ext1
      · simp [dilationMatrix_smul_base, default]
      · rw [dilationMatrix_smul_height, show Complex.normSq β = 1 from h, one_mul]))
    have hμ : 0 < Complex.normSq ((β : ℂ) ^ 2 - 1) := Complex.normSq_pos.2 fun h => hl <| by
      have h1 := congrArg Complex.normSq (sub_eq_zero.1 h)
      rw [map_pow, map_one] at h1
      exact (pow_eq_one_iff_of_nonneg hl0.le two_ne_zero).1 h1
    refine ⟨2 * l * (Real.cosh ε - 1) / Complex.normSq ((β : ℂ) ^ 2 - 1),
      div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 (Real.one_le_cosh ε))) hμ.le,
      fun x hd => ?_⟩
    have hε : 0 < ε := dist_nonneg.trans_lt hd
    have hcosh : ∀ y, Real.cosh (dist (c.1 y) y) = 1 +
        (Complex.normSq ((β : ℂ) ^ 2 - 1) * Complex.normSq (g⁻¹ • y).base +
          (l - 1) ^ 2 * (g⁻¹ • y).height ^ 2) / (2 * l * (g⁻¹ • y).height ^ 2) := fun y => by
      rw [hβ, dist_conj_smul, cosh_dist_dilationMatrix_smul]
    have h1 := Real.cosh_lt_cosh.2 (show |dist (c.1 x) x| < |ε| by
      rwa [abs_of_nonneg dist_nonneg, abs_of_pos hε])
    have h2 := hcosh x
    set t := (g⁻¹ • x).height
    have ht : 0 < t := (g⁻¹ • x).height_pos
    have hN := Complex.normSq_nonneg (g⁻¹ • x).base
    refine ⟨⟨hc, hca, ?_⟩, ?_⟩
    · have h3 : Real.cosh (dist (c.1 o) o) ≤ Real.cosh (dist (c.1 x) x) := by
        rw [h2, hcosh o, ho, inv_smul_smul]
        refine add_le_add le_rfl ?_
        rw [div_le_div_iff₀ (by simp [default]; linarith) (by positivity)]
        simp [default]
        nlinarith [mul_nonneg (mul_nonneg hμ.le hN) hl0.le]
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h3
      linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      have h4 : (Complex.normSq ((β : ℂ) ^ 2 - 1) * Complex.normSq (g⁻¹ • x).base +
          (l - 1) ^ 2 * t ^ 2) / (2 * l * t ^ 2) < Real.cosh ε - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h4
      nlinarith [mul_nonneg (sq_nonneg (l - 1)) (sq_nonneg t)]
  choose! R hR hcone using hcone
  set R₀ := ∑ c ∈ hF.toFinset, R c
  set K := (fun y : ℂ × Icc 1 L => g • (⟨y.1, y.2, one_pos.trans_le y.2.2.1⟩ : UpperHalfSpace3)) ''
    (Metric.closedBall 0 (√(R₀ * L ^ 2)) ×ˢ univ)
  refine ⟨K, ((isCompact_closedBall _ _).prod isCompact_univ).image
    ((continuous_const_smul g).comp (continuous_mk (by fun_prop) (by fun_prop) _)),
    fun c x hc hca hd => ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (g⁻¹ • x).height_pos hL
  let D : ℂˣ →* SL(2, ℂ) := MonoidHom.mk' dilationMatrix dilationMatrix_mul
  have hpow : (a ^ (-n)).1 = toIsometryEquiv (g * dilationMatrix (α ^ (-n)) * g⁻¹) := by
    rw [SubgroupClass.coe_zpow, haα, ← map_zpow, conj_zpow, show dilationMatrix α = D α from rfl,
      ← map_zpow D]
    rfl
  set x' := (a ^ (-n)).1 x
  have hd' : dist (c.1 x') x' < ε := by
    rwa [show c.1 x' = (a ^ (-n)).1 (c.1 x) from congrArg (fun e : G => e.1 x)
      (hca.zpow_right (-n)).eq, IsometryEquiv.dist_eq]
  obtain ⟨hcF, hN⟩ := hcone c hc hca x' hd'
  have ht : (g⁻¹ • x').height = L ^ (-n) * (g⁻¹ • x).height := by
    show (g⁻¹ • (a ^ (-n)).1 x).height = _
    rw [hpow, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul,
      dilationMatrix_smul_height, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hLn : 0 < L ^ n := zpow_pos (one_pos.trans hL) n
  have h1 : 1 ≤ (g⁻¹ • x').height := by
    rw [ht, zpow_neg, inv_mul_eq_div, le_div_iff₀ hLn, one_mul]
    exact hn
  have h2 : (g⁻¹ • x').height ≤ L := by
    rw [ht, zpow_neg, inv_mul_eq_div, div_le_iff₀ hLn, ← zpow_one_add₀ (one_pos.trans hL).ne',
      add_comm]
    exact hn'.le
  refine ⟨a ^ (-n), ((g⁻¹ • x').base, ⟨_, h1, h2⟩), ⟨mem_closedBall_zero_iff.2 ?_, mem_univ _⟩,
    smul_inv_smul g x'⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm]
  refine hN.trans (mul_le_mul
    (Finset.single_le_sum (f := R) (fun d hd => ?_) (hF.mem_toFinset.2 hcF))
    (pow_le_pow_left₀ (g⁻¹ • x').height_pos.le h2 2) (sq_nonneg _)
    (Finset.sum_nonneg fun d hd => ?_))
  all_goals exact hR d (hF.mem_toFinset.1 hd).1 (hF.mem_toFinset.1 hd).2.1

/-- A uniformizing group of Poincaré extensions of finite covolume has a cusp cover with finitely
many cusps. -/
theorem exists_cuspCover_of_measure_ne_top (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain G s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤) :
    ∃ κ : Type, Finite κ ∧ Nonempty (CuspCover G κ) := by
  obtain ⟨ε, F, K₀, hε, hFfin, hK₀, hmarg, hne, hinj, hrep, hthick⟩ :=
    hG.exists_finite_classes hlift hs hsf
  have := hFfin.to_subtype
  let κ : Type := {a : F // ∃ g : SL(2, ℂ), a.1.1 = frameTranslation g 1 ∧
    ∀ c : G, Commute c a.1 → ∃ u : ℂ, c.1 = frameTranslation g u}
  have hmem : ∀ i : κ, frameTranslation i.2.choose 1 ∈ G := fun i =>
    i.2.choose_spec.1 ▸ i.1.1.2
  choose v w hli hvw hall using fun i : κ =>
    hG.exists_translation_lattice hlift hs hsf one_ne_zero (hmem i)
  set H := (√(2 * (Real.cosh ε - 1)))⁻¹
  have hS : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
  have hH : 0 < H := by positivity
  have hdisp : ∀ (i : κ) (p : UpperHalfSpace3), H < (i.2.choose⁻¹ • p).height →
      dist (i.1.1.1 p) p < ε := fun i p hp => by
    rw [i.2.choose_spec.1, frameTranslation, dist_conj_smul]
    set q := i.2.choose⁻¹ • p
    have h1 : Real.cosh (dist (translationMatrix 1 • q) q) < Real.cosh ε := by
      rw [cosh_dist_translationMatrix_smul, norm_one, one_pow]
      have h3 : H ^ 2 * (2 * (Real.cosh ε - 1)) = 1 := by
        rw [inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
      have h4 : H ^ 2 < q.height ^ 2 := pow_lt_pow_left₀ hp hH.le two_ne_zero
      have h5 : 1 / (2 * q.height ^ 2) < Real.cosh ε - 1 := by
        rw [div_lt_iff₀ (by nlinarith)]
        nlinarith
      linarith
    rwa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h1
  have hcore : ∀ a : F, ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ (c : G) (x : UpperHalfSpace3), c ≠ 1 → Commute c a → dist (c.1 x) x < ε →
        ∃ δ : G, δ.1 x ∈ K ∨ ∃ i : κ, H < (i.2.choose⁻¹ • δ.1 x).height := by
    intro a
    obtain ⟨g, hg⟩ := hG.exists_centraliserFrame hlift (hne _ a.2)
    rcases hg with ⟨α, hα, haα, hcent⟩ | hpar
    · obtain ⟨K, hK, h⟩ := hG.exists_compact_of_dilation hα haα hcent ε
      exact ⟨K, hK, fun c x hc hca hd => (h c x hc hca hd).imp fun _ => Or.inl⟩
    · let i : κ := ⟨a, g, hpar⟩
      obtain ⟨K, hK, h⟩ := hG.exists_compact_of_translation hlift hs hsf (hmem i) hε
      refine ⟨K, hK, fun c x hc hca hd => ?_⟩
      obtain ⟨u, hu⟩ := i.2.choose_spec.2 c hca
      obtain ⟨δ, hδ | hδ⟩ := h c u x hc hu hd
      exacts [⟨δ, .inl hδ⟩, ⟨δ, .inr ⟨i, hδ⟩⟩]
  choose K hK hcore using hcore
  refine ⟨κ, Subtype.finite, ⟨{
    frame := fun i => i.2.choose
    height := fun _ => H
    first := v
    second := w
    core := (⋃ a, K a) ∪ K₀
    height_pos := fun _ => hH
    linearIndependent := hli
    translation_mem := hvw
    eq_of_mem := ?_
    isCompact_core := (isCompact_iUnion hK).union hK₀
    exists_smul_mem := ?_ }⟩⟩
  · intro i k γ p hi hk
    have h1 : dist ((γ * i.1.1 * γ⁻¹).1 (γ.1 p)) (γ.1 p) < ε := by
      show dist (γ.1 (i.1.1.1 (γ.1⁻¹ (γ.1 p)))) (γ.1 p) < ε
      rw [IsometryEquiv.inv_apply_self, IsometryEquiv.dist_eq]
      exact hdisp i p hi
    have hc : Commute (γ * i.1.1 * γ⁻¹) k.1.1 := hmarg _ _ _ h1 (hdisp k (γ.1 p) hk)
    obtain rfl : i = k := Subtype.ext (Subtype.ext (hinj _ i.1.2 _ k.1.2 γ hc))
    refine ⟨rfl, ?_⟩
    obtain ⟨u, hu⟩ := i.2.choose_spec.2 γ (hG.commute_of_commute_conj hlift hc.symm).symm
    obtain ⟨m, n, rfl⟩ := hall i u (hu ▸ γ.2)
    exact ⟨m, n, hu⟩
  · intro p
    by_cases hp : ∀ a : G, a ≠ 1 → ε ≤ dist (a.1 p) p
    · obtain ⟨δ, hδ⟩ := hthick p hp
      exact ⟨δ, .inl (.inr hδ)⟩
    push Not at hp
    obtain ⟨c, hc, hd⟩ := hp
    obtain ⟨b, hb, γ, hγ⟩ := hrep p c hc hd
    have h1 : dist ((γ * c * γ⁻¹).1 (γ.1 p)) (γ.1 p) < ε := by
      show dist (γ.1 (c.1 (γ.1⁻¹ (γ.1 p)))) (γ.1 p) < ε
      rwa [IsometryEquiv.inv_apply_self, IsometryEquiv.dist_eq]
    obtain ⟨δ, hδ | hδ⟩ := hcore ⟨b, hb⟩ _ _ (fun h => hc (conj_eq_one_iff.1 h)) hγ h1
    · exact ⟨δ * γ, .inl (.inl (mem_iUnion.2 ⟨_, hδ⟩))⟩
    · exact ⟨δ * γ, .inr hδ⟩

end IsUniformizingGroup

end Canon

end
