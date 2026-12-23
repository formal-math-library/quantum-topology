import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedCusps

/-!
# The group of a structure with one filled end

When the only end of a completed structure has a coprime pair as coefficient, the kernel of the
holonomy is generated normally by the slope, the holonomy group is cocompact, and its elements
commuting with the meridian are those of the lattice of the end: they keep the axis, the points
which the meridian moves least.

## Main results

* `Canon.DeformedEnd.IsDevelopedEnds.ker_holonomy_eq_normalClosure`
* `Canon.DeformedEnd.IsDevelopedEnds.compactSpace_quotient_range`
* `Canon.DeformedEnd.IsDevelopedEnds.exists_lattice_of_commute`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- A bent translation is trivial only at full turns. -/
theorem exp_eq_one_of_bendIso_eq_one {c n : ℂ} (h : bendIso c n = 1) :
    Complex.exp (c * n) = 1 := by
  have hb := (bendIso_apply c n ⟨0, 1, one_pos⟩).1
  rw [h, mul_zero, zero_add] at hb
  change (0 : ℂ) = _ at hb
  have := mul_bendBase c n
  rw [← hb, mul_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- The distance by which a bent translation moves a point grows with the ratio of the point. -/
theorem cosh_dist_bendIso {c : ℂ} (hc : c ≠ 0) (n : ℂ) (p : UpperHalfSpace3) :
    Real.cosh (dist p (bendIso c n p)) =
      1 + (‖Complex.exp (c * n) - 1‖ ^ 2 / ‖c‖ ^ 2 * ratio c p ^ 2 +
        (Real.exp (c * n).re - 1) ^ 2) / (2 * Real.exp (c * n).re) := by
  have hbase : (bendIso c n p).base - p.base =
      (Complex.exp (c * n) - 1) * (c * p.base + 1) / c := by
    rw [eq_div_iff hc, (bendIso_apply c n p).1]
    linear_combination mul_bendBase c n
  have hD : (p.base.re - (bendIso c n p).base.re) ^ 2 +
      (p.base.im - (bendIso c n p).base.im) ^ 2 = ‖(bendIso c n p).base - p.base‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hp := p.height_pos
  rw [cosh_dist, sq_dist_toEuclidean, hD, hbase, (bendIso_apply c n p).2, norm_div, norm_mul,
    ratio, add_right_inj]
  field_simp [Real.exp_ne_zero, norm_ne_zero_iff.2 hc]
  ring

namespace IsDevelopedEnds

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g k : ι → SL(2, ℂ)}
  {h H : ι → ℝ} {m l : ι → Γ} {τ T u : ι → ℂ} {D : HyperbolicDevelopingPair Γ}
  (hD : IsCuspData Γ g h m l τ) (hE : IsDevelopedEnds g τ H D k T u)

include hD

/-- The two generators of a lattice commute. -/
theorem commute_lattice (i : ι) : Commute (m i) (l i) := by
  have h₁ := latticeElement_mul hD i (1, 0) (0, 1)
  have h₂ := latticeElement_mul hD i (0, 1) (1, 0)
  rw [add_comm] at h₂
  show m i * l i = l i * m i
  simpa [latticeElement] using h₁.trans h₂.symm

include hE

/-- The slope of a filled end has trivial holonomy. -/
theorem holonomy_slope_eq_one {i : ι} {p q : ℤ}
    (hpq : u i * ((p : ℂ) + q * T i) = 2 * Real.pi * Complex.I) :
    D.holonomy (m i ^ p * l i ^ q) = 1 := by
  have hu : u i ≠ 0 := fun h0 => by simp [h0, Real.pi_ne_zero] at hpq
  show D.holonomy (latticeElement m l i (p, q)) = 1
  rw [holonomy_latticeElement hD hE, endHolonomy,
    bendIso_eq_one hu (by rw [hpq, Complex.exp_two_pi_mul_I]), mul_one, mul_inv_cancel]

/-- With one end, filled along a slope, the slope generates the kernel of the holonomy
normally. -/
theorem ker_holonomy_eq_normalClosure [Subsingleton ι] {i : ι} {p q : ℤ}
    (hpq : u i * ((p : ℂ) + q * T i) = 2 * Real.pi * Complex.I) :
    D.holonomy.ker = Subgroup.normalClosure {m i ^ p * l i ^ q} := by
  have hu : u i ≠ 0 := fun h0 => by simp [h0, Real.pi_ne_zero] at hpq
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (holonomy_slope_eq_one hD hE hpq)))
  rw [ker_holonomy_eq_endKernel hD hE]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨hγ, j, ⟨a, b⟩, rfl⟩
  obtain rfl := Subsingleton.elim j i
  rw [holonomy_latticeElement hD hE, endHolonomy, conj_eq_one_iff] at hγ
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (exp_eq_one_of_bendIso_eq_one hγ)
  simp only at hn
  have hab : (a : ℂ) + b * T j = n * ((p : ℂ) + q * T j) :=
    mul_left_cancel₀ hu (by rw [hn, ← hpq]; ring)
  have hb : (b : ℝ) = n * q := by
    have := congrArg Complex.im hab
    simp at this
    exact mul_right_cancel₀ (hE.modulus_im_ne_zero j) (by linear_combination this)
  have ha : (a : ℝ) = n * p := by
    have := congrArg Complex.re hab
    simp at this
    linear_combination this - (T j).re * hb
  have ha' : a = p * n := by rw [mul_comm]; exact_mod_cast ha
  have hb' : b = q * n := by rw [mul_comm]; exact_mod_cast hb
  show latticeElement m l j (a, b) ∈ _
  rw [latticeElement, ha', hb', zpow_mul, zpow_mul,
    ← ((commute_lattice hD j).zpow_zpow p q).mul_zpow]
  exact zpow_mem (Subgroup.subset_normalClosure (Set.mem_singleton _)) n

/-- With all ends filled the holonomy group is cocompact. -/
theorem compactSpace_quotient_range [Finite ι] (hu : ∀ i, u i ≠ 0) :
    CompactSpace (MulAction.orbitRel.Quotient D.holonomy.range UpperHalfSpace3) := by
  obtain ⟨C⟩ := nonempty_cuspCover hD hE
  refine ⟨?_⟩
  convert C.isCompact_core.image (continuous_quotient_mk'
    (s := MulAction.orbitRel D.holonomy.range UpperHalfSpace3)) using 1
  refine (eq_univ_of_forall fun x => ?_).symm
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨γ, hγ | ⟨i, -⟩⟩ := C.exists_smul_mem p
  · exact ⟨_, hγ, Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)⟩
  · exact absurd i.2 (hu i.1)

/-- An element that commutes with the meridian of a filled end, where the meridian moves, keeps
the axis and so has the holonomy of the lattice of that end. -/
theorem exists_lattice_of_commute [Finite ι] {i : ι} (hu : u i ≠ 0)
    (hm : D.holonomy (m i) ≠ 1) {δ : Γ} (hc : Commute (D.holonomy δ) (D.holonomy (m i))) :
    ∃ x : ℤ × ℤ, D.holonomy δ = D.holonomy (latticeElement m l i x) := by
  have hf : D.holonomy (m i) = endHolonomy k u i 1 := by
    simpa [latticeElement] using holonomy_latticeElement hD hE i (1, 0)
  have hne : Complex.exp (u i * 1) ≠ 1 := fun e => hm (by
    rw [hf, endHolonomy, bendIso_eq_one hu e, mul_one, mul_inv_cancel])
  set w := axisPoint k u i 0
  have hw : w ∈ endCore k u i := endCore_eq_range hu ▸ ⟨0, rfl⟩
  have hdist : dist (D.holonomy δ w) (D.holonomy (m i) (D.holonomy δ w)) =
      dist w (D.holonomy (m i) w) := by
    rw [← IsometryEquiv.mul_apply, ← hc.eq, IsometryEquiv.mul_apply]
    exact (D.holonomy δ).isometry.dist_eq _ _
  simp only [hf, endHolonomy_apply] at hdist
  rw [← dist_smul (k i)⁻¹, inv_smul_smul,
    ← dist_smul (k i)⁻¹ w, inv_smul_smul] at hdist
  have hcosh := congrArg Real.cosh hdist
  rw [cosh_dist_bendIso hu, cosh_dist_bendIso hu,
    ratio_of_mem_core (show (k i)⁻¹ • w ∈ core (u i) from hw)] at hcosh
  have hA : 0 < ‖Complex.exp (u i * 1) - 1‖ ^ 2 / ‖u i‖ ^ 2 := by
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h2 := norm_pos_iff.2 hu
    positivity
  have hzero : ratio (u i) ((k i)⁻¹ • D.holonomy δ w) = 0 := by
    rw [add_right_inj, div_left_inj' (by positivity), add_left_inj, zero_pow two_ne_zero,
      mul_zero, mul_eq_zero] at hcosh
    exact sq_eq_zero_iff.1 (hcosh.resolve_left hA.ne')
  have hcore : D.holonomy δ w ∈ endCore k u i := by
    rw [ratio, div_eq_zero_iff, norm_eq_zero] at hzero
    exact hzero.resolve_right ((k i)⁻¹ • D.holonomy δ w).height_pos.ne'
  obtain ⟨-, x, hx⟩ := eq_of_endCore hD hE hw (δ := δ)
    (endCore_subset_endTube i _ hcore)
  exact ⟨x, hx.trans (holonomy_latticeElement hD hE i x).symm⟩

end IsDevelopedEnds

end Canon.DeformedEnd

end
