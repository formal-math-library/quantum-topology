/-
Short elements with uncrossed axes have bounded periods.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ClosedCase.Normalise
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Growth
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.PeriodBound

/-!
# The closed case

A group `K` acts freely, properly and coboundedly on hyperbolic space and its subgroup `S` properly
on the plane, and `B` is a finitely generated subgroup of infinite index in `S` for which lines
with uncrossed translates have segments near the orbit.  An element of `B` with uncrossed axis is
a bounded power of a root.  With a point far from the orbit of `B` at infinity, take the conjugate
of the root whose axis reaches highest: the vertical line at its image of infinity is uncrossed and
gives a segment near the orbit from the base point to its image under this conjugate.  So the
period of an element that moves some point a bounded amount is bounded.

## Main results

* `LowDimensionalTopology.Lerf.exists_far_of_index_eq_zero`: points far from the orbit.
* `LowDimensionalTopology.Lerf.exists_period_le_of_uncrossed`: the bound on periods.
-/

open Set Matrix Metric.FourPoint Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- An orbit of a subgroup of infinite index has points far from it, for a proper action. -/
theorem exists_far_of_index_eq_zero {S Y : Type*} [Group S] [PseudoMetricSpace Y]
    (ρ : S →* (Y ≃ᵢ Y)) {p : Y} (hfin : ∀ r : ℝ, {s : S | dist p (ρ s p) ≤ r}.Finite)
    {B : Subgroup S} (hidx : B.index = 0) (R : ℝ) : ∃ z, ∀ b ∈ B, R < dist z (ρ b p) := by
  by_contra h
  push Not at h
  have hfinite : Finite (S ⧸ B) := by
    have := (hfin R).to_subtype
    refine Finite.of_surjective
      (fun f : {s : S | dist p (ρ s p) ≤ R} => ((f.1⁻¹ : S) : S ⧸ B)) ?_
    intro c
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨b, hb, hd⟩ := h (ρ s⁻¹ p)
    refine ⟨⟨b⁻¹ * s⁻¹, ?_⟩, QuotientGroup.eq.2 ?_⟩
    · show dist p _ ≤ R
      rw [map_mul, IsometryEquiv.mul_apply, ← (ρ b).dist_eq, map_inv (f := ρ) b,
        IsometryEquiv.apply_inv_self, dist_comm]
      exact hd
    · simpa using B.inv_mem hb
  exact Subgroup.index_ne_zero_of_finite hidx

variable {B : Subgroup SL(2, ℝ)} {M : ℝ} {g : SL(2, ℝ)}

/-- The element `g` takes the vertical line over `g⁻¹ ∞` to the one over `g ∞`, turned over. -/
theorem smul_verticalLine (hc : g 1 0 ≠ 0) (t : ℝ) :
    g • verticalLine (-(g 1 1) / g 1 0) t =
      verticalLine (g 0 0 / g 1 0) (-t - Real.log (g 1 0 ^ 2)) := by
  obtain ⟨hre, him⟩ := re_im_smul g (verticalLine (-(g 1 1) / g 1 0) t)
  rw [re_verticalLine, im_verticalLine] at hre him
  have h0 : g 1 0 * (-(g 1 1) / g 1 0) + g 1 1 = 0 := by field_simp; ring
  rw [h0] at hre him
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_re, hre, re_verticalLine]
    have := Real.exp_ne_zero t
    field_simp
    ring
  · rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, him, im_verticalLine, Real.exp_sub,
      Real.exp_neg, Real.exp_log (pow_two_pos_of_ne_zero hc)]
    have := Real.exp_ne_zero t
    field_simp
    ring

/-- A point of a vertical line near the bounded orbit is not high. -/
theorem height_le_of_near (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    (hM0 : 0 ≤ M) {x : SL(2, ℝ)} (hx : x ∈ B) {u t R : ℝ}
    (h : dist (verticalLine u t) (x • UpperHalfPlane.I) ≤ R) : t ≤ Real.log (M + 1) + R := by
  have h1 := (UpperHalfPlane.dist_log_im_le _ _).trans h
  rw [im_verticalLine, Real.log_exp, Real.dist_eq] at h1
  have h2 : (x • UpperHalfPlane.I).im ≤ M + 1 := by
    have h3 := hM x hx
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h3
    nlinarith [mul_self_nonneg (x • UpperHalfPlane.I).re]
  linarith [Real.log_le_log (UpperHalfPlane.im_pos _) h2, le_abs_self
    (t - Real.log (x • UpperHalfPlane.I).im)]

/-- A point of the orbit near a point above height one of a vertical line is near `i`. -/
theorem dist_I_le_of_near (hM : ∀ x ∈ B, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2)
    (hM0 : 0 ≤ M) {x : SL(2, ℝ)} (hx : x ∈ B) {u t U D : ℝ} (hu : |u| ≤ U) (ht : 0 ≤ t)
    (h : dist (verticalLine u t) (x • UpperHalfPlane.I) ≤ D) :
    dist (x • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * D + Real.log (M + 1) + U := by
  have h1 := height_le_of_near hM hM0 hx h
  have h2 := dist_triangle4 (x • UpperHalfPlane.I) (verticalLine u t) (verticalLine u 0)
    UpperHalfPlane.I
  rw [dist_verticalLine, sub_zero, abs_of_nonneg ht] at h2
  linarith [dist_verticalLine_zero_I u, dist_comm (x • UpperHalfPlane.I) (verticalLine u t)]

/-- Ranges and meetings transfer along a bijection. -/
theorem Crosses.comp_equiv {X Y : Type*} {γ γ' : ℝ → X} (e : X ≃ Y) (h : Crosses γ γ') :
    Crosses (fun t => e (γ t)) fun t => e (γ' t) := by
  refine ⟨fun h' => h.1 (e.injective.image_injective ?_), ?_⟩
  · rwa [← range_comp, ← range_comp]
  · obtain ⟨-, ⟨_, ⟨u, rfl⟩, v, hv⟩⟩ := h
    exact ⟨e (γ u), ⟨u, rfl⟩, v, congrArg e hv⟩

variable {K : Type*} [Group K] (φ : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D_X : ℝ} {S : Subgroup K} (ρ : S →* (ℍ ≃ᵢ ℍ)) {p : ℍ}

/-- **The closed case.**  The periods of the elements with uncrossed axes that move some point a
bounded amount are bounded. -/
theorem exists_period_le_of_uncrossed (hDX : ∀ x, ∃ g, dist x (φ g o) ≤ D_X)
    (hfinX : ∀ r : ℝ, {g | dist o (φ g o) ≤ r}.Finite) (hfreeX : ∀ g x, φ g x = x → g = 1)
    (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z : ℍ, ρ s z = M • z)
    (hax : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ)
    (hfin : ∀ r : ℝ, {s | dist p (ρ s p) ≤ r}.Finite) {B : Subgroup S} (hB : B.FG)
    (hidx : B.index = 0)
    (harc : ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → ∃ D' : ℝ,
      ∀ γ : ℝ → ℍ, (∀ s t, dist (γ s) (γ t) = |s - t|) →
      (∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) →
      (∃ M : ℝ, ∀ t, (∃ b ∈ B, dist (γ t) (ρ b p) ≤ R) → |t| ≤ M) →
      ∀ t₀ t₁, t₀ ≤ t₁ → (∃ b ∈ B, dist (γ t₀) (ρ b p) ≤ R) →
        (∃ b ∈ B, dist (γ t₁) (ρ b p) ≤ R) →
        ∃ τ₀ τ₁ : ℝ, τ₀ ≤ t₀ ∧ t₁ ≤ τ₁ ∧ ∃ b₀ ∈ B, ∃ b₁ ∈ B, dist (ρ b₀ p) (γ τ₀) ≤ D' ∧
          dist (ρ b₁ p) (γ τ₁) ≤ D' ∧ ∀ f : ℝ → UpperHalfSpace, f 0 = φ b₀ o →
            f (dist (φ b₀ o) (φ b₁ o)) = φ b₁ o →
            (∀ s ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)),
              dist (f s) (f t) = |s - t|) →
            ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D')
    (T₀ : ℝ) : ∃ L : ℝ, ∀ b ∈ B, ∀ γ ℓ, IsAxis (ρ b) γ ℓ →
      (∀ b' ∈ B, ¬Crosses γ fun t => ρ b' (γ t)) → (∃ q, dist q (φ b q) ≤ T₀) → ℓ ≤ L := by
  classical
  -- the frame at infinity
  obtain ⟨R₀, hR₀⟩ := exists_dist_orbit_le_of_between ρ hSL hax p hfin hB
  obtain ⟨z, hz⟩ := exists_far_of_index_eq_zero ρ hfin hidx (R₀ + 1)
  obtain ⟨P, M, hM0, hPI, hPO⟩ := exists_frame_bounded (O := (fun b => ρ b p) '' B) (p := p)
    (R := R₀)
    (by
      rintro _ ⟨b, hb, rfl⟩ x hx
      obtain ⟨c, hc, hd⟩ := hR₀ 1 B.one_mem b hb x (by simpa using hx)
      exact ⟨_, ⟨c, hc, rfl⟩, hd⟩)
    ⟨z, by rintro _ ⟨c, hc, rfl⟩; exact hz c hc⟩
  have hlift : ∀ s : S, ∃ x : SL(2, ℝ), ∀ w, ρ s (P • w) = P • x • w := fun s => by
    obtain ⟨A, hA⟩ := hSL s
    exact ⟨P⁻¹ * A * P, fun w => by rw [hA, ← mul_smul, ← mul_smul]; congr 1; group⟩
  choose lift hlift using hlift
  let C : Subgroup SL(2, ℝ) :=
    { carrier := {x | ∃ s ∈ B, ∀ w, ρ s (P • w) = P • x • w}
      mul_mem' := by
        rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
        exact ⟨s * s', B.mul_mem hs hs', fun w => by
          rw [map_mul, IsometryEquiv.mul_apply, h', h, mul_smul]⟩
      one_mem' := ⟨1, B.one_mem, fun w => by simp⟩
      inv_mem' := by
        rintro x ⟨s, hs, h⟩
        refine ⟨s⁻¹, B.inv_mem hs, fun w => (ρ s).injective ?_⟩
        rw [h, map_inv, IsometryEquiv.apply_inv_self, smul_inv_smul] }
  -- lifts are unique up to sign and elements are determined by lifts
  have huniq : ∀ {s : S} {x : SL(2, ℝ)}, (∀ w, ρ s (P • w) = P • x • w) →
      x = lift s ∨ x = -lift s := fun {s x} h => by
    have h1 : ∀ w : ℍ, ((lift s)⁻¹ * x) • w = w := fun w => by
      rw [mul_smul, inv_smul_eq_iff]
      exact MulAction.injective P ((h w).symm.trans (hlift s w))
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq h1 with h2 | h2
    · exact Or.inl (inv_mul_eq_one.1 h2).symm
    · exact Or.inr (by rw [show x = lift s * ((lift s)⁻¹ * x) by group, h2, mul_neg_one])
  have hinj : ∀ {s s' : S}, (∀ w, ρ s w = ρ s' w) → s = s' := fun {s s'} h => by
    by_contra hne
    obtain ⟨γ, ℓ, hγ⟩ := hax (s⁻¹ * s') fun h' => hne (inv_mul_eq_one.1 h')
    have h1 := hγ.apply_eq 0
    rw [map_mul, IsometryEquiv.mul_apply, ← h, map_inv, IsometryEquiv.inv_apply_self,
      zero_add] at h1
    have h2 := hγ.dist_eq 0 ℓ
    rw [← h1, dist_self, zero_sub, abs_neg, abs_of_pos hγ.pos] at h2
    exact hγ.pos.ne h2
  have hnegI : ∀ (x : SL(2, ℝ)) (w : ℍ), (-x) • w = x • w := fun x w => by
    rw [← neg_one_mul, mul_smul, Teichmuller.neg_one_smul_eq]
  have htrace : ∀ x ∈ C, x = 1 ∨ x = -1 ∨ 2 < |(x : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rintro x ⟨s, hs, h⟩
    rcases eq_or_ne s 1 with rfl | hne
    · exact (eq_one_or_eq_neg_one_of_forall_smul_eq fun w =>
        MulAction.injective P (by simpa using (h w).symm)).imp_right Or.inl
    · obtain ⟨γ, ℓ, hγ⟩ := hax s hne
      have h1 := two_lt_abs_trace_of_isAxis hγ (M := P * x * P⁻¹) fun w => by
        rw [mul_smul, mul_smul, ← h, smul_inv_smul]
      refine Or.inr (Or.inr ?_)
      rwa [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, show P⁻¹ * (P * x) = x by group] at h1
  have hfinC : ∀ (w : ℍ) (r : ℝ), {x : SL(2, ℝ) | x ∈ C ∧ dist (x • w) w ≤ r}.Finite := by
    intro w r
    refine ((hfin (r + 2 * dist p (P • w))).biUnion
      fun s _ => (toFinite {lift s, -lift s})).subset ?_
    rintro x ⟨⟨s, hs, h⟩, hd⟩
    refine mem_biUnion (show dist p (ρ s p) ≤ _ from ?_) (huniq h)
    have e : dist (ρ s (P • w)) (P • w) ≤ r := by rwa [h, dist_smul]
    linarith [dist_triangle4 p (P • w) (ρ s (P • w)) (ρ s p), (ρ s).dist_eq (P • w) p,
      dist_comm (P • w) p, dist_comm (ρ s (P • w)) (P • w)]
  have hMC : ∀ x ∈ C, Complex.normSq ((x • UpperHalfPlane.I : ℍ) : ℂ) ≤ M ^ 2 := by
    rintro x ⟨s, hs, h⟩
    have h1 := hPO _ ⟨s, hs, rfl⟩
    dsimp only at h1
    rwa [← hPI, h, inv_smul_smul] at h1
  have hne : ∀ x ∈ C, x = 1 ∨ x = -1 ∨ x 1 0 ≠ 0 := fun x hx => by
    refine (htrace x hx).imp_right fun h => h.imp_right fun h => ?_
    obtain ⟨Q, l, hl, hQ⟩ := exists_diagonal_frame h
    exact (abs_fixed_le hMC hM0 hx hl hQ).1
  -- the constants
  obtain ⟨ε, hε, hgrow⟩ := exists_forall_mul_le_dist_pow φ hDX hfinX hfreeX
  have hsq : ∀ s : S, s ≠ 1 → (s : K) ^ 2 ≠ 1 := fun s hs h => by
    obtain ⟨γ, ℓ, hγ⟩ := hax s hs
    have h3 := hγ.pow_apply 2 0
    rw [← map_pow, show s ^ 2 = 1 from Subtype.ext (by simpa using h), map_one,
      IsometryEquiv.coe_one, id_eq] at h3
    have h4 := hγ.dist_eq 0 (0 + (2 : ℕ) * ℓ)
    rw [← h3, dist_self] at h4
    push_cast at h4
    simp [hγ.pos.ne'] at h4
  obtain ⟨N, hN⟩ := exists_nat_ge (T₀ / ε)
  rw [div_le_iff₀ hε] at hN
  obtain ⟨R₁, hR₁⟩ := harc
  obtain ⟨D', hD'⟩ := hR₁ (max R₁ (2 * M)) (le_max_left _ _)
  obtain ⟨C', hC'⟩ := ((hfin (2 * D' + Real.log (M + 1) + 2 * M)).image
    fun s : S => dist o (φ s o)).bddAbove
  have hfinS : ∀ r : ℝ, {s : S | dist o ((φ.comp S.subtype) s o) ≤ r}.Finite := fun r =>
    (hfinX r).preimage Subtype.val_injective.injOn
  obtain ⟨L, hL⟩ := exists_period_bound (φ.comp S.subtype) o
    (S := (⊤ : Subgroup S)) (ρ.comp (⊤ : Subgroup S).subtype) (B.comap (⊤ : Subgroup S).subtype)
    Hyperbolic.dist_add_dist_le_max (by norm_num)
    (fun a b => (exists_segment a b).imp fun f hf => ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    hfinS ⟨ε, hε, fun s hs m q => by simpa using hgrow (s : K) (hsq s hs) m q⟩
    p T₀ (D' + 2 * C' + 6)
  refine ⟨max (2 * N * Real.log 2) L, fun b hb γ ℓ hγ hnc hq => ?_⟩
  obtain ⟨q, hq⟩ := hq
  have hb1 : b ≠ 1 := by
    rintro rfl
    have h2 := hγ.dist_eq 0 ℓ
    rw [show γ ℓ = γ 0 by simpa using (hγ.apply_eq 0).symm, dist_self, zero_sub, abs_neg,
      abs_of_pos hγ.pos] at h2
    exact hγ.pos.ne h2
  have hxC : lift b ∈ C := ⟨b, hb, hlift b⟩
  have hx1 : lift b ≠ 1 := fun h => hb1 (hinj fun w => by
    rw [← smul_inv_smul P w, hlift, h]; simp)
  have hx2 : lift b ≠ -1 := fun h => hb1 (hinj fun w => by
    rw [← smul_inv_smul P w, hlift, h, hnegI, one_smul]; simp)
  obtain ⟨Q, l, hl, hQ⟩ :=
    exists_diagonal_frame (((htrace _ hxC).resolve_left hx1).resolve_left hx2)
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl; linarith
  -- the axis in the frame
  have hη : IsAxis (ρ b) (fun t => P • Q • UpperHalfPlane.imAxis t) (2 * Real.log |l|) := by
    refine ⟨fun s t => by rw [dist_smul, dist_smul, UpperHalfPlane.isometry_imAxis.dist_eq,
      Real.dist_eq], mul_pos two_pos (Real.log_pos hl), fun t => ?_⟩
    rw [hlift, ← smul_imAxis_of_diagonal hl0 hQ, ← mul_smul Q, ← mul_smul (lift b)]
    congr 2
    group
  have hrange : range γ = range fun t => P • Q • UpperHalfPlane.imAxis t :=
    hγ.range_eq_range hη
  have hℓ : ℓ = 2 * Real.log |l| := by
    obtain ⟨v, hv⟩ : γ 0 ∈ range fun t => P • Q • UpperHalfPlane.imAxis t :=
      hrange.le ⟨0, rfl⟩
    have h1 := hγ.dist_eq 0 ℓ
    rw [show γ ℓ = ρ b (γ 0) by rw [hγ.apply_eq, zero_add], ← hv, hη.apply_eq, hη.dist_eq,
      sub_add_cancel_left, abs_neg, abs_of_pos hη.pos, zero_sub, abs_neg, abs_of_pos hγ.pos] at h1
    exact h1.symm
  -- the root
  obtain ⟨g₀, hg₀, a, ha, hag, hprim, n, hn, hla, hgn⟩ :=
    exists_primitive_diagonal hfinC hxC hl hQ
  obtain ⟨s₀, hs₀, hs₀g⟩ := id hg₀
  have hpow : ∀ m : ℕ, ∀ w, ρ (s₀ ^ m) (P • w) = P • (g₀ ^ m) • w := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => intro w; rw [pow_succ, map_mul, IsometryEquiv.mul_apply, hs₀g, ih, pow_succ,
        mul_smul]
  have hs₀b : s₀ ^ n = b := hinj fun w => by
    rw [← smul_inv_smul P w, hpow, hlift]
    rcases hgn with h | h <;> rw [h]
    rw [hnegI]
  have hnN : n ≤ N := by
    have h1 : s₀ ≠ 1 := fun h => hb1 (by rw [← hs₀b, h, one_pow])
    have h2 := hgrow _ (hsq s₀ h1) n q
    rw [← Subgroup.coe_pow, hs₀b] at h2
    have h3 : ε * n ≤ ε * N := by linarith
    exact_mod_cast le_of_mul_le_mul_left h3 hε
  have hℓn : ℓ = 2 * n * Real.log |a| := by rw [hℓ, hla, Real.log_pow]; ring
  rcases le_or_gt |a| 2 with ha2 | ha2
  · refine le_trans ?_ (le_max_left _ _)
    rw [hℓn]
    exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hnN)
      (Real.log_le_log (by linarith) ha2) (Real.log_nonneg ha.le) (by positivity)
  refine le_trans ?_ (le_max_right _ _)
  -- the highest conjugate
  obtain ⟨c, hc, hcmin⟩ := exists_least_conjugate hMC (hfinC UpperHalfPlane.I) hg₀
  obtain ⟨bc, hbc, hbcg⟩ := id hc
  obtain ⟨g, hg⟩ : ∃ g, g = c * g₀ * c⁻¹ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = bc * s₀ * bc⁻¹ := ⟨_, rfl⟩
  have hgC : g ∈ C := hg ▸ C.mul_mem (C.mul_mem hc hg₀) (C.inv_mem hc)
  have hsB : s ∈ B := hs ▸ B.mul_mem (B.mul_mem hbc hs₀) (B.inv_mem hbc)
  have hsg : ∀ w, ρ s (P • w) = P • g • w := fun w => by
    have hci : ρ bc⁻¹ (P • w) = P • c⁻¹ • w := (ρ bc).injective (by
      rw [map_inv, IsometryEquiv.apply_inv_self, hbcg, smul_inv_smul])
    rw [hs, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hci, hs₀g, hbcg,
      hg, mul_smul, mul_smul]
  have hD : (((c * Q)⁻¹ * g * (c * Q) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a, 0; 0, a⁻¹] := by
    rwa [show (c * Q)⁻¹ * g * (c * Q) = Q⁻¹ * g₀ * Q by rw [hg]; group]
  obtain ⟨hg0, hg2⟩ := abs_fixed_le hMC hM0 hgC ha hD
  obtain ⟨hu₁, hu₂⟩ := hg2 ha2.le
  have hfour : ∀ x ∈ C, 0 ≤ x 1 0 * (x * g : SL(2, ℝ)) 1 0 *
      ((g⁻¹ * x : SL(2, ℝ)) 1 0 * (g⁻¹ * x * g : SL(2, ℝ)) 1 0) := by
    intro x hx
    refine lowerLeft_mul_nonneg htrace hgC ha hD hg0 (fun y hy => ?_) (fun y hy p q r t hy' => ?_)
      (fun y hy e he => ?_) hx
    · rw [show y * g * y⁻¹ = y * c * g₀ * (y * c)⁻¹ by rw [hg]; group, hg]
      exact hcmin _ (C.mul_mem hy hc)
    · obtain ⟨b', hb', h'⟩ := C.mul_mem (C.mul_mem (C.inv_mem hc) hy) hc
      refine entries_mul_nonneg_of_not_crosses (γ := fun t => P⁻¹ • γ t) (Q := Q)
        (x := c⁻¹ * y * c) ?_ (fun _ => rfl) (fun hcr => hnc b' hb' ?_) (by
          rwa [show Q⁻¹ * (c⁻¹ * y * c) * Q = (c * Q)⁻¹ * y * (c * Q) by group])
      · rw [show (fun t => P⁻¹ • γ t) = (P⁻¹ • ·) ∘ γ from rfl, range_comp, hrange, ← range_comp]
        exact congrArg range (funext fun t => inv_smul_smul P _)
      · have h2 := hcr.comp_equiv (MulAction.toPerm P)
        simpa [← h'] using h2
    · refine hprim _ (C.mul_mem (C.mul_mem (C.inv_mem hc) hy) hc) e ?_
      rwa [show Q⁻¹ * (c⁻¹ * y * c) * Q = (c * Q)⁻¹ * y * (c * Q) by group]
  have htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 0 := fun h => by
    rcases htrace g hgC with h1 | h1 | h1
    · exact hg0 (by rw [h1]; simp)
    · exact hg0 (by rw [h1]; simp)
    · rw [h] at h1; norm_num at h1
  -- the vertical line
  set u := g 0 0 / g 1 0
  set K₀ := Real.log (g 1 0 ^ 2)
  have hmem : ∀ {b' : S}, b' ∈ B → ∃ x ∈ C, ∀ w, ρ b' (P • w) = P • x • w :=
    fun {b'} hb' => ⟨lift b', ⟨b', hb', hlift b'⟩, hlift b'⟩
  have hdist : ∀ {t : ℝ} {b' : S} {x : SL(2, ℝ)}, (∀ w, ρ b' (P • w) = P • x • w) →
      dist (P • verticalLine u t) (ρ b' p) =
        dist (verticalLine u t) (x • UpperHalfPlane.I) := fun {t b' x} h => by
    rw [← hPI, h, dist_smul]
  have hback : ∀ (t : ℝ) (x : SL(2, ℝ)), dist (verticalLine u t) (x • UpperHalfPlane.I) =
      dist (verticalLine (-(g 1 1) / g 1 0) (-t - K₀)) ((g⁻¹ * x) • UpperHalfPlane.I) := by
    intro t x
    rw [← dist_smul g (verticalLine _ (-t - K₀)), smul_verticalLine hg0, mul_smul, smul_inv_smul]
    congr 2
    ring
  have hu₂' : |-(g 1 1) / g 1 0| ≤ 2 * M := by rwa [neg_div, abs_neg]
  have hbase₁ : ∃ b' ∈ B, dist (P • verticalLine u 0) (ρ b' p) ≤ max R₁ (2 * M) := by
    refine ⟨1, B.one_mem, ?_⟩
    rw [hdist (x := 1) (fun w => by simp), one_smul]
    exact (dist_verticalLine_zero_I u).trans (hu₁.trans (le_max_right _ _))
  have hbase₀ : ∃ b' ∈ B, dist (P • verticalLine u (-K₀)) (ρ b' p) ≤ max R₁ (2 * M) := by
    refine ⟨s, hsB, ?_⟩
    rw [hdist hsg, hback, inv_mul_cancel, one_smul, neg_neg, sub_self]
    exact (dist_verticalLine_zero_I _).trans (hu₂'.trans (le_max_right _ _))
  obtain ⟨τ₀, τ₁, hτ₀, hτ₁, b₀, hb₀, b₁, hb₁, hd₀, hd₁, hseg⟩ :=
    hD' (fun t => P • verticalLine u t) (fun s t => by rw [dist_smul, dist_verticalLine])
      (fun b' hb' hcr => by
        obtain ⟨hne', _, ⟨t, rfl⟩, t', ht'⟩ := hcr
        obtain ⟨x, hx, hx'⟩ := hmem hb'
        simp only [hx'] at ht'
        rcases eq_one_or_neg_one_of_smul_verticalLine hne hgC hg0 htr hfour hx
          (MulAction.injective P ht') with rfl | rfl
        · exact hne' (congrArg range (funext fun t => by rw [hx', one_smul]))
        · exact hne' (congrArg range (funext fun t => by rw [hx', hnegI, one_smul])))
      ⟨|K₀| + |Real.log (M + 1) + max R₁ (2 * M)|, fun t ⟨b', hb', hd⟩ => by
        obtain ⟨x, hx, hx'⟩ := hmem hb'
        rw [hdist hx'] at hd
        have h1 := height_le_of_near hMC hM0 hx hd
        rw [hback] at hd
        have h2 := height_le_of_near hMC hM0 (C.mul_mem (C.inv_mem hgC) hx) hd
        rw [abs_le]
        constructor <;> linarith [le_abs_self K₀, neg_abs_le K₀, abs_nonneg K₀,
          le_abs_self (Real.log (M + 1) + max R₁ (2 * M))]⟩
      (min (-K₀) 0) (max (-K₀) 0) min_le_max
      (by rcases min_choice (-K₀) 0 with h | h <;> rw [h] <;> assumption)
      (by rcases max_choice (-K₀) 0 with h | h <;> rw [h] <;> assumption)
  -- the labels are near the base point and its image
  have hl₁ : dist o (φ b₁ o) ≤ C' := by
    obtain ⟨x, hx, hx'⟩ := hmem hb₁
    rw [dist_comm, hdist hx'] at hd₁
    refine hC' ⟨b₁, ?_, rfl⟩
    show dist p (ρ b₁ p) ≤ _
    rw [← hPI, hx', dist_smul, dist_comm]
    exact dist_I_le_of_near hMC hM0 hx hu₁ ((le_max_right _ _).trans hτ₁) hd₁
  have hl₀ : dist (φ s o) (φ b₀ o) ≤ C' := by
    obtain ⟨x, hx, hx'⟩ := hmem hb₀
    rw [dist_comm, hdist hx', hback] at hd₀
    have h1 : dist o (φ (s⁻¹ * b₀ : S) o) ≤ C' := by
      refine hC' ⟨s⁻¹ * b₀, ?_, rfl⟩
      show dist p (ρ (s⁻¹ * b₀) p) ≤ _
      rw [← (ρ s).dist_eq, map_mul, IsometryEquiv.mul_apply, map_inv,
        IsometryEquiv.apply_inv_self, ← hPI, hx', hsg, dist_smul,
        ← dist_smul g⁻¹, inv_smul_smul, ← mul_smul, dist_comm]
      exact dist_I_le_of_near hMC hM0 (C.mul_mem (C.inv_mem hgC) hx) hu₂'
        (by linarith [hτ₀, min_le_left (-K₀) 0]) hd₀
    rwa [← (φ (s : K)).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_inv_cancel_left] at h1
  -- the segment from the base point to its image
  have hconj : bc * b * bc⁻¹ = s ^ n := by rw [hs, conj_pow, hs₀b]
  refine hL ⟨bc * b * bc⁻¹, trivial⟩ (B.mul_mem (B.mul_mem hbc hb) (B.inv_mem hbc))
    (fun t => ρ bc (γ t)) ℓ ⟨fun t t' => by rw [IsometryEquiv.dist_eq, hγ.dist_eq], hγ.pos,
      fun t => by
        show ρ (bc * b * bc⁻¹) (ρ bc (γ t)) = _
        rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
          IsometryEquiv.mul_apply, hγ.apply_eq]⟩
    ⟨φ bc q, by
      show dist (φ bc q) (φ ((bc * b * bc⁻¹ : S) : K) (φ bc q)) ≤ T₀
      rw [← IsometryEquiv.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel_right,
        Subgroup.coe_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      exact hq⟩
    ⟨s, trivial⟩ hsB n
    (Subtype.ext (by simpa using hconj.symm)) 1 ?_
  intro f hf0 hf1 hf t ht
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, mul_one, map_one,
    IsometryEquiv.coe_one, id_eq] at hf0 hf1 hf ht ⊢
  obtain ⟨f', hf'0, hf'1, hf'⟩ := exists_segment (φ b₀ o) (φ b₁ o)
  have hz : product (f t) o (φ s o) = 0 := by
    have e1 := hf t ht 0 ⟨le_rfl, dist_nonneg⟩
    have e2 := hf t ht _ ⟨dist_nonneg, le_rfl⟩
    rw [hf0, sub_zero, abs_of_nonneg ht.1] at e1
    rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
    simp only [product, e1, e2]
    ring
  have hprod : product (f t) (φ b₀ o) (φ b₁ o) ≤ 2 * C' := by
    have h1 := product_le_add_of_dist_le (p := f t) hl₀ hl₁
    have h2 : product (f t) (φ s o) o = product (f t) o (φ s o) := by
      simp only [product, dist_comm (φ s o) o]; ring
    linarith
  obtain ⟨r, hr, hrd⟩ := exists_dist_le_product Hyperbolic.dist_add_dist_le_max (f t)
    (φ b₀ o) (φ b₁ o) hf'0 hf'1 (fun x _ y _ => hf' x y)
  obtain ⟨e, he, hed⟩ := hseg f' hf'0 hf'1 (fun x _ y _ => hf' x y) r hr
  exact ⟨⟨e, trivial⟩, he, by linarith [dist_triangle (f t) (f' r) (φ e o)]⟩

end LowDimensionalTopology.Lerf
