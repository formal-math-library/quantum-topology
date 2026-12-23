import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.NoSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Compression

/-!
# Removing the crossings that bound discs

While some slice of the double sum of two sphere free sheets has a sphere component, one sheet is
compressed along a disc of the other. That lowers the number of crossing curves, keeps the maps
on the edge and the quotient's lift there, and does not lower the sum of the Euler
characteristics.

## Main results

* `Canon.Sutured.Piece.IsTransversePair.exists_sphereFree_slices`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ φ' ψ : N → ℂ}
  {u : N → ℝ}

omit [SigmaCompactSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Where the first map is unchanged a transverse pair stays one. -/
private theorem IsTransversePair.congr_left (hp : P.IsTransversePair φ ψ) (hφ' : P.IsSheet φ')
    (h : ∀ x ∈ P.sheet φ' ∩ P.sheet ψ, φ' =ᶠ[𝓝 x] φ) : P.IsTransversePair φ' ψ := by
  have hmem : ∀ x ∈ P.sheet φ' ∩ P.sheet ψ, x ∈ P.sheet φ ∩ P.sheet ψ := fun x hx =>
    ⟨⟨hx.1.1, (h x hx).self_of_nhds ▸ hx.1.2⟩, hx.2⟩
  refine ⟨hφ', hp.isSheet_right, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(show (fun y => ((φ' y).im, (ψ y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (ψ y).im) from
      (h x hx).mono fun y hy => by simp [hy]).mfderiv_eq]
    exact hp.regular x (hmem x hx)
  · have hx' : x ∈ P.sheet φ' ∩ P.sheet ψ :=
      ⟨⟨hx.1.1.symm.le, hx.1.2⟩, hx.2.1.symm.le, hx.2.2⟩
    rw [(show (fun y => (((φ' y).im, (ψ y).im), P.height y)) =ᶠ[𝓝 x]
        fun y => (((φ y).im, (ψ y).im), P.height y) from
      (h x hx').mono fun y hy => by simp [hy]).mfderiv_eq]
    exact hp.transverse x ⟨⟨hx.1.1, (hmem x hx').1.2⟩, hx.2⟩

/-- The number of components of the crossing of two sheets. -/
private def crossings (P : Piece N) (φ ψ : N → ℂ) : ℕ :=
  (connectedComponentIn (P.sheet φ ∩ P.sheet ψ) '' (P.sheet φ ∩ P.sheet ψ)).ncard

variable [SimplyConnectedSpace N]

/-- A disc of the second sheet with rim in the first gives a compression of the first. -/
private theorem IsTransversePair.exists_compressed (hN : IsOrientableManifold 3 N)
    (hE : IsPreconnected P.edge) (hp : P.IsTransversePair φ ψ) (hfree : SphereFree (P.sheet φ))
    {g : ℂ → N} (hg : IsDiscMap g) (hgP : MapsTo g (closedBall 0 1) {x | 0 < P.height x})
    (hgψ : MapsTo g (closedBall 0 1) (P.sheet ψ)) (hgφ : MapsTo g (sphere 0 1) (P.sheet φ)) :
    ∃ (φ' : N → ℂ) (d : N → ℝ), P.IsTransversePair φ' ψ ∧ SphereFree (P.sheet φ') ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      crossings P φ' ψ < crossings P φ ψ ∧ EqOn φ' φ P.edge ∧ EqOn d 0 P.edge ∧
      ContinuousOn d P.side ∧ ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (2 * π * d x) : ℂ) := by
  set O : Set N := {x | 0 < P.height x} ∩ {x | 0 < (ψ x).re}
  have hOψ : ∀ x ∈ O, (ψ x).im = 0 → x ∈ P.sheet ψ := fun x hx h0 =>
    have hpos : 0 ≤ P.height x := le_of_lt (show 0 < P.height x from hx.1)
    ⟨hpos, hp.isSheet_right.eq_one_of_im_eq_zero hpos h0 (le_of_lt (show 0 < (ψ x).re from hx.2))⟩
  obtain ⟨φ', hφ', hfree', hχ, hedge, hsame, ⟨x₀, hx₀O, hx₀G, hx₀φ, hx₀'⟩, θ, hθ, hθ'⟩ :=
    hp.isSheet_left.exists_compressed hN hfree
      ((isOpen_lt continuous_const P.continuous_height).inter
        (isOpen_lt continuous_const
          (Complex.continuous_re.comp hp.isSheet_right.contMDiff.continuous)) : IsOpen O)
      (fun x hx => hx.1) hp.isSheet_right.contMDiff_im
      (fun x hx h0 => hp.isSheet_right.regular x (hOψ x hx h0).1 (hOψ x hx h0).2) hg
      (fun z hz => ⟨⟨hgP hz, by simp [(hgψ hz).2]⟩, by simp [(hgψ hz).2]⟩)
      (fun z hz => (hgφ hz).2)
      fun x hx h0 h1 => hp.symm.regular x ⟨hOψ x hx h0, (hOψ x hx h0).1, h1⟩
  have hev : ∀ x ∈ P.sheet φ' ∩ P.sheet ψ, φ' =ᶠ[𝓝 x] φ := fun x hx =>
    hsame x hx.1 fun _ => by simp [hx.2.2]
  obtain ⟨d, hd, hd0, hd'⟩ : ∃ d : N → ℝ, ContinuousOn d P.side ∧ EqOn d 0 P.edge ∧
      ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (2 * π * d x) : ℂ) := by
    have hint : ∀ x ∈ P.edge, ∃ n : ℤ, θ x = n * (2 * π) := fun x hx => by
      have h := hθ' x (edge_subset_side hx)
      rw [hedge hx] at h
      have hne : φ x ≠ 0 := fun h0 => by
        simpa [h0] using hp.isSheet_left.norm_eq_one x (edge_subset_side hx)
      have h1 : Circle.exp (θ x) = 1 :=
        Circle.coe_eq_one.1 ((mul_right_eq_self₀.1 h.symm).resolve_right hne)
      exact Circle.exp_eq_one.1 h1
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ x ∈ P.edge, θ x = n * (2 * π) := by
      rcases P.edge.eq_empty_or_nonempty with he | ⟨a, ha⟩
      · exact ⟨0, by simp [he]⟩
      obtain ⟨n, hn⟩ := hint a ha
      refine ⟨n, fun x hx => ?_⟩
      obtain ⟨m, hm⟩ := hint x hx
      by_contra hne
      have hoc := (hE.image θ (hθ.mono edge_subset_side)).ordConnected
      have key : ∀ (a b : N) (m n : ℤ), a ∈ P.edge → b ∈ P.edge → θ a = m * (2 * π) →
          θ b = n * (2 * π) → ¬ m < n := fun a b m n ha hb hθa hθb hlt => by
        have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        obtain ⟨y, hy, hy'⟩ := hoc.out ⟨a, ha, hθa⟩ ⟨b, hb, hθb⟩
          (show ((m : ℝ) + 1 / 2) * (2 * π) ∈ Icc _ _ from
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
        obtain ⟨l, hl⟩ := hint y hy
        rw [hy'] at hl
        have := mul_right_cancel₀ Real.two_pi_pos.ne' hl
        have : ((2 * m + 1 : ℤ) : ℝ) = ((2 * l : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_inj.1 this
        omega
      rcases lt_trichotomy m n with hlt | rfl | hlt
      · exact key x a m n hx ha hm hn hlt
      · exact hne hm
      · exact key a x n m ha hx hn hm hlt
    refine ⟨fun x => θ x / (2 * π) - n, (hθ.div_const _).sub continuousOn_const, fun x hx => ?_,
      fun x hx => ?_⟩
    · simp only [hn x hx, Pi.zero_apply]
      rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', sub_self]
    · rw [hθ' x hx]
      refine congrArg (fun c : Circle => φ x * (c : ℂ)) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
      field_simp
      ring
  refine ⟨φ', d, hp.congr_left hφ' hev, hfree', hχ, ?_, hedge, hd0, hd, hd'⟩
  -- fewer crossings
  set Γ := P.sheet φ ∩ P.sheet ψ
  set Γ' := P.sheet φ' ∩ P.sheet ψ
  have hsub : Γ' ⊆ Γ := fun x hx => ⟨⟨hx.1.1, (hev x hx).self_of_nhds ▸ hx.1.2⟩, hx.2⟩
  have hcl : IsClosed Γ' := (hp.congr_left hφ' hev).isCompact_inter.isClosed
  have hcomp : ∀ x ∈ Γ', connectedComponentIn Γ x ⊆ Γ' := fun x hx y hy => by
    by_contra hyn
    obtain ⟨z, hz, hzW, hzn⟩ := (isPreconnected_connectedComponentIn (x := x) (F := Γ))
      {z | φ' =ᶠ[𝓝 z] φ} Γ'ᶜ isOpen_setOfPred_eventually_nhds hcl.isOpen_compl
      (fun z _ => (em (z ∈ Γ')).imp (hev z) id)
      ⟨x, mem_connectedComponentIn (hsub hx), hev x hx⟩ ⟨y, hy, hyn⟩
    exact hzn ⟨⟨((connectedComponentIn_subset _ _ hz).1).1, (show φ' =ᶠ[𝓝 z] φ from
      hzW).self_of_nhds ▸ (connectedComponentIn_subset _ _ hz).1.2⟩,
        (connectedComponentIn_subset _ _ hz).2⟩
  have hfin : (connectedComponentIn Γ '' Γ).Finite := by
    have : CompactSpace Γ := isCompact_iff_compactSpace.1 hp.isCompact_inter
    refine (hp.oneManifoldBoundary.finite_components.image (image Subtype.val)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_range_self (⟨x, hx⟩ : Γ), (connectedComponentIn_eq_image hx).symm⟩
  have heq : ∀ x ∈ Γ', connectedComponentIn Γ' x = connectedComponentIn Γ x := fun x hx =>
    (connectedComponentIn_mono x hsub).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hsub hx)) (hcomp x hx))
  have hx₀Γ : x₀ ∈ Γ :=
    ⟨⟨le_of_lt (show 0 < P.height x₀ from hx₀O.1), hx₀φ⟩, hOψ x₀ hx₀O hx₀G⟩
  refine ncard_lt_ncard (ssubset_iff_exists.2
    ⟨?_, connectedComponentIn Γ x₀, mem_image_of_mem _ hx₀Γ, ?_⟩) hfin
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, (heq x hx).symm⟩
  · rintro ⟨x, hx, he⟩
    rw [heq x hx] at he
    exact hx₀' ((hcomp x hx) (he ▸ mem_connectedComponentIn hx₀Γ)).1.2

/-- A transverse pair of sphere free sheets can be changed off the edge, not lowering the sum of
the Euler characteristics, so that for narrow windows no slice has a sphere component. -/
theorem IsTransversePair.exists_sphereFree_slices (hN : IsOrientableManifold 3 N)
    (hE : IsPreconnected P.edge) (hp : P.IsTransversePair φ ψ) (hφfree : SphereFree (P.sheet φ))
    (hψfree : SphereFree (P.sheet ψ)) (hu : ContinuousOn u P.side)
    (heq : ∀ x ∈ P.side, φ x = ψ x * (Circle.exp (2 * π * u x) : ℂ)) :
    ∃ (φ' ψ' : N → ℂ) (v : N → ℝ) (V : Set N), P.IsLiftedPair φ' ψ' v V ∧
      P.IsTransversePair φ' ψ' ∧
      eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') ∧
      EqOn ψ' ψ P.edge ∧ EqOn v u P.edge ∧
      ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i : ℤ,
        SphereFree (P.levelSlice (levelFun w v φ' ψ') i) := by
  induction hn : crossings P φ ψ using Nat.strong_induction_on generalizing φ ψ u with
  | h n ih =>
    obtain ⟨v, V, hd, hvu⟩ := exists_isLiftedPair hp.isSheet_left hp.isSheet_right hu heq
    obtain ⟨w₀, hw₀, hdisc⟩ := hd.exists_disc_of_not_sphereFree hN hp
    by_cases hall : ∀ w ∈ Ioo 0 w₀, ∀ i : ℤ, SphereFree (P.levelSlice (levelFun w v φ ψ) i)
    · exact ⟨φ, ψ, v, V, hd, hp, le_rfl, fun _ _ => rfl, fun x hx => hvu (edge_subset_side hx),
        w₀, hw₀, hall⟩
    push Not at hall
    obtain ⟨w, hw, i, hbad⟩ := hall
    obtain ⟨g, hg, hgP, hgΓ, -, hcase⟩ := hdisc w hw i hφfree hψfree hbad
    rcases hcase with hgφ | hgψ
    · -- the second sheet is compressed
      obtain ⟨ψ', d, hp', hfree', hχ, hlt, hedge, hd0, hdc, hd'⟩ :=
        hp.symm.exists_compressed hN hE hψfree hg hgP hgφ fun z hz => (hgΓ hz).2
      have hlt' : crossings P φ ψ' < n := by
        rw [← hn, crossings, crossings, inter_comm (P.sheet φ) (P.sheet ψ'),
          inter_comm (P.sheet φ) (P.sheet ψ)]
        exact hlt
      obtain ⟨φ₁, ψ₁, v₁, V₁, h1, h2, h3, h4, h5, h6⟩ :=
        ih _ hlt' hp'.symm hφfree hfree' (u := fun x => u x - d x) (hu.sub hdc) (fun x hx => by
          rw [hd' x hx, heq x hx, mul_assoc (ψ x), ← Circle.coe_mul, ← Circle.exp_add]
          ring_nf) rfl
      exact ⟨φ₁, ψ₁, v₁, V₁, h1, h2, by linarith, h4.trans hedge,
        fun x hx => by simp [h5 hx, hd0 hx], h6⟩
    · -- the first sheet is compressed
      obtain ⟨φ', d, hp', hfree', hχ, hlt, hedge, hd0, hdc, hd'⟩ :=
        hp.exists_compressed hN hE hφfree hg hgP hgψ fun z hz => (hgΓ hz).1
      obtain ⟨φ₁, ψ₁, v₁, V₁, h1, h2, h3, h4, h5, h6⟩ :=
        ih _ (hn ▸ hlt) hp' hfree' hψfree (u := fun x => u x + d x) (hu.add hdc) (fun x hx => by
          rw [hd' x hx, heq x hx, mul_assoc (ψ x), ← Circle.coe_mul, ← Circle.exp_add]
          ring_nf) rfl
      exact ⟨φ₁, ψ₁, v₁, V₁, h1, h2, by linarith, h4,
        fun x hx => by simp [h5 hx, hd0 hx], h6⟩

end Canon.Sutured.Piece

end
