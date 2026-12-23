/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.DeckLoop
import Canon.Lemmas.Teichmuller.Penner.WPTwistPieces

/-!
# The auxiliary loops of the partners

The loops of the partners of a curve in the two pieces beside it are halves of an auxiliary
curve: in every model the fixed points of the partner on the right are on the right of the axis,
those of the partner on the left on the left, and their seams have the feet whose displacement is
the twist coordinate.

## Main statements

* `Teichmuller.isFootOf_right_of_turn`, `isFootOf_left_of_turn`: the ends of a turn.
* `Teichmuller.Penner.exists_auxiliary_loops`: **auxiliary loops of a curve** with that twist.
-/

open UpperHalfPlane Topology Filter Set Matrix FareySet FareySet.IdealTriangulation
  FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The height of the foot of a matrix. -/
def footHeight (K : SL(2, ℝ)) : {R : ℝ // 0 < R} :=
  ⟨Real.exp (Real.log |K 0 1 / K 1 0| / 2), Real.exp_pos _⟩

/-- Its square is the ratio of the entries off the diagonal. -/
theorem footHeight_sq {K : SL(2, ℝ)} {r : ℝ} (hr : 0 < r) (e : |K 0 1 / K 1 0| = r) :
    (footHeight K : ℝ) ^ 2 = r := by
  show Real.exp (Real.log |K 0 1 / K 1 0| / 2) ^ 2 = r
  rw [e, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.exp_log hr]

/-- The side and the foot depend only on the action, and are those of the inverse as well. -/
theorem IsFootOf.of_smul_eq {δ δ' : SL(2, ℝ)} {ε : ℝ} {R : {R : ℝ // 0 < R}}
    (h : (∀ z : ℍ, δ' • z = δ • z) ∨ ∀ z : ℍ, δ' • z = δ⁻¹ • z) (hf : IsFootOf δ ε R) :
    IsFootOf δ' ε R := by
  obtain ⟨h1, h2⟩ := hf
  rcases h with h | h <;> rcases eq_or_eq_neg_of_forall_smul h with e | e <;>
    · refine ⟨?_, ?_⟩ <;>
        simp [e, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;>
        linarith

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*} [T2Space S] [Finite κ]
  {c : κ → C(Circle, S)} {R L : Set ℍ}
  {G : κ → SL(2, ℝ)} {g X : SL(2, ℝ)} {gg nn : ℕ}
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hG : IsFrameSystem p c G)
  (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hLR : L ⊆ frontier R) (hS : Surface.IsPuncturedSurface ι gg nn)
  (hX : IsBoundaryTurn Δ p c R X) (h10 : (g⁻¹ * X * g) 1 0 ≠ 0) (h01 : (g⁻¹ * X * g) 0 1 ≠ 0)

include hp hc hG hconn hfree hLR hS hX h10 h01

/-- **A turn of a component on the right** has its fixed points on the right. -/
theorem isFootOf_right_of_turn (hside : IsRightOf p c R L g) :
    IsFootOf (g⁻¹ * X * g) 1 (footHeight (g⁻¹ * X * g)) := by
  obtain ⟨x₁, x₂, hx, h1, h2⟩ := exists_ends_of_turn hp hc hG hconn hfree hside hLR hS hX h10 h01
  set K := g⁻¹ * X * g
  have hpos : 0 < x₁ * x₂ := mul_pos hx.pos (hx.pos.trans_le hx.le)
  have e : |K 0 1 / K 1 0| = x₁ * x₂ := by
    rw [show K 0 1 / K 1 0 = -(x₁ * x₂) by rw [div_eq_iff h10]; linarith, abs_neg,
      abs_of_pos hpos]
  refine ⟨?_, ?_⟩
  · rw [footHeight_sq hpos e]
    exact h2
  · rw [one_mul, ← h1, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 h10) (add_pos hx.pos (hx.pos.trans_le hx.le))

/-- **A turn of a component on the left** has its fixed points on the left. -/
theorem isFootOf_left_of_turn (hside : IsRightOf p c R L (g * axisFlip)) :
    IsFootOf (g⁻¹ * X * g) (-1) (footHeight (g⁻¹ * X * g)) := by
  set K := g⁻¹ * X * g
  have eK : (g * axisFlip)⁻¹ * X * (g * axisFlip) = axisFlip⁻¹ * K * axisFlip := by
    simp only [K, _root_.mul_inv_rev, mul_assoc]
  obtain ⟨k00, k01, k10, k11⟩ : (axisFlip⁻¹ * K * axisFlip) 0 0 = K 1 1 ∧
      (axisFlip⁻¹ * K * axisFlip) 0 1 = -K 1 0 ∧ (axisFlip⁻¹ * K * axisFlip) 1 0 = -K 0 1 ∧
      (axisFlip⁻¹ * K * axisFlip) 1 1 = K 0 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [axisFlip, coe_slMk, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨x₁, x₂, hx, h1, h2⟩ := exists_ends_of_turn hp hc hG hconn hfree hside hLR hS hX
    (by rw [eK, k10]; exact neg_ne_zero.2 h01) (by rw [eK, k01]; exact neg_ne_zero.2 h10)
  rw [eK, k10, k00, k11] at h1
  rw [eK, k10, k01] at h2
  have hpos : 0 < x₁ * x₂ := mul_pos hx.pos (hx.pos.trans_le hx.le)
  have e : |K 0 1 / K 1 0| = (x₁ * x₂)⁻¹ := by
    have e1 : K 1 0 = -(K 0 1 * (x₁ * x₂)) := by linarith
    rw [show K 0 1 / K 1 0 = -(x₁ * x₂)⁻¹ by rw [e1]; field_simp, abs_neg,
      abs_of_pos (inv_pos.2 hpos)]
  refine ⟨?_, ?_⟩
  · rw [footHeight_sq (inv_pos.2 hpos) e, ← div_eq_mul_inv, div_eq_iff hpos.ne']
    linarith
  · have hsum : 0 < x₁ + x₂ := add_pos hx.pos (hx.pos.trans_le hx.le)
    have e1 : -1 * (K 1 0 * (K 0 0 - K 1 1)) =
        K 0 1 ^ 2 * (x₁ * x₂) * (x₁ + x₂) := by
      rw [show K 1 0 = -(K 0 1 * (x₁ * x₂)) by linarith,
        show K 0 0 - K 1 1 = K 0 1 * (x₁ + x₂) by linarith]
      ring
    rw [e1]
    exact mul_pos (mul_pos (pow_two_pos_of_ne_zero h01) hpos) hsum

end Teichmuller

namespace Teichmuller.Penner

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  {hdet : ∀ g y, (ρ g y).det = 1} {l : κ → C(ℝ, E)} {γ : κ → G} {A₀ A₁ : Set E → G}
  (hA : IsPieceGenerators T B j hdet c l γ A₀ A₁) (hS : Surface.IsPuncturedSurface j g₀ k₀)
  (hc : IsPantsSystem c) (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
  (hγ : ∀ i, γ i • l i 0 = l i 1) {h : Set E → G → G}
  (hh : ∀ R N, IsPiece p c R → IsPieceEnd cusp l γ R N →
    (fun e => h R N • e) '' R = R ∧
    (∀ y, (ρ N y * ρ (h R N) y - ρ (h R N) y * ρ N y).det < 0) ∧
    ∃ (R₀ : Set E) (σ : G), IsPiece p c R₀ ∧ (fun e => σ • e) '' R₀ = R ∧
      ∃ XY ∈ ({(A₀ R₀, A₁ R₀), (A₁ R₀, A₀ R₀), (A₀ R₀ * A₁ R₀, A₀ R₀)} : Set (G × G)),
        (N = σ * XY.1 * σ⁻¹ ∨ N = σ * XY.1⁻¹ * σ⁻¹) ∧ h R N = σ * XY.2 * σ⁻¹)

omit [Finite κ] in
/-- The lift of a closed curve in a model names the conjugate of the holonomy in any frame. -/
theorem isDeckOfLoop_of_lift {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
    (hM : IsDeckModel T B j hdet y Φ Δ) (q : SL(2, ℝ)) {d : C(Circle, S)} {m : C(ℝ, E)}
    (hm : ∀ s : ℝ, p (m s) = d (Circle.exp (2 * Real.pi * s))) {a : G} {e : E} (h0 : m 0 = e)
    (h1 : m 1 = a • e) :
    IsDeckOfLoop (fun z => p (Φ.symm (q • z))) d (q⁻¹ • Φ e)
      (q⁻¹ * slHolonomy hdet y a * q) := by
  refine ⟨fun z => ?_, ⟨fun s => q⁻¹ • Φ (m s),
    (continuous_const_smul _).comp (Φ.continuous.comp m.continuous)⟩, congrArg (q⁻¹ • Φ ·) h0, ?_,
    fun s => ?_⟩
  · show (p ∘ Φ.symm) (q • (q⁻¹ * slHolonomy hdet y a * q) • z) = _
    rw [mul_smul, mul_smul, smul_inv_smul, hM.isUniformization.apply_smul (hM.mem a)]
    rfl
  · show q⁻¹ • Φ (m 1) = _
    rw [mul_smul, mul_smul, smul_inv_smul, h1, hM.map_smul]
  · show p (Φ.symm (q • q⁻¹ • Φ (m s))) = _
    rw [smul_inv_smul, Φ.symm_apply_apply, hm]

omit [Finite κ] in
/-- A partner and its inverse have one foot. -/
theorem foot_of_partner {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
    (hM : IsDeckModel T B j hdet y Φ Δ) {q : SL(2, ℝ)} {a a' : G} (hor : a' = a ∨ a' = a⁻¹) {ε' : ℝ}
    (hf : IsFootOf (q⁻¹ * slHolonomy hdet y a' * q) ε'
      (footHeight (q⁻¹ * slHolonomy hdet y a' * q))) :
    IsFootOf (q⁻¹ * slHolonomy hdet y a * q) ε'
      (footHeight (q⁻¹ * slHolonomy hdet y a * q)) := by
  rcases hor with rfl | rfl
  · exact hf
  have e : ∀ z : ℍ, slHolonomy hdet y a⁻¹ • z = (slHolonomy hdet y a)⁻¹ • z :=
    hM.holonomy_inv_smul a
  rw [show footHeight (q⁻¹ * slHolonomy hdet y a * q) =
      footHeight (q⁻¹ * slHolonomy hdet y a⁻¹ * q) from Subtype.ext (by
    show Real.exp _ = Real.exp _
    rw [div_conj_inv_entries e])]
  refine hf.of_smul_eq (Or.inr fun z => ?_)
  rw [eq_inv_smul_iff]
  simp only [mul_smul, e, smul_inv_smul, inv_smul_smul]

omit [Finite κ] [SimplyConnectedSpace E] in
/-- The image of a boundary lift in a model. -/
theorem image_range_subset_frontier {Φ : E ≃ₜ ℍ} {R : Set E} {m : C(ℝ, E)}
    (hmR : range m ⊆ frontier R) : (range fun s => Φ (m s)) ⊆ frontier (Φ '' R) := by
  rintro _ ⟨s, rfl⟩
  rw [← Φ.image_frontier]
  exact mem_image_of_mem _ (hmR ⟨s, rfl⟩)

include hA hS hc hl hγ hh

/-- **Auxiliary loops of a curve.**  The loops of the partners in the two pieces beside `c i`
have the twist coordinate as their twist in every model, in the orientation of the
triangulation. -/
theorem exists_auxiliary_loops [Fintype ι] {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3} {F K : Type*}
    {T₁ : Surface.IdealTriangulation S F K}
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F ≃ Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z)
    (hyp : ∀ k y, 2 < |ρ (γ k) y 0 0 + ρ (γ k) y 1 1|) (i : κ) (b : C) {Rl Rr : Set E}
    (hRl : IsPiece p c Rl) (hRr : IsPiece p c Rr) (hlRl : range (l i) ⊆ frontier Rl)
    (hlRr : range (l i) ⊆ frontier Rr)
    (hside : ∀ (y : ι → ℝ) (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j),
      IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x →
      ∀ (g : SL(2, ℝ)) (t : ℝ), 0 < t →
      (∀ w : ℍ, HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ (γ i) y, hdet (γ i) y⟩ (g • w) =
        g • dil t • w) →
      IsRightOf (p ∘ Φ.symm) c (Φ '' Rl) (range fun s => Φ (l i s)) (g * axisFlip) ∧
        IsRightOf (p ∘ Φ.symm) c (Φ '' Rr) (range fun s => Φ (l i s)) g) :
    ∃ aR aL : C(Circle, S), ∀ {y : ι → ℝ} {x : DecoratedSpace j},
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) →
      ∃ p' hp', FiniteAreaSpace.mk p' hp' = x.forget ∧ PreservesFaceOrder T₁ p' ∧
        twistCoord T B ρ (γ i) b (h Rl (γ i)) (h Rr (γ i)) y ∈
          auxiliaryTwists j p' c i aR aL := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨aR, mR, hmR, hmR0, hmR1⟩ :=
    T.isQuotientCoveringMap.exists_closedCurve_at (h Rr (γ i)) (l i 0)
  obtain ⟨aL, mL, hmL, hmL0, hmL1⟩ :=
    T.isQuotientCoveringMap.exists_closedCurve_at (h Rl (γ i)) (l i 0)
  refine ⟨aR, aL, fun {y x} hx => ?_⟩
  obtain ⟨Φ, x', hx', hlen⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp (y i)) fun i => Real.exp_pos _
  obtain rfl : x = x' := eq_of_signedLength_eq hS T hπ hL fun e => by
    have := (hx e).trans (hlen e).symm
    simpa using this
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx'.map_smul hx'.exists_matrix
  have hM : IsDeckModel T B j hdet y Φ Δ :=
    ⟨⟨x, hx'⟩, hΔ, fun g => (hmem _).2 ⟨g, mobVec_holonomy hdet hsgn g y⟩,
      holonomy_smul_eq hdet hsgn hx', fun N hN => by
        obtain ⟨a, ha⟩ := (hmem N).1 hN
        refine ⟨a, fun z => ?_⟩
        rw [← Φ.apply_symm_apply z, ← hx'.map_smul a N ha, holonomy_smul_eq hdet hsgn hx']
        rfl⟩
  let m : κ → C(ℝ, ℍ) := fun k => ⟨fun s => Φ (l k s), Φ.continuous.comp (l k).continuous⟩
  have hm : ∀ k s, (p ∘ Φ.symm) (m k s) = turns (c k) s := fun k s => by simp [m, turns, hl]
  have hframe : ∀ k, ∃ (q : SL(2, ℝ)) (t κ' : ℝ), 0 < t ∧
      (∀ w : ℍ, slHolonomy hdet y (γ k) • q • w = q • dil t • w) ∧
      ∀ s, |(q⁻¹ • Φ (l k s)).re| ≤ κ' * (q⁻¹ • Φ (l k s)).im := by
    intro k
    obtain ⟨-, q, t, ht, hq, κ', hκ⟩ := exists_axis_coordinate hΔ hc (l := m k) (i := k)
      (hm k) (hM.mem (γ k)) fun n s => hM.lift_add_intCast (hl k) (hγ k) n s
    exact ⟨q, t, κ', ht, hq, fun s => hκ _ ⟨s, rfl⟩⟩
  choose g t κ' ht hg hκ using hframe
  have hG : IsFrameSystem (p ∘ Φ.symm) c g := fun k =>
    ⟨m k, hm k, k, m k, hm k, rfl, κ' k, fun z ⟨s, hs⟩ => hs ▸ hκ k s⟩
  have hU : geodesicUnion (p ∘ Φ.symm) g =
      ⋃ k, range fun r => p (Φ.symm (g k • radialPoint r 0)) := rfl
  obtain ⟨hsl, hsr⟩ := hside y Φ x hx' (g i) (t i) (ht i) (hg i)
  obtain ⟨hq, hforget⟩ := hx'.forget_eq
  choose Γ hΓc hΓ using fun k => hΔ.exists_geodesic_loop (l := m k) (hm k) (hM.mem (γ k))
    (by simpa [m] using (hM.lift_add_intCast (hl k) (hγ k) 1 0).symm) (L := 2 * t k)
    fun z => by rw [hg, mul_div_cancel_left₀ _ two_ne_zero]
  have hrange : ∀ k, range (Γ k) = range fun r => p (Φ.symm (g k • radialPoint r 0)) :=
    fun k => range_geodesic_loop (q := p ∘ Φ.symm) (mul_pos two_pos (ht k)).ne' (hΓ k)
  have hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (pennerVec T (fun i => Real.exp (y i)) B a)
      (pennerVec T (fun i => Real.exp (y i)) B c) (pennerVec T (fun i => Real.exp (y i)) B b) :=
    fun a b c h => vecDet3_pos_of_sbtw
      (fun a b c he hc => vecDet3_pennerVec_pos T (fun i => Real.exp_pos (y i)) B he hc) h
  refine ⟨_, hq, hforget.symm, hx'.preservesFaceOrder hu hπ hL ε hε, Γ,
    fun k => ⟨hΓc k, g k, 2 * t k, mul_pos two_pos (ht k), hΓ k⟩, g i, (g i)⁻¹ • Φ (l i 0),
    fun r => by rw [hrange]; exact ⟨r, rfl⟩,
    ⟨dil (t i), 2 * t i, mul_pos two_pos (ht i), ⟨fun w => ?_,
      ⟨fun s => (g i)⁻¹ • Φ (l i s), (continuous_const_smul _).comp (m i).continuous⟩, rfl, ?_,
      fun s => ?_⟩, fun w => dil_smul_coe (t i) w⟩,
    (g i)⁻¹ * slHolonomy hdet y (h Rr (γ i)) * g i, (g i)⁻¹ * slHolonomy hdet y (h Rl (γ i)) * g i,
    footHeight ((g i)⁻¹ * slHolonomy hdet y (h Rr (γ i)) * g i),
    footHeight ((g i)⁻¹ * slHolonomy hdet y (h Rl (γ i)) * g i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (p ∘ Φ.symm) (g i • dil (t i) • w) = _
    rw [← hg, hΔ.apply_smul (hM.mem _)]
  · show (g i)⁻¹ • Φ (l i 1) = dil (t i) • (g i)⁻¹ • Φ (l i 0)
    rw [inv_smul_eq_iff, ← hg, smul_inv_smul, ← hγ i, hM.map_smul]
  · show (p ∘ Φ.symm) (g i • (g i)⁻¹ • Φ (l i s)) = _
    simp [hl]
  · exact isDeckOfLoop_of_lift hM (g i) hmR hmR0 hmR1
  · obtain ⟨h', hor, hP, hun⟩ :=
      exists_isSeamPartner hA hS hc hl hγ hh hM hRr hlRr (ht i) (hg i) (hκ i)
    have hne : ((g i)⁻¹ * slHolonomy hdet y h' * g i) 1 0 ≠ 0 ∧
        ((g i)⁻¹ * slHolonomy hdet y h' * g i) 0 1 ≠ 0 := by
      obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
      exact ⟨hC, hB⟩
    have hR' := hRr.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
    exact foot_of_partner hM hor (isFootOf_right_of_turn hΔ hc hG hR'.isPreconnected hR'.free
      (image_range_subset_frontier hlRr) hS hP.turn hne.1 hne.2 hsr)
  · exact isDeckOfLoop_of_lift hM (g i) hmL hmL0 hmL1
  · obtain ⟨h', hor, hP, hun⟩ :=
      exists_isSeamPartner hA hS hc hl hγ hh hM hRl hlRl (ht i) (hg i) (hκ i)
    have hne : ((g i)⁻¹ * slHolonomy hdet y h' * g i) 1 0 ≠ 0 ∧
        ((g i)⁻¹ * slHolonomy hdet y h' * g i) 0 1 ≠ 0 := by
      obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
      exact ⟨hC, hB⟩
    have hR' := hRl.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
    exact foot_of_partner hM hor (isFootOf_left_of_turn hΔ hc hG hR'.isPreconnected hR'.free
      (image_range_subset_frontier hlRl) hS hP.turn hne.1 hne.2 hsl)
  · simp only [hrange]
    exact (isSeamFoot_right_iff_of_partner hA hS hc hl hγ hh hM hRr hlRr (ht i) (hg i) (hκ i)
      hG hsr _).2 ⟨0, by simp [footHeight]; rfl⟩
  · simp only [hrange]
    exact (isSeamFoot_left_iff_of_partner hA hS hc hl hγ hh hM hRl hlRl (ht i) (hg i) (hκ i)
      hG hsl _).2 ⟨0, by simp [footHeight]; rfl⟩
  · rw [twistCoord_eq_of_frame hdet hsgn (ht i) (hg i) (hyp i) b (by
      rintro a (rfl | rfl)
      exacts [partner_entries_ne_zero hA hS hc hl hγ hh hM hRl hlRl (ht i) (hg i) (hκ i),
        partner_entries_ne_zero hA hS hc hl hγ hh hM hRr hlRr (ht i) (hg i) (hκ i)])]
    simp only [footHeight, Real.log_exp]
    rfl

end Teichmuller.Penner
