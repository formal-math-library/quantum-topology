/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPartners
import Canon.Lemmas.Teichmuller.Penner.PantsSeamData
import Canon.Lemmas.Teichmuller.Penner.PantsSeamFeet
import Canon.Lemmas.Teichmuller.Penner.WPTwistFeet

/-!
# The twist values of the partners in the two pieces of a curve

In every model the partner of the deck element of a curve in a piece beside it, or its inverse, is
a seam partner of the component, so on that side the seam feet are the translates of its foot by
half periods.  Hence the twist values are the twist coordinate of the two partners up to half
lengths.

## Main statements

* `Teichmuller.Penner.exists_isSeamPartner`: **a partner is a seam partner in every model**.
* `Teichmuller.Penner.mem_twistValues_iff_of_partners`: **the twist values**.
-/

open UpperHalfPlane Topology Filter Set Matrix FareySet FareySet.IdealTriangulation
  FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

/-- Inverting up to sign keeps the ratio of the off-diagonal entries in a frame. -/
theorem div_conj_inv_entries {g H H' : SL(2, ℝ)} (h : ∀ z : ℍ, H' • z = H⁻¹ • z) :
    (g⁻¹ * H' * g) 0 1 / (g⁻¹ * H' * g) 1 0 = (g⁻¹ * H * g) 0 1 / (g⁻¹ * H * g) 1 0 := by
  set K := g⁻¹ * H * g
  rcases eq_or_eq_neg_of_forall_smul (A := g⁻¹ * H' * g) (B := K⁻¹) fun z => by
    simp [K, mul_smul, _root_.mul_inv_rev, h] with e | e <;> rw [e] <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, neg_div_neg_eq]

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  {hdet : ∀ g y, (ρ g y).det = 1} {l : κ → C(ℝ, E)} {γ : κ → G} {A₀ A₁ : Set E → G}

/-- A lift in a model is moved by the powers of the holonomy. -/
theorem IsDeckModel.lift_add_intCast {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}
    (hM : IsDeckModel T B j hdet y Φ Δ) {d : C(Circle, S)} {l : C(ℝ, E)}
    (hl : ∀ s : ℝ, p (l s) = d (Circle.exp (2 * Real.pi * s))) {a : G} (ha : a • l 0 = l 1)
    (n : ℤ) (s : ℝ) : Φ (l (s + n)) = slHolonomy hdet y a ^ n • Φ (l s) := by
  rw [Penner.lift_add_intCast T hl ha]
  generalize l s = e
  induction n using Int.induction_on generalizing e with
  | zero => simp
  | succ n ih => rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_smul, mul_smul, ih, hM.map_smul]
  | pred n ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, mul_smul, mul_smul, ih, hM.map_smul,
      hM.holonomy_inv_smul]

variable (hA : IsPieceGenerators T B j hdet c l γ A₀ A₁) (hS : Surface.IsPuncturedSurface j g₀ k₀)
  (hc : IsPantsSystem c) (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
  (hγ : ∀ i, γ i • l i 0 = l i 1) {h : Set E → G → G}
  (hh : ∀ R N, IsPiece p c R → IsPieceEnd cusp l γ R N →
    (fun e => h R N • e) '' R = R ∧
    (∀ y, (ρ N y * ρ (h R N) y - ρ (h R N) y * ρ N y).det < 0) ∧
    ∃ (R₀ : Set E) (σ : G), IsPiece p c R₀ ∧ (fun e => σ • e) '' R₀ = R ∧
      ∃ XY ∈ ({(A₀ R₀, A₁ R₀), (A₁ R₀, A₀ R₀), (A₀ R₀ * A₁ R₀, A₀ R₀)} : Set (G × G)),
        (N = σ * XY.1 * σ⁻¹ ∨ N = σ * XY.1⁻¹ * σ⁻¹) ∧ h R N = σ * XY.2 * σ⁻¹)
  {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)} (hM : IsDeckModel T B j hdet y Φ Δ)
  {R : Set E} (hR : IsPiece p c R) {i : κ} (hlR : range (l i) ⊆ frontier R)
  {g : SL(2, ℝ)} {t k : ℝ} (ht : 0 < t)
  (hg : ∀ w : ℍ, slHolonomy hdet y (γ i) • g • w = g • dil t • w)
  (hk : ∀ s, |(g⁻¹ • Φ (l i s)).re| ≤ k * (g⁻¹ • Φ (l i s)).im)

include hA hS hc hl hγ hh hM hR hlR ht hg hk

/-- **A partner is a seam partner in every model.**  The partner of a curve in a piece beside it,
or its inverse, is a seam partner of the component, and it moves the axis to an unlinked one. -/
theorem exists_isSeamPartner :
    ∃ h' : G, (h' = h R (γ i) ∨ h' = (h R (γ i))⁻¹) ∧
      IsSeamPartner Δ (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s))
        (slHolonomy hdet y (γ i)) (slHolonomy hdet y h') ∧
      0 < (g⁻¹ * slHolonomy hdet y h' * g) 0 0 * (g⁻¹ * slHolonomy hdet y h' * g) 0 1 *
        (g⁻¹ * slHolonomy hdet y h' * g) 1 0 * (g⁻¹ * slHolonomy hdet y h' * g) 1 1 := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨-, hneg, R₀, σ, hR₀, rfl, ⟨X, Y⟩, hXY, hN, hh'⟩ :=
    hh R (γ i) hR (Or.inl ⟨i, 1, by simpa using hlR, by simp⟩)
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (l i s), Φ.continuous.comp (l i).continuous⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by simp [m, turns, hl]
  obtain ⟨h', hor, hkeep, hgen, hturn, hun⟩ := hA.exists_seam_data hM hc hR₀ hXY hN hh' (hneg y)
    hm (fun n s => hM.lift_add_intCast (hl i) (hγ i) n s) ht.ne' hg
    (fun z ⟨s, hs⟩ => hs ▸ hk s)
  have hboth : ∀ Z ∈ ({slHolonomy hdet y h', slHolonomy hdet y (γ i) * slHolonomy hdet y h'} :
      Set SL(2, ℝ)), IsBoundaryTurn Δ (p ∘ Φ.symm) c (Φ '' ((fun e => σ • e) '' R₀)) Z := by
    refine fun Z hZ => ⟨?_, (hturn Z hZ).imp id
      fun ⟨i', m', M, h1, h2, _, h3⟩ => ⟨i', m', M, h1, h2, h3⟩⟩
    rcases hZ with rfl | rfl
    exacts [hM.mem _, Δ.mul_mem (hM.mem _) (hM.mem _)]
  exact ⟨h', hor, IsSeamPartner.of_unlinked hM.isUniformization hc
    ⟨i, m, hm, rfl, k, fun z ⟨s, hs⟩ => hs ▸ hk s⟩ (hM.mem h')
    (fun z hz => hM.smul_mem_image hkeep hz) hgen (hboth _ (mem_insert _ _))
    (hboth _ (mem_insert_of_mem _ rfl)) hun, hun⟩

/-- The entries of a partner in the frame. -/
theorem partner_entries_ne_zero :
    ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 0 1 ≠ 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 1 0 ≠ 0 := by
  obtain ⟨h', hor, -, hun⟩ := exists_isSeamPartner hA hS hc hl hγ hh hM hR hlR ht hg hk
  show (g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 0 1 ≠ 0 ∧
    (g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 1 0 ≠ 0
  obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
  rcases hor with rfl | rfl
  · exact ⟨hB, hC⟩
  · have e := div_conj_inv_entries (g := g) (hM.holonomy_inv_smul (h R (γ i)))
    have := e ▸ div_ne_zero hB hC
    exact div_ne_zero_iff.1 this

/-- **The feet with the piece on the right.** -/
theorem isSeamFoot_right_iff_of_partner {G' : κ → SL(2, ℝ)}
    (hG : IsFrameSystem (p ∘ Φ.symm) c G')
    (hside : IsRightOf (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s)) g)
    (r : {r : ℝ // 0 < r}) :
    IsSeamFoot j (fun z => p (Φ.symm (g • z))) (geodesicUnion (p ∘ Φ.symm) G') 1 r ↔
      ∃ m : ℤ, Real.log r =
        Real.log |((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 0 1 /
          ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 1 0| / 2 + m * t := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨h', hor, hP, -⟩ := exists_isSeamPartner hA hS hc hl hγ hh hM hR hlR ht hg hk
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have hLR : (range fun s => Φ (l i s)) ⊆ frontier (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    rw [← Φ.image_frontier]
    exact mem_image_of_mem _ (hlR ⟨s, rfl⟩)
  refine (hP.isSeamFoot_right_iff hM.isUniformization hc hS hG hR'.isOpen hR'.isPreconnected
    hR'.free hR'.frontier_over hR'.nonempty hLR ht (hM.mem _) hg hside r).trans ?_
  show (∃ m : ℤ, _ = Real.log |_| / 2 + _) ↔ ∃ m : ℤ, _ = Real.log
    |(g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 0 1 /
      (g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 1 0| / 2 + _
  rcases hor with rfl | rfl
  · rfl
  · rw [div_conj_inv_entries (hM.holonomy_inv_smul _)]

/-- **The feet with the piece on the left.** -/
theorem isSeamFoot_left_iff_of_partner {G' : κ → SL(2, ℝ)}
    (hG : IsFrameSystem (p ∘ Φ.symm) c G')
    (hside : IsRightOf (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s)) (g * axisFlip))
    (r : {r : ℝ // 0 < r}) :
    IsSeamFoot j (fun z => p (Φ.symm (g • z))) (geodesicUnion (p ∘ Φ.symm) G') (-1) r ↔
      ∃ m : ℤ, Real.log r =
        Real.log |((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 0 1 /
          ((g : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ (h R (γ i)) y * g) 1 0| / 2 + m * t := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨h', hor, hP, -⟩ := exists_isSeamPartner hA hS hc hl hγ hh hM hR hlR ht hg hk
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have hLR : (range fun s => Φ (l i s)) ⊆ frontier (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    rw [← Φ.image_frontier]
    exact mem_image_of_mem _ (hlR ⟨s, rfl⟩)
  refine (hP.isSeamFoot_left_iff hM.isUniformization hc hS hG hR'.isOpen hR'.isPreconnected
    hR'.free hR'.frontier_over hR'.nonempty hLR ht (hM.mem _) hg hside r).trans ?_
  show (∃ m : ℤ, _ = Real.log |_| / 2 + _) ↔ ∃ m : ℤ, _ = Real.log
    |(g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 0 1 /
      (g⁻¹ * slHolonomy hdet y (h R (γ i)) * g) 1 0| / 2 + _
  rcases hor with rfl | rfl
  · rfl
  · rw [div_conj_inv_entries (hM.holonomy_inv_smul _)]

omit hM hR hlR ht hg hk

/-- **The twist values of the partners.**  If at every point the piece `Rl` is on the left of the
axis of `γ i` and `Rr` on the right, the twist values are the twist coordinate of their partners
up to multiples of half the length. -/
theorem mem_twistValues_iff_of_partners [Fintype ι] {n : ℕ}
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
        IsRightOf (p ∘ Φ.symm) c (Φ '' Rr) (range fun s => Φ (l i s)) g)
    {y : ι → ℝ} {x : DecoratedSpace j}
    (hx : ∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e))
    (τ : ℝ) :
    τ ∈ twistValues j T₁ c i x.forget ↔ ∃ m : ℤ,
      τ = twistCoord T B ρ (γ i) b (h Rl (γ i)) (h Rr (γ i)) y +
        m * (axisLength ρ (γ i) y / 2) := by
  have : T2Space S := hS.isOfType.t2Space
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
  have hframe : ∀ k, ∃ (q : SL(2, ℝ)) (t κ' : ℝ), 0 < t ∧
      (∀ w : ℍ, slHolonomy hdet y (γ k) • q • w = q • dil t • w) ∧
      ∀ s, |(q⁻¹ • Φ (l k s)).re| ≤ κ' * (q⁻¹ • Φ (l k s)).im := by
    intro k
    let m : C(ℝ, ℍ) := ⟨fun s => Φ (l k s), Φ.continuous.comp (l k).continuous⟩
    obtain ⟨-, q, t, ht, hq, κ', hκ⟩ := exists_axis_coordinate hΔ hc (l := m) (i := k)
      (fun s => by simp [m, turns, hl]) (hM.mem (γ k))
      fun n s => hM.lift_add_intCast (hl k) (hγ k) n s
    exact ⟨q, t, κ', ht, hq, fun s => hκ _ ⟨s, rfl⟩⟩
  choose g t κ' ht hg hκ using hframe
  have hG : IsFrameSystem (p ∘ Φ.symm) c g := fun k => by
    let m : C(ℝ, ℍ) := ⟨fun s => Φ (l k s), Φ.continuous.comp (l k).continuous⟩
    have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c k) s := fun s => by simp [m, turns, hl]
    exact ⟨m, hm, k, m, hm, rfl, κ' k, fun z ⟨s, hs⟩ => hs ▸ hκ k s⟩
  obtain ⟨hsl, hsr⟩ := hside y Φ x hx' (g i) (t i) (ht i) (hg i)
  refine mem_twistValues_iff_twistCoord hdet hsgn hS hπ hL ε hε hx' hyp
    (fun k => ⟨l k, hl k, hγ k⟩) ht hg i b ?_
    (fun R => isSeamFoot_right_iff_of_partner hA hS hc hl hγ hh hM hRr hlRr (ht i) (hg i) (hκ i)
      hG hsr R)
    (fun R => isSeamFoot_left_iff_of_partner hA hS hc hl hγ hh hM hRl hlRl (ht i) (hg i) (hκ i)
      hG hsl R) τ
  rintro a (rfl | rfl)
  exacts [partner_entries_ne_zero hA hS hc hl hγ hh hM hRl hlRl (ht i) (hg i) (hκ i),
    partner_entries_ne_zero hA hS hc hl hγ hh hM hRr hlRr (ht i) (hg i) (hκ i)]

end Teichmuller.Penner
