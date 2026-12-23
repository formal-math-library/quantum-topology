/-
The pieces on the left and on the right of the curves of a pants system.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPieceBasic
import Canon.Lemmas.Teichmuller.Penner.PantsSeamSides
import Canon.Lemmas.Teichmuller.Penner.RegionPair
import Canon.Lemmas.Teichmuller.Penner.WPSeamGlue
import Canon.Lemmas.Teichmuller.Penner.WPSeamSides

/-!
# The left and the right piece of a curve

Beside a lift of every curve of a pants system lie two pieces, one to the right and one to the
left of the directed axis of its deck element; which one is on the left does not depend on the
point.  An element that keeps the left piece and moves the axis carries it to the left, and no
axis separates two axes at one piece.

## Main statements

* `Teichmuller.Penner.vecSide_iff_of_piece`: no axis separates a piece.
* `Teichmuller.Penner.isRightOf_of_vecSide`: the side of a piece from the side of an end.
* `Teichmuller.Penner.exists_mem_stabiliser`: an element of a piece that moves a given axis.
* `Teichmuller.Penner.exists_left_right_pieces`: **the two pieces at every point**.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing Topology Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} (hS : Surface.IsPuncturedSurface j g₀ k₀)
  (hc : IsPantsSystem c) {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
  {l : κ → C(ℝ, E)} (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
  {γ : κ → G} (hγ : ∀ i, γ i • l i 0 = l i 1)
  (hyp : ∀ i y, 2 < |ρ (γ i) y 0 0 + ρ (γ i) y 1 1|)

section Model

variable {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}
  (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x)
  {Δ : Subgroup SL(2, ℝ)} (hΔ : IsUniformization Δ (p ∘ Φ.symm))
  (hmem : ∀ N, N ∈ Δ ↔ ∃ a : G, ∀ d, mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
      pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
    mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
      -pennerVec T (fun i => Real.exp (y i)) B (a • d))
  {R : Set E} (hR : IsPiece p c R)

include hR

omit [Group G] [MulAction G E] [SimplyConnectedSpace E] [Finite κ] in
/-- A piece carried to the half-plane. -/
theorem IsPiece.image_model (Φ : E ≃ₜ ℍ) : IsPiece (p ∘ Φ.symm) c (Φ '' R) :=
  hR.image Φ fun e => congrArg p (Φ.symm_apply_apply e)

include hS hc hdet hsgn hl hγ hyp hx hΔ hmem

/-- **No axis separates a piece.** -/
theorem vecSide_iff_of_piece {i i' : κ} (hlR : range (l i') ⊆ frontier R) {h : G}
    (hh : ∃ e ∈ R, h • e ∈ R) (b : C) {k : G ⧸ Subgroup.zpowers (γ i)}
    (hk : i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
    (hk' : i = i' → k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) :
    vecSide ρ (γ i) y k (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) ↔
      vecSide ρ (γ i) y k (ρ h y *ᵥ endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) := by
  have h' := hR.image_model Φ
  obtain ⟨e, he, hhe⟩ := hh
  refine vecSide_iff_of_component hS hc hdet hsgn hx hΔ hmem hl hγ hyp h'.isOpen h'.isPreconnected
    h'.free h'.frontier_over ?_ ⟨Φ e, mem_image_of_mem _ he, ?_⟩ b hk hk'
  · rw [← Φ.image_frontier]
    rintro _ ⟨s, rfl⟩
    exact mem_image_of_mem _ (hlR ⟨s, rfl⟩)
  · rw [Φ.symm_apply_apply]
    exact mem_image_of_mem _ hhe

/-- **The side of a piece from the side of an end.**  In a coordinate `g` along the directed axis
of `γ i`, a piece at the lift is on the right unless an element that keeps it carries the axis to
the left. -/
theorem isRightOf_of_vecSide {i : κ} (hlR : range (l i) ⊆ frontier R) {h : G}
    (hh : ∃ e ∈ R, h • e ∈ R)
    (hne : h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
    (b : C) {g : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (hg : ∀ w : ℍ, HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ (γ i) y, hdet (γ i) y⟩ (g • w) =
      g • dil t • w) :
    (vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
        (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) →
      IsRightOf (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s)) (g * axisFlip)) ∧
    (¬vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
        (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) →
      IsRightOf (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s)) g) := by
  have : T2Space S := hS.isOfType.t2Space
  set k₀ : G ⧸ Subgroup.zpowers (γ i) := ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) with hk₀
  have h' := hR.image_model Φ
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (l i s), Φ.continuous.comp (l i).continuous⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by simp [m, turns, hl]
  let N : SL(2, ℝ) := ⟨ρ (γ i) y, hdet (γ i) y⟩
  have hN : N ∈ Δ := (hmem _).2 ⟨γ i, mobVec_holonomy hdet hsgn (γ i) y⟩
  obtain ⟨m₁, N₁, -, -, -, hN₁, -, -, hm₁, hmz₁, -⟩ :=
    exists_lift_frame hS hc hdet hsgn hx hΔ hmem (hl i) (hγ i) 1
  have hNN : ∀ w : ℍ, N • w = N₁ • w := by
    refine hΔ.smul_eq_smul hN hN₁ (z := m 0) ?_
    have e1 := hmz₁ 1 0
    rw [hm₁, hm₁, one_smul, one_smul, zero_add, zpow_one, Int.cast_one] at e1
    show N • Φ (l i 0) = N₁ • Φ (l i 0)
    rw [← e1, ← hγ i, holonomy_smul_eq hdet hsgn hx]
  have hdil : ∀ w : ℍ, N₁ • g • w = g • dil t • w := fun w => by rw [← hNN, hg]
  obtain ⟨k, hk⟩ := exists_cone_of_dil (Φ := (Homeomorph.smul g⁻¹ : ℍ ≃ₜ ℍ)) (l := m₁)
    (N := N₁) hmz₁ (t := t) fun w => by
      simp only [Homeomorph.smul_apply]
      rw [inv_smul_eq_iff, ← hdil, smul_inv_smul]
  have hrange : range m₁ = range m := congrArg range (funext fun s => by simp [hm₁, m])
  have hF : IsAxisFrame (p ∘ Φ.symm) c (range m) g :=
    ⟨i, m, hm, rfl, k, fun z hz => by simpa using hk z (hrange ▸ hz)⟩
  have hdisj : Disjoint (Φ '' R) (range m) := disjoint_range_of_free h'.free hm
  -- the translate of the lift is in the closure of the piece
  obtain ⟨e, he, hhe⟩ := hh
  obtain ⟨mh, Nh, q, th, kh, -, -, hmh, hmhv, -, -, hkh, -, hqA⟩ :=
    exists_lift_frame hS hc hdet hsgn hx hΔ hmem (hl i) (hγ i) h
  have hFh : IsAxisFrame (p ∘ Φ.symm) c (range mh) q := ⟨i, mh, hmh, rfl, kh, hkh⟩
  have hmhR : range mh ⊆ closure (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    rw [hmhv, holonomy_smul_eq hdet hsgn hx]
    refine frontier_subset_closure (smul_mem_frontier_of_mem hΔ h'.isOpen h'.isPreconnected h'.free
      h'.frontier_over ((hmem _).2 ⟨h, mobVec_holonomy hdet hsgn h y⟩)
      (mem_image_of_mem Φ he) ?_ ?_)
    · rw [← holonomy_smul_eq hdet hsgn hx]
      exact mem_image_of_mem _ hhe
    · rw [← Φ.image_frontier]
      exact mem_image_of_mem _ (hlR ⟨s, rfl⟩)
  have hmm : range m ≠ range mh := by
    intro e'
    obtain ⟨s, hs⟩ : m 0 ∈ range mh := e' ▸ mem_range_self 0
    have h1 : Φ (h • l i s) = Φ ((1 : G) • l i 0) := by rw [← hmhv, hs, one_smul]; rfl
    obtain ⟨-, hk1⟩ := eq_of_smul_lift_eq T hc hl hγ (Φ.injective h1)
    refine hne ?_
    rw [hk₀]
    show ((h * 1 : G) : G ⧸ Subgroup.zpowers (γ i)) = _
    rw [mul_one, hk1]
  have hun := hF.unlinked hΔ hc hFh hmm
  have hgA : (g : Matrix (Fin 2) (Fin 2) ℝ) * !![2⁻¹, 0; 0, -2⁻¹] *
      (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate = axisAt ρ (γ i) y k₀ := by
    rw [axisAt_one hdet hsgn, ← axisMat_of_dil (N := N) ht hg]
  rw [vecSide_translate_iff_mul_neg hdet hsgn (hyp i) b hgA hqA]
  have h0010 : (g⁻¹ * q) 0 0 * (g⁻¹ * q) 1 0 ≠ 0 := fun e => hun.ne' (by
    linear_combination (g⁻¹ * q) 0 1 * (g⁻¹ * q) 1 1 * e)
  have hflip : ((g * axisFlip)⁻¹ * q) 0 0 = (g⁻¹ * q) 1 0 ∧
      ((g * axisFlip)⁻¹ * q) 1 0 = -(g⁻¹ * q) 0 0 := by
    rw [_root_.mul_inv_rev, mul_assoc]
    constructor <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, axisFlip,
        UpperHalfPlane.coe_slMk, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rcases hF.isRightOf_or hΔ hc h'.isPreconnected hdisj with hside | hside
  · exact ⟨fun hneg => absurd (hside.mul_pos_of_hasTail (hFh.hasTail hΔ hc hmhR) h0010)
      hneg.not_gt, fun _ => hside⟩
  · refine ⟨fun _ => hside, fun hneg => absurd ?_ hneg⟩
    have := hside.mul_pos_of_hasTail (hFh.hasTail hΔ hc hmhR)
      (by rw [hflip.1, hflip.2, mul_neg, neg_ne_zero, mul_comm]; exact h0010)
    rw [hflip.1, hflip.2, mul_neg, neg_pos, mul_comm] at this
    exact this

omit hyp in
/-- An element of a piece that moves the axis of a boundary lift. -/
theorem exists_mem_stabiliser {i : κ} (hlR : range (l i) ⊆ frontier R) :
    ∃ h : G, (∃ e ∈ R, h • e ∈ R) ∧
      h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨⟨-, D₀, hD₀, hvol⟩, -⟩ := hx.forget_eq
  have hDsurj : (p ∘ Φ.symm) '' toMeasurable volume D₀ = univ :=
    univ_subset_iff.1 (hD₀ ▸ image_mono (subset_toMeasurable _ _))
  have hDfin : volume (toMeasurable volume D₀) < ⊤ := by rwa [measure_toMeasurable]
  have h' := hR.image_model Φ
  obtain ⟨m, N, g, t, k, hN, ht, hm, hmv, hmz, hg, hk, -, -⟩ :=
    exists_lift_frame hS hc hdet hsgn hx hΔ hmem (hl i) (hγ i) 1
  have hmR : range m ⊆ frontier (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    rw [hmv, one_smul, ← Φ.image_frontier]
    exact mem_image_of_mem _ (hlR ⟨s, rfl⟩)
  obtain ⟨q, A, A', Ends, hq, -, -, -, -, hgen, hE⟩ := exists_piece hΔ hc h'.isOpen
    h'.isPreconnected h'.nonempty h'.free h'.frontier_over
  obtain ⟨X, hX, hXR, -, -, hK, -⟩ := exists_seam_partner hΔ hc h'.isOpen h'.isPreconnected h'.free
    h'.frontier_over (measurableSet_toMeasurable _ _) hDsurj hDfin hq hE hm hmR hN hmz hgen
    ht.ne' hg hk
  obtain ⟨a, ha⟩ := (hmem X).1 hX
  have hact : ∀ e, Φ (a • e) = X • Φ e := fun e => hx.map_smul a X ha e
  obtain ⟨e, he⟩ := hR.nonempty
  refine ⟨a, ⟨e, he, ?_⟩, fun hfix => ?_⟩
  · obtain ⟨e', he', hee'⟩ := hXR _ (mem_image_of_mem Φ he)
    rw [← hact, Φ.injective.eq_iff] at hee'
    exact hee' ▸ he'
  · change ((a * 1 : G) : G ⧸ Subgroup.zpowers (γ i)) = ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
      at hfix
    rw [mul_one, QuotientGroup.eq] at hfix
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (show a ∈ Subgroup.zpowers (γ i) by simpa using hfix)
    refine hK.ne (det_commutator_eq_zero_of_zpow (n := z) ?_)
    refine hΔ.smul_eq_smul hX (Δ.zpow_mem hN z) (z := m 0) ?_
    rw [← hmz, hmv, hmv, ← hact, one_smul, one_smul, zero_add, ← hz,
      ← lift_add_intCast T (hl i) (hγ i) z 0, zero_add]

end Model

include hS hc hdet hsgn hl hγ hyp

/-- **The two pieces of a curve.**  At every point, in every coordinate along the directed axis of
its deck element, one is on the right and the other on the left, and their elements carry the
axis to these sides. -/
theorem exists_left_right_pieces [Fintype ι] {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
    (hun : ∀ i i' y (b : C) (k : G ⧸ Subgroup.zpowers (γ i)),
      (i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
      0 < axisForm (axisAt ρ (γ i) y k) (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) *
        axisForm (axisAt ρ (γ i) y k) (endMinus (axisMat (ρ (γ i') y)) (logVec T B y b)))
    (i : κ) (b : C) :
    ∃ Rl Rr : Set E, IsPiece p c Rl ∧ IsPiece p c Rr ∧
      range (l i) ⊆ frontier Rl ∧ range (l i) ⊆ frontier Rr ∧
      (∀ (y : ι → ℝ) (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j),
        IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x →
        ∀ (g : SL(2, ℝ)) (t : ℝ), 0 < t →
        (∀ w : ℍ, HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ (γ i) y, hdet (γ i) y⟩ (g • w) =
          g • dil t • w) →
        IsRightOf (p ∘ Φ.symm) c (Φ '' Rl) (range fun s => Φ (l i s)) (g * axisFlip) ∧
          IsRightOf (p ∘ Φ.symm) c (Φ '' Rr) (range fun s => Φ (l i s)) g) ∧
      ∀ (h : G) (y : ι → ℝ),
        h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) →
        ((∃ e ∈ Rl, h • e ∈ Rl) →
          vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
              (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
            vecSide ρ (γ i) y (h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
              (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) ∧
        ((∃ e ∈ Rr, h • e ∈ Rr) →
          ¬vecSide ρ (γ i) y ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
              (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
            ¬vecSide ρ (γ i) y (h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
              (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) := by
  have hmodel : ∀ y : ι → ℝ, ∀ (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j),
      IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x →
      ∃ Δ : Subgroup SL(2, ℝ), IsUniformization Δ (p ∘ Φ.symm) ∧
      ∀ N, N ∈ Δ ↔ ∃ a : G, ∀ d, mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
          pennerVec T (fun i => Real.exp (y i)) B (a • d) ∨
        mobVec N (pennerVec T (fun i => Real.exp (y i)) B d) =
          -pennerVec T (fun i => Real.exp (y i)) B (a • d) := fun y Φ x hx =>
    exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  obtain ⟨Φ₀, x₀, hx₀, -⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp ((0 : ι → ℝ) i)) fun i => Real.exp_pos _
  obtain ⟨Δ₀, hΔ₀, hmem₀⟩ := hmodel 0 Φ₀ x₀ hx₀
  obtain ⟨Rl', Rr', hpiece, hpair⟩ :=
    exists_left_right_components hS hc hdet hsgn hx₀ hΔ₀ hmem₀ hl hγ hyp i
  have hback : ∀ R' ∈ ({Rl', Rr'} : Set (Set ℍ)),
      IsPiece p c (Φ₀ ⁻¹' R') ∧ range (l i) ⊆ frontier (Φ₀ ⁻¹' R') := fun R' hR' => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpiece R' hR'
    refine ⟨IsPiece.preimage ⟨h1, h2, h3, h4, h5⟩, ?_⟩
    rw [← Φ₀.preimage_frontier]
    rintro _ ⟨s, rfl⟩
    exact h6 ⟨s, rfl⟩
  obtain ⟨hPl, hlRl⟩ := hback Rl' (Or.inl rfl)
  obtain ⟨hPr, hlRr⟩ := hback Rr' (Or.inr rfl)
  set k₀ : G ⧸ Subgroup.zpowers (γ i) := ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
  have hpairy : ∀ (h : G) (y : ι → ℝ), h • k₀ ≠ k₀ →
      ((∃ e ∈ Φ₀ ⁻¹' Rl', h • e ∈ Φ₀ ⁻¹' Rl') →
        vecSide ρ (γ i) y k₀ (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
          vecSide ρ (γ i) y (h • k₀) (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) ∧
      ((∃ e ∈ Φ₀ ⁻¹' Rr', h • e ∈ Φ₀ ⁻¹' Rr') →
        ¬vecSide ρ (γ i) y k₀ (ρ h y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec T B y b)) ∧
          ¬vecSide ρ (γ i) y (h • k₀) (endPlus (axisMat (ρ (γ i) y)) (logVec T B y b))) := by
    intro h y hne
    rw [vecSide_translate_iff hdet hsm hsgn hyp hun (fun _ => hne.symm) b y 0,
      vecSide_endPlus_iff hdet hsm hsgn hyp hun (fun _ => hne) b y 0]
    refine ⟨fun ⟨e, he, hhe⟩ => (hpair h b hne).1 ⟨Φ₀ e, he, ?_⟩,
      fun ⟨e, he, hhe⟩ => (hpair h b hne).2 ⟨Φ₀ e, he, ?_⟩⟩ <;>
      rwa [Φ₀.symm_apply_apply]
  refine ⟨_, _, hPl, hPr, hlRl, hlRr, fun y Φ x hx g t ht hg => ?_, hpairy⟩
  obtain ⟨Δ, hΔ, hmem⟩ := hmodel y Φ x hx
  obtain ⟨hL', hkeep, hneL⟩ :=
    exists_mem_stabiliser hS hc hdet hsgn hl hγ hx₀ hΔ₀ hmem₀ hPl hlRl
  obtain ⟨hR', hkeep', hneR⟩ :=
    exists_mem_stabiliser hS hc hdet hsgn hl hγ hx₀ hΔ₀ hmem₀ hPr hlRr
  exact ⟨(isRightOf_of_vecSide hS hc hdet hsgn hl hγ hyp hx hΔ hmem hPl hlRl hkeep hneL b ht hg).1
      ((hpairy hL' y hneL).1 hkeep).1,
    (isRightOf_of_vecSide hS hc hdet hsgn hl hγ hyp hx hΔ hmem hPr hlRr hkeep' hneR b ht hg).2
      ((hpairy hR' y hneR).2 hkeep').1⟩

end Teichmuller.Penner
