import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Surfaces split along a transversal level

A compact set that near some curves is a regular level, split along these curves by a second
function transversal to it, has the Euler characteristic of its two sides together. So a surface
has no part of positive Euler characteristic when its two sides have none.

## Main definitions

* `Canon.Sutured.IsLevelSplit`: the hypotheses of a split.
* `Canon.Sutured.EulerNonpos`: no clopen part has positive Euler characteristic.

## Main results

* `Canon.Sutured.IsLevelSplit.hasEulerChar`
* `Canon.Sutured.EulerNonpos.of_isLevelSplit`, `Canon.Sutured.EulerNonpos.sphereFree`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The closed sets `A` and `B` cover `T` and meet only in the open set `O`, in which `T` is the
level `G = 0`, transversal to `s`, and `s` tells the two apart. -/
structure IsLevelSplit (T A B O : Set N) (G s : N → ℝ) : Prop where
  isOpen : IsOpen O
  contMDiff_fst : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G
  contMDiff_snd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  isCompact : IsCompact T
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = T
  inter_subset : A ∩ B ⊆ O
  mem_iff : ∀ x ∈ O, x ∈ T ↔ G x = 0
  left_iff : ∀ x ∈ O, x ∈ T → (x ∈ A ↔ s x ≤ 0)
  right_iff : ∀ x ∈ O, x ∈ T → (x ∈ B ↔ 0 ≤ s x)
  transverse : ∀ x ∈ A ∩ B, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (s y, G y)) x)

/-- Every closed and relatively open part of the set has an Euler characteristic, and it is not
positive. -/
def EulerNonpos (X : Set N) : Prop :=
  ∀ S ⊆ X, IsClosed S → (∃ O, IsOpen O ∧ S = X ∩ O) → ∃ χ, HasEulerChar S χ ∧ χ ≤ 0

namespace IsLevelSplit

variable {T A B O : Set N} {G s : N → ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The level cut out on a closed relatively open part is split in the same way. -/
theorem restrict [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (h : IsLevelSplit T A B O G s)
    {S U : Set N} (hS : IsClosed S) (hU : IsOpen U) (hSU : S = T ∩ U) :
    IsLevelSplit S (S ∩ A) (S ∩ B) (O ∩ U) G s where
  isOpen := h.isOpen.inter hU
  contMDiff_fst := h.contMDiff_fst
  contMDiff_snd := h.contMDiff_snd
  isCompact := h.isCompact.of_isClosed_subset hS (hSU ▸ inter_subset_left)
  isClosed_left := hS.inter h.isClosed_left
  isClosed_right := hS.inter h.isClosed_right
  union_eq := by
    rw [← inter_union_distrib_left, h.union_eq, inter_eq_left]
    exact hSU ▸ inter_subset_left
  inter_subset := fun x hx => ⟨h.inter_subset ⟨hx.1.2, hx.2.2⟩, (hSU ▸ hx.1.1 :).2⟩
  mem_iff := fun x hx => by rw [hSU]; exact ⟨fun hT => (h.mem_iff x hx.1).1 hT.1,
    fun h0 => ⟨(h.mem_iff x hx.1).2 h0, hx.2⟩⟩
  left_iff := fun x hx hT => ⟨fun hA => (h.left_iff x hx.1 (hSU ▸ hT :).1).1 hA.2,
    fun h0 => ⟨hT, (h.left_iff x hx.1 (hSU ▸ hT :).1).2 h0⟩⟩
  right_iff := fun x hx hT => ⟨fun hB => (h.right_iff x hx.1 (hSU ▸ hT :).1).1 hB.2,
    fun h0 => ⟨hT, (h.right_iff x hx.1 (hSU ▸ hT :).1).2 h0⟩⟩
  transverse := fun x hx => h.transverse x ⟨hx.1.2, hx.2.2⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The Euler characteristics of the two sides add up. -/
theorem hasEulerChar (h : IsLevelSplit T A B O G s) {a b : ℤ} (ha : HasEulerChar A a)
    (hb : HasEulerChar B b) : HasEulerChar T (a + b) := by
  set Y : Set N := A ∩ B
  have hAT : A ⊆ T := h.union_eq ▸ subset_union_left
  have hBT : B ⊆ T := h.union_eq ▸ subset_union_right
  have hY : IsCompact Y := (h.isCompact.of_isClosed_subset h.isClosed_left hAT).inter_right
    h.isClosed_right
  have hY0 : ∀ x ∈ Y, s x = 0 ∧ G x = 0 := fun x hx =>
    ⟨le_antisymm ((h.left_iff x (h.inter_subset hx) (hAT hx.1)).1 hx.1)
      ((h.right_iff x (h.inter_subset hx) (hAT hx.1)).1 hx.2),
      (h.mem_iff x (h.inter_subset hx)).1 (hAT hx.1)⟩
  have hYeq : Y = O ∩ (fun y => (s y, G y)) ⁻¹' {0} := by
    ext x
    refine ⟨fun hx => ⟨h.inter_subset hx, Prod.ext (hY0 x hx).1 (hY0 x hx).2⟩,
      fun ⟨hxO, hx⟩ => ?_⟩
    have hs : s x = 0 := congrArg Prod.fst hx
    have hT : x ∈ T := (h.mem_iff x hxO).2 (congrArg Prod.snd hx)
    exact ⟨(h.left_iff x hxO hT).2 hs.le, (h.right_iff x hxO hT).2 hs.ge⟩
  have hc : HasEulerChar Y 0 := hasEulerChar_level_pair
    (h.contMDiff_snd.prodMk_space h.contMDiff_fst) hY h.isOpen hYeq h.transverse
  have hs0 : ∀ x ∈ Y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x ≠ 0 := fun x hx h0 => by
    obtain ⟨v, hv⟩ := h.transverse x hx ((1 : ℝ), (0 : ℝ))
    have := (mfderiv_pair_apply (h.contMDiff_snd.mdifferentiableAt (by simp))
      (h.contMDiff_fst.mdifferentiableAt (by simp)) v).symm.trans hv
    rw [h0] at this
    exact zero_ne_one (α := ℝ) (congrArg Prod.fst this)
  obtain ⟨Φ, X, V, hΦ, hV, hYV, hsX, hGX⟩ := exists_crossing_flow h.contMDiff_snd h.contMDiff_fst
    hY isClosed_univ hs0 fun x hx => h.transverse x hx.1
  obtain ⟨V₁, ε, hV₁, hYV₁, hε, hlin⟩ := exists_radius_flow hΦ h.contMDiff_snd hY
    (hV.inter h.isOpen) (subset_inter hYV h.inter_subset) fun y hy => hsX y hy.1
  have hkeep : ∀ z ∈ V₁, ∀ t, |t| ≤ ε → G (Φ t z) = G z := fun z hz t ht => by
    simpa using hΦ.apply_eq_add_mul h.contMDiff_fst (c := 0) fun r hr =>
      hGX _ (hlin z hz r ((abs_le_abs_of_mem_uIcc_zero hr).trans ht)).1.1 (mem_univ _)
  obtain ⟨d₀, hd₀, hdV⟩ := exists_pos_forall_abs_le (eventually_forall_mem_flow hΦ hY hV₁ hYV₁)
  set d := min d₀ ε
  have hd : 0 < d := lt_min hd₀ hε
  set W : Set N := V₁ ∩ O ∩ {z | |s z| < d}
  have hW : IsOpen W := (hV₁.inter h.isOpen).inter
    (isOpen_lt h.contMDiff_snd.continuous.abs continuous_const)
  have hmove : ∀ x ∈ Y, ∀ τ, |τ| < d → Φ τ x ∈ T ∩ W ∧ s (Φ τ x) = τ := by
    intro x hx τ hτ
    obtain ⟨⟨-, hO⟩, hs⟩ := hlin x (hYV₁ hx) τ (hτ.le.trans (min_le_right _ _))
    rw [(hY0 x hx).1, zero_add] at hs
    have hG := hkeep x (hYV₁ hx) τ (hτ.le.trans (min_le_right _ _))
    exact ⟨⟨(h.mem_iff _ hO).2 (hG.trans (hY0 x hx).2),
      ⟨hdV τ (hτ.le.trans (min_le_left _ _)) x hx, hO⟩,
      show |s (Φ τ x)| < d by rwa [hs]⟩, hs⟩
  have hback : ∀ z ∈ T ∩ W, |s z| < d ∧ Φ (-s z) z ∈ Y := by
    rintro z ⟨hzT, ⟨hzV, hzO⟩, hzd⟩
    have ht : |(-s z)| ≤ ε := by rw [abs_neg]; exact hzd.le.trans (min_le_right _ _)
    obtain ⟨⟨-, hO⟩, hs⟩ := hlin z hzV _ ht
    rw [add_neg_cancel] at hs
    refine ⟨hzd, hYeq.symm.subset ⟨hO, Prod.ext hs ?_⟩⟩
    exact (hkeep z hzV _ ht).trans ((h.mem_iff z hzO).1 hzT)
  obtain ⟨c, hc', hrange, hcval⟩ :=
    isOpenEmbedding_flowProduct hΦ h.contMDiff_snd.continuous hW hd hmove hback
  let ι : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let e : Y × ℝ → T := fun p => c (p.1, ι p.2)
  have hι0 : (ι 0 : ℝ) = 0 := by
    show ((orderIsoIooNegOneOne ℝ).toHomeomorph 0 : ℝ) = 0
    unfold orderIsoIooNegOneOne
    exact zero_div (1 + |(0 : ℝ)|)
  have hle : ∀ t u, (ι t : ℝ) ≤ ι u ↔ t ≤ u := fun t u =>
    Subtype.coe_le_coe.trans (orderIsoIooNegOneOne ℝ).le_iff_le
  have hsE : ∀ p, (e p : N) ∈ O ∧ s (e p : N) = d * ι p.2 := fun p => by
    have ht : |d * (ι p.2 : ℝ)| < d := by
      rw [abs_mul, abs_of_pos hd]
      exact mul_lt_of_lt_one_right hd (abs_lt.2 (ι p.2).2)
    obtain ⟨h1, h2⟩ := hmove _ p.1.2 _ ht
    rw [hcval]
    exact ⟨h1.2.1.2, h2⟩
  have key := HasEulerChar.of_seam (X := T) (Y := Y) (A := Subtype.val ⁻¹' A)
    (B := Subtype.val ⁻¹' B) (e := e) (h.isClosed_left.preimage continuous_subtype_val)
    (h.isClosed_right.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => (h.union_eq.symm.subset x.2))
    (hc'.comp (Homeomorph.refl Y |>.prodCongr ι).isOpenEmbedding)
    (fun p => by
      rw [mem_preimage, h.left_iff _ (hsE p).1 (e p).2, (hsE p).2, mul_nonpos_iff_pos_imp_nonpos,
        ← hle p.2 0, hι0]
      exact ⟨fun h1 => h1.1 hd, fun h1 => ⟨fun _ => h1, fun _ => hd.le⟩⟩)
    (fun p => by
      rw [mem_preimage, h.right_iff _ (hsE p).1 (e p).2, (hsE p).2, ← hle 0 p.2, hι0]
      exact mul_nonneg_iff_of_pos_left hd)
    (fun x hx => ⟨(⟨x.1, hx⟩, 0), Subtype.ext <| by
      rw [hcval]
      simp [hι0, hΦ.map_zero]⟩)
    (ha.of_homeomorph (subsetHomeomorph hAT)) (hb.of_homeomorph (subsetHomeomorph hBT)) hc
  simpa using key

/-- Disjoint closed sets: the Euler characteristics add up. -/
theorem hasEulerChar_of_disjoint {X₁ X₂ : Set N} (h₁ : IsCompact X₁) (h₂ : IsCompact X₂)
    (hd : Disjoint X₁ X₂) {a b : ℤ} (ha : HasEulerChar X₁ a) (hb : HasEulerChar X₂ b) :
    HasEulerChar ↥(X₁ ∪ X₂) (a + b) :=
  hasEulerChar (O := ∅) (G := 0) (s := 0)
    ⟨isOpen_empty, contMDiff_const, contMDiff_const, h₁.union h₂, h₁.isClosed, h₂.isClosed, rfl,
      fun _ hx => (disjoint_left.1 hd hx.1 hx.2).elim, fun _ hx => hx.elim, fun _ hx => hx.elim,
      fun _ hx => hx.elim, fun _ hx => (disjoint_left.1 hd hx.1 hx.2).elim⟩ ha hb

end IsLevelSplit

namespace EulerNonpos

variable {X Y : Set N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- It passes to closed and relatively open parts. -/
theorem of_relOpen (h : EulerNonpos X) {U : Set N} (hU : IsOpen U) (hXU : Y = X ∩ U) :
    EulerNonpos Y := fun S hS hSc ⟨O, hO, hSO⟩ =>
  h S (hS.trans (hXU ▸ inter_subset_left)) hSc
    ⟨U ∩ O, hU.inter hO, by rw [hSO, hXU, inter_assoc]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The Euler characteristic of the whole. -/
theorem exists_hasEulerChar (h : EulerNonpos X) (hX : IsClosed X) :
    ∃ χ, HasEulerChar X χ ∧ χ ≤ 0 :=
  h X Subset.rfl hX ⟨univ, isOpen_univ, (inter_univ X).symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- It passes to copies of a compact set. -/
theorem of_homeomorph [T2Space N] (h : EulerNonpos X) (hX : IsCompact X) (e : Y ≃ₜ X) :
    EulerNonpos Y := by
  intro S hS hSc ⟨O, hO, hSO⟩
  have := isCompact_iff_compactSpace.1 hX
  have := e.symm.compactSpace
  set A : Set X := e '' (Subtype.val ⁻¹' S)
  obtain ⟨V, hV, hVA⟩ := isOpen_induced_iff.1
    (e.isOpenMap _ (show IsOpen (Subtype.val ⁻¹' S : Set Y) from
      isOpen_induced_iff.2 ⟨O, hO, Set.ext fun y => ⟨fun hy => hSO ▸ ⟨y.2, hy⟩,
        fun hy => (hSO ▸ hy :).2⟩⟩))
  obtain ⟨χ, hχ, hle⟩ := h (Subtype.val '' A) (by rintro _ ⟨y, -, rfl⟩; exact y.2)
    ((e.isClosedMap _ (hSc.preimage continuous_subtype_val)).isCompact.image
      continuous_subtype_val).isClosed ⟨V, hV, by
      rw [← Subtype.image_preimage_coe, hVA]⟩
  let i₁ : (Subtype.val ⁻¹' S : Set Y) ≃ₜ S := (subsetHomeomorph hS).symm
  let i₂ : A ≃ₜ Subtype.val '' A := Topology.IsEmbedding.subtypeVal.homeomorphImage A
  exact ⟨χ, hχ.of_homeomorph (i₂.symm.trans ((e.image _).symm.trans i₁)), hle⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Without positive parts there is no sphere. -/
theorem sphereFree (h : EulerNonpos X) (hX : IsCompact X) [T2Space N] [LocallyConnectedSpace X] :
    SphereFree X := fun x hx => ⟨fun e => by
  have hsub : connectedComponentIn X x ⊆ X := connectedComponentIn_subset X x
  obtain ⟨O, hO, hXO⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have himg : connectedComponentIn X x = X ∩ O := by
    rw [connectedComponentIn_eq_image hx, ← hXO, Subtype.image_preimage_coe]
  have := isCompact_iff_compactSpace.1 hX
  have hcl : IsClosed (connectedComponentIn X x) := by
    rw [connectedComponentIn_eq_image hx]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨χ, hχ, hle⟩ := h _ hsub hcl ⟨O, hO, himg⟩
  have h2 := (hχ.of_homeomorph e).eulerCharacteristic_eq
  rw [eulerCharacteristic_sphere (EuclideanSpace ℝ (Fin 3)) (m := 1) finrank_euclideanSpace_fin]
    at h2
  norm_num at h2
  omega⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {T A B O : Set N} {G s : N → ℝ}

/-- It passes from the two sides of a split to the whole. -/
theorem of_isLevelSplit (hs : IsLevelSplit T A B O G s) (hA : EulerNonpos A)
    (hB : EulerNonpos B) : EulerNonpos T := fun S hST hS ⟨U, hU, hSU⟩ => by
  have part : ∀ {P : Set N}, IsClosed P → P ⊆ T → EulerNonpos P →
      ∃ χ, HasEulerChar ↥(S ∩ P) χ ∧ χ ≤ 0 := fun {P} hP hPT hn =>
    hn _ inter_subset_right (hS.inter hP) ⟨U, hU, by
      rw [hSU, inter_right_comm, inter_eq_right.2 hPT, inter_comm]⟩
  obtain ⟨a, ha, ha0⟩ := part hs.isClosed_left (hs.union_eq ▸ subset_union_left) hA
  obtain ⟨b, hb, hb0⟩ := part hs.isClosed_right (hs.union_eq ▸ subset_union_right) hB
  exact ⟨a + b, (hs.restrict hS hU hSU).hasEulerChar ha hb, add_nonpos ha0 hb0⟩

end EulerNonpos

end Canon.Sutured

end
