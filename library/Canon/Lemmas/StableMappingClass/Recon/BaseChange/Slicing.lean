/-
Cocycles near compact sets cut into slices by real functions.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Cup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-!
# Slicing cocycles near compact sets

A cocycle is null near a compact set when it is so near the slices by a real function and the
cocycles of one degree less near a slice extend, up to null ones, to the whole set.  Iterating
over real coordinates bounds the degrees of the cocycles near a compact set by the number of the
coordinates and the degrees near their common level sets.

## Main definitions

* `StableMappingClass.Recon.IsNullNear A u`, `StableMappingClass.Recon.IsClosedNear A u`: the
  cochain `u` is null, resp. a cocycle, near `A`.
* `StableMappingClass.Recon.IsExtendableFrom A B k`: near `B` the cocycles of degree `k` come, up
  to null ones, from cocycles near `A`.

## Main results

* `IsNullNear.union`: the gluing step;
* `isNullNear_of_slices`: one function;
* `isNullNear_of_coordinates`, `isNullNear_of_coordinates_of_isExtendable`: several coordinates.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {W : Type u} [TopologicalSpace W] {A B : Set W} {k : ℕ}

/-- The cochain is null on a neighbourhood of `A`. -/
def IsNullNear (A : Set W) (u : singularCochain W ℂ k) : Prop :=
  ∃ N, IsOpen N ∧ A ⊆ N ∧ KillsRelCycles univ N u

/-- The cochain is a cocycle on a neighbourhood of `A`. -/
def IsClosedNear (A : Set W) (u : singularCochain W ℂ k) : Prop :=
  ∃ N, IsOpen N ∧ A ⊆ N ∧ IsRelCocycleOn univ N u

/-- Near `B` the cocycles of degree `k` come, up to null ones, from cocycles near `A`. -/
def IsExtendableFrom (A B : Set W) (k : ℕ) : Prop :=
  ∀ w : singularCochain W ℂ k, IsClosedNear B w →
    ∃ w' : singularCochain W ℂ k, IsClosedNear A w' ∧ IsNullNear B (w - w')

/-- Null near a set is null near its subsets. -/
theorem IsNullNear.mono {u : singularCochain W ℂ k} (h : IsNullNear B u) (hAB : A ⊆ B) :
    IsNullNear A u :=
  let ⟨N, hN, hBN, hk⟩ := h
  ⟨N, hN, hAB.trans hBN, hk⟩

/-- A cocycle near a set is one near its subsets. -/
theorem IsClosedNear.mono {u : singularCochain W ℂ k} (h : IsClosedNear B u) (hAB : A ⊆ B) :
    IsClosedNear A u :=
  let ⟨N, hN, hBN, hu⟩ := h
  ⟨N, hN, hAB.trans hBN, hu⟩

/-- Near the empty set every cochain is null. -/
theorem isNullNear_empty (u : singularCochain W ℂ k) : IsNullNear (∅ : Set W) u :=
  ⟨∅, isOpen_empty, Subset.rfl, killsRelCycles_empty u⟩

/-- The zero cochain is a cocycle near every set. -/
theorem isClosedNear_zero (A : Set W) : IsClosedNear A (0 : singularCochain W ℂ k) :=
  ⟨univ, isOpen_univ, subset_univ A, isRelCocycleOn_univ_iff.2 (by
    rw [map_zero]
    exact isVanishingOn_zero _ _)⟩

/-- When the cocycles near `B` are null they extend. -/
theorem isExtendableFrom_of_isNullNear
    (h : ∀ w : singularCochain W ℂ k, IsClosedNear B w → IsNullNear B w) :
    IsExtendableFrom A B k := fun w hw => ⟨0, isClosedNear_zero A, by rw [sub_zero]; exact h w hw⟩

/-- A combination of cocycles near `A` is one. -/
theorem IsClosedNear.sub {u v : singularCochain W ℂ k} (hu : IsClosedNear A u)
    (hv : IsClosedNear A v) : IsClosedNear A (u - v) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  obtain ⟨M, hM, hAM, hv⟩ := hv
  refine ⟨N ∩ M, hN.inter hM, subset_inter hAN hAM, isRelCocycleOn_univ_iff.2 ?_⟩
  rw [map_sub]
  exact (hu.2.mono inter_subset_left).sub (hv.2.mono inter_subset_right)

/-- Differences of cochains null near `A` are null. -/
theorem IsNullNear.sub {u v : singularCochain W ℂ k} (hu : IsNullNear A u)
    (hv : IsNullNear A v) : IsNullNear A (u - v) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  obtain ⟨M, hM, hAM, hv⟩ := hv
  exact ⟨N ∩ M, hN.inter hM, subset_inter hAN hAM,
    killsRelCycles_sub (KillsRelCycles.mono hu inter_subset_left)
      (KillsRelCycles.mono hv inter_subset_right)⟩

/-- Sums of cocycles near `A` are cocycles. -/
theorem IsClosedNear.add {u v : singularCochain W ℂ k} (hu : IsClosedNear A u)
    (hv : IsClosedNear A v) : IsClosedNear A (u + v) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  obtain ⟨M, hM, hAM, hv⟩ := hv
  refine ⟨N ∩ M, hN.inter hM, subset_inter hAN hAM, isRelCocycleOn_univ_iff.2 ?_⟩
  rw [map_add]
  exact (hu.2.mono inter_subset_left).add (hv.2.mono inter_subset_right)

/-- A cochain vanishing on a neighbourhood is null. -/
theorem isNullNear_of_isVanishingOn {u : singularCochain W ℂ k} {N : Set W} (hN : IsOpen N)
    (hAN : A ⊆ N) (h : IsVanishingOn u N) : IsNullNear A u :=
  ⟨N, hN, hAN, killsRelCycles_of_isVanishingOn h⟩

/-- The zero cochain is null near every set. -/
theorem isNullNear_zero (A : Set W) : IsNullNear A (0 : singularCochain W ℂ k) :=
  isNullNear_of_isVanishingOn isOpen_univ (subset_univ A) (isVanishingOn_zero _ _)

/-- Sums of cochains null near `A` are null. -/
theorem IsNullNear.add {u v : singularCochain W ℂ k} (hu : IsNullNear A u)
    (hv : IsNullNear A v) : IsNullNear A (u + v) := by
  have := hu.sub ((isNullNear_zero A).sub hv)
  rwa [zero_sub, sub_neg_eq_add] at this

/-- Multiples of cochains null near `A` are null. -/
theorem IsNullNear.smul {u : singularCochain W ℂ k} (r : ℂ) (hu : IsNullNear A u) :
    IsNullNear A (r • u) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  exact ⟨N, hN, hAN, fun z hz hdz => by
    rw [linearCombination_smul_cochain, hu z hz hdz, smul_zero]⟩

/-- Finite sums of cochains null near `A` are null. -/
theorem isNullNear_sum {ι : Type*} (s : Finset ι) {u : ι → singularCochain W ℂ k}
    (h : ∀ i ∈ s, IsNullNear A (u i)) : IsNullNear A (∑ i ∈ s, u i) :=
  Finset.sum_induction u _ (fun _ _ => IsNullNear.add) (isNullNear_zero A) h

/-- Multiples of cocycles near `A` are cocycles. -/
theorem IsClosedNear.smul {u : singularCochain W ℂ k} (r : ℂ) (hu : IsClosedNear A u) :
    IsClosedNear A (r • u) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  refine ⟨N, hN, hAN, isRelCocycleOn_univ_iff.2 ?_⟩
  rw [map_smul]
  exact hu.2.smul r

/-- Finite sums of cocycles near `A` are cocycles. -/
theorem isClosedNear_sum {ι : Type*} (s : Finset ι) {u : ι → singularCochain W ℂ k}
    (h : ∀ i ∈ s, IsClosedNear A (u i)) : IsClosedNear A (∑ i ∈ s, u i) :=
  Finset.sum_induction u _ (fun _ _ => IsClosedNear.add) (isClosedNear_zero A) h

/-- Pull-backs of cochains null near a set are null near its preimage. -/
theorem IsNullNear.transport {V : Type*} [TopologicalSpace V] (f : C(V, W))
    {u : singularCochain W ℂ k} (hu : IsNullNear A u) :
    IsNullNear (f ⁻¹' A) (singularCochainTransport ℂ f k u) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  refine ⟨f ⁻¹' N, hN.preimage f.continuous, preimage_mono hAN, fun z hz hdz => ?_⟩
  have hdz0 : singularChainBoundary V k z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint
      (disjoint_left.2 fun x hx _ => hx.2 (mem_univ x)) hdz hdz
  rw [← linearCombination_singularChainTransport (R := ℂ)]
  refine hu _ (singularChainTransport_mem (fun y hy => hy) hz) ?_
  rw [singularChainBoundary_transport_eq_zero f hdz0]
  exact Submodule.zero_mem _

/-- Pull-backs of cocycles near a set are cocycles near its preimage. -/
theorem IsClosedNear.transport {V : Type*} [TopologicalSpace V] (f : C(V, W))
    {u : singularCochain W ℂ k} (hu : IsClosedNear A u) :
    IsClosedNear (f ⁻¹' A) (singularCochainTransport ℂ f k u) := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  refine ⟨f ⁻¹' N, hN.preimage f.continuous, preimage_mono hAN, isRelCocycleOn_univ_iff.2 ?_⟩
  rw [← singularCochainTransport_singularCoboundary]
  exact isVanishingOn_transport f hu.2

variable [T2Space W]

/-- A cocycle near `A`, null near `A ∩ B`, extends by zero to a cocycle near `A ∪ B`. -/
theorem exists_isClosedNear_union {u : singularCochain W ℂ k} (hA : IsCompact A)
    (hB : IsCompact B) (hu : IsClosedNear A u) (h : IsNullNear (A ∩ B) u) :
    ∃ u' : singularCochain W ℂ k, IsClosedNear (A ∪ B) u' ∧ IsNullNear A (u' - u) ∧
      IsNullNear B u' := by
  obtain ⟨N, hN, hAN, hu⟩ := hu
  obtain ⟨M, hM, hABM, hk⟩ := h
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, -, hW⟩ :=
    exists_shrink hA hB hN hAN isOpen_univ (subset_univ B) hM hABM
  obtain ⟨d, hd, h₁, h₂⟩ := exists_glue hW₁ hW₂ (hu.mono hW₁N)
    (c' := (0 : singularCochain W ℂ k))
    (isRelCocycleOn_univ_iff.2 (by rw [map_zero]; exact isVanishingOn_zero _ _))
    (by rw [sub_zero]; exact hk.mono hW)
  refine ⟨d, ⟨W₁ ∪ W₂, hW₁.union hW₂, union_subset_union hAW hBW, hd⟩, ⟨W₁, hW₁, hAW, h₁⟩,
    W₂, hW₂, hBW, ?_⟩
  rwa [sub_zero] at h₂

/-- **The gluing step.**  Null near two compact sets is null near their union when the cocycles
of one degree less near the intersection extend to the first. -/
theorem IsNullNear.union {u : singularCochain W ℂ (k + 1)} (hA : IsCompact A) (hB : IsCompact B)
    (hu : IsClosedNear (A ∪ B) u) (h₁ : IsNullNear A u) (h₂ : IsNullNear B u)
    (hext : IsExtendableFrom A (A ∩ B) k) : IsNullNear (A ∪ B) u := by
  obtain ⟨N, hN, hABN, hu⟩ := hu
  obtain ⟨N₁, hN₁, hAN₁, hk₁⟩ := h₁
  obtain ⟨N₂, hN₂, hBN₂, hk₂⟩ := h₂
  obtain ⟨β₁, -, hβ₁⟩ := hk₁.exists_primitive
  obtain ⟨β₂, -, hβ₂⟩ := hk₂.exists_primitive
  have hw : IsClosedNear (A ∩ B) (β₁ - β₂) := by
    refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, inter_subset_inter hAN₁ hBN₂,
      isRelCocycleOn_univ_iff.2 ?_⟩
    rw [map_sub]
    have := (hβ₂.mono (T := N₁ ∩ N₂) inter_subset_right).sub
      (hβ₁.mono (T := N₁ ∩ N₂) inter_subset_left)
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨w', ⟨N₃, hN₃, hAN₃, hw'⟩, M, hM, hABM, hk⟩ := hext _ hw
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB ((hN₁.inter hN₃).inter hN) (subset_inter (subset_inter hAN₁ hAN₃)
      (subset_union_left.trans hABN)) (hN₂.inter hN) (subset_inter hBN₂
      (subset_union_right.trans hABN)) hM hABM
  refine ⟨W₁ ∪ W₂, hW₁.union hW₂, union_subset_union hAW hBW,
    KillsRelCycles.union_of_primitives isClosed_univ hW₁ hW₂
      (hu.mono (union_subset (hW₁N.trans inter_subset_right) (hW₂N.trans inter_subset_right)))
      (β := β₁ - w') (isVanishingOn_sdiff_univ _ W₁) ?_ (isVanishingOn_sdiff_univ β₂ W₂)
      (hβ₂.mono (hW₂N.trans inter_subset_left)) ?_⟩
  · have h := (hβ₁.mono (hW₁N.trans (inter_subset_left.trans inter_subset_left))).add
      (hw'.2.mono (hW₁N.trans (inter_subset_left.trans inter_subset_right)))
    rw [map_sub]
    rwa [sub_add] at h
  · rw [sub_right_comm]
    exact hk.mono hW

omit [T2Space W] in
/-- A neighbourhood of a slice of a compact set contains the slices nearby. -/
theorem exists_pos_inter_preimage_subset {φ : W → ℝ} (hA : IsCompact A) (hφ : ContinuousOn φ A)
    {N : Set W} (hN : IsOpen N) {t : ℝ} (ht : A ∩ φ ⁻¹' {t} ⊆ N) :
    ∃ δ > 0, A ∩ φ ⁻¹' Metric.ball t δ ⊆ N := by
  have hC : IsCompact (φ '' (A \ N)) := (hA.diff hN).image_of_continuousOn (hφ.mono sdiff_subset)
  have htC : t ∉ φ '' (A \ N) := fun ⟨x, hx, hxt⟩ => hx.2 (ht ⟨hx.1, hxt⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl t htC
  exact ⟨δ, hδ, fun x hx => by_contra fun hxN => hball hx.2 ⟨x, ⟨hx.1, hxN⟩, rfl⟩⟩

/-- **Slices by one function.**  A cocycle near a compact set null near every slice is null when
the cocycles of one degree less near the slices extend. -/
theorem isNullNear_of_slices {φ : W → ℝ} (hA : IsCompact A) (hφ : ContinuousOn φ A)
    {u : singularCochain W ℂ (k + 1)} (hu : IsClosedNear A u)
    (hnull : ∀ t, IsNullNear (A ∩ φ ⁻¹' {t}) u)
    (hext : ∀ t, IsExtendableFrom A (A ∩ φ ⁻¹' {t}) k) : IsNullNear A u := by
  have hcompact : ∀ C : Set ℝ, IsClosed C → IsCompact (A ∩ φ ⁻¹' C) := fun C hC =>
    hA.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hA.isClosed hC) inter_subset_left
  -- the bands null near themselves
  have hband : ∀ t, ∃ δ > 0, IsNullNear (A ∩ φ ⁻¹' Metric.ball t δ) u := fun t => by
    obtain ⟨N, hN, hsub, hk⟩ := hnull t
    obtain ⟨δ, hδ, hδN⟩ := exists_pos_inter_preimage_subset hA hφ hN hsub
    exact ⟨δ, hδ, N, hN, hδN, hk⟩
  choose δ hδ hδnull using hband
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (hA.image_of_continuousOn hφ)
    (c := fun t => Metric.ball t (δ t)) (fun _ => Metric.isOpen_ball)
    fun t _ => mem_iUnion.2 ⟨t, Metric.mem_ball_self (hδ t)⟩
  obtain ⟨R, hR⟩ := (hA.image_of_continuousOn hφ).isBounded.subset_closedBall 0
  have hsmall : ∀ a b : ℝ, b - a < η → IsNullNear (A ∩ φ ⁻¹' Icc a b) u := fun a b hab => by
    by_cases hne : ∃ x ∈ A, φ x ∈ Icc a b
    · obtain ⟨x, hx, hxab⟩ := hne
      obtain ⟨i, hi⟩ := hleb (φ x) (mem_image_of_mem φ hx)
      refine (hδnull i).mono fun y hy => ⟨hy.1, hi ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.2.1, hy.2.2, hxab.1, hxab.2],
        by linarith [hy.2.1, hy.2.2, hxab.1, hxab.2]⟩
    · exact (isNullNear_empty u).mono fun y hy => hne ⟨y, hy.1, hy.2⟩
  -- one band after the other
  have hsteps : ∀ m : ℕ, IsNullNear (A ∩ φ ⁻¹' Icc (-R) (-R + m * (η / 2))) u := fun m => by
    induction m with
    | zero => exact hsmall _ _ (by simp [hη])
    | succ m ih =>
      set a := -R + m * (η / 2)
      have hb : -R + ((m + 1 : ℕ) : ℝ) * (η / 2) = a + η / 2 := by push_cast; ring
      have ha : -R ≤ a := le_add_of_nonneg_right (by positivity)
      rw [hb]
      have hunion : A ∩ φ ⁻¹' Icc (-R) (a + η / 2) =
          A ∩ φ ⁻¹' Icc (-R) a ∪ A ∩ φ ⁻¹' Icc a (a + η / 2) := by
        rw [← inter_union_distrib_left, ← preimage_union, Icc_union_Icc_eq_Icc ha (by linarith)]
      have hinter : A ∩ φ ⁻¹' Icc (-R) a ∩ (A ∩ φ ⁻¹' Icc a (a + η / 2)) = A ∩ φ ⁻¹' {a} := by
        rw [← inter_inter_distrib_left, ← preimage_inter,
          Icc_inter_Icc_eq_singleton ha (by linarith)]
      rw [hunion]
      refine IsNullNear.union (hcompact _ isClosed_Icc) (hcompact _ isClosed_Icc)
        (hu.mono (union_subset inter_subset_left inter_subset_left)) ih
        (hsmall _ _ (by linarith)) ?_
      rw [hinter]
      intro w hw
      obtain ⟨w', hw', hww⟩ := hext a w hw
      exact ⟨w', hw'.mono inter_subset_left, hww⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * R / (η / 2))
  refine (hsteps m).mono fun x hx => ⟨hx, ?_⟩
  have h := hR (mem_image_of_mem φ hx)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h
  rw [div_le_iff₀ (by positivity)] at hm
  exact ⟨h.1, by linarith [h.2]⟩

/-- **Several coordinates.**  Let the cocycles of degree at least `b` be null near the common
level sets of `m` functions in a compact set.  Those of degree at least `m + b` are null near
it. -/
theorem isNullNear_of_coordinates {m b : ℕ} {f : W → Fin m → ℝ} (hA : IsCompact A)
    (hf : ContinuousOn f A)
    (h : ∀ c, ∀ j, b ≤ j → ∀ w : singularCochain W ℂ j, IsClosedNear (A ∩ f ⁻¹' {c}) w →
      IsNullNear (A ∩ f ⁻¹' {c}) w)
    (hk : m + b ≤ k) {u : singularCochain W ℂ k} (hu : IsClosedNear A u) : IsNullNear A u := by
  induction m generalizing A k with
  | zero =>
    have hA' : A ∩ f ⁻¹' {Fin.elim0} = A :=
      inter_eq_left.2 fun x _ => Subsingleton.elim (f x) _
    have := h Fin.elim0 k (by simpa using hk) u
    rw [hA'] at this
    exact this hu
  | succ m ih =>
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hφ : ContinuousOn (fun x => f x 0) A := (continuous_apply 0).comp_continuousOn hf
    have hf' : ContinuousOn (fun x => Fin.tail (f x)) A :=
      (continuous_pi fun j : Fin m => continuous_apply (Fin.succ j)).comp_continuousOn hf
    have hslice : ∀ t : ℝ, ∀ j, m + b ≤ j → ∀ w : singularCochain W ℂ j,
        IsClosedNear (A ∩ (fun x => f x 0) ⁻¹' {t}) w →
          IsNullNear (A ∩ (fun x => f x 0) ⁻¹' {t}) w := by
      intro t j hj w hw
      refine ih (hA.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hA.isClosed
        isClosed_singleton) inter_subset_left) (hf'.mono inter_subset_left) (fun c l hl v hv => ?_)
        hj hw
      have heq : A ∩ (fun x => f x 0) ⁻¹' {t} ∩ (fun x => Fin.tail (f x)) ⁻¹' {c} =
          A ∩ f ⁻¹' {Fin.cons t c} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
        refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => ?_⟩
        · rw [← Fin.cons_self_tail (f x), hx.1, hx.2]
        · rw [hx]
          exact ⟨Fin.cons_zero _ _, Fin.tail_cons _ _⟩
      rw [heq] at hv ⊢
      exact h _ l hl v hv
    exact isNullNear_of_slices hA hφ hu
      (fun t => hslice t (i + 1) (by omega) u (hu.mono inter_subset_left))
      fun t => isExtendableFrom_of_isNullNear (hslice t i (by omega))

/-- **The top degree.**  Let the cocycles of degree above `b` be null near the common level sets
of `m + 1` functions in a compact set and those of degree `b` extend.  Those of degree `m + 1 + b`
are null near it. -/
theorem isNullNear_of_coordinates_of_isExtendable {m b : ℕ} {f : W → Fin (m + 1) → ℝ}
    (hA : IsCompact A) (hf : ContinuousOn f A)
    (h : ∀ c, ∀ j, b < j → ∀ w : singularCochain W ℂ j, IsClosedNear (A ∩ f ⁻¹' {c}) w →
      IsNullNear (A ∩ f ⁻¹' {c}) w)
    (hext : ∀ c, IsExtendableFrom A (A ∩ f ⁻¹' {c}) b) (hk : k = m + 1 + b)
    {u : singularCochain W ℂ k} (hu : IsClosedNear A u) : IsNullNear A u := by
  induction m generalizing A k with
  | zero =>
    subst hk
    obtain ⟨i, hi⟩ : ∃ i, 0 + 1 + b = i + 1 := ⟨b, by omega⟩
    revert u
    rw [hi]
    intro u hu
    have hφ : ContinuousOn (fun x => f x 0) A := (continuous_apply 0).comp_continuousOn hf
    have heq : ∀ t : ℝ, A ∩ (fun x => f x 0) ⁻¹' {t} = A ∩ f ⁻¹' {fun _ => t} := fun t => by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right fun _ => ⟨fun hx => funext fun j => by rw [Fin.fin_one_eq_zero j, hx],
        fun hx => by rw [hx]⟩
    refine isNullNear_of_slices hA hφ hu (fun t => ?_) fun t => ?_
    · rw [heq]
      exact h _ _ (by omega) u (hu.mono inter_subset_left)
    · rw [heq, show i = b by omega]
      exact hext _
  | succ m ih =>
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hφ : ContinuousOn (fun x => f x 0) A := (continuous_apply 0).comp_continuousOn hf
    have hf' : ContinuousOn (fun x => Fin.tail (f x)) A :=
      (continuous_pi fun j : Fin (m + 1) => continuous_apply (Fin.succ j)).comp_continuousOn hf
    have hAt : ∀ t, IsCompact (A ∩ (fun x => f x 0) ⁻¹' {t}) := fun t =>
      hA.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hA.isClosed isClosed_singleton)
        inter_subset_left
    have heq : ∀ t c, A ∩ (fun x => f x 0) ⁻¹' {t} ∩ (fun x => Fin.tail (f x)) ⁻¹' {c} =
        A ∩ f ⁻¹' {Fin.cons t c} := fun t c => by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
      refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => ?_⟩
      · rw [← Fin.cons_self_tail (f x), hx.1, hx.2]
      · rw [hx]
        exact ⟨Fin.cons_zero _ _, Fin.tail_cons _ _⟩
    refine isNullNear_of_slices hA hφ hu (fun t => ?_) fun t =>
      isExtendableFrom_of_isNullNear fun w hw => ih (hAt t) (hf'.mono inter_subset_left)
        (fun c j hj v hv => ?_) (fun c v hv => ?_) (by omega) hw
    · refine isNullNear_of_coordinates (b := b + 1) (hAt t) (hf'.mono inter_subset_left)
        (fun c j hj v hv => ?_) (by omega) (hu.mono inter_subset_left)
      rw [heq] at hv ⊢
      exact h _ j hj v hv
    · rw [heq] at hv ⊢
      exact h _ j hj v hv
    · rw [heq] at hv ⊢
      obtain ⟨v', hv', hvv⟩ := hext _ v hv
      exact ⟨v', hv'.mono inter_subset_left, hvv⟩

/-- Null near finitely many pairwise disjoint compact sets is null near their union. -/
theorem isNullNear_biUnion_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {F : ι → Set W}
    (hF : ∀ i ∈ s, IsCompact (F i)) (hd : (s : Set ι).PairwiseDisjoint F)
    {u : singularCochain W ℂ (k + 1)} (hu : IsClosedNear (⋃ i ∈ s, F i) u)
    (h : ∀ i ∈ s, IsNullNear (F i) u) : IsNullNear (⋃ i ∈ s, F i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isNullNear_empty u).mono (by simp)
  | @insert i s hi ih =>
    simp only [Finset.set_biUnion_insert] at hu ⊢
    refine IsNullNear.union (hF i (Finset.mem_insert_self i s))
      (s.isCompact_biUnion fun j hj => hF j (Finset.mem_insert_of_mem hj)) hu
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) (hd.subset (by simp))
        (hu.mono subset_union_right) fun j hj => h j (Finset.mem_insert_of_mem hj))
      (isExtendableFrom_of_isNullNear fun w _ => (isNullNear_empty w).mono fun x hx => ?_)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx.2
    exact disjoint_left.1 (hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
      fun e => hi (e ▸ hj)) hx.1 hxj

end StableMappingClass.Recon
