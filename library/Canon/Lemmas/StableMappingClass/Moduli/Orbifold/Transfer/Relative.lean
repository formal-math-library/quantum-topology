/-
The transfer for pairs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Chart

/-!
# The transfer for pairs of open sets

For open sets `A ⊆ V` the statements on cycles pass to relative cycles of `(V, A)`, chains carried
by `V` with boundary carried by `A`, by the five lemma with the sum of translates in place of the
projection to the invariant part: every relative cycle of `(V, A)` is, up to a non-zero multiple,
a relative boundary plus the image of a relative cycle of the preimages, and a relative cycle of
the preimages whose image is a relative boundary has a multiple of its sum of translates which is
a relative boundary.

## Main results

* `exists_relativeCycle_lift`, `exists_relativeBoundary_transferSum` in a linear quotient chart.
-/

open AlgebraicTopology Set

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {G : Type*} [Group G] [Fintype G]

section Pair

variable {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y]
  [ContinuousConstSMul G Y] {q : C(Y, X)} {A V : Set X}

/-- Relative cycles of a pair lift when cycles of both sets lift and the sums of translates
detect boundaries on the larger set. -/
theorem exists_lift_of_boundary_mem (hq : ∀ (g : G) y, q (g • y) = q y) (hAV : A ⊆ V) {k : ℕ}
    (hlV : LiftsCycles q V k) (hlA : ∀ j, k = j + 1 → LiftsCycles q A j)
    (hiV : ∀ j, k = j + 1 → DetectsBoundaries G q V j) {z : singularChain X k}
    (hz : z ∈ singularChainsIn X V k)
    (hdz : singularChainBoundary X k z ∈ singularChainsIn X A (k - 1)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ z' ∈ singularChainsIn Y (q ⁻¹' V) k,
      singularChainBoundary Y k z' ∈ singularChainsIn Y (q ⁻¹' A) (k - 1) ∧
      ∃ r ∈ singularChainsIn X V (k + 1), ∃ u ∈ singularChainsIn X A k,
        N • z = singularChainPush k q z' + succBoundary X k r + u := by
  cases k with
  | zero =>
    obtain ⟨N, hN, z', hz', hdz', r, hr, hNz⟩ := hlV z hz rfl
    exact ⟨N, hN, z', hz', by rw [hdz']; exact Submodule.zero_mem _, r, hr, 0,
      Submodule.zero_mem _, by rw [hNz, add_zero]⟩
  | succ j =>
    have hdz₁ : succBoundary X j z ∈ singularChainsIn X A j := hdz
    obtain ⟨M, hM, w', hw', hdw', r, hr, hMw⟩ :=
      hlA j rfl _ hdz₁ (singularChainBoundary_succBoundary j z)
    have hr' : succBoundary X j r = M • succBoundary X j z - singularChainPush j q w' := by
      rw [hMw, add_sub_cancel_left]
    obtain ⟨N₁, hN₁, a', ha', hda'⟩ := hiV j rfl w'
      (singularChainsIn_mono (preimage_mono hAV) _ hw') hdw' (M • z - r)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hz) (singularChainsIn_mono hAV _ hr))
      (by rw [map_sub, map_zsmul, hr']; abel)
    set card : ℤ := (Fintype.card G : ℤ) with hcard
    have hcard0 : card ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
    obtain ⟨P, hP, u', hu', hdu', p, hp, hPu⟩ := hlV
      ((N₁ * card) • (M • z - r) - singularChainPush (j + 1) q a')
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hz)
        (singularChainsIn_mono hAV _ hr)))
        (singularChainPush_mem_singularChainsIn _ q (fun y hy => hy) ha'))
      (show succBoundary X j _ = 0 by
        simp only [map_sub, map_zsmul, succBoundary_singularChainPush, hda',
          singularChainPush_transferSum G hq, hr', ← hcard]
        module)
    refine ⟨P * N₁ * card * M, by simp [hP, hN₁, hM, hcard0], u' + P • a',
      Submodule.add_mem _ hu' (Submodule.smul_mem _ _ ha'), ?_, p, hp, (P * N₁ * card) • r,
      Submodule.smul_mem _ _ hr, ?_⟩
    · show succBoundary Y j (u' + P • a') ∈ singularChainsIn Y (q ⁻¹' A) j
      rw [map_add, map_zsmul, hda', show succBoundary Y j u' = 0 from hdu', zero_add]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (transferSum_mem_singularChainsIn G hq hw'))
    · rw [map_add, map_zsmul]
      linear_combination (norm := module) hPu

/-- The sums of translates detect relative boundaries of a pair when they detect boundaries on
both sets and cycles lift on the smaller set. -/
theorem exists_boundary_add_eq_transferSum (hq : ∀ (g : G) y, q (g • y) = q y) (hAV : A ⊆ V)
    {k : ℕ} (hiV : DetectsBoundaries G q V k)
    (hiA : ∀ j, k = j + 1 → DetectsBoundaries G q A j) (hlA : LiftsCycles q A k)
    {z' : singularChain Y k} (hz' : z' ∈ singularChainsIn Y (q ⁻¹' V) k)
    (hdz' : singularChainBoundary Y k z' ∈ singularChainsIn Y (q ⁻¹' A) (k - 1))
    {c : singularChain X (k + 1)} (hc : c ∈ singularChainsIn X V (k + 1))
    {u : singularChain X k} (hu : u ∈ singularChainsIn X A k)
    (hcu : singularChainPush k q z' = succBoundary X k c + u) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ b ∈ singularChainsIn Y (q ⁻¹' V) (k + 1),
      ∃ u' ∈ singularChainsIn Y (q ⁻¹' A) k,
        succBoundary Y k b + u' = N • transferSum G k z' := by
  set card : ℤ := (Fintype.card G : ℤ) with hcard
  have hcard0 : card ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
  have hdu : singularChainBoundary X k u =
      singularChainPush (k - 1) q (singularChainBoundary Y k z') := by
    rw [← singularChainBoundary_singularChainPush, hcu, map_add,
      singularChainBoundary_succBoundary, zero_add]
  obtain ⟨N, hN, f, hf, hdf⟩ : ∃ N : ℤ, N ≠ 0 ∧ ∃ f ∈ singularChainsIn Y (q ⁻¹' A) k,
      singularChainBoundary Y k f = N • transferSum G (k - 1) (singularChainBoundary Y k z') := by
    cases k with
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp [singularChainBoundary]⟩
    | succ j =>
      have hw : succBoundary Y j z' ∈ singularChainsIn Y (q ⁻¹' A) j := hdz'
      have hdu' : succBoundary X j u = singularChainPush j q (succBoundary Y j z') := hdu
      obtain ⟨N, hN, f, hf, hdf⟩ :=
        hiA j rfl _ hw (singularChainBoundary_succBoundary j z') u hu hdu'
      exact ⟨N, hN, f, hf, hdf⟩
  have hy : (N * card) • u - singularChainPush k q f ∈ singularChainsIn X A k :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hu)
      (singularChainPush_mem_singularChainsIn k q (fun y hy => hy) hf)
  obtain ⟨M, hM, h, hh, hdh, r, hr, hMy⟩ := hlA _ hy (by
    rw [map_sub, map_zsmul, hdu, singularChainBoundary_singularChainPush, hdf, map_zsmul,
      singularChainPush_transferSum G hq, smul_smul, ← hcard, sub_self])
  have hmono : ∀ {x : singularChain Y k}, x ∈ singularChainsIn Y (q ⁻¹' A) k →
      x ∈ singularChainsIn Y (q ⁻¹' V) k :=
    fun hx => singularChainsIn_mono (preimage_mono hAV) _ hx
  obtain ⟨P, hP, b, hb, hdb⟩ := hiV ((M * N) • transferSum G k z' - M • f - h)
    (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (transferSum_mem_singularChainsIn G hq hz'))
      (Submodule.smul_mem _ _ (hmono hf))) (hmono hh))
    (by
      rw [map_sub, map_sub, map_zsmul, map_zsmul, singularChainBoundary_transferSum, hdf, hdh,
        smul_smul, sub_self, sub_zero])
    ((M * N * card) • c + r)
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hc) (singularChainsIn_mono hAV _ hr))
    (by
      simp only [map_add, map_sub, map_zsmul, singularChainPush_transferSum G hq, hcu, ← hcard]
      linear_combination (norm := module) -hMy)
  refine ⟨P * (M * N * card), by simp [hP, hM, hN, hcard0], b, hb,
    P • (M • transferSum G k f + transferSum G k h), Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (transferSum_mem_singularChainsIn G hq hf))
        (transferSum_mem_singularChainsIn G hq hh)), ?_⟩
  rw [hdb, map_sub, map_sub, map_zsmul, map_zsmul, transferSum_transferSum]
  module

end Pair

section Chart

variable {Y X : Type u} {E : Type*} [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y]
  [ContinuousConstSMul G Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Y → E}
  {L : G → E →L[ℝ] E} {q : C(Y, X)} {A V : Set X}

/-- **Relative cycles lift in a linear quotient chart**: up to a non-zero multiple, a chain of the
open set `V` with boundary in the open subset `A` is the image of a chain of the preimage of `V`
with boundary in that of `A`, plus a boundary in `V` and a chain in `A`. -/
theorem exists_relativeCycle_lift (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (hA : IsOpen A) (hV : IsOpen V) (hAV : A ⊆ V)
    (hVq : V ⊆ range q) {k : ℕ} {z : singularChain X k} (hz : z ∈ singularChainsIn X V k)
    (hdz : singularChainBoundary X k z ∈ singularChainsIn X A (k - 1)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ z' ∈ singularChainsIn Y (q ⁻¹' V) k,
      singularChainBoundary Y k z' ∈ singularChainsIn Y (q ⁻¹' A) (k - 1) ∧
      ∃ r ∈ singularChainsIn X V (k + 1), ∃ u ∈ singularChainsIn X A k,
        N • z = singularChainPush k q z' + succBoundary X k r + u :=
  exists_lift_of_boundary_mem (fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm) hAV
    (liftsCycles_and_detectsBoundaries hι hL hopen hfib hV hVq k).1
    (fun j _ => (liftsCycles_and_detectsBoundaries hι hL hopen hfib hA (hAV.trans hVq) j).1)
    (fun j _ => (liftsCycles_and_detectsBoundaries hι hL hopen hfib hV hVq j).2) hz hdz

/-- **Sums of translates detect relative boundaries in a linear quotient chart**: a chain of the
preimage of `V` with boundary in that of `A`, whose image is a boundary in `V` plus a chain in
`A`, has a non-zero multiple of its sum of translates of the same form in the preimages. -/
theorem exists_relativeBoundary_transferSum (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) (hopen : IsOpenMap q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (hA : IsOpen A) (hV : IsOpen V) (hAV : A ⊆ V)
    (hVq : V ⊆ range q) {k : ℕ} {z' : singularChain Y k}
    (hz' : z' ∈ singularChainsIn Y (q ⁻¹' V) k)
    (hdz' : singularChainBoundary Y k z' ∈ singularChainsIn Y (q ⁻¹' A) (k - 1))
    {c : singularChain X (k + 1)} (hc : c ∈ singularChainsIn X V (k + 1))
    {u : singularChain X k} (hu : u ∈ singularChainsIn X A k)
    (hcu : singularChainPush k q z' = succBoundary X k c + u) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ b ∈ singularChainsIn Y (q ⁻¹' V) (k + 1),
      ∃ u' ∈ singularChainsIn Y (q ⁻¹' A) k,
        succBoundary Y k b + u' = N • transferSum G k z' :=
  exists_boundary_add_eq_transferSum (fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm) hAV
    (liftsCycles_and_detectsBoundaries hι hL hopen hfib hV hVq k).2
    (fun j _ => (liftsCycles_and_detectsBoundaries hι hL hopen hfib hA (hAV.trans hVq) j).2)
    (liftsCycles_and_detectsBoundaries hι hL hopen hfib hA (hAV.trans hVq) k).1
    hz' hdz' hc hu hcu

end Chart

end StableMappingClass.Moduli
