/-
Twisted homology at the end of the complement of a closed set is killed by a power of t - 1.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.TwistedTorsion
import Canon.Lemmas.CassonGordon.CyclicCoverBound.LiftSum
import Canon.Lemmas.CassonGordon.Twisted.Components
import Canon.Lemmas.CassonGordon.Twisted.CoverPullback
import Canon.Lemmas.CyclicCover.GermChains
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Homology

/-!
# Twisted homology at the end

Let `S` be a closed set in a compact space, and let the cocycle `a` of the complement have an
infinite cyclic covering as cover, the translations shifting the degree.  Where `t - 1` is
nilpotent of order `l` near `S` in the covering, `(T - 1) ^ l` kills twisted homology at the end:
twisted cycles near `S` are combinations of images of cycles upstairs near `S`.

## Main results

* `FarTopology.CG.Anchor.mem_span_image_cycles_of_subset`: twisted cycles in a subset.
* `FarTopology.CG.Anchor.isKilledAtEnd_of_isShiftNilpotentNear`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
  CyclicCovering
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix (monomial monomial_add)
open Knot.CassonGordon (twistedBoundary multiplier coverMap pushTwisted_single IsCocycleCover
  twistedBoundary_coverMap mem_span_image_cycles coverMap_singularChainPush pullbackProj
  apply_pullbackProj twistedBoundary_mapDomain)

noncomputable section

namespace FarTopology.CG.Anchor

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {m : ℕ} [NeZero m]
  {a : singularCochain X (ZMod m × ℤ) 1} {q : C(E, X)} {b : E → ZMod m × ℤ}

/-- **Twisted cycles in a subset** are spanned by the images of the cycles of the cover over
it. -/
theorem mem_span_image_cycles_of_subset (hb : IsCocycleCover a q b) {V : Set X} {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]}
    (hc : c ∈ twistedChainsIn V n) (hdc : twistedBoundary (multiplier a) n c = 0) :
    c ∈ Submodule.span ℂ[T;T⁻¹] (coverMap q b n ''
      {z | z ∈ singularChainsIn E (q ⁻¹' V) n ∧ singularChainBoundary E n z = 0}) := by
  let k : C(V, X) := subsetInclusion V
  have hk : Topology.IsEmbedding k := Topology.IsEmbedding.subtypeVal
  have hinj : ∀ i, Function.Injective (singularSimplexMap i k) := fun i τ τ' h =>
    ext_toMap fun t => hk.injective (congrArg (fun σ => toMap σ t) h)
  obtain ⟨c₀, rfl⟩ : ∃ c₀, Finsupp.mapDomain (singularSimplexMap n k) c₀ = c := by
    refine ⟨c.comapDomain (singularSimplexMap n k) (hinj n).injOn,
      Finsupp.mapDomain_comapDomain _ (hinj n) c fun σ hσ => ?_⟩
    have h := (Finsupp.mem_supported _ c).1 hc hσ
    exact ⟨restrictSimplex σ h, ext_toMap fun t => toMap_restrictSimplex σ h t⟩
  have hd₀ : twistedBoundary (multiplier fun e => a (singularSimplexMap 1 k e)) n c₀ = 0 := by
    refine Finsupp.mapDomain_injective (hinj (n - 1)) ?_
    rw [Finsupp.mapDomain_zero, ← hdc, twistedBoundary_mapDomain]
  have h := mem_span_image_cycles (hb.comap hk) hd₀
  let L := Finsupp.lmapDomain ℂ[T;T⁻¹] ℂ[T;T⁻¹] (singularSimplexMap n k)
  have h' := Submodule.mem_map_of_mem (f := L) h
  rw [Submodule.map_span] at h'
  refine Submodule.span_mono ?_ h'
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨singularChainPush n (subsetInclusion (q ⁻¹' range k)) z, ⟨?_, by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]⟩, ?_⟩
  · refine singularChainPush_mem_singularChainsIn n (subsetInclusion (q ⁻¹' range k))
      (S := univ) (T := q ⁻¹' V) (fun e _ => ?_)
      ((mem_singularChainsIn_iff (S := univ) z).2 fun _ _ _ => mem_univ _)
    obtain ⟨v, hv⟩ : q (e : E) ∈ range k := e.2
    show q (e : E) ∈ V
    rw [← hv]
    exact v.2
  · rw [coverMap_singularChainPush (p' := q.comp (subsetInclusion (q ⁻¹' range k)))
      (b' := fun e => b e) _ (fun _ => rfl) (fun _ => rfl)]
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp [L]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg]
    | single τ j =>
      rw [coverMap, coverMap, pushTwisted_single, pushTwisted_single, map_zsmul,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      refine congrArg (j • ·) (congrArg₂ Finsupp.single (ext_toMap fun t => ?_) rfl)
      simp only [toMap_singularSimplexMap]
      exact (apply_pullbackProj q hk _).symm

end FarTopology.CG.Anchor

namespace FarTopology.CG.Anchor

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E] [AddAction ℤ E] {S : Set M}
  {m : ℕ} {a : singularCochain ↥Sᶜ (ZMod m × ℤ) 1} {p : E → ↥(univ : Set ↥Sᶜ)}
  (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ZMod m × ℤ}

/-- The map to twisted chains turns the deck transformation into the variable. -/
theorem coverMap_deck_sub_one (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {n : ℕ}
    (z : singularChain E n) :
    coverMap (coverProj hp) b n ((singularChainPush n (deck hp 1) - 1) z) =
      (LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹]) • coverMap (coverProj hp) b n z := by
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_smul, one_smul]
  congr 1
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, smul_add]
  | single τ j =>
    rw [singularChainPush_single, coverMap, pushTwisted_single, pushTwisted_single,
      smul_comm (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) j]
    congr 1
    refine Eq.trans ?_ (Finsupp.smul_single _ _ _).symm
    refine congrArg₂ Finsupp.single (ext_toMap fun t => ?_) ?_
    · simp only [toMap_singularSimplexMap]
      exact coverProj_vadd hp 1 _
    · rw [toMap_singularSimplexMap, ContinuousMap.comp_apply,
        show ∀ y : E, deck hp 1 y = (1 : ℤ) +ᵥ y from fun _ => rfl, hbt, monomial_add, smul_eq_mul]
      congr 1
      simp [monomial]

/-- Iterated, the deck transformation less one becomes the power of the variable less one. -/
theorem coverMap_deck_sub_one_pow (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {n : ℕ}
    (l : ℕ) (z : singularChain E n) :
    coverMap (coverProj hp) b n (((singularChainPush n (deck hp 1) - 1) ^ l) z) =
      (LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹]) ^ l • coverMap (coverProj hp) b n z := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, Module.End.mul_apply, ih, coverMap_deck_sub_one hp hbt, smul_smul, pow_succ]

variable [NeZero m] [CompactSpace M]

/-- **Twisted homology at the end.**  Where `t - 1` is nilpotent of order `l` near `S`, the power
`(T - 1) ^ l` kills it. -/
theorem isKilledAtEnd_of_isShiftNilpotentNear (hb : IsCocycleCover a (coverProj hp) b)
    (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {l : ℕ}
    (h : IsShiftNilpotentNear hp (fun y => ((y : ↥Sᶜ) : M)) S l) :
    IsKilledAtEnd a ((LaurentPolynomial.T 1 - 1 : ℂ[T;T⁻¹]) ^ l) := by
  set r : ℂ[T;T⁻¹] := (LaurentPolynomial.T 1 - 1) ^ l with hr
  have key : ∀ {N : Set M}, IsOpen N → S ⊆ N → ∃ N' : Set M, IsOpen N' ∧ S ⊆ N' ∧ N' ⊆ N ∧
      ∀ (n : ℕ), ∀ c ∈ twistedChainsIn (Subtype.val ⁻¹' N' : Set ↥Sᶜ) n,
        twistedBoundary (multiplier a) n c = 0 →
        ∃ w ∈ twistedChainsIn (Subtype.val ⁻¹' N : Set ↥Sᶜ) (n + 1),
          twistedBoundary (multiplier a) (n + 1) w = r • c := by
    intro N hN hSN
    obtain ⟨N', hN', hSN', hsub, hN''⟩ := h.exists_singularChainBoundary_eq hN hSN
    refine ⟨N', hN', hSN', hsub, fun n c hc hdc => ?_⟩
    let A := ((twistedChainsIn (Subtype.val ⁻¹' N : Set ↥Sᶜ) (n + 1)).map
      (twistedBoundary (multiplier a) (n + 1))).comap (LinearMap.lsmul ℂ[T;T⁻¹]
        ((TopCat.toSSet.obj (TopCat.of ↥Sᶜ)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) r)
    refine (Submodule.span_le (p := A)).2 ?_ (mem_span_image_cycles_of_subset hb hc hdc)
    rintro _ ⟨z, ⟨hz, hdz⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hN'' n z hz hdz
    refine ⟨coverMap (coverProj hp) b (n + 1) w, (Finsupp.mem_supported _ _).2 ?_, ?_⟩
    · intro σ hσ
      by_contra hσN
      refine Finsupp.mem_support_iff.1 hσ ?_
      rw [coverMap, Knot.CassonGordon.pushTwisted, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ?_, smul_zero]
      rintro rfl
      exact hσN fun t => (mem_singularChainsIn_iff w).1 hw τ hτ t
    · show twistedBoundary (multiplier a) (n + 1) _ = r • _
      rw [twistedBoundary_coverMap hb]
      exact (congrArg _ hwz).trans (coverMap_deck_sub_one_pow hp hbt l z)
  have hcpt : ∀ {N : Set M}, IsOpen N → S ⊆ N →
      IsCompact ((Subtype.val ⁻¹' N : Set ↥Sᶜ)ᶜ) := fun {N} hN hSN => by
    rw [Subtype.isCompact_iff, ← preimage_compl, Subtype.image_preimage_coe,
      inter_eq_right.2 (compl_subset_compl.2 hSN)]
    exact hN.isClosed_compl.isCompact
  obtain ⟨N₁, hN₁, hSN₁, -, h₁⟩ := key isOpen_univ (subset_univ S)
  obtain ⟨N₂, hN₂, hSN₂, h21, h₂⟩ := key hN₁ hSN₁
  refine ⟨_, _, hcpt hN₁ hSN₁, hcpt hN₂ hSN₂,
    compl_subset_compl.2 (preimage_mono h21), fun c hc hdc => ?_, fun c hc hdc => ?_⟩
  · rw [compl_compl] at hc
    obtain ⟨w, -, hw⟩ := h₁ 2 c hc hdc
    exact ⟨w, hw⟩
  · rw [compl_compl] at hc ⊢
    exact h₂ 1 c hc hdc

end FarTopology.CG.Anchor
