/-
The cut-offs of the regularised propagators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ChargeForms

/-!
# The cut-offs around the diagonal over a closed set

For a closed set `Z` of interior points, around the diagonal over `Z` a cut-off `χ` is chosen with
separated support in given neighbourhoods, and a second one `ψ` that makes up one near the whole
diagonal, vanishes near the pairs with a point in `Z` and does not couple points near the boundary
with points near `Z`.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_restCutOffs`
-/

open Set Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- A smooth function one near a closed set and zero near another, with the support of the
function outside the latter. -/
theorem exists_pairCutOff {n : ℕ} {P : PolarisedManifold n} {F B : Set (P.M × P.M)}
    (hF : IsClosed F) (hB : IsClosed B) (hd : Disjoint B F) :
    ∃ f : P.M × P.M → ℝ, ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f ∧
      (∀ q ∈ F, ∀ᶠ y in 𝓝 q, f y = 1) ∧ (∀ q ∈ B, ∀ᶠ y in 𝓝 q, f y = 0) ∧
      tsupport f ⊆ Bᶜ := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) hB hF hd
  exact ⟨f, f.contMDiff, fun q hq => eventually_nhdsSet_iff_forall.1 h1 q hq,
    fun q hq => eventually_nhdsSet_iff_forall.1 h0 q hq,
    fun q hq hqB => notMem_tsupport_iff_eventuallyEq.2
      (eventually_nhdsSet_iff_forall.1 h0 q hqB) hq⟩

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
  {Z : Set P.M} {V : Set P.M} {O : Set (P.M × P.M)}

/-- **The cut-offs**: `χ` is one near the diagonal over `Z`, with separated support in `O` inside
`V × V`; `ψ` vanishes near the pairs with a point in `Z` and on `U × V`, with `U` a neighbourhood
of the boundary, and `χ + ψ = 1` near the diagonal. -/
theorem exists_restCutOffs (hZ : IsClosed Z) (hV : IsOpen V) (hZV : Z ⊆ V) {K : Set P.M}
    (hK : IsClosed K) (hVK : V ⊆ K) (hKi : ∀ x ∈ K, (𝓡∂ (n + 2)).IsInteriorPoint x)
    (hO : IsOpen O) (hZO : ∀ x ∈ Z, (x, x) ∈ O) :
    ∃ (χ ψ : P.M × P.M → ℝ) (U : Set P.M),
      ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ ∧
      ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ ψ ∧
      tsupport χ ⊆ O ∩ V ×ˢ V ∧
      (∀ q ∈ tsupport χ, q.1 ≠ q.2 →
        A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0) ∧
      (∀ x ∈ Z, ∀ᶠ y in 𝓝 (x, x), χ y = 1) ∧
      (∀ x : P.M × P.M, x.1 ∈ Z ∨ x.2 ∈ Z → ∀ᶠ y in 𝓝 x, ψ y = 0) ∧
      (∀ x : P.M, ∀ᶠ y in 𝓝 (x, x), χ y + ψ y = 1) ∧
      IsOpen U ∧ (∀ x, (𝓡∂ (n + 2)).IsBoundaryPoint x → x ∈ U) ∧
      ∀ a ∈ U, ∀ b ∈ V, χ (a, b) = 0 ∧ χ (b, a) = 0 ∧ ψ (a, b) = 0 ∧ ψ (b, a) = 0 := by
  obtain ⟨O₁, hO₁, hd₁, hsep⟩ := exists_separatedRegion (A := A)
  have hdiag : IsClosed {q : P.M × P.M | q.1 = q.2} := isClosed_eq continuous_fst continuous_snd
  -- the first cut-off
  obtain ⟨χ, hχs, hχ1, -, hχsupp⟩ := exists_pairCutOff
    (hdiag.inter (hZ.preimage continuous_fst)) ((hO.inter hO₁).inter (hV.prod hV)).isClosed_compl
    (disjoint_left.2 fun q hq ⟨(he : q.1 = q.2), (hq1 : q.1 ∈ Z)⟩ => hq (by
      rw [← show (q.1, q.1) = q from Prod.ext rfl he]
      exact ⟨⟨hZO _ hq1, hd₁ _⟩, hZV hq1, hZV hq1⟩))
  rw [compl_compl] at hχsupp
  have hχZ : ∀ x ∈ Z, ∀ᶠ y in 𝓝 (x, x), χ y = 1 := fun x hx => hχ1 _ ⟨rfl, hx⟩
  -- a neighbourhood of the boundary away from `K`
  obtain ⟨T, U, hT, hU, hKT, hbU, hTU⟩ := normal_separation hK
    ((𝓡∂ (n + 2)).isClosed_boundary (M := P.M) (n := (∞ : WithTop ℕ∞)) (by simp))
    (disjoint_left.2 fun x hx hb =>
      ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKi x hx) hb)
  -- the second cut-off
  set B := ({q : P.M × P.M | q.1 ∈ Z ∨ q.2 ∈ Z} ∩ (interior {q | χ q = 1})ᶜ) ∪
    ((closure U ×ˢ K) ∪ (K ×ˢ closure U))
  have hUK : ∀ x ∈ closure U, x ∉ K := fun x hx hxK =>
    closure_minimal (subset_compl_iff_disjoint_left.2 hTU) hT.isClosed_compl hx (hKT hxK)
  have hB : IsClosed B := IsClosed.union
    (((hZ.preimage continuous_fst).union (hZ.preimage continuous_snd)).inter
      isOpen_interior.isClosed_compl)
    ((isClosed_closure.prod hK).union (hK.prod isClosed_closure))
  have hBd : Disjoint B {q : P.M × P.M | q.1 = q.2} := disjoint_left.2 fun ⟨a, b⟩ hq he => by
    obtain rfl : a = b := he
    rcases hq with ⟨hz, hn⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hn (mem_interior_iff_mem_nhds.2 (hχZ a (hz.elim id id)))
    · exact hUK a h1 h2
    · exact hUK a h2 h1
  obtain ⟨κ, hκs, hκ1, hκ0, -⟩ := exists_pairCutOff hdiag hB hBd
  have hU0 : ∀ a ∈ U, ∀ b, χ (a, b) = 0 ∧ χ (b, a) = 0 := fun a ha b => by
    have haV : a ∉ V := fun h => hUK a (subset_closure ha) (hVK h)
    exact ⟨image_eq_zero_of_notMem_tsupport fun h => haV (hχsupp h).2.1,
      image_eq_zero_of_notMem_tsupport fun h => haV (hχsupp h).2.2⟩
  refine ⟨χ, fun q => (1 - χ q) * κ q, U, hχs, (contMDiff_const.sub hχs).mul hκs,
    fun q hq => ⟨(hχsupp hq).1.1, (hχsupp hq).2⟩, fun q hq => hsep q (hχsupp hq).1.2, hχZ,
    fun q hq => ?_, fun x => ?_, hU, fun x hx => hbU hx, fun a ha b hb => ?_⟩
  · by_cases hi : q ∈ interior {q | χ q = 1}
    · filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y (hy : χ y = 1)
      simp [hy]
    · filter_upwards [hκ0 q (Or.inl ⟨hq, hi⟩)] with y hy
      simp [hy]
  · filter_upwards [hκ1 (x, x) rfl] with y hy
    simp [hy]
  · have h1 := (hκ0 (a, b) (Or.inr (Or.inl ⟨subset_closure ha, hVK hb⟩))).self_of_nhds
    have h2 := (hκ0 (b, a) (Or.inr (Or.inr ⟨hVK hb, subset_closure ha⟩))).self_of_nhds
    exact ⟨(hU0 a ha b).1, (hU0 a ha b).2, by simp [h1], by simp [h2]⟩

end QuantisationTheory.BVBFV.SeamRegularisation

end
