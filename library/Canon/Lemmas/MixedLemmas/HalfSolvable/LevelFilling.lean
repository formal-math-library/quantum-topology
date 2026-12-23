/-
Chains bounded by combinations of the cycles of two levels, off a level between them.
-/
import Canon.Lemmas.Duality.Oriented.EndPages

/-!
# Chains between the cycles of two levels, off a level between them

Let `p` be a map of a closed oriented 3-manifold `V` to the circle, with cycles `γ s i` on its
levels near `1` and cocycles of the bands dual to them, whose values on the chains bounded by the
cycles on either side of a band are a matrix `S` and its transpose.  If `S x' = Sᵀ x`, the
combination `x'` of the cycles of a level and the combination `x` of the cycles of a higher level
are rationally homologous in the complement of every level between them: they cobound once around
the circle.

A cocycle on the complement of the level has a coboundary supported near the level, which is a
combination `w` of the dual cocycles; so its values on the two combinations of cycles are
`Sᵀ w` on `x'` and `S w` on `x`.

## Main results

* `MixedLemmas.HalfSolvable.exists_zsmul_eq_boundary_of_mulVec_eq`.
-/

open Set AlgebraicTopology AlgebraicTopology.End Matrix Module

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {V : Type} [TopologicalSpace V] [T2Space V] {O : singularChain V 3 → V → Prop}
  {p : C(V, Circle)} {δ : ℝ} {r : ℕ} {γ : ℝ → Fin r → singularChain V 1}
  {S : Matrix (Fin r) (Fin r) ℚ} {k : ℚ}

/-- The values on the cycles of the levels off a band of a cochain with coboundary of compact
support in the band: a matrix and its transpose applied to one combination. -/
theorem exists_linearCombination_eq_mulVec (hπ : δ < Real.pi) (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : IsLevelDual γ O p δ S k) (hk : k ≠ 0) {a b : ℝ} (ha : -δ ≤ a) (hab : a < b)
    (hb : b ≤ δ) {ψ : singularCochain V ℚ 1}
    (hψ : singularCoboundary ℚ V ℚ 1 ψ ∈ compactSupportCocycles (levelBand p a b) 2) :
    ∃ w : Fin r → ℚ,
      (∀ s ∈ Ioo b δ, ∀ i, Finsupp.linearCombination ℤ ψ (γ s i) = (S *ᵥ w) i) ∧
      ∀ s ∈ Ioo (-δ) a, ∀ i, Finsupp.linearCombination ℤ ψ (γ s i) = (Sᵀ *ᵥ w) i := by
  classical
  set S₁ := levelBand p a b
  have hS₁ : IsOpen S₁ := isOpen_levelBand p a b
  have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨w, hread⟩ := exists_reading_combination hO hspan hk ha hc hb hψ
  obtain ⟨u, hucs, hupair, -, huR, huL⟩ := hu a b ha hab hb
  set φ := singularCoboundary ℚ V ℚ 1 ψ
  have hb' : φ - ∑ j, w j • u j ∈ compactSupportCocycles S₁ 2 :=
    Submodule.sub_mem _ hψ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hucs j))
  have hcob : φ - ∑ j, w j • u j ∈ compactSupportCoboundaries S₁ 2 := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num) hS₁
      (show 1 + 2 = 3 from rfl) hb' fun x hx => ?_
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := 2) hO hS₁ rfl hx
    rw [← hF _ hb', map_sub, map_sum, hF _ hψ, hread x hx, sub_eq_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hF _ (hucs j), hupair j _ hc x hx, smul_eq_mul]
    ring
  obtain ⟨η, ⟨K, -, hKS, hηK⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  -- the values on a level off the band, from a chain which it bounds
  have hval : ∀ s ∈ Ioo (-δ) δ, s ∉ Ioo a b → ∀ i, ∀ A, singularChainBoundary V 2 A = γ s i →
      Finsupp.linearCombination ℤ ψ (γ s i) =
        ∑ j, w j * Finsupp.linearCombination ℤ (u j) A := by
    intro s hs hs' i A hA
    have hηs : Finsupp.linearCombination ℤ η (γ s i) = 0 :=
      linearCombination_eq_zero_of_isVanishingOn_compl (k := 1) hπ ha hb ⟨hs.1.le, hs.2.le⟩ hs'
        hKS hηK (hγ s hs i).1
    let ev : singularCochain V ℚ 2 →ₗ[ℚ] ℚ :=
      { toFun := fun φ => Finsupp.linearCombination ℤ φ A
        map_add' := fun φ φ' => linearCombination_add_cochain φ φ' A
        map_smul' := fun q φ => linearCombination_smul_cochain q φ A }
    have h : ev (φ - ∑ j, w j • u j) = 0 := by
      show Finsupp.linearCombination ℤ _ A = 0
      rw [← hη, linearCombination_singularCoboundary_eq, hA, hηs]
    rw [map_sub, map_sum, sub_eq_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [← hA, ← linearCombination_singularCoboundary_eq (R := ℚ) 1 ψ A]
    exact h
  refine ⟨w, fun s hs i => ?_, fun s hs i => ?_⟩
  · obtain ⟨A, hA, hAu⟩ := huR s hs i
    rw [hval s ⟨by linarith [hs.1], hs.2⟩ (fun h => (lt_asymm h.2 hs.1).elim) i A hA]
    simp only [hAu, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · obtain ⟨A, hA, hAu⟩ := huL s hs i
    rw [hval s ⟨hs.1, by linarith [hs.2]⟩ (fun h => (lt_asymm h.1 hs.2).elim) i A hA]
    simp only [hAu, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Once around the circle.**  If `S x' = Sᵀ x`, the combination `x'` of the cycles of a level
and the combination `x` of the cycles of a higher level are rationally homologous off every level
between them. -/
theorem exists_zsmul_eq_boundary_of_mulVec_eq [CompactSpace V] (hπ : δ < Real.pi)
    (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : IsLevelDual γ O p δ S k) (hk : k ≠ 0) {x x' : Fin r → ℤ}
    (hx : S *ᵥ (fun i => (x' i : ℚ)) = Sᵀ *ᵥ fun i => (x i : ℚ)) {s' c s : ℝ}
    (hs' : s' ∈ Ioo (-δ) c) (hs : s ∈ Ioo c δ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ A ∈ singularChainsIn V (p ⁻¹' {Circle.exp c})ᶜ 2,
      singularChainBoundary V 2 A = m • (∑ i, x' i • γ s' i - ∑ i, x i • γ s i) := by
  classical
  refine exists_zsmul_eq_boundary_of_forall_cocyclesOn fun ψ hψ => ?_
  have ha : (s' + c) / 2 ∈ Ioo s' c := ⟨by linarith [hs'.2], by linarith [hs'.2]⟩
  have hb : (c + s) / 2 ∈ Ioo c s := ⟨by linarith [hs.1], by linarith [hs.1]⟩
  set a := (s' + c) / 2
  set b := (c + s) / 2
  have hcs : singularCoboundary ℚ V ℚ 1 ψ ∈ compactSupportCocycles (levelBand p a b) 2 := by
    refine ⟨⟨p ⁻¹' {Circle.exp c}, (isClosed_singleton.preimage p.continuous).isCompact,
      fun v hv => ⟨c, ⟨ha.2, hb.1⟩, (mem_singleton_iff.1 hv).symm⟩, mem_cocyclesOn.1 hψ⟩, ?_⟩
    exact singularCoboundary_sq_apply _ _ _ 1 ψ
  obtain ⟨w, hwR, hwL⟩ := exists_linearCombination_eq_mulVec hπ hO hγ hspan hu hk
    (by linarith [hs'.1, ha.1]) (ha.2.trans hb.1) (by linarith [hs.2, hb.2]) hcs
  have hR : ∑ i, (x i : ℚ) * Finsupp.linearCombination ℤ ψ (γ s i) =
      (Sᵀ *ᵥ fun i => (x i : ℚ)) ⬝ᵥ w := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
    exact Finset.sum_congr rfl fun i _ => by rw [hwR s ⟨hb.2, hs.2⟩ i]
  have hL : ∑ i, (x' i : ℚ) * Finsupp.linearCombination ℤ ψ (γ s' i) =
      (S *ᵥ fun i => (x' i : ℚ)) ⬝ᵥ w := by
    rw [← vecMul_transpose, ← dotProduct_mulVec]
    exact Finset.sum_congr rfl fun i _ => by rw [hwL s' ⟨hs'.1, ha.1⟩ i]
  simp only [map_sub, map_sum, map_zsmul, zsmul_eq_mul]
  rw [hL, hR, hx, sub_self]

end MixedLemmas.HalfSolvable
