/-
Cocycles supported over an arc of levels, on an oriented manifold with an end.
-/
import Canon.Lemmas.Duality.Oriented.EndHalfDimension

/-!
# Cocycles supported over a band of levels

Let `X` be an oriented manifold of dimension `n + 1` with an end `β : ℝ × V → X`, compact outside
its band, let `U` be open and `C ⊆ U` closed in `X`, and suppose that over the negative half of
the end `U` and `C` are products with subsets `S` and `D` of `V`.  A fundamental chain can be cut
into a part in `U` and a part off `C`.  By the Leibniz rule the pairing of a cocycle `ψ` on `U`
with the coboundary of a spread cocycle of `V` is then read on the part over `S` of the boundary:

* a cocycle of `X` vanishing off `C` pairs to zero there with every cocycle of `U` (isotropy);
* conversely, by Poincaré duality in `U`, a cocycle of `V` vanishing off `D` which pairs to zero
  with every cocycle of `U` extends to a cocycle of `X` vanishing off a closed subset of `U`.

With `U` the preimage of an open arc under a map to the circle, this replaces cutting the
manifold along a level.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_band_split`: the cut fundamental chain.
* `TopologicalFour.SolvableAlgebraic.exists_value_eq_zero_of_cocycle`: isotropy.
* `TopologicalFour.SolvableAlgebraic.exists_cocycle_extends`: the extension.
* `TopologicalFour.SolvableAlgebraic.linearCombination_cup_eq_mul_cupPairing`: the value on the
  part over `S` is the cup pairing of `S`, times the factor of the boundary cycle.
-/

open CategoryTheory Simplicial Opposite Set Topology
open AlgebraicTopology AlgebraicTopology.End

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

section Chains

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chain whose image under an injective map is carried by `T` is carried by the preimage. -/
theorem mem_singularChainsIn_preimage_of_push {f : C(X, Y)} (hf : Function.Injective f) {n : ℕ}
    {T : Set Y} {c : singularChain X n} (hc : singularChainPush n f c ∈ singularChainsIn Y T n) :
    c ∈ singularChainsIn X (f ⁻¹' T) n := by
  classical
  refine (mem_singularChainsIn_iff c).2 fun σ hσ t => ?_
  have hmem : singularSimplexMap n f σ ∈ (singularChainPush n f c).support := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
    exact Finset.mem_image_of_mem _ hσ
  exact (mem_singularChainsIn_iff _).1 hc _ hmem t

/-- A cocycle on `T` which vanishes on `T'` takes the same value on the two images, under a
homotopy into `T`, of a chain whose boundary stays in `T'`. -/
theorem linearCombination_push_eq_of_homotopy_rel (H : C(unitInterval × X, Y)) {S S' : Set X}
    {T T' : Set Y} (hS : ∀ x ∈ S, ∀ t, H (t, x) ∈ T) (hS' : ∀ x ∈ S', ∀ t, H (t, x) ∈ T') {n : ℕ}
    {φ : singularCochain Y ℚ n} (hφ : φ ∈ cocyclesOn T n) (hφ' : IsVanishingOn φ T')
    {c : singularChain X n} (hc : c ∈ singularChainsIn X S n)
    (hdc : singularChainBoundary X n c ∈ singularChainsIn X S' (n - 1)) :
    Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 1) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 0) c) := by
  obtain ⟨r, hr, -, hrT⟩ := exists_singularChainBoundary_prismOperator H n c
  have h1 : Finsupp.linearCombination ℤ φ
      (singularChainBoundary Y (n + 1) (prismOperator H n c)) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℚ)]
    exact (mem_cocyclesOn.1 hφ).linearCombination_eq_zero
      (prismOperator_mem_singularChainsIn H n hS hc)
  rwa [hr, map_sub, map_sub, hφ'.linearCombination_eq_zero (hrT S' T' hS' hdc), sub_zero,
    sub_eq_zero] at h1

/-- The product of cocycles on `W` is a cocycle on `W`. -/
theorem cochainCupAux_mem_cocyclesOn {W : Set X} {p q : ℕ} {φ : singularCochain X ℚ p}
    {ψ : singularCochain X ℚ q} (hφ : φ ∈ cocyclesOn W p) (hψ : ψ ∈ cocyclesOn W q) :
    cochainCupAux (LinearMap.mul ℚ ℚ) p q (p + q) φ ψ ∈ cocyclesOn W (p + q) := by
  rw [mem_cocyclesOn, singularCoboundary_cochainCupAux]
  exact ((mem_cocyclesOn.1 hφ).cochainCupAux_left (LinearMap.mul ℚ ℚ) q _ ψ).add
    (((mem_cocyclesOn.1 hψ).cochainCupAux_right (LinearMap.mul ℚ ℚ) p _ φ).smul _)

end Chains

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {n : ℕ}
  {β : C(ℝ × V, X)} {U C : Set X} {S D : Set V}

/-- **The boundary value.**  If `z₁` is carried by `U` and its boundary is, off `C`, the image of
the chain `c₁` over `S` of the end, a cocycle `ψ` on `U` pairs with the coboundary of a spread `Ψ`
of `b` supported on `C` as the restriction of `ψ` times `b` does on `c₁`. -/
theorem linearCombination_cup_coboundary_band
    (hUS : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ U ↔ p.2 ∈ S))
    (hCD : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ C ↔ p.2 ∈ D)) {j q : ℕ} (hjq : j + q = n)
    {ψ : singularCochain X ℚ j} (hψ : ψ ∈ cocyclesOn U j) {Ψ : singularCochain X ℚ q}
    (hΨ : IsVanishingOn Ψ Cᶜ) (hdΨ : IsVanishingOn (singularCoboundary ℚ X ℚ q Ψ) (band β))
    {b : singularCochain V ℚ q}
    (hΨb : singularCochainMap ℚ ℚ q (negIncl β) Ψ = singularCochainMap ℚ ℚ q negProj b)
    {z₁ : singularChain X (n + 1)} (hz₁ : z₁ ∈ singularChainsIn X U (n + 1))
    {c c₁ : singularChain (End.NegPart V) n} (hc : singularChainBoundary (End.NegPart V) n c = 0)
    (hc₁ : c₁ ∈ singularChainsIn (End.NegPart V) {p | p.1.2 ∈ S} n)
    (hc₂ : c - c₁ ∈ singularChainsIn (End.NegPart V) {p | p.1.2 ∉ D} n)
    {B : singularChain X n} (hB : B ∈ singularChainsIn X Cᶜ n)
    (hbd : singularChainPush n (negIncl β) c₁ + B = singularChainBoundary X (n + 1) z₁) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j (q + 1) (n + 1) ψ
        (singularCoboundary ℚ X ℚ q Ψ)) z₁ =
      (-1 : ℤ) ^ j • Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n
        (singularCochainMap ℚ ℚ j (slice β (-1)) ψ) b) (singularChainPush n negProj c₁) := by
  subst hjq
  have hΨC := hΨ.cochainCupAux_right (LinearMap.mul ℚ ℚ) j (j + q) ψ
  -- the Leibniz rule
  have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show j + q + 1 = j + q + 1 from rfl) ψ Ψ z₁
  rw [((mem_cocyclesOn.1 hψ).cochainCupAux_left (LinearMap.mul ℚ ℚ) q (j + q + 1)
    Ψ).linearCombination_eq_zero hz₁, zero_add] at h
  -- move the boundary onto a slice
  let H : C(unitInterval × End.NegPart V, X) := β.comp
    ⟨fun p => ((1 - (p.1 : ℝ)) * p.2.1.1 + (p.1 : ℝ) * (-1), p.2.1.2), by fun_prop⟩
  have hneg : ∀ p : unitInterval × End.NegPart V,
      (1 - (p.1 : ℝ)) * p.2.1.1 + (p.1 : ℝ) * (-1) < 0 := fun p => by
    have h1 : p.2.1.1 < 0 := p.2.2.1
    rcases p.1.2.1.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 p.1.2.2) h1.le]
  have h0 : homotopySlice H 0 = negIncl β := ContinuousMap.ext fun p => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * p.1.1 + ((0 : unitInterval) : ℝ) * (-1), p.1.2) =
      β p.1
    simp
  have h1 : homotopySlice H 1 = (slice β (-1)).comp negProj := ContinuousMap.ext fun p => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * p.1.1 + ((1 : unitInterval) : ℝ) * (-1), p.1.2) =
      β (-1, p.1.2)
    simp
  have hcoc : cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ Ψ ∈
      cocyclesOn (U ∩ band β) (j + q) :=
    cochainCupAux_mem_cocyclesOn (cocyclesOn_anti inter_subset_left j hψ)
      (mem_cocyclesOn.2 (hdΨ.mono inter_subset_right))
  have hdc : singularChainBoundary (End.NegPart V) (j + q) c₁ ∈
      singularChainsIn (End.NegPart V) {p | p.1.2 ∉ D} (j + q - 1) := by
    have h' := singularChainBoundary_mem_singularChainsIn hc₂
    rw [map_sub, hc, zero_sub] at h'
    exact neg_mem_iff.1 h'
  have hslide := linearCombination_push_eq_of_homotopy_rel H
    (S := {p | (p : End.NegPart V).1.2 ∈ S}) (S' := {p | (p : End.NegPart V).1.2 ∉ D})
    (T := U ∩ band β) (T' := Cᶜ)
    (fun p hp t => ⟨(hUS _ (hneg (t, p))).2 hp, mem_image_of_mem β ⟨hneg (t, p), mem_univ _⟩⟩)
    (fun p hp t hmem => hp ((hCD (_, p.1.2) (hneg (t, p))).1 hmem)) hcoc hΨC hc₁ hdc
  have hsplit : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ Ψ)
      (singularChainBoundary X (j + q + 1) z₁) =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ Ψ)
          (singularChainPush (j + q) (negIncl β) c₁) := by
    rw [← hbd, map_add, hΨC.linearCombination_eq_zero hB, add_zero]
  have hval : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q)
      (singularCochainMap ℚ ℚ j (slice β (-1)) ψ) b) (singularChainPush (j + q) negProj c₁) =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ Ψ)
          (singularChainBoundary X (j + q + 1) z₁) := by
    rw [hsplit, ← h0, ← hslide, h1, singularChainPush_comp,
      ← linearCombination_singularCochainMap_eq (R := ℚ) (j + q) (slice β (-1)),
      singularCochainMap_cochainCupAux,
      singularCochainMap_slice_of_spread hΨb (by norm_num : (-1 : ℝ) < 0)]
  rw [hval]
  refine Eq.trans ?_ (congrArg (((-1 : ℤ) ^ j) • ·) h.symm)
  simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

variable (hβ : IsOpenEmbedding β) [T2Space X] {O : singularChain X (n + 1) → X → Prop}

include hβ in
/-- **The cut fundamental chain.**  A fundamental chain of the complement of the band has a part
in `U`, a fundamental chain of the part in `C`, whose boundary is, off `C`, the part over `S` of
the boundary cycle of the whole. -/
theorem exists_band_split (hO : IsOrientation O) (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hcpt : IsCompact (band β)ᶜ) (hUS : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ U ↔ p.2 ∈ S))
    (hCD : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ C ↔ p.2 ∈ D)) :
    ∃ (z z₁ : singularChain X (n + 1)) (c c₁ : singularChain (End.NegPart V) n),
      IsOrientedFundamentalChain O (band β)ᶜ z ∧
      singularChainBoundary (End.NegPart V) n c = 0 ∧
      singularChainPush n (negIncl β) c = singularChainBoundary X (n + 1) z ∧
      z₁ ∈ singularChainsIn X U (n + 1) ∧
      IsOrientedFundamentalChain O ((band β)ᶜ ∩ C) z₁ ∧
      c₁ ∈ singularChainsIn (End.NegPart V) {p | p.1.2 ∈ S} n ∧
      c - c₁ ∈ singularChainsIn (End.NegPart V) {p | p.1.2 ∉ D} n ∧
      ∃ B ∈ singularChainsIn X Cᶜ n,
        singularChainPush n (negIncl β) c₁ + B = singularChainBoundary X (n + 1) z₁ := by
  obtain ⟨w, hw, hwK⟩ := exists_isOrientedFundamentalChain_sum hO hcpt (Finset.univ : Finset Bool)
    (W := fun b => if b then U else Cᶜ)
    (fun b _ => by cases b; exacts [hC.isOpen_compl, hU])
    (fun x _ => by
      by_cases hx : x ∈ C
      · exact mem_biUnion (Finset.mem_univ true) (hCU hx)
      · exact mem_biUnion (Finset.mem_univ false) hx)
  rw [Fintype.sum_bool] at hwK
  have hw₁ : w true ∈ singularChainsIn X U (n + 1) := hw true
  have hw₂ : w false ∈ singularChainsIn X Cᶜ (n + 1) := hw false
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hwK
  obtain ⟨d₁, hd₁⟩ : ∃ d : singularChain X n, d = singularChainBoundary X (n + 1) (w true) :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : singularChain X n, d = singularChainBoundary X (n + 1) (w false) :=
    ⟨_, rfl⟩
  have hd₁U : d₁ ∈ singularChainsIn X U n := by
    subst hd₁
    exact singularChainBoundary_mem_singularChainsIn (n := n + 1) hw₁
  have hd₂C : d₂ ∈ singularChainsIn X Cᶜ n := by
    subst hd₂
    exact singularChainBoundary_mem_singularChainsIn (n := n + 1) hw₂
  have hcd : singularChainPush n (negIncl β) c = d₁ + d₂ := by
    rw [hcz, hd₁, hd₂]; exact map_add _ _ _
  have hemb : IsEmbedding (negIncl β) := hβ.isEmbedding.comp IsEmbedding.subtypeVal
  have hband : singularChainPush n (negIncl β) c ∈ singularChainsIn X (band β) n :=
    singularChainPush_mem_singularChainsIn_of_forall n (negIncl β)
      (fun x => mem_image_of_mem β x.2) c
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 (mem_sup_inter_of_eq_add hd₁U hband
    (Submodule.neg_mem _ hd₂C) (by rw [hcd, add_neg_cancel_right]))
  obtain ⟨c₁, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hemb
    (singularChainsIn_mono (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx.2
      exact ⟨⟨p, hp⟩, rfl⟩) n hA)
  refine ⟨w true + w false, w true, c, c₁, hwK, hc, hcz, hw₁, ?_, ?_, ?_, B,
    singularChainsIn_mono inter_subset_right n hB, hAB.trans hd₁⟩
  · have h := (hwK.mono (inter_subset_left (t := C))).add_of_mem hO (Submodule.neg_mem _
      (singularChainsIn_mono (compl_subset_compl.2 inter_subset_right) _ hw₂))
    rwa [add_neg_cancel_right] at h
  · exact singularChainsIn_mono (fun p hp => (hUS p.1 p.2.1).1 hp) n
      (mem_singularChainsIn_preimage_of_push hemb.injective
        (singularChainsIn_mono inter_subset_left n hA))
  · refine singularChainsIn_mono (S := negIncl β ⁻¹' Cᶜ)
      (fun p hp hD => hp ((hCD p.1 p.2.1).2 hD)) n
      (mem_singularChainsIn_preimage_of_push hemb.injective (T := Cᶜ) ?_)
    rw [map_sub, hcd, ← hAB, add_sub_right_comm, add_sub_cancel_left]
    exact Submodule.add_mem _ (singularChainsIn_mono inter_subset_right n hB) hd₂C

include hβ in
/-- **Isotropy.**  A cocycle of `X` which vanishes off `C` and spreads `b` over the band pairs to
zero with every cocycle of `U`, on the part over `S` of the boundary cycle. -/
theorem exists_value_eq_zero_of_cocycle (hO : IsOrientation O) (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (hcpt : IsCompact (band β)ᶜ)
    (hUS : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ U ↔ p.2 ∈ S))
    (hCD : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ C ↔ p.2 ∈ D)) :
    ∃ (z : singularChain X (n + 1)) (c c₁ : singularChain (End.NegPart V) n),
      IsOrientedFundamentalChain O (band β)ᶜ z ∧
      singularChainBoundary (End.NegPart V) n c = 0 ∧
      singularChainPush n (negIncl β) c = singularChainBoundary X (n + 1) z ∧
      singularChainPush n negProj c₁ ∈ singularChainsIn V S n ∧
      singularChainPush n negProj c - singularChainPush n negProj c₁ ∈
        singularChainsIn V Dᶜ n ∧
      ∀ {j q : ℕ}, j + q = n → ∀ ψ ∈ cocyclesOn U j, ∀ (Φ : singularCochain X ℚ q)
        (b : singularCochain V ℚ q), singularCoboundary ℚ X ℚ q Φ = 0 → IsVanishingOn Φ Cᶜ →
        singularCochainMap ℚ ℚ q (negIncl β) Φ = singularCochainMap ℚ ℚ q negProj b →
          Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n
            (singularCochainMap ℚ ℚ j (slice β (-1)) ψ) b) (singularChainPush n negProj c₁) = 0 := by
  obtain ⟨z, z₁, c, c₁, hz, hc, hcz, hz₁, -, hc₁, hc₂, B, hB, hbd⟩ :=
    exists_band_split hβ hO hU hC hCU hcpt hUS hCD
  refine ⟨z, c, c₁, hz, hc, hcz,
    singularChainPush_mem_singularChainsIn n negProj (fun _ hp => hp) hc₁, ?_, ?_⟩
  · rw [← map_sub]
    exact singularChainPush_mem_singularChainsIn n negProj (fun _ hp => hp) hc₂
  · intro j q hjq ψ hψ Φ b hΦ hΦC hΦb
    have h := linearCombination_cup_coboundary_band hUS hCD hjq hψ hΦC
      (by rw [hΦ]; exact isVanishingOn_zero _ _) hΦb hz₁ hc hc₁ hc₂ hB hbd
    rw [hΦ, map_zero, linearCombination_zero_cochain] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num))

include hβ in
/-- **Extension.**  A cocycle `b` of `V` vanishing off `D` which pairs to zero with the cocycles
of `U` on every part over `S` of a boundary cycle extends to a cocycle of `X`: it is a spread of
`b` far down the end and vanishes off a closed subset of `U`. -/
theorem exists_cocycle_extends (hO : IsOrientation O) (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (band β)ᶜ) (hUS : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ U ↔ p.2 ∈ S))
    (hCD : ∀ p : ℝ × V, p.1 < 0 → (β p ∈ C ↔ p.2 ∈ D)) {j q : ℕ} (hjq : j + q = n)
    {b : singularCochain V ℚ q} (hb : b ∈ singularCocyclesB ℚ V ℚ q) (hbD : IsVanishingOn b Dᶜ)
    (hval : ∀ (z : singularChain X (n + 1)) (c : singularChain (End.NegPart V) n),
      IsOrientedFundamentalChain O (band β)ᶜ z → singularChainBoundary (End.NegPart V) n c = 0 →
      singularChainPush n (negIncl β) c = singularChainBoundary X (n + 1) z →
      ∀ d ∈ singularChainsIn V S n, singularChainPush n negProj c - d ∈ singularChainsIn V Dᶜ n →
      ∀ ψ ∈ cocyclesOn U j, Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n
        (singularCochainMap ℚ ℚ j (slice β (-1)) ψ) b) d = 0) :
    ∃ (Φ χ : singularCochain X ℚ q) (C' : Set X) (T : ℝ),
      singularCoboundary ℚ X ℚ q Φ = 0 ∧ IsClosed C' ∧ C' ⊆ U ∧ IsVanishingOn Φ C'ᶜ ∧
      singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b ∧
      T < 0 ∧ IsVanishingOn (Φ - χ) (β '' (Iio T ×ˢ univ)) := by
  obtain ⟨χ, hχd, hχ, hχS⟩ := exists_spread hβ hb
  have hχC : IsVanishingOn χ Cᶜ := (hχS D hbD).mono (compl_subset_compl.2 fun x hx => by
    obtain ⟨⟨p, ⟨hp, -⟩, rfl⟩, p', ⟨-, hp'⟩, he⟩ := hx
    rw [hβ.injective he] at hp'
    exact (hCD p hp).2 hp')
  obtain ⟨Ψ, hΨd, hΨb, hΨC⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) (isOpen_band hβ)
    hC.isOpen_compl χ hχd (hχC.singularCoboundary ℚ)
  have hΨC' : IsVanishingOn Ψ Cᶜ := by
    have := hΨC.add hχC
    rwa [sub_add_cancel] at this
  have hΨχ : singularCochainMap ℚ ℚ q (negIncl β) Ψ = singularCochainMap ℚ ℚ q negProj b := by
    rw [← hχ, ← sub_eq_zero, ← map_sub]
    funext σ
    exact hΨb _ fun t => ⟨_, (SingularSimplex.toMap σ t).2, rfl⟩
  set K : Set X := (band β)ᶜ ∩ C with hKdef
  have hK : IsCompact K := hcpt.inter_right hC
  have hKU : K ⊆ U := inter_subset_right.trans hCU
  have hKv : IsVanishingOn (singularCoboundary ℚ X ℚ q Ψ) Kᶜ := by
    rwa [hKdef, compl_inter, compl_compl]
  have hΨc : singularCoboundary ℚ X ℚ q Ψ ∈ compactSupportCocycles U (q + 1) :=
    ⟨⟨K, hK, hKU, hKv⟩, singularCoboundary_sq_apply ℚ X ℚ q Ψ⟩
  obtain ⟨z, z₁, c, c₁, hz, hc, hcz, hz₁, hz₁K, hc₁, hc₂, B, hB, hbd⟩ :=
    exists_band_split hβ hO hU hC hCU hcpt hUS hCD
  have hjq' : j + (q + 1) = n + 1 := by omega
  have hpair : ∀ ψ ∈ cocyclesOn U j,
      Oriented.cupPairing O U ψ (singularCoboundary ℚ X ℚ q Ψ) = 0 := by
    intro ψ hψ
    rw [Oriented.cupPairing_eq hO hU hjq' hψ hΨc.2 hK hKU hKv hz₁ hz₁K,
      linearCombination_cup_coboundary_band hUS hCD hjq hψ hΨC'
        (hΨd.mono subset_union_left) hΨχ hz₁ hc hc₁ hc₂ hB hbd,
      hval z c hz hc hcz _ (singularChainPush_mem_singularChainsIn n negProj (fun _ hp => hp) hc₁)
        (by
          rw [← map_sub]
          exact singularChainPush_mem_singularChainsIn n negProj (fun _ hp => hp) hc₂) ψ hψ,
      smul_zero]
  have hcob : singularCoboundary ℚ X ℚ q Ψ ∈ compactSupportCoboundaries U (q + 1) := by
    by_contra hnot
    obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨ψ, hψ, hψl⟩ :=
      (Oriented.isPoincareDualityOn_of_isOpen hO (Nat.succ_ne_zero n) hU).exists_cupPairing_eq
        hjq' l fun φ hφ => by
          rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
          exact Submodule.mem_map_of_mem hφ
    exact hl ((hψl _ hΨc).symm.trans (hpair ψ hψ))
  obtain ⟨η, ⟨L, hL, hLU, hηL⟩, hdη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  -- a height below the support
  obtain ⟨T, hT, hTL⟩ : ∃ T : ℝ, T < 0 ∧ ∀ p : ℝ × V, p.1 < T → β p ∉ L := by
    have hcpt' : IsCompact (β ⁻¹' (L ∩ β '' (Iic (-1) ×ˢ univ))) :=
      hβ.isInducing.isCompact_preimage' (hL.inter_right (hclosed _))
        (inter_subset_right.trans (image_subset_range _ _))
    obtain ⟨r, hr⟩ := (hcpt'.image continuous_fst).bddBelow
    refine ⟨min r (-1), by linarith [min_le_right r (-1 : ℝ)], fun p hp hmem => ?_⟩
    have hle : p.1 ∈ Iic (-1 : ℝ) := (hp.trans_le (min_le_right _ _)).le
    linarith [hr ⟨p, ⟨hmem, ⟨p, ⟨hle, mem_univ _⟩, rfl⟩⟩, rfl⟩, min_le_left r (-1 : ℝ)]
  refine ⟨Ψ - η, χ, C ∪ L, T, by rw [map_sub, hdη, sub_self], hC.union hL.isClosed,
    union_subset hCU hLU, ?_, hχ, hT, ?_⟩
  · exact (hΨC'.mono (compl_subset_compl.2 subset_union_left)).sub
      (hηL.mono (compl_subset_compl.2 subset_union_right))
  · have h1 : IsVanishingOn (Ψ - χ) (β '' (Iio T ×ˢ univ)) := hΨb.mono (image_mono
      (prod_mono (Iio_subset_Iio hT.le) Subset.rfl))
    have h2 : IsVanishingOn η (β '' (Iio T ×ˢ univ)) := hηL.mono (by
      rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
      exact hTL p hp)
    have h3 := h1.sub h2
    rwa [sub_right_comm] at h3

/-- **The part over `S` of a cycle.**  If a cycle `d` of the compact oriented manifold `V` takes
the value `μ` times the fundamental chain on the cocycles of top degree, its part `d₁` over `S`
takes on `ψ ⌣ b`, for `b` supported on `D ⊆ S`, the cup pairing of `S` times `μ`. -/
theorem linearCombination_cup_eq_mul_cupPairing [T2Space V] [CompactSpace V]
    {OV : singularChain V n → V → Prop} (hOV : IsOrientation OV) (hS : IsOpen S) (hD : IsClosed D)
    (hDS : D ⊆ S) {d d₁ : singularChain V n} {μ : ℚ}
    (hd : ∀ φ ∈ singularCocyclesB ℚ V ℚ n, ∀ z₀ : singularChain V n,
      IsOrientedFundamentalChain OV univ z₀ →
        Finsupp.linearCombination ℤ φ d = μ * Finsupp.linearCombination ℤ φ z₀)
    (hd₁ : d₁ ∈ singularChainsIn V S n) (hd₂ : d - d₁ ∈ singularChainsIn V Dᶜ n) {j q : ℕ}
    (hjq : j + q = n) {ψ : singularCochain V ℚ j} (hψ : ψ ∈ cocyclesOn S j)
    {b : singularCochain V ℚ q} (hb : b ∈ singularCocyclesB ℚ V ℚ q) (hbD : IsVanishingOn b Dᶜ) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ b) d₁ =
      μ * Oriented.cupPairing OV S ψ b := by
  subst hjq
  have hbD' := hbD.cochainCupAux_right (LinearMap.mul ℚ ℚ) j (j + q) ψ
  have hcoc : cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ b ∈ cocyclesOn S (j + q) :=
    cochainCupAux_mem_cocyclesOn hψ (mem_cocyclesOn.2 (by
      rw [LinearMap.mem_ker.1 hb]; exact isVanishingOn_zero _ _))
  obtain ⟨Φ, hΦd, hΦS, hΦD⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) hS
    hD.isOpen_compl _ hcoc (hbD'.singularCoboundary ℚ)
  have hΦ : Φ ∈ singularCocyclesB ℚ V ℚ (j + q) := LinearMap.mem_ker.2 (funext fun σ =>
    hΦd σ fun t => (em (SingularSimplex.toMap σ t ∈ D)).imp (fun h => hDS h) id)
  have hΦv : IsVanishingOn Φ Dᶜ := by
    have := hΦD.add hbD'
    rwa [sub_add_cancel] at this
  have heq : ∀ a ∈ singularChainsIn V S (j + q), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℚ ℚ) j q (j + q) ψ b) a = Finsupp.linearCombination ℤ Φ a :=
    fun a ha => by
      have h := hΦS.linearCombination_eq_zero ha
      rw [linearCombination_sub_cochain, sub_eq_zero] at h
      exact h.symm
  obtain ⟨w, hw, hwK⟩ := exists_isOrientedFundamentalChain_sum hOV (isCompact_univ (X := V))
    (Finset.univ : Finset Bool) (W := fun b => if b then S else Dᶜ)
    (fun b _ => by cases b; exacts [hD.isOpen_compl, hS])
    (fun x _ => by
      by_cases hx : x ∈ D
      · exact mem_biUnion (Finset.mem_univ true) (hDS hx)
      · exact mem_biUnion (Finset.mem_univ false) hx)
  rw [Fintype.sum_bool] at hwK
  have hw₁ : w true ∈ singularChainsIn V S (j + q) := hw true
  have hw₂ : w false ∈ singularChainsIn V Dᶜ (j + q) := hw false
  have hD' : IsOrientedFundamentalChain OV D (w true) := by
    have h := (hwK.mono (subset_univ D)).add_of_mem hOV (Submodule.neg_mem _ hw₂)
    rwa [add_neg_cancel_right] at h
  rw [Oriented.cupPairing_eq hOV hS rfl hψ (LinearMap.mem_ker.1 hb) hD.isCompact hDS hbD hw₁ hD',
    heq _ hw₁, heq _ hd₁]
  have h := hd Φ hΦ _ hwK
  rw [map_add, hΦv.linearCombination_eq_zero hw₂, add_zero] at h
  rw [← h, eq_comm, ← sub_eq_zero, ← map_sub]
  exact hΦv.linearCombination_eq_zero hd₂

end TopologicalFour.SolvableAlgebraic
