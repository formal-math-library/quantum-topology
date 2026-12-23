import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.CofinalBase

/-!
# Splitting the translations below a sum of dominant cocharacters

The sums of the saturations of two coweights are closed under going down by simple coroots along
which they pair positively, so they contain the saturation of the sum of the two coweights. Hence
every translation in the closure of the arc orbit of `θ + μ` is a product of translations in the
closures of the orbits of `θ` and `μ`.

## Main results

* `RootPairing.Base.sub_coroot_mem_saturation`: one step down inside a saturation.
* `RootPairing.Base.exists_sub_mem_saturation`: saturations of sums split.
* `HopfAlgebra.BorelTorus.exists_grassmannianPoint_sub_mem_closure_arcOrbit`: the splitting of
  translations.
-/

noncomputable section

namespace SatakePackage.RootPairing.Base

open _root_.RootPairing _root_.RootPairing.Base

open SatakePackage

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- A member of a saturation may be lowered by a simple coroot to which it pairs positively. -/
theorem sub_coroot_mem_saturation {μ x : N} (hx : x ∈ b.saturation μ) {j : ι} (hj : j ∈ b.support)
    (hpos : 0 < P.root' j x) : x - P.coroot j ∈ b.saturation μ := fun w hw => by
  let := P.indexNeg
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  by_cases hp : b.IsPos (σ j)
  · rw [map_sub, ← (hσ j).1, ← sub_add]
    exact add_mem (hx w hw) (b.coroot_mem_corootCone_of_isPos hp)
  · have hn : b.IsPos (-σ j) := (IsPos.neg_iff_not b (σ j)).2 hp
    have hnc : P.coroot (-σ j) = -w (P.coroot j) := by
      rw [indexNeg_neg, coroot_reflectionPerm, coreflection_apply_self, (hσ j).1]
    obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ P.root' j x - 1)
    have hsplit : μ - w (x - P.coroot j) =
        (μ - (w * P.coreflection j) x) + (P.root' j x - 1) • P.coroot (-σ j) := by
      rw [hnc, LinearEquiv.mul_apply, coreflection_apply, map_sub, map_sub, map_zsmul, sub_smul,
        one_smul, smul_neg]
      abel
    rw [hsplit, hn', natCast_zsmul]
    exact add_mem (hx _ (mul_mem hw (b.coreflection_mem_coweightWeyl hj)))
      (nsmul_mem (b.coroot_mem_corootCone_of_isPos hn) n)

/-- **A dominant coweight below a sum of two is a sum of members of their saturations.** -/
theorem exists_sub_mem_saturation_of_isDominant {θ μ a : N} (ha : a ∈ b.saturation θ) {x : N}
    (hxa : x - a ∈ b.saturation μ) {ν : N} (hν : b.IsDominantCoweight ν)
    (h : x - ν ∈ b.corootCone) :
    ∃ a', a' ∈ b.saturation θ ∧ ν - a' ∈ b.saturation μ := by
  obtain ⟨c, hc⟩ := b.mem_corootCone_iff.1 h
  induction hn : ∑ i, c i using Nat.strongRecOn generalizing x a c with
  | ind n ih =>
    by_cases h0 : x = ν
    · exact ⟨a, ha, h0 ▸ hxa⟩
    obtain ⟨j, hcj, hpos⟩ : ∃ j : b.support, c j ≠ 0 ∧ 0 < P.root' j (x - ν) := by
      by_contra! hle
      have hdom : b.IsDominantCoweight (-(x - ν)) := fun i hi => by
        rw [map_neg, neg_nonneg]
        rcases eq_or_ne (c ⟨i, hi⟩) 0 with hci | hci
        · rw [← hc]
          have := b.root'_sum_zsmul_nonpos (c := fun l => (c l : ℤ))
            (fun l => Int.natCast_nonneg _) (j := ⟨i, hi⟩) (by simp [hci])
          simpa using this
        · exact hle ⟨i, hi⟩ hci
      have hmem : -(x - ν) ∈ AddSubgroup.closure (P.coroot '' b.support) :=
        neg_mem (AddSubgroup.le_closure_toAddSubmonoid _ h)
      exact h0 (sub_eq_zero.1
        (b.eq_zero_of_mem_corootCone h (b.mem_corootCone_of_isDominant hdom hmem)))
    have hposx : 0 < P.root' j a + P.root' j (x - a) := by
      rw [← map_add, add_sub_cancel]
      rw [map_sub] at hpos
      have := hν j j.2
      omega
    obtain ⟨a₁, ha₁, hxa₁⟩ : ∃ a₁, a₁ ∈ b.saturation θ ∧
        x - P.coroot j - a₁ ∈ b.saturation μ := by
      by_cases hp : 0 < P.root' j a
      · exact ⟨_, b.sub_coroot_mem_saturation ha j.2 hp, by rwa [sub_sub_sub_cancel_right]⟩
      · refine ⟨a, ha, ?_⟩
        rw [sub_right_comm]
        exact b.sub_coroot_mem_saturation hxa j.2 (by omega)
    classical
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + Pi.single j 1 :=
      ⟨c - Pi.single j 1, funext fun l => by
        rcases eq_or_ne l j with rfl | hl
        · simp; omega
        · simp [Pi.single_eq_of_ne hl]⟩
    have hsum : ∑ i, c' i • P.coroot i = x - P.coroot j - ν := by
      rw [sub_right_comm, ← hc, hc']
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    refine ih (∑ i, c' i) ?_ ha₁ hxa₁
      (b.mem_corootCone_iff.2 ⟨c', hsum⟩) c' hsum rfl
    rw [← hn, hc']
    simp [Finset.sum_add_distrib, Pi.single_apply]

/-- **The saturation of a sum of dominant coweights splits.** -/
theorem exists_sub_mem_saturation {θ μ x : N} (hθ : b.IsDominantCoweight θ)
    (hμ : b.IsDominantCoweight μ) (hx : x ∈ b.saturation (θ + μ)) :
    ∃ a, a ∈ b.saturation θ ∧ x - a ∈ b.saturation μ := by
  obtain ⟨w, hw, hdom⟩ := b.exists_isDominantCoweight_apply x
  obtain ⟨a, ha, ha'⟩ := b.exists_sub_mem_saturation_of_isDominant
    (b.mem_saturation_of_isDominant hθ (x := θ) (μ := θ) (by simp)) (x := θ + μ) (μ := μ)
    (by simpa using b.mem_saturation_of_isDominant hμ (x := μ) (μ := μ) (by simp)) hdom (hx w hw)
  refine ⟨w⁻¹ a, b.apply_mem_saturation ha (inv_mem hw), ?_⟩
  have h := b.apply_mem_saturation ha' (inv_mem hw)
  rwa [map_sub, show w⁻¹ (w x) = x from w.symm_apply_apply x] at h

end SatakePackage.RootPairing.Base

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

open _root_.AlgebraicGeometry (zariskiTopologyPoints)

attribute [local instance] zariskiTopologyPoints

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)

include hG in
/-- **Every translation in the closure of the orbit of `θ + μ` is a product of translations in the
closures of the orbits of `θ` and `μ`.** -/
theorem exists_grassmannianPoint_sub_mem_closure_arcOrbit {θ μ l : X →+ ℤ}
    (hθ : P.IsDominant θ) (hμ : P.IsDominant μ)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit (θ + μ))) :
    ∃ a, P.grassmannianPoint a ∈ closure (P.arcOrbit θ) ∧
      P.grassmannianPoint (l - a) ∈ closure (P.arcOrbit μ) := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  have hdom : ∀ {m}, P.IsDominant m ↔ b.IsDominantCoweight m := isDominant_iff hev hpos
  have hle : ∀ {m n}, P.DominanceLE m n ↔ n - m ∈ b.corootCone := dominanceLE_iff hev hbrd hpos
  have hiff : ∀ {m x : X →+ ℤ}, P.IsDominant m →
      (P.grassmannianPoint x ∈ closure (P.arcOrbit m) ↔ x ∈ b.saturation m) := by
    intro m x hm
    rw [P.closure_arcOrbit_eq hG hm]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨ν, ⟨hν, hνm⟩, hx⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj (hdom.1 hν) hx
      exact b.apply_mem_saturation
        (b.mem_saturation_of_isDominant (hdom.1 hν) (hle.1 hνm)) hf
    · obtain ⟨f, hf, hfx⟩ := b.exists_isDominantCoweight_apply x
      refine ⟨f x, ⟨hdom.2 hfx, hle.2 (hx f hf)⟩, ?_⟩
      have h := grassmannianPoint_apply_mem_arcOrbit hev htor (inv_mem hf) (f x)
      rwa [show f⁻¹ (f x) = x from f.symm_apply_apply x] at h
  have hsum : P.IsDominant (θ + μ) := fun α hα => add_nonneg (hθ α hα) (hμ α hα)
  obtain ⟨a, ha, ha'⟩ := b.exists_sub_mem_saturation (hdom.1 hθ) (hdom.1 hμ) ((hiff hsum).1 hl)
  exact ⟨a, (hiff hθ).2 ha, (hiff hμ).2 ha'⟩

end SatakePackage.HopfAlgebra.BorelTorus

end
