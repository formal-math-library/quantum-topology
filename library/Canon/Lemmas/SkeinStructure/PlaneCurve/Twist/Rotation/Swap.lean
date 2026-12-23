/-
The rotation of the cuts, on the series of their Euler characteristics.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.CutSwap
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.PairSeries

/-!
# The swap

Sending an ideal `I` with a cut `J` killed by the top coefficient to the ideal `I'` with `J = x I'`
is a regular bijection onto the pairs of an ideal with a cut, so the series of the lower cuts of
dimension `k` is `Q ^ k` times that of the upper cuts of codimension `k`.

## Main results

* `SkeinStructure.PlaneCurve.orbitSeries_lowerCut_eq`: the swap.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)}

/-- The pairs of the lower cuts of given types. -/
theorem coeff_orbitSeries_lowerCut (hf : f.Monic) (k : ℕ) (x y : MvPolynomial ℕ ℤ) (l : ℕ) :
    IsConstructible (subspaceCoord '' {Q | ∃ W J, IsLowerCut f (fun i => complete ℤ i)
        (fun i => complete ℤ i) x y k l W J ∧ Q = pairSubspace W J}) ∧
      PowerSeries.coeff l (orbitSeries (fun _ a η =>
          subspaceChi (typeCutSet a η x y ∩ {U | finrank ℂ U = k})) f) =
        subspaceChi {Q | ∃ W J, IsLowerCut f (fun i => complete ℤ i) (fun i => complete ℤ i)
          x y k l W J ∧ Q = pairSubspace W J} := by
  refine coeff_orbitSeries_eq_subspaceChi_pairs hf l
    (fun _ a η => typeCutSet a η x y ∩ {U | finrank ℂ U = k})
    (fun a η => isConstructible_typeCutSet_inter a η x y (· = k)) (fun a η U hU => hU.2)
    (fun d e a η => subspaceChi_typeCutSet_inter_conj e a η x y (· = k))
    _ (fun W J h => ⟨h.1, h.2.1, h.2.2.1⟩) fun W g φ a η hW h J hJ hJW => ?_
  rw [mem_inter_iff, mem_ofPred_eq,
    h.comap_mem_typeCutSet_iff hf hW (fun v hv => (h.map_topCoeff v hv).symm) x y hJ hJW]
  have hd := h.finrank_comap hf hW hJ hJW
  constructor
  · rintro ⟨-, -, -, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h4, h5, h7, h8⟩, by omega⟩
  · rintro ⟨⟨h4, h5, h7, h8⟩, h6⟩
    exact ⟨hW, hJ, hJW, h4, h5, by omega, h7, h8⟩

/-- The pairs of the upper cuts of given types. -/
theorem coeff_orbitSeries_upperCut (hf : f.Monic) (k : ℕ) (x y : MvPolynomial ℕ ℤ) (j : ℕ) :
    IsConstructible (subspaceCoord '' {Q | ∃ W T, IsUpperCut f (fun i => complete ℤ i)
        (fun i => complete ℤ i) x y k j W T ∧ Q = pairSubspace W T}) ∧
      PowerSeries.coeff j (orbitSeries (fun d a _ =>
          subspaceChi (typeCutSet a 0 y x ∩ {U | finrank ℂ U + k = d})) f) =
        subspaceChi {Q | ∃ W T, IsUpperCut f (fun i => complete ℤ i) (fun i => complete ℤ i)
          x y k j W T ∧ Q = pairSubspace W T} := by
  refine coeff_orbitSeries_eq_subspaceChi_pairs hf j
    (fun d a _ => typeCutSet a 0 y x ∩ {U | finrank ℂ U + k = d})
    (fun a _ => isConstructible_typeCutSet_inter a 0 y x (fun m => m + k = f.natDegree))
    (c := f.natDegree - k) (fun a η U hU => Nat.eq_sub_of_add_eq hU.2)
    (fun d e a η => ?_) _ (fun W J h => ⟨h.1, h.2.1, h.2.2.1⟩) fun W g φ a η hW h J hJ hJW => ?_
  · simpa only [LinearMap.zero_comp] using
      subspaceChi_typeCutSet_inter_conj e a 0 y x (fun m => m + k = d)
  rw [mem_inter_iff, mem_ofPred_eq,
    h.comap_mem_typeCutSet_iff hf hW (θ := 0) (ζ := 0) (fun v _ => rfl) y x hJ hJW]
  have hd := h.finrank_comap hf hW hJ hJW
  constructor
  · rintro ⟨-, -, -, h4, h6, h7, h8⟩
    exact ⟨⟨h4, by simp, h8, h7⟩, by omega⟩
  · rintro ⟨⟨h4, -, h8, h7⟩, h6⟩
    exact ⟨hW, hJ, hJW, h4, by omega, h7, h8⟩

/-- The lower cuts of colength `j + k` have the Euler characteristic of the upper cuts of
colength `j`. -/
theorem subspaceChi_lowerCut_eq_upperCut (hf : f.Monic) {k j l : ℕ} (hj : j + k = l)
    (x y : MvPolynomial ℕ ℤ) :
    subspaceChi {Q | ∃ W J, IsLowerCut f (fun i => complete ℤ i) (fun i => complete ℤ i)
        x y k l W J ∧ Q = pairSubspace W J} =
      subspaceChi {Q | ∃ W T, IsUpperCut f (fun i => complete ℤ i) (fun i => complete ℤ i)
        x y k j W T ∧ Q = pairSubspace W T} := by
  have hjl : j + 1 ≤ l + 1 := by omega
  set π := restrictLevel f.natDegree hjl
  set X := mulX (l + 1) f.natDegree
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (restrictLevel_surjective hjl))
  have hπs : ∀ v, π (s v) = v := LinearMap.congr_fun hs
  obtain ⟨t, ht⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  obtain ⟨D, hD⟩ := LinearMap.exists_extend t
  have hXD : ∀ v ∈ LinearMap.range X, X (D v) = v := fun v hv => by
    have h₁ : D v = t ⟨v, hv⟩ := LinearMap.congr_fun hD ⟨v, hv⟩
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun ht ⟨v, hv⟩)
  let A : ((Fin (j + 1) × Fin f.natDegree) ⊕ (Fin (j + 1) × Fin f.natDegree) → ℂ) →ₗ[ℂ]
      (Fin (l + 1) × Fin f.natDegree) ⊕ (Fin (l + 1) × Fin f.natDegree) → ℂ :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm.toLinearMap ∘ₗ
      LinearMap.prod (s ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
        (X ∘ₗ s ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl)
  let B : ((Fin (l + 1) × Fin f.natDegree) ⊕ (Fin (l + 1) × Fin f.natDegree) → ℂ) →ₗ[ℂ]
      (Fin (j + 1) × Fin f.natDegree) ⊕ (Fin (j + 1) × Fin f.natDegree) → ℂ :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm.toLinearMap ∘ₗ
      LinearMap.prod (π ∘ₗ D ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
        (π ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl)
  have hA : ∀ W J, IsLowerCut f (fun i => complete ℤ i) (fun i => complete ℤ i) x y k l W J →
      (pairSubspace W J).comap A ⊓ ⊤ = pairSubspace ((J.comap X).map π) (W.map π) := by
    intro W J h
    obtain ⟨-, hW, hJ⟩ := h.rotate hjl hf hj
    refine inf_top_eq _ |>.trans (Submodule.ext fun v => ?_)
    rw [Submodule.mem_comap, mem_pairSubspace_iff, mem_pairSubspace_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨_, h₂, hπs _⟩, ⟨_, h₁, hπs _⟩⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨hW.le (?_ : π (s (v ∘ Sum.inr)) ∈ W.map π), ?_⟩
      · rwa [hπs]
      · show X (s (v ∘ Sum.inl)) ∈ J
        refine hJ.le ⟨_, ?_, rfl⟩
        show π (s (v ∘ Sum.inl)) ∈ (J.comap X).map π
        rw [hπs]
        exact h₁
  have hB : ∀ W T, IsUpperCut f (fun i => complete ℤ i) (fun i => complete ℤ i) x y k j W T →
      (pairSubspace W T).comap B ⊓ pairSubspace ⊤ (LinearMap.range X) =
        pairSubspace (T.comap π) ((W.comap π).map X) := by
    intro W T h
    have hkX : LinearMap.ker X ≤ W.comap π :=
      (ker_mulX_le (h.rotate hjl hf hj).1.1.1 (h.rotate hjl hf hj).1.1.2.2).trans
        (Submodule.comap_mono h.2.2.1)
    refine Submodule.ext fun v => ?_
    rw [Submodule.mem_inf, Submodule.mem_comap, mem_pairSubspace_iff, mem_pairSubspace_iff,
      mem_pairSubspace_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, -, h₃⟩
      exact ⟨h₂, _, h₁, hXD _ h₃⟩
    · rintro ⟨h₂, m, hm, hmv⟩
      have hr : v ∘ Sum.inr ∈ LinearMap.range X := ⟨m, hmv⟩
      refine ⟨⟨?_, h₂⟩, trivial, hr⟩
      show D (v ∘ Sum.inr) ∈ W.comap π
      have hdiff : D (v ∘ Sum.inr) - m ∈ W.comap π := hkX (by
        rw [LinearMap.mem_ker, map_sub, hXD _ hr, hmv, sub_self])
      simpa using (W.comap π).add_mem hdiff hm
  refine subspaceChi_eq_of_comap_bijOn (A := A) (R := ⊤) (B := B)
    (R' := pairSubspace ⊤ (LinearMap.range X)) (coeff_orbitSeries_lowerCut hf k x y l).1
    (coeff_orbitSeries_upperCut hf k x y j).1
    (c := 2 * ((l + 1) * f.natDegree - l) + k - f.natDegree)
    (d := 2 * ((j + 1) * f.natDegree - j) - k) ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
  · rintro _ ⟨W, J, h, rfl⟩
    exact ⟨_, _, (h.rotate hjl hf hj).1, hA W J h⟩
  · rintro _ ⟨W, J, h, rfl⟩ _ ⟨W', J', h', rfl⟩ he
    simp only [hA _ _ h, hA _ _ h'] at he
    obtain ⟨he₁, he₂⟩ := pairSubspace_inj.1 he
    obtain ⟨-, hW, hJ⟩ := h.rotate hjl hf hj
    obtain ⟨-, hW', hJ'⟩ := h'.rotate hjl hf hj
    rw [← hW, ← hJ, he₁, he₂, hW', hJ']
  · rintro _ ⟨W, T, h, rfl⟩
    obtain ⟨hL, hW, hT⟩ := h.rotate hjl hf hj
    exact ⟨_, ⟨_, _, hL, rfl⟩, (hA _ _ hL).trans (by rw [hW, hT])⟩
  · rintro _ ⟨W, J, h, rfl⟩
    obtain ⟨hU, hW, hJ⟩ := h.rotate hjl hf hj
    rw [hA _ _ h, hB _ _ hU, hW, hJ]
  · rintro _ ⟨W, J, h, rfl⟩
    rw [finrank_pairSubspace]
    have := h.2.2.2.2.2.1
    have := h.1.2.2
    omega
  · rintro _ ⟨W, T, h, rfl⟩
    rw [finrank_pairSubspace]
    have := h.2.2.2.2.1
    have := h.1.2.2
    omega

/-- **The swap.** The lower cuts of dimension `k` have `Q ^ k` times the series of the upper cuts
of codimension `k`. -/
theorem orbitSeries_lowerCut_eq (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (k : ℕ)
    (x y : MvPolynomial ℕ ℤ) :
    orbitSeries (fun _ a η => subspaceChi (typeCutSet a η x y ∩ {U | finrank ℂ U = k})) f =
      PowerSeries.X ^ k * orbitSeries
        (fun d a _ => subspaceChi (typeCutSet a 0 y x ∩ {U | finrank ℂ U + k = d})) f := by
  refine PowerSeries.ext fun l => ?_
  rw [(coeff_orbitSeries_lowerCut hf k x y l).2, PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · rw [(coeff_orbitSeries_upperCut hf k x y (l - k)).2,
      subspaceChi_lowerCut_eq_upperCut hf (Nat.sub_add_cancel hk) x y]
  · rw [subspaceChi, eq_empty_of_forall_notMem (s := subspaceCoord '' _) ?_, chi_empty]
    rintro _ ⟨_, ⟨W, J, h, rfl⟩, rfl⟩
    exact hk (h.le_colength hf)

end SkeinStructure.PlaneCurve

end
