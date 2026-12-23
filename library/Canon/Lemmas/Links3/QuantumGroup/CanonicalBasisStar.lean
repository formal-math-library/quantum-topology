/-
The canonical basis of Lusztig's algebra is stable under the anti-involution.
-/
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Kernel
import Canon.Lemmas.Crystal.Global.ModuleCanonical
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.TensorCrystal

/-!
# The anti-involution permutes the canonical basis

The anti-involution `*` of Lusztig's algebra `f` that fixes the generators `θ_i` permutes the
canonical basis of `f`.

That it permutes the canonical basis up to signs is clear, because the canonical basis and its
negative are cut out by the integral form, the bar involution and the bilinear form.  The signs are
found by induction on the weight, in a tensor product `V(λ) ⊗ V(μ)` of highest weight modules.

## Main results

* `Published3.star_mem_globalBasis`
* `Published3.star_mem_canonicalBasis_iff`
-/

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm
open Crystal (regularAtZero evalZero)
open scoped TensorProduct Pointwise

namespace Published3

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The span in `V(λ) ⊗ V(μ)` of the tensors whose second factor has a weight `μ - ν` with `ν` of
degree more than `c`. -/
noncomputable def higherPart (c : ℕ) :
    Submodule (RatFunc ℚ) (RootForm C n ⊗[RatFunc ℚ] RootForm C m) :=
  Submodule.span (RatFunc ℚ) {z | ∃ (x : RootForm C n) (y : RootForm C m) (ν : I →₀ ℕ),
    c < ν.degree ∧ y ∈ weightSpace C m ν ∧ z = x ⊗ₜ[RatFunc ℚ] y}

variable {n m}

/-- The operators `F_j` of the tensor product preserve the higher part. -/
theorem tensorF_mem_higherPart (j : I) {c : ℕ} {z : RootForm C n ⊗[RatFunc ℚ] RootForm C m}
    (hz : z ∈ higherPart C n m c) : tensorF C n m j z ∈ higherPart C n m c := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, ν, hν, hy, rfl⟩ := hz
    rw [tensorF_tmul]
    refine add_mem (Submodule.subset_span ⟨_, y, ν, hν, hy, rfl⟩)
      (Submodule.subset_span ⟨_, _, _, ?_, opF_mem_weightSpace C m j hy, rfl⟩)
    rw [map_add]
    omega
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

/-- The higher part is orthogonal to the tensors whose second factor has degree `c`. -/
theorem productForm_eq_zero_of_mem_higherPart {c : ℕ} {z : RootForm C n ⊗[RatFunc ℚ] RootForm C m}
    (hz : z ∈ higherPart C n m c) {ν : I →₀ ℕ} (hν : ν.degree = c) (x : RootForm C n)
    {y : RootForm C m} (hy : y ∈ weightSpace C m ν) :
    productForm C n m z (x ⊗ₜ[RatFunc ℚ] y) = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x', y', ν', hν', hy', rfl⟩ := hz
    rw [productForm_tmul, polarization_eq_zero_of_mem_weightSpace C m hy' hy, mul_zero]
    rintro rfl
    omega
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add z z' _ _ hz hz' => rw [map_add, LinearMap.add_apply, hz, hz', add_zero]
  | smul a z _ hz => rw [map_smul, LinearMap.smul_apply, hz, smul_zero]

/-- If `⟨h_i, λ⟩ = 0`, then `F_i^c (v_λ ⊗ v_μ) = v_λ ⊗ F_i^c v_μ`. -/
theorem tensorMapAux_theta_pow_of_eq_zero {i : I} (hi : n i = 0) (c : ℕ) :
    tensorMapAux C n m (LusztigAlgebraB.theta C i ^ c) =
      vector C n ⊗ₜ[RatFunc ℚ] (LusztigAlgebraB.theta C i ^ c • vector C m) := by
  induction c with
  | zero => rw [pow_zero, tensorMapAux_one, one_smul]
  | succ c ih =>
    have h0 : opF C n i (vector C n) = 0 := by
      have h := theta_pow_smul_vector_eq_zero C n i (a := 1) (by omega)
      rwa [pow_one] at h
    rw [pow_succ', tensorMapAux_theta_mul, ih, tensorF_tmul, h0, TensorProduct.zero_tmul, zero_add,
      opK_vector, hi, mul_zero, pow_zero, one_smul, mul_smul]
    rfl

/-- If `⟨h_i, λ⟩ = 0`, then the image of `P θ_i^c v_{λ + μ}` in `V(λ) ⊗ V(μ)` is
`P v_λ ⊗ θ_i^c v_μ` up to the higher part. -/
theorem tensorMapAux_mul_theta_pow_sub_mem {i : I} (hi : n i = 0) (c : ℕ) (P : LusztigAlgebraB C) :
    tensorMapAux C n m (P * LusztigAlgebraB.theta C i ^ c) -
      (P • vector C n) ⊗ₜ[RatFunc ℚ] (LusztigAlgebraB.theta C i ^ c • vector C m) ∈
        higherPart C n m c := by
  have hy : LusztigAlgebraB.theta C i ^ c • vector C m ∈ weightSpace C m (Finsupp.single i c) :=
    smul_vector_mem_weightSpace C m (LusztigAlgebraB.theta_pow_mem_weightSpace C i c)
  induction P using induction_theta C with
  | h1 =>
    rw [one_mul, one_smul, tensorMapAux_theta_pow_of_eq_zero C hi, sub_self]
    exact zero_mem _
  | hθ j P ih =>
    have h := tensorF_mem_higherPart C j ih
    rw [map_sub, tensorF_tmul, ← tensorMapAux_theta_mul, ← mul_assoc, ← sub_sub] at h
    have h2 : opK C n j (P • vector C n) ⊗ₜ[RatFunc ℚ]
        opF C m j (LusztigAlgebraB.theta C i ^ c • vector C m) ∈ higherPart C n m c := by
      refine Submodule.subset_span ⟨_, _, _, ?_, opF_mem_weightSpace C m j hy, rfl⟩
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      omega
    have h3 := add_mem h h2
    rwa [sub_add_cancel, opF_smul_vector] at h3
  | hadd P Q hP hQ =>
    have h := add_mem hP hQ
    rwa [sub_add_sub_comm, ← map_add, ← add_mul, ← TensorProduct.add_tmul, ← add_smul] at h
  | hsmul a P hP =>
    have h := Submodule.smul_mem _ a hP
    rwa [smul_sub, ← map_smul, ← smul_mul_assoc, TensorProduct.smul_tmul', ← smul_assoc] at h

/-- For `c ≤ ⟨h_i, μ⟩` the vector `f̃_i^c v_μ` is not in `q L(μ)`. -/
theorem mono_replicate_notMem {i : I} {c : ℕ} (hc : c ≤ m i) :
    mono C m (List.replicate c i) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m := by
  induction c with
  | zero => simpa using vector_not_mem_smul_crystalLattice C m
  | succ c ih =>
    intro hq
    have h := Crystal.apply_mem_X_smul (kashiwaraE C m i)
      (fun x hx => kashiwaraE_mem_crystalLattice_of_loopInv (loopInv C) m i hx) hq
    rw [mono_replicate, kashiwaraE_kashiwaraF_pow_vector C m i (by omega), ← mono_replicate] at h
    exact ih (by omega) h

/-- Two monomials in Kashiwara's operators outside `q L(λ)` have the pairing `0` or `1` at
`q = 0`. -/
theorem evalZero_polarization_nonneg (w w' : List I)
    (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hw' : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    0 ≤ evalZero (polarization C n (mono C n w) (mono C n w')) := by
  by_cases hww : LusztigFree.weight w = LusztigFree.weight w'
  · have h := (loopInv C w.length).form_mono n w w' le_rfl hww hw hw'
    by_cases hsub : mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
    · rw [h.1 hsub]
      exact zero_le_one
    · exact (h.2 hsub).ge
  · rw [polarization_eq_zero_of_mem_weightSpace C n (mono_mem_weightSpace C n w)
      (mono_mem_weightSpace C n w') hww, Crystal.evalZero_zero]

/-- The image in `V(λ) ⊗ V(μ)` of the vector `G v_{λ + μ}`, for a member `G` of the global basis of
`f`, has a non-negative pairing at `q = 0` with the tensors of monomials in Kashiwara's
operators. -/
theorem exists_sub_mem_of_mem_globalBasis {G : LusztigAlgebraB C}
    (hG : G ∈ LusztigAlgebraB.globalBasis C) (u v : List I)
    (hu : mono C n u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n)
    (hv : mono C m v ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C m) :
    ∃ t : RootForm C n ⊗[RatFunc ℚ] RootForm C m,
      tensorMapAux C n m G - t ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m ∧
      productForm C n m t (mono C n u ⊗ₜ[RatFunc ℚ] mono C m v) ∈ regularAtZero ∧
      0 ≤ evalZero (productForm C n m t (mono C n u ⊗ₜ[RatFunc ℚ] mono C m v)) := by
  rw [← tensorMap_smul_vector]
  rcases (loopOutput C).mk_smul_vector_mem_or (n + m)
    (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG) with hb | hb
  · obtain ⟨p, w, w₁, w₂, -, hw, hw₁, hw₂, hsub⟩ := exists_isTensorResidue (loopInv C) ⟨_, hb⟩
    have h₁ := polarization_mono_mem_of_loopInv (loopInv C) n w₁ u
    have h₂ := polarization_mono_mem_of_loopInv (loopInv C) m w₂ v
    refine ⟨mono C n w₁ ⊗ₜ[RatFunc ℚ] mono C m w₂, ?_, ?_, ?_⟩
    · have h := tensorMap_mem_X_smul_of_loopInv (loopInv C) ((Submodule.Quotient.eq _).mp hw.symm)
      rw [map_sub] at h
      have h' := add_mem h hsub
      rwa [sub_add_sub_cancel] at h'
    · rw [productForm_tmul]
      exact mul_mem h₁ h₂
    · rw [productForm_tmul, Crystal.evalZero_mul h₁ h₂]
      exact mul_nonneg (evalZero_polarization_nonneg C _ _ (not_mem_X_smul_of_mk_eq hw₁) hu)
        (evalZero_polarization_nonneg C _ _ (not_mem_X_smul_of_mk_eq hw₂) hv)
  · refine ⟨0, ?_, ?_, ?_⟩
    · rw [sub_zero]
      exact tensorMap_mem_X_smul_of_loopInv (loopInv C) ((Submodule.Quotient.mk_eq_zero _).mp hb)
    · rw [map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · rw [map_zero, LinearMap.zero_apply, Crystal.evalZero_zero]

/-- **The sign.**  Let `G` and `g` be members of the global basis of `f`, with `g` not in `f θ_i`.
Then `G` is not congruent to `- g θ_i^(c)` modulo `f θ_i^(c+1)`. -/
theorem neg_sub_ne_mul_theta_pow {G g : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C)
    (hg : g ∈ LusztigAlgebraB.globalBasis C) {η : I →₀ ℕ}
    (hgη : g ∈ LusztigAlgebraB.weightSpace C η) {i : I}
    (hdiv : ¬ ∃ R, g = R * LusztigAlgebraB.theta C i) (c : ℕ) (z : LusztigAlgebraB C) :
    -G - g * dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) c ≠ z * LusztigAlgebraB.theta C i ^ (c + 1) := by
  classical
  intro hGg
  obtain ⟨n, hni, hnj⟩ : ∃ n : I → ℕ, n i = 0 ∧ ∀ j, j ≠ i → η j ≤ n j :=
    ⟨Function.update η i 0, by simp, fun j hj => by simp [hj]⟩
  obtain ⟨m, hmi⟩ : ∃ m : I → ℕ, m i = c := ⟨fun _ => c, rfl⟩
  -- the vector `g v_λ` has a class in `B(λ)`
  have hg0 : g • vector C n ≠ 0 := fun h0 => hdiv
    (exists_mul_theta_of_smul_vector_eq_zero C n hni hnj hgη h0)
  have hgB : g • vector C n ∈ globalBasis C n :=
    (smul_vector_mem_globalBasis_or_eq_zero C n
      ((global_basis_existence_of_globalInv (loopOutput C)
        (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
        (globalInv C)).2.2.2.2.2.2 n).1 hg).resolve_right hg0
  obtain ⟨hgq, u, hgu⟩ := mk_mem_crystalImage_iff.1 ((mem_globalBasis_iff C n).1 hgB).2.2.2
  have hu : mono C n u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := fun hq =>
    hgq (by simpa using add_mem hgu hq)
  have hv := mono_replicate_notMem C hmi.ge
  obtain ⟨t, ht, htr, ht0⟩ := exists_sub_mem_of_mem_globalBasis C hG u (List.replicate c i) hu hv
  -- the image of `G v_{λ + μ}` is `- g v_λ ⊗ F_i^(c) v_μ` up to the higher part
  have hz : tensorMapAux C n m (z * LusztigAlgebraB.theta C i ^ (c + 1)) = 0 := by
    refine tensorMapAux_mul_eq_zero C n m (tensorMapAux_eq_zero_of_mem_relations C n m ?_) z
    exact Submodule.subset_span ⟨i, by simp [hni, hmi]⟩
  have hs : -tensorMapAux C n m G - (g • vector C n) ⊗ₜ[RatFunc ℚ]
      mono C m (List.replicate c i) ∈ higherPart C n m c := by
    have h := Submodule.smul_mem _ (Ring.inverse (qFactorial
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) c))
      (tensorMapAux_mul_theta_pow_sub_mem C (n := n) (m := m) hni c g)
    rw [smul_sub, ← map_smul, ← mul_smul_comm, ← TensorProduct.tmul_smul, ← smul_assoc] at h
    rw [← map_neg, mono_replicate, kashiwaraF_pow_vector,
      eq_add_of_sub_eq' hGg, map_add, hz, add_zero]
    exact h
  have hD := tmul_mem_smul_tensorLattice_left hgu (mono_mem_crystalLattice C m (List.replicate c i))
  rw [TensorProduct.sub_tmul] at hD
  -- so the tensor `m_u ⊗ F_i^(c) v_μ + t` is in `q (L(λ) ⊗ L(μ))` up to the higher part
  have h0 := evalZero_productForm_mono_of_mem_X_smul_of_loopInv (loopInv C)
    (neg_mem (add_mem hD ht)) u (List.replicate c i)
  have hs0 := productForm_eq_zero_of_mem_higherPart C hs (Finsupp.degree_single i c)
    (mono C n u) (y := mono C m (List.replicate c i)) (by
      have h := mono_mem_weightSpace C m (List.replicate c i)
      rwa [LusztigFree.weight_replicate] at h)
  have huu := polarization_mono_mem_of_loopInv (loopInv C) n u u
  have hvv := polarization_mono_mem_of_loopInv (loopInv C) m (List.replicate c i)
    (List.replicate c i)
  rw [show ∀ a b d e : RootForm C n ⊗[RatFunc ℚ] RootForm C m,
      -(a - b + (d - e)) = b + e + (-d - a) from fun a b d e => by abel, map_add,
    LinearMap.add_apply, hs0, add_zero, map_add, LinearMap.add_apply,
    Crystal.evalZero_add (by rw [productForm_tmul]; exact mul_mem huu hvv) htr, productForm_tmul,
    Crystal.evalZero_mul huu hvv, evalZero_polarization_mono_self_of_loopInv (loopInv C) n hu,
    evalZero_polarization_mono_self_of_loopInv (loopInv C) m hv] at h0
  linarith

/-- The anti-involution preserves the signed basis of `f`. -/
theorem star_mem_signedBasis {x : LusztigAlgebraB C} (hx : x ∈ LusztigAlgebraB.signedBasis C) :
    LusztigAlgebraB.star C x ∈ LusztigAlgebraB.signedBasis C := by
  obtain ⟨⟨ν, hν⟩, hint, hbar, hnorm⟩ := hx
  refine ⟨⟨ν, LusztigAlgebraB.star_mem_weightSpace C hν⟩,
    LusztigAlgebraB.star_mem_dividedPowerSubalgebra C _ hint, ?_, ?_⟩
  · rw [LusztigAlgebraB.bar_star, hbar]
  · rintro _ rfl _ rfl
    obtain ⟨p, hp⟩ := hnorm x rfl x rfl
    exact ⟨p, by rw [LusztigAlgebraB.form_star, hp, if_pos rfl, if_pos rfl]⟩

/-- **The anti-involution preserves the global basis**: if `G` is a member of the global basis of
`f`, then so is `G*`. -/
theorem star_mem_globalBasis {G : LusztigAlgebraB C} (hG : G ∈ LusztigAlgebraB.globalBasis C) :
    LusztigAlgebraB.star C G ∈ LusztigAlgebraB.globalBasis C := by
  have h := loopOutput C
  have hf := LusztigAlgebraB.globalInv C
  obtain ⟨ξ, hξ⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis h hf hG
  induction hd : ξ.degree using Nat.strong_induction_on generalizing ξ G with
  | _ d ih =>
    obtain ⟨G₁, hG₁, hs | hs⟩ := LusztigAlgebraB.exists_eq_or_eq_neg_of_mem_signedBasis h hf
      (star_mem_signedBasis C (LusztigAlgebraB.mem_signedBasis_of_mem_globalBasis h hf hG))
    · rwa [hs]
    exfalso
    have hG₁ξ : G₁ ∈ LusztigAlgebraB.weightSpace C ξ := by
      have h1 := neg_mem (LusztigAlgebraB.star_mem_weightSpace C hξ)
      rwa [hs, neg_neg] at h1
    by_cases h0 : ξ = 0
    · subst h0
      rw [LusztigAlgebraB.eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hξ,
        LusztigAlgebraB.eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG₁ hG₁ξ,
        LusztigAlgebraB.star_one] at hs
      have h1 := congrArg (LusztigAlgebraB.form C 1) hs
      rw [map_neg, LusztigAlgebraB.form_one_one] at h1
      norm_num at h1
    · obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, he, -, hL⟩ :=
        LusztigAlgebraB.exists_sub_mem_lowerForm h hf h0 hG₁ hG₁ξ
      obtain ⟨z, hz⟩ := LusztigAlgebraB.exists_eq_theta_pow_mul_of_mem_lowerForm C i (c + 1) hL
      have hlt : η.degree < d := by
        rw [← hd, ← hηξ, map_add, Finsupp.degree_single]
        omega
      refine neg_sub_ne_mul_theta_pow C hG (ih η.degree hlt hg η hgη rfl)
        (LusztigAlgebraB.star_mem_weightSpace C hgη) (i := i) ?_ c (LusztigAlgebraB.star C z) ?_
      · rintro ⟨R, hR⟩
        have hg' : g = LusztigAlgebraB.theta C i * LusztigAlgebraB.star C R := by
          rw [← LusztigAlgebraB.star_star C g, hR, LusztigAlgebraB.star_mul,
            LusztigAlgebraB.star_theta]
        have h1 := LusztigAlgebraB.kashiwaraF_mem_X_smul C i he
        rw [hg', LusztigAlgebraB.kashiwaraF_kashiwaraE_theta_mul, ← hg'] at h1
        exact LusztigAlgebraB.notMem_X_smul_of_mem_globalBasis hg h1
      · have h1 := congrArg (LusztigAlgebraB.star C) hz
        rw [map_sub, LusztigAlgebraB.star_mul, LusztigAlgebraB.star_mul,
          LusztigAlgebraB.star_dividedPower, LusztigAlgebraB.star_theta_pow] at h1
        rw [← h1, ← neg_eq_iff_eq_neg.2 hs, map_neg, LusztigAlgebraB.star_star]

/-- The anti-involution preserves the global basis of `f`. -/
theorem star_mem_globalBasis_iff (x : LusztigAlgebraB C) :
    LusztigAlgebraB.star C x ∈ LusztigAlgebraB.globalBasis C ↔
      x ∈ LusztigAlgebraB.globalBasis C :=
  ⟨fun h => by simpa using star_mem_globalBasis C h, star_mem_globalBasis C⟩

/-- **The anti-involution permutes Lusztig's canonical basis of `f`.** -/
theorem star_mem_canonicalBasis_iff (x : LusztigAlgebraB C) :
    LusztigAlgebraB.star C x ∈ LusztigAlgebraB.canonicalBasis C ↔
      x ∈ LusztigAlgebraB.canonicalBasis C := by
  rw [LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C),
    star_mem_globalBasis_iff]

end Published3
