/-
Irreducible representations seen on several disjoint sets of sites.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.RestrictedRepresentation
import Canon.Lemmas.Quantum.Lattice.SplitEquivalence
import Canon.Lemmas.Quantum.Lattice.TwoDim.Frame

/-!
# Common compressions on disjoint regions

In an irreducible representation the type I property passes from a set of sites to the other
sites, and to a part of the set over which some vector functional is a product.  Two irreducible
representations have a common compression on a set when nonzero projections of the generated
algebras compress them there onto one functional.  This passes from disjoint sets to their union,
and on all sites it makes the representations quasi-equivalent.

## Main definitions

* `Quantum.Lattice.IsQuasiLocalAlgebra.HasCommonCompression`: a common compression on a set.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.isTypeI_compl`: type I passes to the other sites.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isTypeI_of_product_subset`: type I passes to a part.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isQuasiEquivalent_restrict_of_inner_eq`: a common vector
  functional on a set of type I.
* `Quantum.Lattice.IsQuasiLocalAlgebra.HasCommonCompression.union`: compressions multiply.
* `Quantum.Lattice.IsQuasiLocalAlgebra.HasCommonCompression.isQuasiEquivalent`.
-/

open scoped InnerProductSpace

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ S T : Set V}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A larger set of sites generates a larger algebra. -/
theorem generated_mono (h : S ⊆ T) {x : H →L[ℂ] H}
    (hx : x ∈ (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra) :
    x ∈ (π.comp (hι.regionAlgebra T).subtype).generatedVonNeumannAlgebra := by
  rw [← SetLike.mem_coe, StarAlgHom.coe_generatedVonNeumannAlgebra] at hx ⊢
  refine Set.centralizer_subset (Set.centralizer_subset ?_) hx
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, hι.regionAlgebra_mono h a.2⟩, rfl⟩

/-- The algebra generated on a set of sites commutes with the elements of every disjoint set. -/
theorem commute_generated (h : Disjoint S T) {x : H →L[ℂ] H}
    (hx : x ∈ (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra) {b : A}
    (hb : b ∈ hι.regionAlgebra T) : Commute x (π b) :=
  StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hx fun a =>
    (hι.commute_of_mem_regionAlgebra h a.2 hb).map π

/-- An algebra of type I is carried by an irreducible representation with a unit vector. -/
theorem exists_irreducible_of_isTypeI [Nontrivial H]
    (h : (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (ρ : hι.regionAlgebra S →⋆ₐ[ℂ] (L →L[ℂ] L)) (k : L), ρ.IsIrreducibleRep ∧
        ρ.IsQuasiEquivalent (π.comp (hι.regionAlgebra S).subtype) ∧ ‖k‖ = 1 := by
  have : IsClosed (hι.regionAlgebra S : Set A) := hι.isClosed_regionAlgebra S
  let _ : CStarAlgebra (hι.regionAlgebra S) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra S)
  obtain ⟨-, L, _, _, _, ⟨e⟩⟩ := h
  obtain ⟨ρ, -, hρ, he⟩ := StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv e
  have := hρ.1
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact ⟨L, inferInstance, inferInstance, inferInstance, ρ, ((‖x‖⁻¹ : ℝ) : ℂ) • x, hρ, he,
    by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩

/-- **In an irreducible representation type I passes to the other sites.** -/
theorem isTypeI_compl (hπ : π.IsIrreducibleRep)
    (h : (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI) :
    (π.comp (hι.regionAlgebra Sᶜ).subtype).generatedVonNeumannAlgebra.IsTypeI := by
  have := hπ.1
  obtain ⟨L, _, _, _, ρ, k, hρ, he, hk⟩ := exists_irreducible_of_isTypeI h
  obtain ⟨p, hpM, hp0, hps, hpp, hpa⟩ := exists_projection_of_vector hρ he hk
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hp0
  set v := ((‖p y‖⁻¹ : ℝ) : ℂ) • p y with hv'
  have hv : ‖v‖ = 1 := by
    have h0 : p y ≠ 0 := hy
    simp [hv', norm_smul, h0]
  have hpv : p v = v := by
    rw [hv', map_smul, ← mul_apply_eq_comp, hpp]
  have key : ∀ b ∈ hι.regionAlgebra Sᶜ, ∀ a : hι.regionAlgebra S,
      ⟪v, π (b * a) v⟫_ℂ = ⟪k, ρ a k⟫_ℂ * ⟪v, π b v⟫_ℂ := fun b hb a => by
    have hc : Commute p (π b) := commute_generated disjoint_compl_right hpM hb
    calc ⟪v, π (b * a) v⟫_ℂ = ⟪p v, π b (π a (p v))⟫_ℂ := by rw [hpv, map_mul]; rfl
      _ = ⟪v, π b ((p * π a * p) v)⟫_ℂ := by
        rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hps).apply_clm,
          ← mul_apply_eq_comp p (π b), hc.eq]
        rfl
      _ = ⟪k, ρ a k⟫_ℂ * ⟪v, π b v⟫_ℂ := by
        rw [hpa, smul_apply, hpv, map_smul, inner_smul_right]
  refine hι.isTypeI_of_product_vector hπ hv fun b hb a ha => ?_
  rw [compl_compl] at ha
  have hva : ⟪v, π a v⟫_ℂ = ⟪k, ρ ⟨a, ha⟩ k⟫_ℂ := by
    simpa [inner_self_eq_norm_sq_to_K, hv] using key 1 (one_mem _) ⟨a, ha⟩
  rw [hva, (hι.commute_of_mem_regionAlgebra disjoint_compl_right ha hb).eq]
  exact key b hb ⟨a, ha⟩

/-- **A product over two parts of a set of type I gives type I on each part.** -/
theorem isTypeI_of_product_subset (hπ : π.IsIrreducibleRep) (hST : S ⊆ T)
    (hT : (π.comp (hι.regionAlgebra T).subtype).generatedVonNeumannAlgebra.IsTypeI)
    {v : H} (hv : ‖v‖ = 1)
    (hprod : ∀ a ∈ hι.regionAlgebra S, ∀ b ∈ hι.regionAlgebra (T \ S),
      ⟪v, π (b * a) v⟫_ℂ = ⟪v, π b v⟫_ℂ * ⟪v, π a v⟫_ℂ) :
    (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI := by
  have := hπ.1
  have : IsClosed (hι.regionAlgebra T : Set A) := hι.isClosed_regionAlgebra T
  let _ : CStarAlgebra (hι.regionAlgebra T) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra T)
  obtain ⟨L, _, _, _, ρ, k, hρ, he, -⟩ := exists_irreducible_of_isTypeI hT
  obtain ⟨L', _, _, _, ρ', k', hρ', he', hk'⟩ :=
    exists_irreducible_of_isTypeI (isTypeI_compl hπ hT)
  obtain ⟨κ, ξ, hξ⟩ := hρ.exists_vecSum_eq_of_isQuasiEquivalent he v
  have hvec : ∀ i, ∃ z : H, ‖z‖ = ‖ξ i‖ ∧ ∀ (a : hι.regionAlgebra T) (b : hι.regionAlgebra Tᶜ),
      ⟪z, π ((a : A) * b) z⟫_ℂ = ⟪ξ i, ρ a (ξ i)⟫_ℂ * ⟪k', ρ' b k'⟫_ℂ := fun i => by
    by_cases h0 : ξ i = 0
    · exact ⟨0, by simp [h0], fun a b => by simp [h0]⟩
    obtain ⟨w, hw, hwab⟩ := exists_vector_inner_eq_mul hπ hρ he hρ' he'
      (k := ((‖ξ i‖⁻¹ : ℝ) : ℂ) • ξ i) (by simp [norm_smul, h0]) hk'
    refine ⟨((‖ξ i‖ : ℝ) : ℂ) • w, by simp [norm_smul, hw], fun a b => ?_⟩
    have hne : ((‖ξ i‖ : ℝ) : ℂ) ≠ 0 := by simp [h0]
    rw [map_smul, inner_smul_left, inner_smul_right, hwab, map_smul, inner_smul_left,
      inner_smul_right]
    simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
    field_simp
  choose z hz hzab using hvec
  let η : lp (fun _ : κ => H) 2 := ⟨z, memℓp_gen (by
    simpa [hz] using (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal))⟩
  have hη : ∀ a ∈ hι.regionAlgebra T, ∀ b : hι.regionAlgebra Tᶜ,
      VonNeumannAlgebra.vecSum η (π (a * b)) = ⟪v, π a v⟫_ℂ * ⟪k', ρ' b k'⟫_ℂ := fun a ha b => by
    rw [show ⟪v, π a v⟫_ℂ = VonNeumannAlgebra.vecSum ξ (ρ ⟨a, ha⟩) from (hξ ⟨a, ha⟩).symm,
      VonNeumannAlgebra.vecSum_eq_tsum, VonNeumannAlgebra.vecSum_eq_tsum, ← tsum_mul_right]
    exact tsum_congr fun i => hzab i ⟨a, ha⟩ b
  have hηT : ∀ a ∈ hι.regionAlgebra T, VonNeumannAlgebra.vecSum η (π a) = ⟪v, π a v⟫_ℂ :=
    fun a ha => by simpa [inner_self_eq_norm_sq_to_K, hk'] using hη a ha 1
  have hη0 : η ≠ 0 := fun h0 => by
    have h1 := hηT 1 (one_mem _)
    rw [h0, map_one π, VonNeumannAlgebra.vecSum_one] at h1
    simp [inner_self_eq_norm_sq_to_K, hv] at h1
  refine isTypeI_restrict_of_product hπ hη0 fun a ha c hc => ?_
  let f : A →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun x => VonNeumannAlgebra.vecSum η (π x)
      map_add' := fun x y => by rw [map_add, VonNeumannAlgebra.vecSum_add]
      map_smul' := fun r x => by
        rw [map_smul, VonNeumannAlgebra.vecSum_smul, RingHom.id_apply, smul_eq_mul] }
    (‖η‖ * ‖η‖) fun x => by
      show ‖⟪η, VonNeumannAlgebra.ampApply η (π x)⟫_ℂ‖ ≤ _
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      gcongr
      refine (VonNeumannAlgebra.norm_ampApply_le η (π x)).trans ?_
      rw [mul_comm]
      gcongr
      exact NonUnitalStarAlgHom.norm_apply_le π x
  let M : Submodule ℂ A := LinearMap.ker
    (f.toLinearMap.comp (LinearMap.mulRight ℂ a) - f a • f.toLinearMap)
  have hM : IsClosed (M : Set A) := isClosed_eq
    ((f.continuous.comp (continuous_id.mul continuous_const)).sub
      (f.continuous.const_smul _)) continuous_const
  have hcM : c ∈ M := hι.mem_of_forall_mul_mem_region hM (Γ := T \ S) (Δ := Sᶜ)
    (fun b hb b' hb' => ?_) hc
  · have h : f (c * a) - f a * f c = 0 := hcM
    change VonNeumannAlgebra.vecSum η (π (c * a)) - _ = 0 at h
    rw [map_mul] at h
    rw [sub_eq_zero.1 h]
    exact mul_comm _ _
  · show f (b * b' * a) - f a * f (b * b') = 0
    have hT' : b' ∈ hι.regionAlgebra Tᶜ :=
      hι.regionAlgebra_mono (show Sᶜ \ (T \ S) ⊆ Tᶜ from fun x hx hxT => hx.2 ⟨hxT, hx.1⟩) hb'
    have hbT : b ∈ hι.regionAlgebra T := hι.regionAlgebra_mono Set.sdiff_subset hb
    have haT : a ∈ hι.regionAlgebra T := hι.regionAlgebra_mono hST ha
    rw [mul_assoc, (hι.commute_of_mem_regionAlgebra disjoint_compl_left hT' haT).eq, ← mul_assoc,
      show f (b * a * b') = _ from hη _ (mul_mem hbT haT) ⟨b', hT'⟩,
      show f (b * b') = _ from hη b hbT ⟨b', hT'⟩, show f a = _ from hηT a haT, hprod a ha b hb]
    ring

/-- Irreducible representations of type I on a set with vectors of one functional there are
quasi-equivalent on the set. -/
theorem isQuasiEquivalent_restrict_of_inner_eq
    (hπS : (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hσS : (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    {x : H} {y : K} (hx : x ≠ 0)
    (h : ∀ a ∈ hι.regionAlgebra S, ⟪x, π a x⟫_ℂ = ⟪y, σ a y⟫_ℂ) :
    (π.comp (hι.regionAlgebra S).subtype).IsQuasiEquivalent
      (σ.comp (hι.regionAlgebra S).subtype) := by
  set π' := π.comp (hι.regionAlgebra S).subtype
  let φ : hι.regionAlgebra S →ₗ[ℂ] ℂ := (innerSL ℂ x).toLinearMap.comp
    ((ContinuousLinearMap.apply ℂ H x).toLinearMap.comp π'.toAlgHom.toLinearMap)
  obtain ⟨L, _, _, _, ρ, Θ, hρ⟩ := π'.exists_isGNSTriple_of_vector x φ fun b => rfl
  have hΘ : Θ ≠ 0 := fun hΘ => hx (by
    have h1 := hρ.inner_apply 1
    rw [hΘ, inner_zero_left] at h1
    simpa [φ, π'] using h1.symm)
  exact (StarAlgHom.isQuasiEquivalent_of_vectorFunctional
      (VonNeumannAlgebra.isFactor_iff_isFactorB.mp hπS.1) hρ hΘ x fun b => rfl).trans
    (StarAlgHom.isQuasiEquivalent_of_vectorFunctional
      (VonNeumannAlgebra.isFactor_iff_isFactorB.mp hσS.1) hρ hΘ y fun b => h b b.2).symm

/-- Nonzero projections in the algebras that `π` and `σ` generate on `S` compress both, on the
algebra of `S`, onto one functional. -/
def HasCommonCompression (hι : IsQuasiLocalAlgebra d ι) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (S : Set V) : Prop :=
  ∃ p ∈ (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra,
    ∃ q ∈ (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra,
      p ≠ 0 ∧ IsStarProjection p ∧ q ≠ 0 ∧ IsStarProjection q ∧
        ∀ a ∈ hι.regionAlgebra S, ∃ c : ℂ, p * π a * p = c • p ∧ q * σ a * q = c • q

/-- Representations quasi-equivalent on a set of type I have a common compression there. -/
theorem HasCommonCompression.of_isQuasiEquivalent [Nontrivial H]
    (hS : (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (he : (π.comp (hι.regionAlgebra S).subtype).IsQuasiEquivalent
      (σ.comp (hι.regionAlgebra S).subtype)) : hι.HasCommonCompression π σ S := by
  obtain ⟨L, _, _, _, ρ, k, hρ, heρ, hk⟩ := exists_irreducible_of_isTypeI hS
  obtain ⟨p, hpM, hp0, hps, hpp, hpa⟩ := exists_projection_of_vector hρ heρ hk
  obtain ⟨q, hqM, hq0, hqs, hqq, hqa⟩ := exists_projection_of_vector hρ (heρ.trans he) hk
  exact ⟨p, hpM, q, hqM, hp0, ⟨hpp, hps⟩, hq0, ⟨hqq, hqs⟩,
    fun a ha => ⟨_, hpa ⟨a, ha⟩, hqa ⟨a, ha⟩⟩⟩

/-- **Common compressions of disjoint sets multiply.** -/
theorem HasCommonCompression.union (hS : hι.HasCommonCompression π σ S)
    (hT : hι.HasCommonCompression π σ T) (hπ : π.IsIrreducibleRep) (hσ : σ.IsIrreducibleRep)
    (hd : Disjoint S T) : hι.HasCommonCompression π σ (S ∪ T) := by
  obtain ⟨p, hp, q, hq, hp0, hpP, hq0, hqP, hpq⟩ := hS
  obtain ⟨p', hp', q', hq', hp0', hpP', hq0', hqP', hpq'⟩ := hT
  have hcp : Commute p p' := StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hp fun a =>
    (commute_generated hd.symm hp' a.2).symm
  have hcq : Commute q q' := StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hq fun a =>
    (commute_generated hd.symm hq' a.2).symm
  refine ⟨p * p', mul_mem (generated_mono Set.subset_union_left hp)
      (generated_mono Set.subset_union_right hp'), q * q',
    mul_mem (generated_mono Set.subset_union_left hq) (generated_mono Set.subset_union_right hq'),
    mul_ne_zero_of_commute (Γ := S) hπ hp0 hp0'
      (fun b hb => commute_generated disjoint_compl_right hp hb)
      (fun a ha => commute_generated hd.symm hp' ha), hpP.mul hpP' hcp,
    mul_ne_zero_of_commute (Γ := S) hσ hq0 hq0'
      (fun b hb => commute_generated disjoint_compl_right hq hb)
      (fun a ha => commute_generated hd.symm hq' ha), hqP.mul hqP' hcq, fun x hx => ?_⟩
  let f : A →ₗ[ℂ] (H →L[ℂ] H) × (K →L[ℂ] K) :=
    (((LinearMap.mulRight ℂ (p * p')).comp
      ((LinearMap.mulLeft ℂ (p * p')).comp π.toAlgHom.toLinearMap))).prod
    ((LinearMap.mulRight ℂ (q * q')).comp
      ((LinearMap.mulLeft ℂ (q * q')).comp σ.toAlgHom.toLinearMap))
  let l : Submodule ℂ ((H →L[ℂ] H) × (K →L[ℂ] K)) := ℂ ∙ (p * p', q * q')
  have hcont : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (g : A →⋆ₐ[ℂ] (X →L[ℂ] X)) (r : X →L[ℂ] X), Continuous fun a => r * g a * r := fun g r =>
    (continuous_const.mul (AddMonoidHomClass.continuous_of_bound g 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le g a)).mul continuous_const
  have hl : IsClosed ((l.comap f : Submodule ℂ A) : Set A) :=
    (Submodule.closed_of_finiteDimensional l).preimage
      ((hcont π (p * p')).prodMk (hcont σ (q * q')))
  have hfx : x ∈ l.comap f := hι.mem_of_forall_mul_mem_region hl (Γ := S) (Δ := S ∪ T)
    (fun a ha b hb => ?_) hx
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfx
    exact ⟨c, (congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩
  · have hbT : b ∈ hι.regionAlgebra T :=
      hι.regionAlgebra_mono (fun y hy => hy.1.resolve_left hy.2) hb
    obtain ⟨c, hc₁, hc₂⟩ := hpq a ha
    obtain ⟨c', hc₁', hc₂'⟩ := hpq' b hbT
    have key : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        (g : A →⋆ₐ[ℂ] (X →L[ℂ] X)) (r r' : X →L[ℂ] X), Commute r r' → Commute r' (g a) →
        Commute r (g b) → r * g a * r = c • r → r' * g b * r' = c' • r' →
        r * r' * g (a * b) * (r * r') = (c * c') • (r * r') := by
      intro X _ _ _ g r r' hrr hra hrb h1 h2
      calc r * r' * g (a * b) * (r * r')
          = r * g a * r' * (g b * r) * r' := by
            rw [map_mul, mul_assoc r r', ← mul_assoc r', hra.eq]
            simp only [mul_assoc]
        _ = r * g a * (r' * r) * (g b * r') := by
            rw [← hrb.eq]
            simp only [mul_assoc]
        _ = (r * g a * r) * (r' * g b * r') := by
            rw [hrr.symm.eq]
            simp only [mul_assoc]
        _ = (c * c') • (r * r') := by rw [h1, h2, smul_mul_smul_comm]
    refine Submodule.mem_span_singleton.2 ⟨c * c', Prod.ext ?_ ?_⟩
    · exact (key π p p' hcp (commute_generated hd.symm hp' ha) (commute_generated hd hp hbT)
        hc₁ hc₁').symm
    · exact (key σ q q' hcq (commute_generated hd.symm hq' ha) (commute_generated hd hq hbT)
        hc₂ hc₂').symm

/-- **A common compression on all sites gives quasi-equivalence.** -/
theorem HasCommonCompression.isQuasiEquivalent (h : hι.HasCommonCompression π σ Set.univ)
    (hπ : π.IsIrreducibleRep) (hσ : σ.IsIrreducibleRep) : π.IsQuasiEquivalent σ := by
  obtain ⟨p, -, q, -, hp0, hpP, hq0, hqP, hpq⟩ := h
  have hvec : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (g : A →⋆ₐ[ℂ] (X →L[ℂ] X)) (r : X →L[ℂ] X), r ≠ 0 → IsStarProjection r →
      ∃ v : X, v ≠ 0 ∧ ∀ (a : A) (c : ℂ), r * g a * r = c • r → ⟪v, g a v⟫_ℂ = c := by
    intro X _ _ _ g r hr hrP
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hr
    have hy0 : r y ≠ 0 := hy
    set v := ((‖r y‖⁻¹ : ℝ) : ℂ) • r y with hv'
    have hv : ‖v‖ = 1 := by simp [hv', norm_smul, hy0]
    have hrv : r v = v := by
      rw [hv', map_smul, ← mul_apply_eq_comp, hrP.isIdempotentElem.eq]
    refine ⟨v, fun h => by simp [h] at hv, fun a c hc => ?_⟩
    calc ⟪v, g a v⟫_ℂ = ⟪r v, g a (r v)⟫_ℂ := by rw [hrv]
      _ = ⟪v, (r * g a * r) v⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hrP.isSelfAdjoint).apply_clm _ _
      _ = c := by
        rw [hc, smul_apply, hrv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
        simp
  obtain ⟨v, hv0, hv⟩ := hvec π p hp0 hpP
  obtain ⟨w, -, hw⟩ := hvec σ q hq0 hqP
  refine hπ.isQuasiEquivalent_of_inner_eq hσ (x := v) (y := w) hv0 fun a => ?_
  obtain ⟨c, hc, hc'⟩ := hpq a (hι.mem_regionAlgebra_univ a)
  rw [hv a c hc, hw a c hc']

end Quantum.Lattice.IsQuasiLocalAlgebra
