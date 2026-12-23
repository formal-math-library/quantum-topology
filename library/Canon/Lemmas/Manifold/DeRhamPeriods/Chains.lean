/-
Integrals of forms smooth on an open set over chains carried by it.
-/
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.SmoothingOperator
import Canon.Lemmas.Manifold.LocalCohomology.MayerVietoris

/-!
# Periods on chains of continuous simplices

Chains are finitely supported integer functions on continuous simplices.  The integral of a form
over such a chain is the sum of the integrals over its smooth simplices.  A form which is smooth
on an open set agrees near a compact subset with a smooth form, so the integral over smooth chains
carried by the set is linear in such forms and satisfies Stokes' formula.

## Main definitions

* `Manifold.DeRhamPeriods.chainsIn S k`: the chains carried by `S`.
* `Manifold.DeRhamPeriods.smoothChains I M k`: the chains of smooth simplices.
* `Manifold.DeRhamPeriods.smoothMapsOfClass I M r k`: the simplices extending to maps of class
  `C^r` on open sets.
* `Manifold.DeRhamPeriods.IsAffineStable A`: a family of simplices closed under affine maps.
* `Manifold.DeRhamPeriods.relSmoothChains I R k`: the chains of simplices which are smooth or
  carried by `R`.
* `Manifold.DeRhamPeriods.IsRelCycle R k z`: the boundary of `z` is carried by `R`.
* `Manifold.DeRhamPeriods.schainIntegral I η`: the integral over chains.

## Main results

* `Manifold.DeRhamPeriods.schainIntegral_extDeriv`: Stokes' formula for forms smooth on an open
  set.
* `Manifold.DeRhamPeriods.exists_small_decomposition`: chains carried by a union of two open sets.
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

section Chains

variable {X : Type*} [TopologicalSpace X] {S T : Set X} {k : ℕ}

/-- The chains whose simplices lie in `S`. -/
def chainsIn (S : Set X) (k : ℕ) : Submodule ℤ (SChain X k) :=
  supported ℤ ℤ {σ | range σ ⊆ S}

/-- A chain lies in `S` if and only if every simplex of its support does. -/
theorem mem_chainsIn {c : SChain X k} : c ∈ chainsIn S k ↔ ∀ σ ∈ c.support, range σ ⊆ S :=
  Iff.rfl

/-- A single simplex lying in `S` is a chain in `S`. -/
theorem single_mem_chainsIn {σ : C(Splx k, X)} (h : range σ ⊆ S) (a : ℤ) :
    single σ a ∈ chainsIn S k :=
  single_mem_supported ℤ a h

/-- The chains in a smaller set are chains in a larger one. -/
theorem chainsIn_mono (h : S ⊆ T) : chainsIn S k ≤ chainsIn T k :=
  supported_mono fun _ hσ => hσ.trans h

/-- The chains in two sets are the chains in their intersection. -/
theorem chainsIn_inter : chainsIn (S ∩ T) k = chainsIn S k ⊓ chainsIn T k := by
  rw [chainsIn, chainsIn, chainsIn, ← supported_inter]
  congr 1
  ext σ
  exact subset_inter_iff

/-- Chains in `S` are the chains small for the family with the one member `S`. -/
theorem smallSupp_iff_mem_chainsIn {c : SChain X k} : SmallSupp {S} c ↔ c ∈ chainsIn S k :=
  ⟨fun h σ hσ => by obtain ⟨_, rfl, h'⟩ := h σ hσ; exact h', fun h σ hσ => ⟨S, rfl, h hσ⟩⟩

/-- The boundary of a chain in `S` is in `S`. -/
theorem sbdry_mem_chainsIn {c : SChain X (k + 1)} (hc : c ∈ chainsIn S (k + 1)) :
    sbdry X k c ∈ chainsIn S k :=
  smallSupp_iff_mem_chainsIn.1 (smallSupp_iff_mem_chainsIn.2 hc).map_sbdry

/-- The boundary of `z` is carried by `R`; chains of degree zero have no boundary. -/
def IsRelCycle (R : Set X) : (k : ℕ) → SChain X k → Prop
  | 0, _ => True
  | k + 1, z => sbdry X k z ∈ chainsIn R k

/-- A boundary is a relative cycle. -/
theorem isRelCycle_sbdry {R : Set X} (c : SChain X (k + 1)) : IsRelCycle R k (sbdry X k c) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    show sbdry X k (sbdry X (k + 1) c) ∈ chainsIn R k
    rw [sbdry_sbdry]
    exact Submodule.zero_mem _

/-- A sum of relative cycles is a relative cycle. -/
theorem IsRelCycle.add {R : Set X} {z z' : SChain X k} (hz : IsRelCycle R k z)
    (hz' : IsRelCycle R k z') : IsRelCycle R k (z + z') := by
  cases k with
  | zero => exact trivial
  | succ k =>
    show sbdry X k (z + z') ∈ chainsIn R k
    rw [map_add]
    exact Submodule.add_mem _ hz hz'

/-- A chain in `R` is a relative cycle. -/
theorem isRelCycle_of_mem {R : Set X} {z : SChain X k} (hz : z ∈ chainsIn R k) :
    IsRelCycle R k z := by
  cases k with
  | zero => exact trivial
  | succ k => exact sbdry_mem_chainsIn hz

/-- The points of a chain lie in a compact subset of the set carrying it. -/
theorem exists_isCompact_mem_chainsIn {c : SChain X k} (hc : c ∈ chainsIn S k) :
    ∃ L, IsCompact L ∧ L ⊆ S ∧ c ∈ chainsIn L k :=
  ⟨⋃ σ ∈ c.support, range σ,
    c.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous,
    iUnion₂_subset hc, fun _ hσ => subset_biUnion_of_mem (u := fun τ : C(Splx k, X) => range τ) hσ⟩

/-- A family of simplices is closed under the affine maps of simplices. -/
def IsAffineStable (A : ∀ j, Set C(Splx j, X)) : Prop :=
  ∀ ⦃n j : ℕ⦄ ⦃σ : C(Splx n, X)⦄, σ ∈ A n → ∀ w : Fin (j + 1) → Splx n,
    σ.comp (SingularSubdivision.affine w) ∈ A j

/-- The boundary keeps the chains of a family closed under affine maps. -/
theorem IsAffineStable.sbdry_mem {A : ∀ j, Set C(Splx j, X)} (hA : IsAffineStable A)
    {c : SChain X (k + 1)} (hc : c ∈ supported ℤ ℤ (A (k + 1))) :
    sbdry X k c ∈ supported ℤ ℤ (A k) := by
  rw [supported_eq_span_single] at hc
  refine (Submodule.span_le (p := (supported ℤ ℤ (A k)).comap (sbdry X k))).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  show sbdry X k (single σ 1) ∈ supported ℤ ℤ (A k)
  rw [sbdry_single]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (single_mem_supported ℤ 1 (face_eq_affine k i ▸ hA hσ _))

/-- The operator of the small simplices theorem keeps the chains of a family closed under affine
maps. -/
theorem IsAffineStable.hop_mem {A : ∀ j, Set C(Splx j, X)} (hA : IsAffineStable A)
    (𝒰 : Set (Set X)) {c : SChain X k} (hc : c ∈ supported ℤ ℤ (A k)) :
    hop 𝒰 k c ∈ supported ℤ ℤ (A (k + 1)) := by
  classical
  rw [supported_eq_span_single] at hc
  refine (Submodule.span_le (p := (supported ℤ ℤ (A (k + 1))).comap (hop 𝒰 k))).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  show hop 𝒰 k (single σ 1) ∈ supported ℤ ℤ (A (k + 1))
  rw [hop_single, Dsum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Sd_iterate_single, Th_real]
  intro τ hτ
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact hA hσ w

/-- A chain in a union of two open sets is, up to a boundary and the image of its boundary under
an operator, the sum of chains in the two sets; the operator and the parts keep the chains of
families closed under affine maps and the chains in any set. -/
theorem exists_small_decomposition [T2Space X] {W₁ W₂ : Set X} (h₁ : IsOpen W₁) (h₂ : IsOpen W₂)
    {c : SChain X (k + 1)} (hc : c ∈ chainsIn (W₁ ∪ W₂) (k + 1)) :
    ∃ D : ∀ j, SChain X j →ₗ[ℤ] SChain X (j + 1), (∀ (j : ℕ) (S : Set X), ∀ d ∈ chainsIn S j,
        D j d ∈ chainsIn S (j + 1)) ∧
      (∀ A, IsAffineStable A → ∀ (j : ℕ), ∀ d ∈ supported ℤ ℤ (A j),
        D j d ∈ supported ℤ ℤ (A (j + 1))) ∧
      ∃ a ∈ chainsIn W₁ (k + 1), ∃ b ∈ chainsIn W₂ (k + 1),
        c = a + b + sbdry X (k + 1) (D (k + 1) c) + D k (sbdry X k c) ∧
        (∀ A, IsAffineStable A → c ∈ supported ℤ ℤ (A (k + 1)) →
          a ∈ supported ℤ ℤ (A (k + 1)) ∧ b ∈ supported ℤ ℤ (A (k + 1))) := by
  classical
  obtain ⟨L, hL, hLW, hcL⟩ := exists_isCompact_mem_chainsIn hc
  set 𝒰 : Set (Set X) := {W₁, W₂, Lᶜ} with h𝒰def
  have h𝒰 : ⋃ U ∈ 𝒰, interior U = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ L
    · rcases hLW hx with h | h
      · exact mem_biUnion (x := W₁) (by simp [h𝒰def]) (by rwa [h₁.interior_eq])
      · exact mem_biUnion (x := W₂) (by simp [h𝒰def]) (by rwa [h₂.interior_eq])
    · exact mem_biUnion (x := Lᶜ) (by simp [h𝒰def])
        (by rwa [hL.isClosed.isOpen_compl.interior_eq])
  refine ⟨hop 𝒰, fun j S d hd => smallSupp_iff_mem_chainsIn.1
    (smallSupp_iff_mem_chainsIn.2 hd).map_hop, fun A hA j d hd => hA.hop_mem 𝒰 hd, ?_⟩
  set s := c - sbdry X (k + 1) (hop 𝒰 (k + 1) c) - hop 𝒰 k (sbdry X k c) with hs
  have hsmall : SmallSupp 𝒰 s := smallSupp_sub_hop h𝒰 c
  have hsL : s ∈ chainsIn L (k + 1) := by
    have hc' := smallSupp_iff_mem_chainsIn.2 hcL
    exact smallSupp_iff_mem_chainsIn.1 ((hc'.sub hc'.map_hop.map_sbdry).sub hc'.map_sbdry.map_hop)
  refine ⟨s.filter fun σ => range σ ⊆ W₁, fun σ hσ => ?_,
    s.filter fun σ => ¬ range σ ⊆ W₁, fun σ hσ => ?_, ?_, fun A hA hcs => ?_⟩
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  · rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
    obtain ⟨U, hU, hσU⟩ := hsmall σ hσ.1
    rcases hU with rfl | rfl | rfl
    · exact absurd hσU hσ.2
    · exact hσU
    · obtain ⟨y, hy⟩ : (range σ).Nonempty := range_nonempty _
      exact absurd (hsL hσ.1 hy) (hσU hy)
  · rw [filter_add_filter_not, hs]
    abel
  · have hsm : s ∈ supported ℤ ℤ (A (k + 1)) := Submodule.sub_mem _
      (Submodule.sub_mem _ hcs (hA.sbdry_mem (hA.hop_mem 𝒰 hcs)))
      (hA.hop_mem 𝒰 (hA.sbdry_mem hcs))
    constructor <;>
    · intro σ hσ
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hσ
      exact hsm hσ.1

end Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

variable (I M) in
/-- The chains of smooth simplices. -/
def smoothChains (k : ℕ) : Submodule ℤ (SChain M k) :=
  supported ℤ ℤ (smoothMaps I M k)

variable (I) in
/-- The chains whose simplices are smooth or lie in `R`. -/
def relSmoothChains (R : Set M) (k : ℕ) : Submodule ℤ (SChain M k) :=
  supported ℤ ℤ (smoothMaps I M k ∪ {σ | range σ ⊆ R})

/-- A chain of smooth simplices and simplices in `R` is the sum of a smooth chain and a chain in
`R`. -/
theorem relSmoothChains_eq (R : Set M) (k : ℕ) :
    relSmoothChains I R k = smoothChains I M k ⊔ chainsIn R k :=
  supported_union _ _

/-- Smooth chains are smooth relative to any set. -/
theorem smoothChains_le (R : Set M) : smoothChains I M k ≤ relSmoothChains I R k :=
  supported_mono subset_union_left

/-- Chains in `R` are smooth relative to `R`. -/
theorem chainsIn_le_relSmoothChains (R : Set M) : chainsIn R k ≤ relSmoothChains I R k :=
  supported_mono subset_union_right

/-- A chain of points is smooth. -/
theorem mem_smoothChains_zero (c : SChain M 0) : c ∈ smoothChains I M 0 := by
  intro σ _
  refine ⟨univ, fun _ => σ (stdSimplex.vertex 0), isOpen_univ, subset_univ _, contMDiffOn_const,
    fun x => congrArg σ ?_⟩
  exact Subsingleton.elim _ _

variable (I M) in
/-- Smooth simplices are closed under affine maps. -/
theorem isAffineStable_smoothMaps : IsAffineStable fun j => smoothMaps I M j :=
  fun _ _ _ hσ w => comp_affine_mem_smoothMaps hσ w

variable (I M) in
/-- The simplices which extend to maps of class `C^r` on open sets. -/
def smoothMapsOfClass (r : WithTop ℕ∞) (k : ℕ) : Set C(Splx k, M) :=
  {σ | ∃ (U : Set (Fin (k + 1) → ℝ)) (g : (Fin (k + 1) → ℝ) → M), IsOpen U ∧
    stdSimplex ℝ (Fin (k + 1)) ⊆ U ∧ ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) I r g U ∧
      ∀ t : Splx k, g t = σ t}

/-- A smooth simplex is of class `r` for `r ≤ ∞`. -/
theorem smoothMaps_subset {r : WithTop ℕ∞} (hr : r ≤ ∞) :
    smoothMaps I M k ⊆ smoothMapsOfClass I M r k :=
  fun _ ⟨U, g, hU, hsub, hg, hσ⟩ => ⟨U, g, hU, hsub, hg.of_le hr, hσ⟩

/-- A simplex of class `r` composed with an affine map of simplices is of class `r`. -/
theorem comp_affine_mem_smoothMapsOfClass {r : WithTop ℕ∞} {m : ℕ} {σ : C(Splx k, M)}
    (hσ : σ ∈ smoothMapsOfClass I M r k) (w : Fin (m + 1) → Splx k) :
    σ.comp (SingularSubdivision.affine w) ∈ smoothMapsOfClass I M r m := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := hσ
  have hL : ∀ s : WithTop ℕ∞, ContDiff ℝ s fun x : Fin (m + 1) → ℝ =>
      fun l => ∑ i, x i * (w i : Fin (k + 1) → ℝ) l := fun s =>
    contDiff_pi.2 fun l => ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  exact ⟨_, g ∘ _, hU.preimage (hL 0).continuous, fun x hx => hsub (affine_mem w ⟨x, hx⟩),
    hg.comp (hL r).contMDiff.contMDiffOn fun _ h => h,
    fun x => hσ (SingularSubdivision.affine w x)⟩

variable (I M) in
/-- The simplices of class `r` are closed under affine maps. -/
theorem isAffineStable_smoothMapsOfClass (r : WithTop ℕ∞) :
    IsAffineStable fun j => smoothMapsOfClass I M r j :=
  fun _ _ _ hσ w => comp_affine_mem_smoothMapsOfClass hσ w

section Boundary

variable [IsManifold I ∞ M]

/-- The boundary of a smooth chain is smooth. -/
theorem sbdry_mem_smoothChains {c : SChain M (k + 1)} (hc : c ∈ smoothChains I M (k + 1)) :
    sbdry M k c ∈ smoothChains I M k :=
  sbdry_mem_supported hc

/-- The boundary keeps the chains which are smooth relative to `R`. -/
theorem sbdry_mem_relSmoothChains {R : Set M} {c : SChain M (k + 1)}
    (hc : c ∈ relSmoothChains I R (k + 1)) : sbdry M k c ∈ relSmoothChains I R k := by
  rw [relSmoothChains_eq] at hc ⊢
  obtain ⟨s, hs, e, he, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup (sbdry_mem_smoothChains hs) (sbdry_mem_chainsIn he)

end Boundary

variable (I) in
open Classical in
/-- The integral of a form over a chain: the sum of the integrals over its smooth simplices. -/
def schainIntegral (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : SChain M k →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun σ =>
    if h : IsSmoothOnSimplex I M k σ then SmoothSimplex.integral I η ⟨σ, h⟩ else 0

/-- The integral over a single smooth simplex. -/
theorem schainIntegral_single (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    {σ : C(Splx k, M)} (hσ : σ ∈ smoothMaps I M k) (a : ℤ) :
    schainIntegral I η (single σ a) = a • SmoothSimplex.integral I η ⟨σ, hσ⟩ := by
  rw [schainIntegral, linearCombination_single]
  exact congrArg (a • ·) (dif_pos hσ)

/-- The integral over the chain of continuous maps of a smooth chain is that over the chain. -/
theorem schainIntegral_toSChain (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (d : SmoothSimplex I M k →₀ ℤ) :
    schainIntegral I η (toSChain k d) = chainIntegral I η d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [show toSChain (I := I) k (single σ a) = single ⟨σ.1, σ.continuous⟩ a from
      Finsupp.mapDomain_single, schainIntegral_single η (σ := ⟨σ.1, σ.continuous⟩) σ.2]
    exact (Finsupp.linearCombination_single _ _ _).symm

/-- The value of a smooth simplex in affine coordinates lies on the simplex. -/
theorem affine_mem_range {σ : C(Splx k, M)} (hσ : σ ∈ smoothMaps I M k) (x : Fin k → ℝ) :
    SmoothSimplex.affine I (⟨σ, hσ⟩ : SmoothSimplex I M k) x ∈ range σ := by
  unfold SmoothSimplex.affine
  split_ifs <;> exact ⟨_, rfl⟩

/-- The integral over a chain only depends on the values of the form on the set carrying it. -/
theorem schainIntegral_congr {L : Set M} {c : SChain M k} (hc : c ∈ chainsIn L k)
    {η θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h : ∀ y ∈ L, η y = θ y) :
    schainIntegral I η c = schainIntegral I θ c := by
  simp only [schainIntegral, linearCombination_apply]
  refine Finsupp.sum_congr fun σ hσ => congrArg (c σ • ·) ?_
  split_ifs with hs
  · refine MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet
      fun x _ => ?_
    simp only [h _ (hc hσ (affine_mem_range hs x))]
  · rfl

/-- The integral of the zero form vanishes. -/
theorem schainIntegral_zero (c : SChain M k) :
    schainIntegral I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) c = 0 := by
  simp only [schainIntegral, linearCombination_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  show c σ • _ = (0 : ℝ)
  split_ifs
  · erw [SmoothSimplex.integral_zero, smul_zero]
  · rw [smul_zero]

/-- The integral of a multiple of a form. -/
theorem schainIntegral_smul (r : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c : SChain M k) : schainIntegral I (r • η) c = r * schainIntegral I η c := by
  simp only [schainIntegral, linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]
  refine congrArg (c σ • ·) ?_
  split_ifs with hs
  · exact MeasureTheory.integral_const_mul r _
  · rw [mul_zero]

/-- The integral over a chain of points is the sum of the values at the points. -/
theorem schainIntegral_single_zero (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ)
    (σ : C(Splx 0, M)) (a : ℤ) :
    schainIntegral I η (single σ a) = a • η (σ (stdSimplex.vertex 0)) ![] := by
  have hσ : σ ∈ smoothMaps I M 0 :=
    mem_smoothChains_zero (single σ (1 : ℤ)) (by simp [support_single])
  erw [schainIntegral_single η hσ, SmoothSimplex.integral_zero_form]
  have hp : SmoothSimplex.affine I (⟨σ, hσ⟩ : SmoothSimplex I M 0) 0 = σ (stdSimplex.vertex 0) := by
    unfold SmoothSimplex.affine
    split_ifs
    · exact congrArg σ (Subsingleton.elim _ _)
    · rfl
  exact congrArg (a • ·) (form_apply_congr_point η hp ![])

section Local

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

open Classical in
/-- A form smooth on an open set agrees near a compact subset with a smooth form. -/
theorem exists_isSmoothForm_eventuallyEq {U L : Set M} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : η ∈ smoothFormsOn P U k) :
    ∃ θ, IsSmoothForm I θ ∧ ∀ x ∈ L, ∀ᶠ y in 𝓝 x, θ y = η y := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hU.isClosed_compl hL.isClosed (disjoint_left.2 fun x hx hxL => hx (hLU hxL))
  have h := indicator_fun_smul_mem (P := P) hU f.contMDiff hη (V := univ) fun x _ => by
    by_cases hx : x ∈ U
    · exact Or.inr hx
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)
  refine ⟨_, fun x₀ z hz => (contDiffWithinAt_formInChart x₀ hz (h _ (mem_univ _)).1).mono
    (extChartAt_target_subset_range x₀), fun x hx => ?_⟩
  filter_upwards [hU.mem_nhds (hLU hx), eventually_nhdsSet_iff_forall.1 hf1 x hx] with y hyU hy
  have hy' : f y = 1 := hy
  rw [if_pos hyU, hy', one_smul]

/-- The integral over smooth chains in an open set is additive in the forms smooth there. -/
theorem schainIntegral_add {U : Set M} (hU : IsOpen U)
    {η θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P U k)
    (hθ : θ ∈ smoothFormsOn P U k) {c : SChain M k} (hc : c ∈ smoothChains I M k)
    (hcU : c ∈ chainsIn U k) :
    schainIntegral I (η + θ) c = schainIntegral I η c + schainIntegral I θ c := by
  obtain ⟨L, hL, hLU, hcL⟩ := exists_isCompact_mem_chainsIn hcU
  obtain ⟨η', hη', hηη'⟩ := exists_isSmoothForm_eventuallyEq hU hL hLU hη
  obtain ⟨θ', hθ', hθθ'⟩ := exists_isSmoothForm_eventuallyEq hU hL hLU hθ
  rw [schainIntegral_congr hcL (θ := η' + θ') fun y hy => by
      rw [Pi.add_apply, Pi.add_apply, (hηη' y hy).self_of_nhds, (hθθ' y hy).self_of_nhds],
    schainIntegral_congr hcL (θ := η') fun y hy => (hηη' y hy).self_of_nhds.symm,
    schainIntegral_congr hcL (η := θ) (θ := θ') fun y hy => (hθθ' y hy).self_of_nhds.symm]
  obtain ⟨d, rfl⟩ := exists_toSChain_eq hc
  rw [schainIntegral_toSChain, schainIntegral_toSChain, schainIntegral_toSChain,
    Manifold.chainIntegral_add hη' hθ']

/-- The integral over smooth chains in an open set is subtractive in the forms smooth there. -/
theorem schainIntegral_sub {U : Set M} (hU : IsOpen U)
    {η θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P U k)
    (hθ : θ ∈ smoothFormsOn P U k) {c : SChain M k} (hc : c ∈ smoothChains I M k)
    (hcU : c ∈ chainsIn U k) :
    schainIntegral I (η - θ) c = schainIntegral I η c - schainIntegral I θ c := by
  rw [eq_sub_iff_add_eq,
    ← schainIntegral_add hU ((smoothFormsOn P U k).sub_mem hη hθ) hθ hc hcU, sub_add_cancel]

/-- **Stokes' formula** for a form smooth on an open set and a smooth chain in it. -/
theorem schainIntegral_extDeriv {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ smoothFormsOn P U k)
    {c : SChain M (k + 1)} (hc : c ∈ smoothChains I M (k + 1)) (hcU : c ∈ chainsIn U (k + 1)) :
    schainIntegral I (extDeriv I η) c = schainIntegral I η (sbdry M k c) := by
  obtain ⟨L, hL, hLU, hcL⟩ := exists_isCompact_mem_chainsIn hcU
  obtain ⟨η', hη', hηη'⟩ := exists_isSmoothForm_eventuallyEq hU hL hLU hη
  rw [schainIntegral_congr hcL (θ := extDeriv I η') fun y hy =>
      (extDeriv_congr_of_eventuallyEq (hηη' y hy)).symm,
    schainIntegral_congr (sbdry_mem_chainsIn hcL) (η := η) (θ := η') fun y hy =>
      (hηη' y hy).self_of_nhds.symm]
  obtain ⟨d, rfl⟩ := exists_toSChain_eq hc
  rw [sbdry_toSChain, schainIntegral_toSChain, schainIntegral_toSChain,
    chainIntegral_extDeriv hη']

/-- A closed form integrates to zero over the boundary of a smooth chain in its domain. -/
theorem schainIntegral_sbdry_eq_zero {U : Set M} (hU : IsOpen U)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U k)
    {c : SChain M (k + 1)} (hc : c ∈ smoothChains I M (k + 1)) (hcU : c ∈ chainsIn U (k + 1)) :
    schainIntegral I η (sbdry M k c) = 0 := by
  rw [← schainIntegral_extDeriv hU hη.1 hc hcU,
    schainIntegral_congr hcU (θ := 0) fun y hy => hη.2 y hy, schainIntegral_zero]

end Local

end Manifold.DeRhamPeriods
