import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.Regular
import Canon.Lemmas.GroupHomology.DirectSum
import Canon.Lemmas.RingTheory.ModuleOrderProd

/-!
# Twisted Alexander polynomials of direct sums

Let `R` be a commutative ring such that `R[t^{±1}]` is a domain with greatest common divisors.

* If a homomorphism `α : π → G` has its image in a subgroup `H` of finite index `k`, the free
  `R[t^{±1}]`-module on `G` is, as a representation of `π`, the direct sum of `k` copies of the
  free module on `H`, one for each right coset of `H` (`TwistedAlexanderB.cosetInclusion`,
  `TwistedAlexanderB.cosetProjection`). So the homology with coefficients in the first is the
  direct sum of `k` copies of the homology with coefficients in the second
  (`TwistedAlexanderB.regularCosetEquiv`), and its orders are the `k`-th powers of the orders of
  the latter (`TwistedAlexanderB.isOrder_regularRep_pow_index`).
* The twisted Alexander module of a direct sum of two representations is the direct sum of their
  twisted Alexander modules (`TwistedAlexanderB.moduleProdEquiv`), and the product of their
  twisted Alexander polynomials is a twisted Alexander polynomial of the direct sum
  (`TwistedAlexanderB.isGroupPolynomial_prod_of_isGCDMonoid`).
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial CategoryTheory

noncomputable section

namespace TwistedAlexanderB

variable {π G : Type} [Group π] [Group G] {R : Type} [CommRing R]

section Coset

variable (H : Subgroup G)

/-- The bijection of `H` onto the right coset `H s⁻¹`, where `s` is the chosen representative of
the left coset `c`: this right coset is the set of the elements of `G` whose inverses lie in
`c`. -/
def cosetTranslate (c : G ⧸ H) (h : H) : G := (h : G) * (Quotient.out c)⁻¹

/-- The map `cosetTranslate H c` from `H` to `G` is injective. -/
theorem cosetTranslate_injective (c : G ⧸ H) : Function.Injective (cosetTranslate H c) :=
  fun _ _ h => Subtype.ext (mul_right_cancel h)

/-- The inverse of `cosetTranslate H c h` lies in the left coset `c`. -/
theorem mk_inv_cosetTranslate (c : G ⧸ H) (h : H) :
    (QuotientGroup.mk (cosetTranslate H c h)⁻¹ : G ⧸ H) = c := by
  rw [cosetTranslate, mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.2)]
  exact QuotientGroup.out_eq' c

/-- Every element `x` of `G` is a value of `cosetTranslate H c`, for `c` the left coset of `x⁻¹`. -/
theorem exists_cosetTranslate_eq (x : G) :
    ∃ h : H, cosetTranslate H (QuotientGroup.mk x⁻¹) h = x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
  refine ⟨⟨x * Quotient.out (QuotientGroup.mk x⁻¹ : G ⧸ H), ?_⟩, ?_⟩
  · rw [hk, mul_inv_cancel_left]
    exact k.2
  · rw [cosetTranslate, mul_inv_cancel_right]

/-- An element `x` of `G` is a value of `cosetTranslate H c` exactly when `x⁻¹` lies in the left
coset `c`. -/
theorem mem_range_cosetTranslate_iff (c : G ⧸ H) (x : G) :
    x ∈ Set.range (cosetTranslate H c) ↔ (QuotientGroup.mk x⁻¹ : G ⧸ H) = c := by
  constructor
  · rintro ⟨h, rfl⟩
    exact mk_inv_cosetTranslate H c h
  · rintro rfl
    exact exists_cosetTranslate_eq H x

variable (φ : π →* Multiplicative ℤ) (α : π →* G) (hH : ∀ g, α g ∈ H)

/-- The inclusion of the free module on `H` into the free module on `G` as the part spanned by
the right coset `H s⁻¹`; it commutes with the actions of `π` through `α`. -/
def cosetInclusion (c : G ⧸ H) :
    Rep.of (regularRep R φ (α.codRestrict H hH)) ⟶ Rep.of (regularRep R φ α) :=
  Rep.ofHom ⟨Finsupp.lmapDomain R[T;T⁻¹] R[T;T⁻¹] (cosetTranslate H c), fun g => by
    refine Finsupp.lhom_ext fun h p => ?_
    simp only [LinearMap.comp_apply]
    rw [regularRep_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, regularRep_single]
    simp [cosetTranslate, mul_assoc]⟩

/-- The projection of the free module on `G` onto the part spanned by the right coset `H s⁻¹`,
identified with the free module on `H`; it commutes with the actions of `π` through `α`. -/
def cosetProjection (c : G ⧸ H) :
    Rep.of (regularRep R φ α) ⟶ Rep.of (regularRep R φ (α.codRestrict H hH)) :=
  Rep.ofHom ⟨Finsupp.lcomapDomain (cosetTranslate H c) (cosetTranslate_injective H c), fun g => by
    refine Finsupp.lhom_ext fun x p => ?_
    simp only [LinearMap.comp_apply]
    rw [regularRep_single, Finsupp.lcomapDomain_apply, Finsupp.lcomapDomain_apply]
    by_cases hx : x ∈ Set.range (cosetTranslate H c)
    · obtain ⟨h, rfl⟩ := hx
      have e : α g * cosetTranslate H c h = cosetTranslate H c (α.codRestrict H hH g * h) := by
        simp [cosetTranslate, mul_assoc]
      rw [e, Finsupp.comapDomain_single, Finsupp.comapDomain_single, regularRep_single]
    · have hx' : α g * x ∉ Set.range (cosetTranslate H c) := by
        rw [mem_range_cosetTranslate_iff] at hx ⊢
        rwa [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem (hH g))]
      rw [Finsupp.comapDomain_single_of_not_mem_range hx,
        Finsupp.comapDomain_single_of_not_mem_range hx', map_zero]⟩

/-- The inclusion of the part of a coset followed by the projection onto the part of the same coset
is the identity. -/
theorem cosetInclusion_comp_cosetProjection (c : G ⧸ H) :
    cosetInclusion (R := R) H φ α hH c ≫ cosetProjection H φ α hH c = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  refine LinearMap.ext fun v => ?_
  exact Finsupp.comapDomain_mapDomain _ (cosetTranslate_injective H c) v

/-- The inclusion of the part of a coset followed by the projection onto the part of another coset
is zero. -/
theorem cosetInclusion_comp_cosetProjection_of_ne {c c' : G ⧸ H} (h : c ≠ c') :
    cosetInclusion (R := R) H φ α hH c ≫ cosetProjection H φ α hH c' = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  refine Finsupp.lhom_ext fun x p => ?_
  change Finsupp.lcomapDomain (R := R[T;T⁻¹]) (cosetTranslate H c')
    (cosetTranslate_injective H c')
    (Finsupp.lmapDomain R[T;T⁻¹] R[T;T⁻¹] (cosetTranslate H c) (Finsupp.single x p)) = 0
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lcomapDomain_apply,
    Finsupp.comapDomain_single_of_not_mem_range]
  rw [mem_range_cosetTranslate_iff, mk_inv_cosetTranslate]
  exact h

/-- For a subgroup of finite index, the projections onto the parts of the cosets followed by the
inclusions add up to the identity. -/
theorem sum_cosetProjection_comp_cosetInclusion [Fintype (G ⧸ H)] :
    ∑ c, cosetProjection (R := R) H φ α hH c ≫ cosetInclusion H φ α hH c = 𝟙 _ := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum]
  refine Finsupp.lhom_ext fun x p => ?_
  rw [LinearMap.sum_apply]
  have key : ∀ c : G ⧸ H,
      (cosetProjection (R := R) H φ α hH c ≫ cosetInclusion H φ α hH c).hom.toLinearMap
          (Finsupp.single x p)
        = if (QuotientGroup.mk x⁻¹ : G ⧸ H) = c then Finsupp.single x p else 0 := by
    intro c
    change Finsupp.lmapDomain R[T;T⁻¹] R[T;T⁻¹] (cosetTranslate H c)
      (Finsupp.lcomapDomain (R := R[T;T⁻¹]) (cosetTranslate H c) (cosetTranslate_injective H c)
        (Finsupp.single x p)) = _
    rw [Finsupp.lcomapDomain_apply]
    split_ifs with hc
    · obtain ⟨h, rfl⟩ := (mem_range_cosetTranslate_iff H c x).2 hc
      rw [Finsupp.comapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    · rw [Finsupp.comapDomain_single_of_not_mem_range
        (fun hx => hc ((mem_range_cosetTranslate_iff H c x).1 hx)), map_zero]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rfl

/-- **The free module on `G` over a subgroup.** If `α : π → G` has its image in a subgroup `H` of
finite index, the homology of `π` with coefficients in the free `R[t^{±1}]`-module on `G` is the
direct sum, over the cosets of `H`, of copies of the homology with coefficients in the free
module on `H`. -/
def regularCosetEquiv [Fintype (G ⧸ H)] (n : ℕ) :
    groupHomology (Rep.of (regularRep R φ α)) n ≃ₗ[R[T;T⁻¹]]
      (G ⧸ H → groupHomology (Rep.of (regularRep R φ (α.codRestrict H hH))) n) :=
  groupHomology.piEquiv (cosetInclusion H φ α hH) (cosetProjection H φ α hH)
    (cosetInclusion_comp_cosetProjection H φ α hH)
    (fun _ _ h => cosetInclusion_comp_cosetProjection_of_ne H φ α hH h)
    (sum_cosetProjection_comp_cosetInclusion H φ α hH) n

/-- If `α : π → G` has its image in a subgroup `H` of finite index `k`, an order of the homology
with coefficients in the free module on `G` is the `k`-th power of an order of the homology with
coefficients in the free module on `H`. -/
theorem isOrder_regularRep_pow_index [IsDomain R[T;T⁻¹]] [IsGCDMonoid R[T;T⁻¹]]
    [Finite (G ⧸ H)] (n : ℕ) {Δ : R[T;T⁻¹]}
    (h : Module.IsOrderB R[T;T⁻¹]
      (groupHomology (Rep.of (regularRep R φ (α.codRestrict H hH))) n) Δ) :
    Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (regularRep R φ α)) n) (Δ ^ H.index) := by
  have := Fintype.ofFinite (G ⧸ H)
  exact Module.IsOrderB.map_linearEquiv (regularCosetEquiv H φ α hH n).symm (h.pi_const (G ⧸ H))

end Coset

section Prod

variable {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (φ : π →* Multiplicative ℤ)

/-- The morphism of twisted coefficient systems `V[t^{±1}] ⟶ W[t^{±1}]` induced by a linear map
`V → W` that commutes with the actions of `π`. -/
def coefficientHom {ρ : Representation R π V} {σ : Representation R π W} (f : V →ₗ[R] W)
    (hf : ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f) :
    Rep.of (coefficientRep φ ρ) ⟶ Rep.of (coefficientRep φ σ) :=
  Rep.ofHom ⟨f.baseChange R[T;T⁻¹], fun g => by
    change f.baseChange R[T;T⁻¹] ∘ₗ ((T (φ g).toAdd : R[T;T⁻¹]) • (ρ g).baseChange R[T;T⁻¹])
      = ((T (φ g).toAdd : R[T;T⁻¹]) • (σ g).baseChange R[T;T⁻¹]) ∘ₗ f.baseChange R[T;T⁻¹]
    rw [LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, hf g]⟩

variable (ρ : Representation R π V) (σ : Representation R π W)

/-- **Twisted homology of a direct sum.** The twisted Alexander module of a direct sum of two
representations is the direct sum of their twisted Alexander modules, in every degree. -/
def moduleProdEquiv (n : ℕ) :
    TwistedAlexanderB.groupModule φ (ρ.prod σ) n ≃ₗ[R[T;T⁻¹]]
      TwistedAlexanderB.groupModule φ ρ n × TwistedAlexanderB.groupModule φ σ n :=
  groupHomology.prodEquiv
    (coefficientHom φ (σ := ρ.prod σ) (LinearMap.inl R V W) fun g => by ext <;> simp)
    (coefficientHom φ (σ := ρ.prod σ) (LinearMap.inr R V W) fun g => by ext <;> simp)
    (coefficientHom φ (ρ := ρ.prod σ) (LinearMap.fst R V W) fun g => by ext <;> simp)
    (coefficientHom φ (ρ := ρ.prod σ) (LinearMap.snd R V W) fun g => by ext <;> simp)
    (by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      change (LinearMap.fst R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.inl R V W).baseChange R[T;T⁻¹]
        = LinearMap.id
      rw [← LinearMap.baseChange_comp, LinearMap.fst_comp_inl, LinearMap.baseChange_id])
    (by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      change (LinearMap.snd R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.inr R V W).baseChange R[T;T⁻¹]
        = LinearMap.id
      rw [← LinearMap.baseChange_comp, LinearMap.snd_comp_inr, LinearMap.baseChange_id])
    (by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      change (LinearMap.snd R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.inl R V W).baseChange R[T;T⁻¹]
        = 0
      rw [← LinearMap.baseChange_comp, LinearMap.snd_comp_inl, LinearMap.baseChange_zero])
    (by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      change (LinearMap.fst R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.inr R V W).baseChange R[T;T⁻¹]
        = 0
      rw [← LinearMap.baseChange_comp, LinearMap.fst_comp_inr, LinearMap.baseChange_zero])
    (by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
      change (LinearMap.inl R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.fst R V W).baseChange R[T;T⁻¹]
        + (LinearMap.inr R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.snd R V W).baseChange R[T;T⁻¹]
        = LinearMap.id
      have e : LinearMap.inl R V W ∘ₗ LinearMap.fst R V W
          + LinearMap.inr R V W ∘ₗ LinearMap.snd R V W = LinearMap.id := by
        ext <;> simp
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
        e, LinearMap.baseChange_id]) n

/-- **Twisted Alexander polynomials of a direct sum.** Over a ring `R` such that `R[t^{±1}]` is a
domain with greatest common divisors, the product of twisted Alexander polynomials of two
representations is a twisted Alexander polynomial of their direct sum, in every degree. -/
theorem isGroupPolynomial_prod_of_isGCDMonoid [IsDomain R[T;T⁻¹]]
    [IsGCDMonoid R[T;T⁻¹]] (n : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ n Δ) (h' : TwistedAlexanderB.IsGroupPolynomial φ σ n Δ') :
    TwistedAlexanderB.IsGroupPolynomial φ (ρ.prod σ) n (Δ * Δ') :=
  Module.IsOrderB.map_linearEquiv (moduleProdEquiv φ ρ σ n).symm (Module.IsOrderB.prod h h')

end Prod

end TwistedAlexanderB
