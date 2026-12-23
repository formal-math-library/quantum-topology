import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.Factors

/-!
# Terms of commutators of two factors

The commutator of a factor in the first two of three legs and one in the last two expands in two
ways into tensors whose members are products of the members of the expansions. Both kinds of term
lie in the integral lattice of the braided core, and are multiples of `(q; q)` in it of the index
of the conjugation factor.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.exists_mem_braidedCore_of_second`: terms decaying in the first leg.
* `Canon.FormalQuantumGroup.exists_mem_braidedCore_of_first`: terms decaying in the last leg.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {ι : Type*}
  {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  (hd : ∀ i, (d i : ℂ) = D.d i)
  (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))

section Twist

variable {α β γ δ : I →₀ ℤ} {x y : RootPower D.a d 1}

include hd in
/-- Tails move to the end of a product at the cost of a power of `v`. -/
theorem mul_mul_K_eq (hy : IsRootWeight D d δ y) (α β : I →₀ ℤ) (x : RootPower D.a d 1) :
    x * y * rootLeg D.a d 0 (K D.a d (α + β)) = parameterHom (T (-D.form α δ)) •
      (x * rootLeg D.a d 0 (K D.a d α) * (y * rootLeg D.a d 0 (K D.a d β))) := by
  rw [mul_assoc x _ (y * _), ← mul_assoc _ y, hy.K_mul hd, ← parameterHom_T, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, map_one, one_smul, ← K_mul_K, map_mul]
  simp only [mul_assoc]

include hd hwt in
/-- Products of twisted elements of the integral lattices. -/
theorem mul_mul_K_mem_weightSpan
    (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
    (hx : x * rootLeg D.a d 0 (K D.a d α) ∈ weightSpan e wt γ)
    (hy : y * rootLeg D.a d 0 (K D.a d β) ∈ weightSpan e wt δ) :
    x * y * rootLeg D.a d 0 (K D.a d (α + β)) ∈ weightSpan e wt (γ + δ) := by
  rw [mul_mul_K_eq hd (isRootWeight_of_mul_K (isRootWeight_of_mem_weightSpan hwt hy))]
  exact (weightSpan e wt _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range)
    (mul_mem_weightSpan_of_gen h1 hx hy)

include hd in
/-- Products of twisted elements of the middle lattices. -/
theorem mul_mul_K_mem_weightLattice
    (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
    (hy' : IsRootWeight D d δ y)
    (hx : x * rootLeg D.a d 0 (K D.a d α) ∈ weightLattice e wt s γ)
    (hy : y * rootLeg D.a d 0 (K D.a d β) ∈ weightLattice e wt s δ) :
    x * y * rootLeg D.a d 0 (K D.a d (α + β)) ∈ weightLattice e wt s (γ + δ) := by
  rw [mul_mul_K_eq hd hy']
  exact (weightLattice e wt s _).smul_mem (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing)
    (mul_mem_weightLattice_of_gen h2 hx hy)

include hwt in
omit [Fintype I] [DecidableEq I] in
/-- Elements of the middle lattices have their weight. -/
theorem isRootWeight_of_mem_weightLattice (hx : x ∈ weightLattice e wt s γ) :
    IsRootWeight D d γ x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨⟨J, rfl⟩, rfl⟩ := hy; exact (hwt J).smul _
  | zero => exact fun i ↦ by simp
  | add y z _ _ hy hz => exact hy.add hz
  | smul r y _ hy => rw [Subring.smul_def]; exact hy.smul _

end Twist

omit [Fintype I] [DecidableEq I] in
/-- A tensor over three legs is the product of its factors in their legs. -/
theorem legTensor_three (a b c : RootPower D.a d 1) :
    legTensor D.a d 3 ![a, b, c] = rootPlace D.a d (singleLeg (0 : Fin 3)) a *
      rootPlace D.a d (singleLeg 1) b * rootPlace D.a d (singleLeg 2) c := by
  simp [legTensor_apply, List.ofFn_succ, mul_assoc]

/-- A tensor of total weight zero over three legs as a transmuted tensor. -/
theorem legTensor_three_eq (g h : I →₀ ℤ) (a b c : RootPower D.a d 1) :
    legTensor D.a d 3 ![a, b, c] = transmutedTensor D.a d ![g, -g - h, h]
      ![a * rootLeg D.a d 0 (K D.a d g), b * rootLeg D.a d 0 (K D.a d (-h)), c] := by
  rw [transmutedTensor_apply]
  congr 1
  funext i
  fin_cases i <;>
    simp [weightTail, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      mul_assoc, ← map_mul, K_mul_K, K_zero_eq_one]

variable (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := 3)))
  (hs : ∀ J, s J ∈ rootCyclotomicRing)

include he hs in
/-- An integral tensor of total weight zero that is `(q; q)ₖ` times one of the middle lattices is
that multiple of an element of the core. -/
theorem exists_mem_braidedCore_of_legTensor {g h : I →₀ ℤ} {a b c a' b' c' : RootPower D.a d 1}
    (ha : a * rootLeg D.a d 0 (K D.a d g) ∈ weightSpan e wt g)
    (hb : b * rootLeg D.a d 0 (K D.a d (-h)) ∈ weightSpan e wt (-g - h))
    (hc : c ∈ weightSpan e wt h)
    (ha' : a' * rootLeg D.a d 0 (K D.a d g) ∈ weightLattice e wt s g)
    (hb' : b' * rootLeg D.a d 0 (K D.a d (-h)) ∈ weightLattice e wt s (-g - h))
    (hc' : c' ∈ weightLattice e wt s h) {k : ℕ}
    (heq : legTensor D.a d 3 ![a, b, c] = rootPochhammer ℂ k • legTensor D.a d 3 ![a', b', c']) :
    ∃ z ∈ braidedCore e wt s 3, legTensor D.a d 3 ![a, b, c] = rootPochhammer ℂ k • z := by
  rw [rootPochhammer_eq_parameterHom] at heq ⊢
  refine exists_mem_integralPart_eq_smul he (fun J ↦ Subring.prod_mem _ fun i _ ↦ hs _)
    (qPochhammer_T_two_ne_zero k) ?_ heq ?_
  · rw [legTensor_three_eq g h]
    exact transmutedTensor_mem_dilatation fun i ↦ by fin_cases i <;> assumption
  · rw [legTensor_three_eq g h]
    exact transmutedTensor_mem_parameterSpan fun i ↦ by fin_cases i <;> assumption

variable (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
  (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))

/-- A linear map of one leg shifts twisted elements of weight `γ` by `α` in both lattices. -/
def MapsTwisted (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)
    (γ α : I →₀ ℤ) (A : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1) : Prop :=
  (∀ z ∈ weightSpan e wt γ,
    A (z * rootLeg D.a d 0 (K D.a d (-γ))) * rootLeg D.a d 0 (K D.a d γ) ∈
      weightSpan e wt (γ + α)) ∧
  ∀ z ∈ weightLattice e wt s γ,
    A (z * rootLeg D.a d 0 (K D.a d (-γ))) * rootLeg D.a d 0 (K D.a d γ) ∈
      weightLattice e wt s (γ + α)

/-- A linear map of one leg takes plain elements of weight `γ` to elements twisted by `α`. -/
def MapsPlain (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)
    (γ α : I →₀ ℤ) (A : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1) : Prop :=
  (∀ z ∈ weightSpan e wt γ, A z * rootLeg D.a d 0 (K D.a d α) ∈ weightSpan e wt (γ + α)) ∧
  ∀ z ∈ weightLattice e wt s γ,
    A z * rootLeg D.a d 0 (K D.a d α) ∈ weightLattice e wt s (γ + α)

/-- The identity shifts nothing. -/
theorem mapsTwisted_id (γ : I →₀ ℤ) : MapsTwisted e wt s γ 0 LinearMap.id := by
  constructor <;> intro z hz <;>
    simpa [mul_assoc, ← map_mul, K_mul_K, K_zero_eq_one] using hz

/-- The identity takes plain elements to plain ones. -/
theorem mapsPlain_id (γ : I →₀ ℤ) : MapsPlain e wt s γ 0 LinearMap.id := by
  constructor <;> intro z hz <;> simpa [K_zero_eq_one] using hz

variable {ν : ℕ} {g : I →₀ ℤ} {φ η : RootPower D.a d 1} {g₁ g₂ α β : I →₀ ℤ}
  {l₁ r₁ l₂ r₂ : RootPower D.a d 1}
  {A B : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}

/-- The bilinear maps that put a transmuted pair into a tensor of the first kind. -/
def secondPairMap (φ m r : RootPower D.a d 1)
    (A B : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1) (first : Bool) :
    RootPower D.a d 1 →ₗ[PowerSeries ℂ]
      RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 3 :=
  LinearMap.mk₂ (PowerSeries ℂ)
    (fun x y ↦ legTensor D.a d 3
      ![φ, if first then A x * B m else A m * B x, if first then y * r else r * y])
    (fun x x' y ↦ by cases first <;> simp [legTensor_three, add_mul, mul_add])
    (fun c x y ↦ by
      cases first <;> simp only [legTensor_three, map_smul, smul_mul_assoc, mul_smul_comm, if_true,
        Bool.false_eq_true, if_false])
    (fun x y y' ↦ by cases first <;> simp [legTensor_three, add_mul, mul_add])
    (fun c x y ↦ by
      cases first <;> simp only [legTensor_three, map_smul, smul_mul_assoc, mul_smul_comm, if_true,
        Bool.false_eq_true, if_false])

/-- The bilinear maps that put a transmuted pair into a tensor of the second kind. -/
def firstPairMap (η m l : RootPower D.a d 1)
    (A B : RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1) (first : Bool) :
    RootPower D.a d 1 →ₗ[PowerSeries ℂ]
      RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 3 :=
  LinearMap.mk₂ (PowerSeries ℂ)
    (fun x y ↦ legTensor D.a d 3
      ![if first then x * l else l * x, if first then A y * B m else A m * B y, η])
    (fun x x' y ↦ by cases first <;> simp [legTensor_three, add_mul, mul_add])
    (fun c x y ↦ by
      cases first <;> simp only [legTensor_three, map_smul, smul_mul_assoc, mul_smul_comm, if_true,
        Bool.false_eq_true, if_false])
    (fun x y y' ↦ by cases first <;> simp [legTensor_three, add_mul, mul_add])
    (fun c x y ↦ by
      cases first <;> simp only [legTensor_three, map_smul, smul_mul_assoc, mul_smul_comm, if_true,
        Bool.false_eq_true, if_false])

include hd hwt he hs h1 h2 in
/-- A term with the factor `φ` in the first leg, the images of the first members of two transmuted
pairs in the middle one and their second members in the last one is `(q; q)_ν` times an element of
the core. -/
theorem exists_mem_braidedCore_of_second
    (hφ : φ * rootLeg D.a d 0 (K D.a d g) ∈ weightSpan e wt g)
    (hφ' : ∃ y, y * rootLeg D.a d 0 (K D.a d g) ∈ weightLattice e wt s g ∧
      φ = rootPochhammer ℂ ν • y)
    (hA : MapsTwisted e wt s g₁ α A) (hB : MapsTwisted e wt s g₂ β B) (hαβ : α + β = -g)
    (hp₁ : IsTransmutedPair e wt s g₁ l₁ r₁) (hp₂ : IsTransmutedPair e wt s g₂ l₂ r₂) :
    ∃ z ∈ braidedCore e wt s 3,
      legTensor D.a d 3 ![φ, A l₁ * B l₂, r₁ * r₂] = rootPochhammer ℂ ν • z := by
  obtain ⟨hl₁, hr₁, l₁', r₁', hl₁', hr₁', hβ₁⟩ := hp₁
  obtain ⟨hl₂, hr₂, l₂', r₂', hl₂', hr₂', hβ₂⟩ := hp₂
  obtain ⟨y, hy, rfl⟩ := hφ'
  have htw : ∀ (γ : I →₀ ℤ) (l : RootPower D.a d 1),
      l * rootLeg D.a d 0 (K D.a d γ) * rootLeg D.a d 0 (K D.a d (-γ)) = l :=
    fun γ l ↦ mul_K_mul_K_neg l γ
  have hA₁ := hA.1 _ hl₁
  have hB₂ := hB.1 _ hl₂
  have hA₁' := hA.2 _ hl₁'
  have hB₂' := hB.2 _ hl₂'
  rw [htw] at hA₁ hB₂ hA₁' hB₂'
  have e₁ : g₁ + α + (g₂ + β) = -g - (-g₁ + -g₂) := by rw [← hαβ]; abel
  have e₂ : g₁ + g₂ = -(-g₁ + -g₂) := by abel
  refine exists_mem_braidedCore_of_legTensor he hs (g := g) (h := -g₁ + -g₂) hφ
    (e₁ ▸ e₂ ▸ mul_mul_K_mem_weightSpan hd hwt h1 hA₁ hB₂)
    (mul_mem_weightSpan_of_gen h1 hr₁ hr₂) (a' := y) (b' := A l₁' * B l₂') (c' := r₁' * r₂') hy
    (e₁ ▸ e₂ ▸ mul_mul_K_mem_weightLattice hd h2
      (isRootWeight_of_mul_K (isRootWeight_of_mem_weightLattice hwt hB₂')) hA₁' hB₂')
    (mul_mem_weightLattice_of_gen h2 hr₁' hr₂') ?_
  have h₁ := hβ₁ 3 (secondPairMap (rootPochhammer ℂ ν • y) l₂ r₂ A B true)
  have h₂ := hβ₂ 3 (secondPairMap (rootPochhammer ℂ ν • y) l₁' r₁' A B false)
  simp only [secondPairMap, LinearMap.mk₂_apply, if_true, Bool.false_eq_true, if_false] at h₁ h₂
  rw [h₁, h₂]
  simp [legTensor_three]

include hd hwt he hs h1 h2 in
/-- A term with the first members of two transmuted pairs in the first leg, the images of their
second members in the middle one and the factor `η` in the last leg is `(q; q)_ν` times an element
of the core. -/
theorem exists_mem_braidedCore_of_first (hη : η ∈ weightSpan e wt g)
    (hη' : ∃ y ∈ weightLattice e wt s g, η = rootPochhammer ℂ ν • y)
    (hA : MapsPlain e wt s (-g₁) α A) (hB : MapsPlain e wt s (-g₂) β B) (hαβ : α + β = -g)
    (hp₁ : IsTransmutedPair e wt s g₁ l₁ r₁) (hp₂ : IsTransmutedPair e wt s g₂ l₂ r₂) :
    ∃ z ∈ braidedCore e wt s 3,
      legTensor D.a d 3 ![l₁ * l₂, A r₁ * B r₂, η] = rootPochhammer ℂ ν • z := by
  obtain ⟨hl₁, hr₁, l₁', r₁', hl₁', hr₁', hβ₁⟩ := hp₁
  obtain ⟨hl₂, hr₂, l₂', r₂', hl₂', hr₂', hβ₂⟩ := hp₂
  obtain ⟨y, hy, rfl⟩ := hη'
  have hA₁ := hA.1 _ hr₁
  have hB₂ := hB.1 _ hr₂
  have hA₁' := hA.2 _ hr₁'
  have hB₂' := hB.2 _ hr₂'
  have e₁ : -g₁ + α + (-g₂ + β) = -(g₁ + g₂) - g := by
    rw [show -g₁ + α + (-g₂ + β) = -g₁ + -g₂ + (α + β) by abel, hαβ]; abel
  refine exists_mem_braidedCore_of_legTensor he hs (g := g₁ + g₂) (h := g)
    (mul_mul_K_mem_weightSpan hd hwt h1 hl₁ hl₂)
    (e₁ ▸ hαβ ▸ mul_mul_K_mem_weightSpan hd hwt h1 hA₁ hB₂) hη (a' := l₁' * l₂')
    (b' := A r₁' * B r₂')
    (mul_mul_K_mem_weightLattice hd h2
      (isRootWeight_of_mul_K (isRootWeight_of_mem_weightLattice hwt hl₂')) hl₁' hl₂')
    (e₁ ▸ hαβ ▸ mul_mul_K_mem_weightLattice hd h2
      (isRootWeight_of_mul_K (isRootWeight_of_mem_weightLattice hwt hB₂')) hA₁' hB₂') hy ?_
  have h₁ := hβ₁ 3 (firstPairMap (rootPochhammer ℂ ν • y) r₂ l₂ A B true)
  have h₂ := hβ₂ 3 (firstPairMap (rootPochhammer ℂ ν • y) r₁' l₁' A B false)
  simp only [firstPairMap, LinearMap.mk₂_apply, if_true, Bool.false_eq_true, if_false] at h₁ h₂
  rw [h₁, h₂]
  simp [legTensor_three]

end Canon.FormalQuantumGroup

end
