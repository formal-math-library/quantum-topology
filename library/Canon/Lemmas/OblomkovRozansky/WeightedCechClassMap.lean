/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.WeightedCechFibration

/-!
# The map of a Čech class of the second cover

Let the indices of `M` be those of an embedded order followed by a part `B`, and let `g` map a
module `Q` over the first ones to `M`.  A cocycle of degree `k` on `B`, given by endomorphisms
`h K` standing for the sections `h K / ∏ X b`, cups with `g` to a map from the cochains of `Q` to
those on the sets meeting both parts: at the union of a base set `A` and of `K` it is `h K / ∏ X b`
times the image of the component at `A`.  It is a map of double complexes (`isDoubleMap_classMap`)
when `g` intertwines the differentials up to the sign `(-1)^k`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `LocalizedCech.WeightedModule.IsClassData`: such a map and such a cocycle.
* `LocalizedCech.WeightedModule.classMap`: the map.

## Main results

* `LocalizedCech.WeightedModule.isDoubleMap_classMap`: it is a map of double complexes.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι ι₁ : Type} [LinearOrder ι] [LinearOrder ι₁] {Γ Γ₁ : Type*}

section Terms

variable [CommMonoid Γ] [CommMonoid Γ₁] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {χ₁ : ι₁ → Γ₁ →* ℂˣ}
  {δ₁ : Γ₁ →* ℂˣ} (M : WeightedModule χ δ) {Q : WeightedModule χ₁ δ₁} (e : ι₁ ↪o ι)

/-- Division by the product of some of the indices of a set. -/
def divProd {K J : Finset ι} (h : K ⊆ J) : Module.End (MvPolynomial ι ℂ) (M.Local J) :=
  ↑(isUnit_prod_of_subset (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal h
    (⟨indexProd K, Submonoid.mem_powers _⟩ : Submonoid.powers (indexProd K))).unit⁻¹

theorem smul_divProd {K J : Finset ι} (h : K ⊆ J) (x : M.Local J) :
    indexProd K • M.divProd h x = x :=
  LinearMap.congr_fun (IsUnit.mul_val_inv (isUnit_prod_of_subset
    (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal h
    (⟨indexProd K, Submonoid.mem_powers _⟩ : Submonoid.powers (indexProd K)))) x

/-- Products of some of the indices act injectively. -/
theorem smul_pow_mul_injective {A K J : Finset ι} (hA : A ⊆ J) (hK : K ⊆ J) (k : ℕ) :
    Function.Injective fun x : M.Local J => (indexProd A ^ k * indexProd K) • x := by
  have h₁ := (Module.End.isUnit_iff _).1 (isUnit_prod_of_subset
    (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal hA
    (⟨_, k, rfl⟩ : Submonoid.powers (indexProd A)))
  have h₂ := (Module.End.isUnit_iff _).1 (isUnit_prod_of_subset
    (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal hK
    (⟨indexProd K, Submonoid.mem_powers _⟩ : Submonoid.powers (indexProd K)))
  intro x y hxy
  simp only [mul_smul] at hxy
  exact h₂.1 (h₁.1 hxy)

variable (g : Q.carrier →ₗ[MvPolynomial ι₁ ℂ] (M.comapIndex e).carrier)

/-- The image of a component at base indices, on a set containing their images. -/
def baseLocal (A : Finset ι₁) (J : Finset ι) : Q.Local A →ₗ[ℂ] M.Local J :=
  (restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (A.map e.toEmbedding)
      J).restrictScalars ℂ ∘ₗ M.comapLocal e A ∘ₗ
    (IsLocalizedModule.map (Submonoid.powers (indexProd A)) (Q.toLocal A)
      ((M.comapIndex e).toLocal A) g).restrictScalars ℂ

theorem smul_pow_baseLocal {A : Finset ι₁} {J : Finset ι} (hA : A.map e.toEmbedding ⊆ J) {k : ℕ}
    {x : Q.Local A} {m : Q.carrier} (hx : indexProd A ^ k • x = Q.toLocal A m) :
    indexProd (A.map e.toEmbedding) ^ k • M.baseLocal e g A J x = M.toLocal J (g m) := by
  simp only [baseLocal, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [← map_smul (restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal _ J),
    M.smul_pow_comapLocal e (m := g m), restrict_apply _ _ hA]
  rw [← map_smul, hx, localMap_toLocal]

variable (h : Finset ι → Module.End (MvPolynomial ι ℂ) M.carrier)

/-- The cocycle at `K`, divided by the product, times the image of a component at `A`. -/
def classTerm (A : Finset ι₁) {K J : Finset ι} (hK : K ⊆ J) : Q.Local A →ₗ[ℂ] M.Local J :=
  (M.divProd hK * localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J
      (h K)).restrictScalars ℂ ∘ₗ M.baseLocal e g A J

theorem smul_classTerm {A : Finset ι₁} {K J : Finset ι} (hA : A.map e.toEmbedding ⊆ J)
    (hK : K ⊆ J) {k : ℕ} {x : Q.Local A} {m : Q.carrier}
    (hx : indexProd A ^ k • x = Q.toLocal A m) :
    (indexProd (A.map e.toEmbedding) ^ k * indexProd K) • M.classTerm e g h A hK x =
      M.toLocal J (h K (g m)) := by
  rw [mul_smul]
  simp only [classTerm, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Module.End.mul_apply, smul_divProd]
  rw [← map_smul, M.smul_pow_baseLocal e g hA hx, localEnd_apply]

theorem classTerm_congr (x : Q.Cochain) {A A' : Finset ι₁} {K K' J : Finset ι} (hK : K ⊆ J)
    (hK' : K' ⊆ J) (hA : A = A') (hKK : K = K') :
    M.classTerm e g h A hK (x A) = M.classTerm e g h A' hK' (x A') := by
  subst hA hKK
  rfl

/-- The base part of a set of indices. -/
def basePart [Fintype ι₁] (J : Finset ι) : Finset ι₁ :=
  univ.filter fun i => e i ∈ J

theorem map_basePart [Fintype ι₁] (J : Finset ι) :
    (basePart e J).map e.toEmbedding = J ∩ univ.map e.toEmbedding := by
  ext a
  simp only [Finset.mem_map, basePart, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Finset.mem_inter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨ha, i, rfl⟩
    exact ⟨i, ha, rfl⟩

theorem basePart_erase [Fintype ι₁] (J : Finset ι) (i : ι₁) :
    basePart e (J.erase (e i)) = (basePart e J).erase i := by
  ext a
  simp [basePart, e.injective.eq_iff]

/-- The map of the class. -/
def classMap [Fintype ι₁] (B : Finset ι) : Q.Cochain →ₗ[ℂ] M.Cochain :=
  LinearMap.pi fun J =>
    M.classTerm e g h (basePart e J) (K := J ∩ B) Finset.inter_subset_left ∘ₗ
      LinearMap.proj (basePart e J)

theorem classMap_apply [Fintype ι₁] (B : Finset ι) (x : Q.Cochain) (J : Finset ι) :
    M.classMap e g h B x J =
      M.classTerm e g h (basePart e J) (K := J ∩ B) Finset.inter_subset_left
        (x (basePart e J)) :=
  rfl

end Terms

section DoubleMap

variable [CommGroup Γ] [CommGroup Γ₁] [Fintype ι] [Fintype ι₁] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {χ₁ : ι₁ → Γ₁ →* ℂˣ} {δ₁ : Γ₁ →* ℂˣ} {M : WeightedModule χ δ} {Q : WeightedModule χ₁ δ₁}

/-- A map `g` from a module over the first indices, intertwining the weights along an injective
homomorphism `π`, and a cocycle `h` of degree `k` and weight `w` on the part `B` after them. -/
structure IsClassData (e : ι₁ ↪o ι) (g : Q.carrier →ₗ[MvPolynomial ι₁ ℂ] (M.comapIndex e).carrier)
    (B : Finset ι) (h : Finset ι → Module.End (MvPolynomial ι ℂ) M.carrier) (k : ℕ)
    (π : (Γ₁ →* ℂˣ) →* (Γ →* ℂˣ)) (w : Γ →* ℂˣ) : Prop where
  lt : ∀ i, ∀ b ∈ B, e i < b
  union : univ.map e.toEmbedding ∪ B = univ
  injective : Function.Injective π
  map_index : ∀ i, π (χ₁ i) = χ (e i)
  map_degree : π δ₁ = δ
  map_mem : ∀ b, ∀ m ∈ Q.weightSpace b, g m ∈ M.weightSpace (π b)
  comm : ∀ m, g (Q.differential m) = (-1 : ℂ) ^ k • (M.differential (g m) : M.carrier)
  pos : 0 < k
  eq_zero : ∀ K : Finset ι, K.card ≠ k → h K = 0
  cocycle : ∀ K ⊆ B, K.card = k + 1 →
    ∑ b ∈ K, (sign b K * X b : MvPolynomial ι ℂ) • h (K.erase b) = 0
  comm_differential : ∀ K, h K * M.differential = M.differential * h K
  shift : ∀ K ⊆ B, ShiftsWeights (M' := M) (h K) (w * weightProd χ K)

variable {e : ι₁ ↪o ι} {g : Q.carrier →ₗ[MvPolynomial ι₁ ℂ] (M.comapIndex e).carrier}
  {B : Finset ι} {h : Finset ι → Module.End (MvPolynomial ι ℂ) M.carrier} {k : ℕ}
  {π : (Γ₁ →* ℂˣ) →* (Γ →* ℂˣ)} {w : Γ →* ℂˣ} (H : IsClassData e g B h k π w)

include H

theorem IsClassData.map_weightProd (A : Finset ι₁) :
    π (weightProd χ₁ A) = weightProd χ (A.map e.toEmbedding) := by
  simp [weightProd, map_prod, H.map_index, Finset.prod_map]

theorem IsClassData.classTerm_mem {A : Finset ι₁} {K J : Finset ι}
    (hJ : J = A.map e.toEmbedding ∪ K) (hd : Disjoint (A.map e.toEmbedding) K) (hK : K ⊆ B)
    {b : Γ₁ →* ℂˣ} {x : Q.Local A} (hx : x ∈ Q.localWeight A b) :
    M.classTerm e g h A (K := K) (hJ ▸ Finset.subset_union_right) x ∈
      M.localWeight J (π b * w) := by
  obtain ⟨n, m, hm, hn⟩ := hx
  subst hJ
  set P : Finset ι := A.map e.toEmbedding
  refine ⟨n + 1, (indexProd P * indexProd K ^ n : MvPolynomial ι ℂ) • h K (g m), ?_, ?_⟩
  · rw [mul_smul]
    have h₁ := (H.shift K hK).map_mem (H.map_mem _ m hm)
    have h₂ := M.smul_indexProd_mem_weightSpace P (M.smul_pow_mem_weightSpace K n h₁)
    refine M.weightSpace_congr (fun s => ?_) h₂
    rw [show π (b * weightProd χ₁ A ^ n) = π b * weightProd χ P ^ n by
      rw [map_mul, show π (weightProd χ₁ A ^ n) = π (weightProd χ₁ A) ^ n from map_pow π _ n,
        H.map_weightProd]]
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, weightProd, Finset.prod_union hd,
      mul_pow, pow_succ]
    ac_rfl
  · rw [map_smul, ← M.smul_classTerm e g h Finset.subset_union_left Finset.subset_union_right hn,
      smul_smul]
    congr 1
    rw [indexProd, Finset.prod_union hd]
    ring

theorem IsClassData.classTerm_eq_zero (A : Finset ι₁) {K J : Finset ι} (hK : K ⊆ J)
    (hcard : K.card ≠ k) : M.classTerm e g h A hK = 0 := by
  refine LinearMap.ext fun x => ?_
  simp [classTerm, H.eq_zero K hcard]

theorem IsClassData.disjoint : Disjoint (univ.map e.toEmbedding) B :=
  Finset.disjoint_left.2 fun a ha hB => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    exact lt_irrefl _ (H.lt i _ hB)

theorem IsClassData.eq_union (J : Finset ι) :
    J = (basePart e J).map e.toEmbedding ∪ J ∩ B := by
  rw [map_basePart, ← Finset.inter_union_distrib_left, H.union, Finset.inter_univ]

theorem IsClassData.disjoint_parts (J : Finset ι) :
    Disjoint ((basePart e J).map e.toEmbedding) (J ∩ B) := by
  rw [map_basePart]
  exact H.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right

/-- A set outside both parts has no term, as long as the cochain vanishes at no indices. -/
theorem IsClassData.classMap_eq_zero {x : Q.Cochain} (hx : x ∅ = 0) {J : Finset ι}
    (hJ : J ∉ doubleSets (univ.map e.toEmbedding) B) : M.classMap e g h B x J = 0 := by
  rw [classMap_apply]
  by_cases hK : (J ∩ B).card = k
  swap
  · rw [H.classTerm_eq_zero _ _ hK]
    rfl
  have hB : ¬J ⊆ univ.map e.toEmbedding := fun hI => by
    have : J ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (H.disjoint.mono_left hI)
    rw [this, Finset.card_empty] at hK
    exact H.pos.ne hK
  have hA : basePart e J = ∅ := by
    by_contra hne
    refine hJ ⟨(H.union ▸ Finset.subset_univ J), hB, fun hJB => ?_⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact lt_irrefl _ (H.lt i _ (hJB (Finset.mem_filter.1 hi).2))
  rw [hA, hx, map_zero]

theorem IsClassData.classMap_mem {b : Γ₁ →* ℂˣ} {x : Q.Cochain} (hx : x ∈ Q.graded univ b) :
    M.classMap e g h B x ∈
      M.supported (doubleSets (univ.map e.toEmbedding) B) (π b * w * (δ ^ k)⁻¹) := by
  refine ⟨fun J hJ => H.classMap_eq_zero (hx.1 ∅ fun h' => Finset.not_nonempty_empty h'.1) hJ,
    fun J => ?_⟩
  rw [classMap_apply]
  by_cases hK : (J ∩ B).card = k
  swap
  · rw [H.classTerm_eq_zero _ _ hK]
    exact Submodule.zero_mem _
  have h1 := H.classTerm_mem (H.eq_union J) (H.disjoint_parts J) Finset.inter_subset_right
    (hx.2 (basePart e J))
  rw [show π b * w * (δ ^ k)⁻¹ * δ ^ J.card = π (b * δ₁ ^ (basePart e J).card) * w by
    rw [show J.card = (basePart e J).card + k by
      conv_lhs => rw [H.eq_union J, Finset.card_union_of_disjoint (H.disjoint_parts J),
        Finset.card_map, hK], map_mul,
      show π (δ₁ ^ (basePart e J).card) = π δ₁ ^ (basePart e J).card from map_pow π _ _,
      H.map_degree]
    refine MonoidHom.ext fun s => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, pow_add]
    rw [mul_comm (δ s ^ _) (δ s ^ k), ← mul_assoc, inv_mul_cancel_right, mul_right_comm]]
  exact h1

theorem IsClassData.basePart_erase_of_mem {J : Finset ι} {b : ι} (hb : b ∈ B) :
    basePart e (J.erase b) = basePart e J := by
  ext a
  simp [basePart, (H.lt a b hb).ne]

theorem IsClassData.sign_base (J : Finset ι) (i : ι₁) :
    (sign (e i) J : MvPolynomial ι ℂ) = (-1) ^ ((basePart e J).filter (· < i)).card := by
  rw [LocalizedCech.sign]
  congr 1
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding, basePart,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hlt⟩
    rcases Finset.mem_union.1 (H.union ▸ Finset.mem_univ a) with hI | hB
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hI
      exact ⟨j, ⟨ha, e.lt_iff_lt.1 hlt⟩, rfl⟩
    · exact absurd hlt (H.lt i a hB).asymm
  · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
    exact ⟨hj, e.lt_iff_lt.2 hlt⟩

theorem IsClassData.sign_fibre (J : Finset ι) {b : ι} (hb : b ∈ B) :
    (sign b J : MvPolynomial ι ℂ) = (-1) ^ (basePart e J).card * sign b (J ∩ B) := by
  rw [LocalizedCech.sign, LocalizedCech.sign, ← pow_add, ← Finset.card_map e.toEmbedding,
    map_basePart, ← Finset.card_union_of_disjoint]
  · congr 2
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨ha, hlt⟩
      rcases Finset.mem_union.1 (H.union ▸ Finset.mem_univ a) with hI | hB
      exacts [Or.inl ⟨ha, hI⟩, Or.inr ⟨⟨ha, hB⟩, hlt⟩]
    · rintro (⟨ha, hI⟩ | ⟨⟨ha, -⟩, hlt⟩)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hI
        exact ⟨ha, H.lt j b hb⟩
      · exact ⟨ha, hlt⟩
  · exact H.disjoint.mono Finset.inter_subset_right fun a ha =>
      (Finset.mem_inter.1 (Finset.mem_filter.1 ha).1).2

/-- The class commutes with the differentials. -/
theorem IsClassData.classMap_coverDifferential {x : Q.Cochain}
    (hx : ∀ A ∉ cover univ, x A = 0) :
    M.classMap e g h B (Q.coverDifferential univ x) =
      M.differentialOn (doubleSets (univ.map e.toEmbedding) B) (M.classMap e g h B x) := by
  classical
  have hx0 : x ∅ = 0 := hx ∅ fun h' => Finset.not_nonempty_empty h'.1
  funext J
  by_cases hJ : J ∈ doubleSets (univ.map e.toEmbedding) B
  swap
  · rw [differentialOn_apply_of_notMem M hJ]
    refine H.classMap_eq_zero ?_ hJ
    rw [coverDifferential_apply]
    exact proj_apply_of_notMem fun h' => Finset.not_nonempty_empty h'.1
  set A := basePart e J with hAdef
  set K := J ∩ B with hKdef
  have hAJ : A.map e.toEmbedding ⊆ J := by
    rw [hAdef, map_basePart]; exact Finset.inter_subset_left
  have hA : A ∈ cover univ := by
    refine ⟨?_, subset_univ _⟩
    rw [← Finset.map_nonempty (f := e.toEmbedding), hAdef, map_basePart]
    obtain ⟨a, ha, haB⟩ := Finset.not_subset.1 hJ.2.2
    exact ⟨a, Finset.mem_inter.2 ⟨ha, (Finset.mem_union.1 (hJ.1 ha)).resolve_right haB⟩⟩
  rw [differentialOn_apply_of_mem M hJ, classMap_apply, coverDifferential_apply,
    proj_apply_of_mem hA, LocalizedCech.differential_apply, LocalizedCech.differential_apply]
  -- the sum over `J` splits into the base and the fibre indices
  have hsplit : J = A.map e.toEmbedding ∪ K := H.eq_union J
  conv_rhs =>
    arg 2
    rw [show ∑ i ∈ J, (sign i J : MvPolynomial ι ℂ) • restrict (fun i => (X i : MvPolynomial ι ℂ))
        M.toLocal (J.erase i) J (M.classMap e g h B x (J.erase i)) =
      ∑ i ∈ A.map e.toEmbedding ∪ K, (sign i J : MvPolynomial ι ℂ) •
        restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase i) J
          (M.classMap e g h B x (J.erase i)) from Finset.sum_congr hsplit fun _ _ => rfl,
      Finset.sum_union (H.disjoint_parts J), Finset.sum_map]
  obtain ⟨n, m, hn⟩ : ∃ (n : ℕ) (m : (L : {L // L ⊆ A}) → Q.carrier),
      ∀ L : {L // L ⊆ A}, indexProd L.1 ^ n • x L.1 = Q.toLocal L.1 (m L) := by
    choose k₀ m₀ hk₀ using fun L : {L // L ⊆ A} => exists_smul_pow_eq_toLocal Q (x L.1)
    refine ⟨Finset.univ.sup k₀, fun L => indexProd L.1 ^ (Finset.univ.sup k₀ - k₀ L) • m₀ L,
      fun L => ?_⟩
    rw [map_smul, ← hk₀ L, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ L))]
  set P : Finset ι := A.map e.toEmbedding with hP
  refine M.smul_pow_mul_injective (A := P) (K := K) hAJ Finset.inter_subset_left n ?_
  set mA := m ⟨A, subset_rfl⟩
  have hxA := hn ⟨A, subset_rfl⟩
  set q : MvPolynomial ι ℂ := indexProd P ^ n * indexProd K
  -- the left hand side
  have hL : q • M.classTerm e g h A (K := K) Finset.inter_subset_left
      ((-1 : MvPolynomial ι₁ ℂ) ^ A.card •
          localEnd (fun i => (X i : MvPolynomial ι₁ ℂ)) Q.toLocal A Q.differential (x A) +
        ∑ i ∈ A, (sign i A : MvPolynomial ι₁ ℂ) •
          restrict (fun i => (X i : MvPolynomial ι₁ ℂ)) Q.toLocal (A.erase i) A
            (x (A.erase i))) =
      M.toLocal J (h K (g ((-1 : MvPolynomial ι₁ ℂ) ^ A.card • Q.differential mA +
        ∑ i : {i // i ∈ A}, (sign i.1 A * X i.1 ^ n : MvPolynomial ι₁ ℂ) •
          m ⟨A.erase i.1, A.erase_subset i.1⟩))) := by
    refine M.smul_classTerm e g h hAJ Finset.inter_subset_left (k := n) ?_
    rw [smul_add, map_add, Finset.smul_sum, map_sum, ← Finset.sum_attach A]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [smul_comm, ← map_smul (localEnd _ _ _ _), hxA, localEnd_apply, map_smul]
    · rw [smul_comm, mul_smul, map_smul, map_smul,
        show indexProd A ^ n = (X i.1 : MvPolynomial ι₁ ℂ) ^ n * indexProd (A.erase i.1) ^ n by
          rw [← mul_pow, indexProd, indexProd, Finset.mul_prod_erase A _ i.2],
        mul_smul, ← map_smul (restrict _ _ _ _), hn ⟨A.erase i.1, A.erase_subset i.1⟩,
        restrict_apply _ _ (A.erase_subset i.1)]
  -- the right hand side: the part of the differential of `M`
  have hR₁ : q • localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J M.differential
      (M.classMap e g h B x J) = M.toLocal J (M.differential (h K (g mA))) := by
    rw [← map_smul, classMap_apply, M.smul_classTerm e g h hAJ Finset.inter_subset_left hxA,
      localEnd_apply]
  -- the base indices
  have hR₂ : ∀ i : {i // i ∈ A},
      q • restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase (e i.1)) J
          (M.classMap e g h B x (J.erase (e i.1))) =
        M.toLocal J ((X (e i.1) : MvPolynomial ι ℂ) ^ n •
          h K (g (m ⟨A.erase i.1, A.erase_subset i.1⟩))) := fun i => by
    have hK' : J.erase (e i.1) ∩ B = K := by
      rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun hmem =>
        lt_irrefl _ (H.lt i.1 _ (Finset.mem_inter.1 hmem).2)]
    have hA' : (A.erase i.1).map e.toEmbedding ⊆ J.erase (e i.1) := by
      rw [Finset.map_erase]
      exact Finset.erase_subset_erase _ hAJ
    have hs := M.smul_classTerm e g h hA'
      (K := K) (J := J.erase (e i.1)) (hK' ▸ Finset.inter_subset_left)
      (hn ⟨A.erase i.1, A.erase_subset i.1⟩)
    rw [show q = (X (e i.1) : MvPolynomial ι ℂ) ^ n *
        (indexProd ((A.erase i.1).map e.toEmbedding) ^ n * indexProd K) by
      rw [← mul_assoc, ← mul_pow, indexProd, Finset.map_erase,
        show (X (e i.1) : MvPolynomial ι ℂ) = X (e.toEmbedding i.1) from rfl,
        Finset.mul_prod_erase P (fun j => (X j : MvPolynomial ι ℂ))
          (Finset.mem_map_of_mem _ i.2)], mul_smul, map_smul (M.toLocal J), ← map_smul
      (restrict _ _ _ _), classMap_apply]
    congr 1
    rw [← restrict_apply (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase_subset (e i.1)),
      ← hs]
    congr 2
    exact M.classTerm_congr e g h x _ _ (basePart_erase e J i.1) hK'
  -- the fibre indices
  have hR₃ : ∀ b ∈ K, q • restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase b) J
      (M.classMap e g h B x (J.erase b)) =
      M.toLocal J ((X b : MvPolynomial ι ℂ) • h (K.erase b) (g mA)) := fun b hb => by
    have hbB : b ∈ B := (Finset.mem_inter.1 hb).2
    have hK' : J.erase b ∩ B = K.erase b := Finset.erase_inter b J B
    have hA' : A.map e.toEmbedding ⊆ J.erase b := fun a ha => Finset.mem_erase.2
      ⟨fun he => Finset.disjoint_left.1 (H.disjoint_parts J) ha (he ▸ hb), hAJ ha⟩
    have hs := M.smul_classTerm e g h hA' (K := K.erase b)
      (hK' ▸ Finset.inter_subset_left) hxA
    rw [show q = (X b : MvPolynomial ι ℂ) * (indexProd P ^ n * indexProd (K.erase b)) by
      rw [mul_left_comm, indexProd, indexProd, Finset.mul_prod_erase K _ hb], mul_smul,
      map_smul (M.toLocal J), ← map_smul (restrict _ _ _ _), classMap_apply]
    congr 1
    rw [← restrict_apply (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase_subset b), ← hs]
    congr 2
    exact M.classTerm_congr e g h x _ _ (H.basePart_erase_of_mem hbB) hK'
  beta_reduce
  refine hL.trans ?_
  show _ = q • (_ + (∑ i ∈ A, _ + ∑ b ∈ K, _))
  rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, smul_comm q, hR₁,
    ← Finset.sum_attach A (fun i => q • _), ← map_smul (M.toLocal J)]
  simp only [RelEmbedding.coe_toEmbedding]
  rw [Finset.sum_congr rfl fun (i : {i // i ∈ A}) _ => (smul_comm q _ _).trans
      ((congrArg _ (hR₂ i)).trans (map_smul (M.toLocal J) _ _).symm),
    Finset.sum_congr rfl fun b hb => (smul_comm q _ _).trans
      ((congrArg _ (hR₃ b hb)).trans (map_smul (M.toLocal J) _ _).symm),
    ← map_sum, ← map_sum, ← map_add, ← map_add]
  congr 1
  have hK0 : ∑ b ∈ K, (sign b J : MvPolynomial ι ℂ) • (X b : MvPolynomial ι ℂ) •
      h (K.erase b) (g mA) = 0 := by
    by_cases hcard : K.card = k + 1
    · calc _ = (-1 : MvPolynomial ι ℂ) ^ A.card •
            (∑ b ∈ K, (sign b K * X b : MvPolynomial ι ℂ) • h (K.erase b)) (g mA) := by
            rw [LinearMap.sum_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [LinearMap.smul_apply, H.sign_fibre J (Finset.mem_inter.1 hb).2, smul_smul,
              smul_smul, mul_assoc]
        _ = 0 := by rw [H.cocycle K Finset.inter_subset_right hcard, LinearMap.zero_apply,
            smul_zero]
    · refine Finset.sum_eq_zero fun b hb => ?_
      rw [H.eq_zero _ (by rw [Finset.card_erase_of_mem hb]; have := H.pos; omega),
        LinearMap.zero_apply, smul_zero, smul_zero]
  rw [hK0, add_zero]
  by_cases hKk : K.card = k
  swap
  · simp [H.eq_zero K hKk]
  have hg : ∀ (p : MvPolynomial ι₁ ℂ) (y : Q.carrier),
      (g (p • y) : M.carrier) = rename e p • (g y : M.carrier) := fun p y => g.map_smul p y
  have hd : (g (Q.differential mA) : M.carrier) =
      (-1 : MvPolynomial ι ℂ) ^ k • M.differential (g mA) := by
    rw [H.comm, ← algebraMap_smul (MvPolynomial ι ℂ), map_pow, map_neg, map_one]
  have hJc : J.card = A.card + k := by
    rw [hsplit, Finset.card_union_of_disjoint (H.disjoint_parts J), Finset.card_map, ← hKk]
  refine (congrArg (h K) (map_add g _ _)).trans ((map_add (h K) _ _).trans ?_)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hg, map_smul, hd, map_smul, smul_smul, map_pow, map_neg, map_one, ← pow_add, ← hJc,
      show h K (M.differential (g mA)) = M.differential (h K (g mA)) from
        LinearMap.congr_fun (H.comm_differential K) _]
  · refine (congrArg (h K) (map_sum g _ _)).trans ((map_sum (h K) _ _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg, map_smul, smul_smul, H.sign_base J i.1, map_mul, map_pow,
      rename_X, LocalizedCech.sign, map_pow, map_neg, map_one]

/-- **The map of a class is a map of double complexes.** -/
theorem isDoubleMap_classMap : IsDoubleMap (M.classMap e g h B) e B
    (fun b => π b * w * (δ ^ k)⁻¹) where
  injective a b hab := H.injective (mul_right_cancel (mul_right_cancel hab))
  map_mul b := by
    show π (b * δ₁) * w * (δ ^ k)⁻¹ = π b * w * (δ ^ k)⁻¹ * δ
    rw [map_mul, H.map_degree, mul_right_comm (π b) δ w, mul_right_comm]
  map_mem _ _ hx := H.classMap_mem hx
  comm _ hx := H.classMap_coverDifferential hx
  local' x J A hA hxA := by
    rw [classMap_apply, show basePart e J = A from
      Finset.map_injective e.toEmbedding ((map_basePart e J).trans hA), hxA, map_zero]

end DoubleMap

end LocalizedCech.WeightedModule

end
