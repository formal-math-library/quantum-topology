import Canon.Lemmas.QuantumAffine.CategoryO.BorelModes

/-!
# The coproduct on the degree one modes of the Borel algebra

Three maps `j₁`, `j₂`, `Δ` of the Borel algebra into an algebra, the first two with commuting
images and the third given on the generators by the coproduct formulas of the other two, stand
for a tensor product of two modules.  On `x⁻_{i,1}` the map `Δ` is `j₂ x + j₁ x j₂ k_i` plus terms
whose right factor is a raising vector of positive weight.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.IsComulTriple.map_xNeg`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The element `e_0` of a path. -/
noncomputable def eZeroBorel {l : List I} {j : I} (h : IsHighestRootPath C l j) : borel C q :=
  ⟨toLoop C q (eZero C q l j), Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩

variable (C q) in
/-- The monomial `k^μ`. -/
noncomputable def kBorel (μ : I → ℤ) : borel C q :=
  ⟨toLoop C q (kWeight C q μ : QuantumAffine C q), toLoop_kMonomial_mem_borel C q _⟩

/-- The monomials multiply. -/
theorem kBorel_add (μ ν : I → ℤ) : kBorel C q (μ + ν) = kBorel C q μ * kBorel C q ν :=
  Subtype.ext (by simp [kBorel, kWeight_add])

/-- The monomial of zero. -/
theorem kBorel_zero : kBorel C q (0 : I → ℤ) = 1 :=
  Subtype.ext (by simp [kBorel, kWeight_zero])

/-- The monomial of a simple root. -/
theorem kBorel_single (i : I) : kBorel C q (Pi.single i 1) = Borel.k C q 1 i :=
  Subtype.ext (by
    show toLoop C q (kWeight C q (Pi.single i 1) : QuantumAffine C q) = toLoop C q (k C q 1 i)
    rw [kWeight_single, zpow_one]
    rfl)

/-- The inverse monomial of a simple root. -/
theorem kBorel_neg_single (i : I) : kBorel C q (-Pi.single i 1) = Borel.k C q (-1) i :=
  Subtype.ext (by
    show toLoop C q (kWeight C q (-Pi.single i 1) : QuantumAffine C q) = toLoop C q (k C q (-1) i)
    rw [← Pi.single_neg, kWeight_single, zpow_neg, zpow_one]
    rfl)

variable (C q) in
/-- The vectors of a weight in the Borel algebra. -/
noncomputable def weightPart (μ : I → ℤ) : Submodule ℂ (borel C q) :=
  (adWeight C (qPow C q) (kImage (toLoop C q)) μ).comap (borel C q).val.toLinearMap

/-- Membership of a weight part. -/
theorem mem_weightPart {μ : I → ℤ} {y : borel C q} : y ∈ weightPart C q μ ↔
    (y : QuantumLoop C q) ∈ adWeight C (qPow C q) (kImage (toLoop C q)) μ := Iff.rfl

/-- Weight parts multiply. -/
theorem mul_mem_weightPart {μ ν : I → ℤ} {y z : borel C q} (hy : y ∈ weightPart C q μ)
    (hz : z ∈ weightPart C q ν) : y * z ∈ weightPart C q (μ + ν) :=
  mul_mem_adWeight (C := C) hy hz

/-- The `k_i^{±1}` have weight zero. -/
theorem k_mem_weightPart (s : ℤˣ) (i : I) : Borel.k C q s i ∈ weightPart C q 0 := by
  obtain ⟨h1, h2⟩ := units_mem_adWeight (C := C) (v := qPow C q) (kImage_comm (toLoop C q)) i
  rcases Int.units_eq_one_or s with rfl | rfl
  exacts [h1, h2]

/-- The `e_i` have weight `α_i`. -/
theorem e_mem_weightPart (i : I) : Borel.e C q i ∈ weightPart C q (Pi.single i 1) :=
  (chevalleyTriples (toLoop C q)).e_mem i

/-- A monomial scales a weight vector. -/
theorem exists_kBorel_mul {μ : I → ℤ} {y : borel C q} (hy : y ∈ weightPart C q μ) (ν : I → ℤ) :
    ∃ c : ℂ, kBorel C q ν * y = c • (y * kBorel C q ν) :=
  ⟨_, Subtype.ext (map_kWeight_mul_of_mem (toLoop C q) hy ν)⟩

/-- `k_i` conjugates a weight vector by a scalar. -/
theorem k_mul_mul_k_neg {μ : I → ℤ} {y : borel C q} (hy : y ∈ weightPart C q μ) (i : I) :
    Borel.k C q 1 i * y * Borel.k C q (-1) i = ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ) • y :=
  Subtype.ext (conj_of_mem_adWeight hy i)

/-- The inverse of `k_i`. -/
theorem k_mul_k_neg_borel (i : I) : Borel.k C q 1 i * Borel.k C q (-1) i = 1 :=
  Subtype.ext (Units.mul_inv (kImage (toLoop C q) i))

variable (C q) in
/-- The products of `x⁺_{j,r}`, `r ≥ 0`, with their weights. -/
inductive PosMonomial : (I → ℤ) → QuantumLoop C q → Prop
  | one : PosMonomial 0 1
  | cons (j : I) (r : ℕ) {γ : I → ℤ} {y : QuantumLoop C q} : PosMonomial γ y →
      PosMonomial (γ + Pi.single j 1) (toLoop C q (x C q 1 j (r : ℤ)) * y)

omit [Fintype I] in
/-- The weights are nonnegative. -/
theorem PosMonomial.nonneg {γ : I → ℤ} {y : QuantumLoop C q} (h : PosMonomial C q γ y) :
    0 ≤ γ := by
  induction h with
  | one => exact le_rfl
  | cons j r _ ih => exact add_nonneg ih (Pi.single_nonneg.2 zero_le_one)

omit [Fintype I] in
/-- Monomials multiply. -/
theorem PosMonomial.mul {γ δ : I → ℤ} {y z : QuantumLoop C q} (hy : PosMonomial C q γ y)
    (hz : PosMonomial C q δ z) : PosMonomial C q (γ + δ) (y * z) := by
  induction hy with
  | one => rwa [zero_add, one_mul]
  | cons j r _ ih => rw [add_right_comm, mul_assoc]; exact ih.cons j r

/-- The weight of a monomial. -/
theorem PosMonomial.mem_adWeight {γ : I → ℤ} {y : QuantumLoop C q} (h : PosMonomial C q γ y) :
    y ∈ adWeight C (qPow C q) (kImage (toLoop C q)) γ := by
  induction h with
  | one => exact _root_.QuantumAffine.mem_adWeight.2 fun i => by simp [C.toWeight_zero]
  | cons j r _ ih =>
    rw [add_comm]
    exact mul_mem_adWeight (by simpa using map_x_mem_adWeight (toLoop C q) 1 j (r : ℤ)) ih

variable (C q) in
/-- The polynomials of weight `γ` in the `x⁺_{j,r}`, `r ≥ 0`. -/
noncomputable def posPart (γ : I → ℤ) : Submodule ℂ (borel C q) :=
  (Submodule.span ℂ {y | PosMonomial C q γ y}).comap (borel C q).val.toLinearMap

/-- They have their weights. -/
theorem posPart_le_weightPart (γ : I → ℤ) : posPart C q γ ≤ weightPart C q γ :=
  Submodule.comap_mono (Submodule.span_le.2 fun _ h => h.mem_adWeight)

/-- They multiply. -/
theorem mul_mem_posPart {γ δ : I → ℤ} {y z : borel C q} (hy : y ∈ posPart C q γ)
    (hz : z ∈ posPart C q δ) : y * z ∈ posPart C q (γ + δ) := by
  have hle : Submodule.span ℂ {y | PosMonomial C q γ y} * Submodule.span ℂ {y | PosMonomial C q δ y}
      ≤ Submodule.span ℂ {y | PosMonomial C q (γ + δ) y} := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact PosMonomial.mul hu hv
  exact hle (Submodule.mul_mem_mul hy hz)

omit [DecidableEq I] in
/-- The identity has weight zero. -/
theorem one_mem_posPart [DecidableEq I] : (1 : borel C q) ∈ posPart C q 0 :=
  Submodule.subset_span PosMonomial.one

/-- The `e_i` are among them. -/
theorem e_mem_posPart (i : I) : Borel.e C q i ∈ posPart C q (Pi.single i 1) := by
  refine Submodule.subset_span ?_
  have h := PosMonomial.cons (C := C) (q := q) i 0 PosMonomial.one
  rw [zero_add, mul_one, Nat.cast_zero] at h
  exact h

variable (C q) in
/-- The part of weight `μ` of the space of the degree one currents. -/
noncomputable def orbitPart (μ : I → ℤ) : Submodule ℂ (borel C q) :=
  (DegreeOne.part (fun i => adRaise (toLoop C q (x C q 1 i 0)) (kImage (toLoop C q) i))
    (fun i => adLower (toLoop C q (x C q (-1) i 0)) (kImage (toLoop C q) i))
    (fun i => toLoop C q (x C q (-1) i 1)) μ).comap (borel C q).val.toLinearMap

variable (C q) in
/-- Raising by `e_i`. -/
noncomputable def raise (i : I) : borel C q →ₗ[ℂ] borel C q :=
  LinearMap.mulRight ℂ (Borel.k C q (-1) i) ∘ₗ
    (LinearMap.mulLeft ℂ (Borel.e C q i) - LinearMap.mulRight ℂ (Borel.e C q i))

/-- The value of the raising. -/
theorem raise_apply (i : I) (y : borel C q) :
    raise C q i y = (Borel.e C q i * y - y * Borel.e C q i) * Borel.k C q (-1) i := by
  simp [raise]

/-- Raising in the loop algebra. -/
theorem coe_raise (i : I) (y : borel C q) : (raise C q i y : QuantumLoop C q) =
    adRaise (toLoop C q (x C q 1 i 0)) (kImage (toLoop C q) i) y := by
  rw [raise_apply, adRaise_apply]
  rfl

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Three maps of the Borel algebra, the third the product of the first two by the coproduct
`Δ e = e ⊗ 1 + k ⊗ e`, `Δ k = k ⊗ k` of its generators. -/
structure IsComulTriple (j₁ j₂ Δ : borel C q →ₐ[ℂ] A) : Prop where
  /-- The images of the factors commute. -/
  commute : ∀ a b, Commute (j₁ a) (j₂ b)
  /-- The values on the `k_i^{±1}`. -/
  k : ∀ s i, Δ (Borel.k C q s i) = j₁ (Borel.k C q s i) * j₂ (Borel.k C q s i)
  /-- The values on the `e_i`. -/
  e : ∀ i, Δ (Borel.e C q i) = j₁ (Borel.e C q i) + j₁ (Borel.k C q 1 i) * j₂ (Borel.e C q i)
  /-- The values on the `e_0`. -/
  eZero : ∀ (l : List I) (j : I) (h : IsHighestRootPath C l j), Δ (eZeroBorel h) =
    j₁ (eZeroBorel h) + j₁ (Borel.kZero C q 1) * j₂ (eZeroBorel h)

variable (j₁ j₂ : borel C q →ₐ[ℂ] A)

/-- The sums of products `j₁ a j₂ b` with the weights of `b` in a set. -/
noncomputable def splitSpan (L R : (I → ℤ) → Submodule ℂ (borel C q)) (Γ : Set (I → ℤ)) :
    Submodule ℂ A :=
  ⨆ γ ∈ Γ, (L γ).map j₁.toLinearMap * (R γ).map j₂.toLinearMap

variable {j₁ j₂} {L R : (I → ℤ) → Submodule ℂ (borel C q)} {Γ : Set (I → ℤ)}

/-- The products belong to the sums. -/
theorem mul_mem_splitSpan {γ : I → ℤ} (hγ : γ ∈ Γ) {a b : borel C q} (ha : a ∈ L γ)
    (hb : b ∈ R γ) : j₁ a * j₂ b ∈ splitSpan j₁ j₂ L R Γ :=
  le_iSup₂ (f := fun γ (_ : γ ∈ Γ) => (L γ).map j₁.toLinearMap * (R γ).map j₂.toLinearMap) γ hγ
    (Submodule.mul_mem_mul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- A subspace with all the products has the sums. -/
theorem splitSpan_le {S : Submodule ℂ A}
    (h : ∀ γ ∈ Γ, ∀ a ∈ L γ, ∀ b ∈ R γ, j₁ a * j₂ b ∈ S) : splitSpan j₁ j₂ L R Γ ≤ S :=
  iSup₂_le fun γ hγ => Submodule.mul_le.2 <| by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h γ hγ a ha b hb

/-- The nonzero weights in the positive cone. -/
def offSet : Set (I → ℤ) := {γ | 0 ≤ γ ∧ γ ≠ 0}

/-- The weights in the positive cone other than `0` and `α_i`. -/
def farSet (i : I) : Set (I → ℤ) := {γ | 0 ≤ γ ∧ γ ≠ 0 ∧ γ ≠ Pi.single i 1}

omit [Fintype I] in
/-- Sums stay away from `0` and `α_i`. -/
theorem add_mem_farSet {i : I} {γ δ : I → ℤ} (hγ : γ ∈ farSet i) (hδ : 0 ≤ δ) :
    γ + δ ∈ farSet i := by
  obtain ⟨h0, h1, h2⟩ := hγ
  refine ⟨add_nonneg h0 hδ, fun h => h1 (funext fun x => ?_), fun h => ?_⟩
  · have := congrFun h x
    have := h0 x
    have := hδ x
    simp only [Pi.add_apply, Pi.zero_apply] at *
    omega
  · have hle : ∀ x, x ≠ i → γ x = 0 := fun x hx => by
      have := congrFun h x
      have := h0 x
      have := hδ x
      simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_of_ne hx] at *
      omega
    have := congrFun h i
    have := h0 i
    have := hδ i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same] at *
    rcases (show γ i = 0 ∨ γ i = 1 by omega) with hi | hi
    · exact h1 (funext fun x => by rcases eq_or_ne x i with rfl | hx <;> simp [*])
    · exact h2 (funext fun x => by rcases eq_or_ne x i with rfl | hx <;> simp [*])

namespace IsComulTriple

variable {Δ : borel C q →ₐ[ℂ] A} (hΔ : IsComulTriple j₁ j₂ Δ)
include hΔ

/-- Products of split elements. -/
theorem mul_split (a b c d : borel C q) :
    (j₁ a * j₂ b) * (j₁ c * j₂ d) = j₁ (a * c) * j₂ (b * d) := by
  rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (j₂ b), ← (hΔ.commute c b).eq,
    mul_assoc]

/-- The values on the monomials. -/
theorem map_kBorel (μ : I → ℤ) : Δ (kBorel C q μ) = j₁ (kBorel C q μ) * j₂ (kBorel C q μ) := by
  have hmem : μ ∈ AddSubgroup.closure (Set.range fun i : I => (Pi.single i 1 : I → ℤ)) := by
    rw [← Finset.univ_sum_single μ]
    refine sum_mem fun i _ => ?_
    rw [show (Pi.single i (μ i) : I → ℤ) = μ i • Pi.single i 1 from (by simp [← Pi.single_smul])]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  induction hmem using AddSubgroup.closure_induction'' with
  | mem _ h => obtain ⟨i, rfl⟩ := h; rw [kBorel_single, hΔ.k]
  | neg_mem _ h => obtain ⟨i, rfl⟩ := h; rw [kBorel_neg_single, hΔ.k]
  | zero => simp [kBorel_zero]
  | add a b _ _ ha hb =>
    rw [kBorel_add, map_mul, ha, hb, hΔ.mul_split]

/-- Raising a product. -/
theorem raise_split (i : I) (a b : borel C q) :
    (Δ (Borel.e C q i) * (j₁ a * j₂ b) - j₁ a * j₂ b * Δ (Borel.e C q i)) *
        Δ (Borel.k C q (-1) i) =
      j₁ (raise C q i a) * j₂ (b * Borel.k C q (-1) i) +
        (j₁ (Borel.k C q 1 i * a * Borel.k C q (-1) i) *
            j₂ (Borel.e C q i * b * Borel.k C q (-1) i) -
          j₁ (a * (Borel.k C q 1 i * Borel.k C q (-1) i)) *
            j₂ (b * Borel.e C q i * Borel.k C q (-1) i)) := by
  have he : Δ (Borel.e C q i) = j₁ (Borel.e C q i) * j₂ 1 +
      j₁ (Borel.k C q 1 i) * j₂ (Borel.e C q i) := by rw [map_one, mul_one, hΔ.e]
  rw [he, hΔ.k]
  simp only [add_mul, mul_add, sub_mul, hΔ.mul_split, one_mul, mul_one, raise_apply, map_sub]
  simp only [mul_assoc]
  abel

variable (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hind : C.IsIndecomposable)

omit hΔ in
/-- The part of weight `-2α_i` of the degree one space is zero. -/
theorem orbitPart_two_eq_bot (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    orbitPart C q (-Pi.single i 1 - Pi.single i 1) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  have h0 : (y : QuantumLoop C q) = 0 := by
    change (y : QuantumLoop C q) ∈ DegreeOne.part _ _ _ _ at hy
    refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 fun z hz => ?_) hy)
    rcases (degreeOne_lowering (toLoop_cHalf_one C q) hC hq).generator_multiple hz i 2 two_pos
      (by rw [← neg_add', ← two_smul ℤ (Pi.single i 1)]; norm_num) with h | ⟨h, -⟩
    · simp [h]
    · omega
  exact (Submodule.mem_bot ℂ).2 (Subtype.ext h0)

include hC hq hind

/-- **The shape of `Δ x⁻_{i,1}`.** -/
theorem map_xNeg (i : I) (hm : toLoop C q (x C q (-1) i 1) ∈ borel C q) :
    (⟨_, hm⟩ : borel C q) ∈ orbitPart C q (-Pi.single i 1) ∧
    Δ ⟨_, hm⟩ - j₂ ⟨_, hm⟩ - j₁ ⟨_, hm⟩ * j₂ (Borel.k C q 1 i) ∈
      splitSpan j₁ j₂ (fun γ => orbitPart C q (-Pi.single i 1 - γ))
        (fun γ => (posPart C q γ).map (LinearMap.mulRight ℂ (Borel.k C q 1 i))) offSet := by
  have hπ := toLoop_cHalf_one C q
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind hq
  have D := degreeOne_lowering (π := toLoop C q) hπ hC hq
  obtain ⟨hZ, -, -⟩ := top_lowering (π := toLoop C q) hπ hC hind hq hpath
  set R : (I → ℤ) → Submodule ℂ A := fun μ =>
    splitSpan j₁ j₂ (fun γ => orbitPart C q (μ - γ))
      (fun γ => (posPart C q γ).map (LinearMap.mulRight ℂ (kBorel C q (-μ)))) offSet with hRdef
  set Φ : (I → ℤ) → borel C q →ₗ[ℂ] A := fun μ => Δ.toLinearMap - j₂.toLinearMap -
    LinearMap.mulRight ℂ (j₂ (kBorel C q (-μ))) ∘ₗ j₁.toLinearMap
  let T : (I → ℤ) → Submodule ℂ (QuantumLoop C q) := fun μ =>
    (orbitPart C q μ ⊓ (R μ).comap (Φ μ)).map (borel C q).val.toLinearMap
  have hstep : ∀ (μ : I → ℤ) (a : I) (y : borel C q), y ∈ orbitPart C q μ → Φ μ y ∈ R μ →
      raise C q a y ∈ orbitPart C q (μ + Pi.single a 1) ∧
        Φ (μ + Pi.single a 1) (raise C q a y) ∈ R (μ + Pi.single a 1) := by
    intro μ a y hy hΦ
    have hraise : ∀ {ν : I → ℤ} {z : borel C q}, z ∈ orbitPart C q ν →
        raise C q a z ∈ orbitPart C q (ν + Pi.single a 1) := fun {ν z} hz => by
      rw [orbitPart, Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
        coe_raise]
      exact (D.string_part a).raise_mem _ _ hz
    refine ⟨hraise hy, ?_⟩
    set μ' := μ + Pi.single a 1 with hμ'
    have hK : kBorel C q (-μ) * Borel.k C q (-1) a = kBorel C q (-μ') := by
      rw [← kBorel_neg_single, ← kBorel_add, hμ', neg_add]
    have hw : ∀ {ν : I → ℤ} {z : borel C q}, z ∈ orbitPart C q ν → z ∈ weightPart C q ν :=
      fun {ν _} hz => adIntegrable_le _ (D.part_le ν hz)
    have hsplit : ∀ {γ : I → ℤ} {c p : borel C q}, 0 ≤ γ → c ∈ orbitPart C q (μ - γ) →
        p ∈ posPart C q γ →
        j₁ (Borel.k C q 1 a * c * Borel.k C q (-1) a) *
            j₂ (Borel.e C q a * (p * kBorel C q (-μ)) * Borel.k C q (-1) a) -
          j₁ (c * (Borel.k C q 1 a * Borel.k C q (-1) a)) *
            j₂ (p * kBorel C q (-μ) * Borel.e C q a * Borel.k C q (-1) a) ∈ R μ' := by
      intro γ c p hγ hc hp
      obtain ⟨d, hd⟩ := exists_kBorel_mul (e_mem_weightPart a) (-μ)
      have hmem : ∀ p' ∈ posPart C q (γ + Pi.single a 1),
          j₁ c * j₂ (p' * kBorel C q (-μ')) ∈ R μ' := fun p' hp' => by
        refine mul_mem_splitSpan (Γ := offSet) (γ := γ + Pi.single a 1) ⟨add_nonneg hγ
          (Pi.single_nonneg.2 zero_le_one), fun h => ?_⟩ ?_ ⟨p', hp', rfl⟩
        · have := congrFun h a
          have := hγ a
          simp at *
          omega
        · rwa [hμ', add_sub_add_right_eq_sub]
      rw [k_mul_mul_k_neg (hw hc), k_mul_k_neg_borel, mul_one, map_smul, smul_mul_assoc]
      refine sub_mem (Submodule.smul_mem _ _ ?_) ?_
      · rw [← mul_assoc, mul_assoc (_ * p), hK]
        exact hmem _ (by rw [add_comm]; exact mul_mem_posPart (e_mem_posPart a) hp)
      · rw [mul_assoc p, hd, mul_smul_comm, smul_mul_assoc, map_smul, mul_smul_comm,
          ← mul_assoc, mul_assoc (p * _), hK]
        exact Submodule.smul_mem _ _ (hmem _ (mul_mem_posPart hp (e_mem_posPart a)))
    have htail : ∀ z ∈ R μ, (Δ (Borel.e C q a) * z - z * Δ (Borel.e C q a)) *
        Δ (Borel.k C q (-1) a) ∈ R μ' := by
      intro z hz
      refine (splitSpan_le fun γ hγ c hc b hb => ?_ : R μ ≤ (R μ').comap
        (LinearMap.mulRight ℂ (Δ (Borel.k C q (-1) a)) ∘ₗ
          (LinearMap.mulLeft ℂ (Δ (Borel.e C q a)) -
            LinearMap.mulRight ℂ (Δ (Borel.e C q a))))) hz
      obtain ⟨p, hp, rfl⟩ := hb
      show (Δ (Borel.e C q a) * (j₁ c * j₂ (p * kBorel C q (-μ))) -
        j₁ c * j₂ (p * kBorel C q (-μ)) * Δ (Borel.e C q a)) * Δ (Borel.k C q (-1) a) ∈ R μ'
      rw [hΔ.raise_split]
      refine add_mem ?_ (hsplit hγ.1 hc hp)
      rw [mul_assoc, hK]
      refine mul_mem_splitSpan (γ := γ) hγ ?_ ⟨p, hp, rfl⟩
      have h := hraise hc
      rwa [sub_add_eq_add_sub, ← hμ'] at h
    have h1 := hΔ.raise_split a 1 y
    have h2 := hΔ.raise_split a y (kBorel C q (-μ))
    rw [map_one, one_mul] at h1
    rw [hK] at h2
    have hmain := hsplit (γ := 0) le_rfl (c := y) (by rwa [sub_zero]) one_mem_posPart
    rw [one_mul] at hmain
    have hz := htail _ hΦ
    simp only [Φ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply] at hz ⊢
    simp only [show raise C q a 1 = 0 by simp [raise_apply], map_zero, zero_mul, zero_add, mul_one,
      one_mul, k_mul_k_neg_borel, map_one] at h1
    rw [← map_sub, ← sub_mul,
      show (Borel.e C q a * y - y * Borel.e C q a) * Borel.k C q (-1) a = raise C q a y from
        (raise_apply a y).symm] at h1
    have e : Δ (raise C q a y) - j₂ (raise C q a y) -
        j₁ (raise C q a y) * j₂ (kBorel C q (-μ')) =
      (Δ (Borel.e C q a) * (Δ y - j₂ y - j₁ y * j₂ (kBorel C q (-μ))) -
        (Δ y - j₂ y - j₁ y * j₂ (kBorel C q (-μ))) * Δ (Borel.e C q a)) *
          Δ (Borel.k C q (-1) a) +
      (j₁ (Borel.k C q 1 a * y * Borel.k C q (-1) a) *
          j₂ (Borel.e C q a * kBorel C q (-μ) * Borel.k C q (-1) a) -
        j₁ (y * (Borel.k C q 1 a * Borel.k C q (-1) a)) *
          j₂ (kBorel C q (-μ) * Borel.e C q a * Borel.k C q (-1) a)) := by
      simp only [mul_sub, sub_mul] at h1 h2 ⊢
      rw [raise_apply a y, map_mul, map_sub, map_mul, map_mul, sub_mul, ← raise_apply a y, ← h1,
        eq_sub_of_add_eq' h2.symm]
      abel
    rw [e]
    exact add_mem hz hmain
  have hup : ∀ a, ∀ y ∈ ⨆ μ, T μ,
      adRaise (toLoop C q (x C q 1 a 0)) (kImage (toLoop C q) a) y ∈ ⨆ μ, T μ := fun a => by
    refine (iSup_le fun μ => ?_ : (⨆ μ, T μ) ≤ (⨆ μ, T μ).comap _)
    rintro _ ⟨y, ⟨hy, hΦ⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hstep μ a y hy hΦ
    exact Submodule.mem_iSup_of_mem (μ + Pi.single a 1) ⟨_, ⟨h1, h2⟩, coe_raise a y⟩
  have hZmem : l.foldr (fun i => adLower (toLoop C q (x C q (-1) i 0)) (kImage (toLoop C q) i))
      (toLoop C q (x C q (-1) j 1)) ∈ ⨆ μ, T μ := by
    refine Submodule.mem_iSup_of_mem (-pathSum l j)
      ⟨eZeroBorel hpath * kBorel C q (pathSum l j), ⟨?_, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, orbitPart, Submodule.mem_comap]
      show toLoop C q (QuantumAffine.eZero C q l j) * toLoop C q _ ∈ DegreeOne.part _ _ _ _
      rw [← map_mul, ← kTheta_one, hZ]
      exact foldr_mem_part D j l
    · show Φ _ _ ∈ R _
      have hk0 : Borel.kZero C q 1 = kBorel C q (-pathSum l j) := by
        rw [hpath.2]
        exact Subtype.ext (congrArg (fun μ => toLoop C q ((kMonomial C q μ : (QuantumAffine C q)ˣ) :
          QuantumAffine C q)) (Finsupp.ext fun x => by simp))
      simp only [Φ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply]
      rw [neg_neg, map_mul, hΔ.eZero, hΔ.map_kBorel, hk0, add_mul, ← mul_assoc (j₁ _),
        ← map_mul j₁, hΔ.mul_split, ← kBorel_add, neg_add_cancel, kBorel_zero, map_one, one_mul,
        add_sub_cancel_right, sub_self]
      exact zero_mem _
    · show toLoop C q (QuantumAffine.eZero C q l j) * toLoop C q _ = _
      rw [← map_mul, ← kTheta_one, hZ]
  have hmemS := exists_preimage_lowering hπ hq hC hind hpath hup hZmem i
  have hmw : toLoop C q (x C q (-1) i 1) ∈
      adWeight C (qPow C q) (kImage (toLoop C q)) (-Pi.single i 1) := by
    simpa using map_x_mem_adWeight (toLoop C q) (-1) i 1
  have hTw : ∀ μ, T μ ≤ adWeight C (qPow C q) (kImage (toLoop C q)) μ := by
    rintro μ _ ⟨y, ⟨hy, -⟩, rfl⟩
    exact adIntegrable_le _ (D.part_le μ hy)
  rw [iSup_split_single T (-Pi.single i 1), Submodule.mem_sup] at hmemS
  obtain ⟨y, hy, z, hz, hyz⟩ := hmemS
  have hz0 : z = 0 := by
    refine Submodule.disjoint_def.1
      (iSupIndep_adWeight hC hq (kImage_comm (toLoop C q)) (-Pi.single i 1)) z ?_ ?_
    · rw [eq_sub_of_add_eq' hyz]
      exact sub_mem hmw (hTw _ hy)
    · exact (iSup₂_mono fun μ _ => hTw μ : (⨆ μ, ⨆ _ : μ ≠ -Pi.single i 1, T μ) ≤ _) hz
  rw [hz0, add_zero] at hyz
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := hy
  obtain rfl : b = ⟨_, hm⟩ := Subtype.ext (hb.trans hyz)
  refine ⟨hb1, ?_⟩
  simpa only [R, Φ, neg_neg, kBorel_single, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, SetLike.mem_coe, Submodule.mem_comap]
    using hb2

end IsComulTriple

end QuantumGroup.QuantumAffine.CategoryO
