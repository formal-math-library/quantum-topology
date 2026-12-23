import Canon.Lemmas.QuantumAffine.CategoryO.Coproduct

/-!
# The coproduct on the Cartan currents of the Borel algebra

For a coproduct triple of the Borel algebra, `Δ φ⁺_{i,m}` is `∑_s j₁ φ⁺_{i,s} j₂ φ⁺_{i,m-s}` plus
products `j₁ a j₂ b` with `a` of weight `-γ` and `b` of weight `γ` for `γ > 0`.  The proof passes
through the shapes of `Δ h_{i,1}` and `Δ x⁺_{i,r}`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.IsComulTriple.map_phi`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The element `x⁺_{i,r}` of the Borel algebra. -/
noncomputable def xPos (hB : BorelModes C q) (i : I) (r : ℕ) : borel C q :=
  ⟨_, hB.x_mem i r⟩

/-- The element `h_{i,1}` of the Borel algebra. -/
noncomputable def hOne (hB : BorelModes C q) (i : I) : borel C q :=
  ⟨_, hB.h_mem i 0⟩

/-- The element `φ⁺_{i,m}` of the Borel algebra. -/
noncomputable def phiPos (hB : BorelModes C q) (i : I) (m : ℕ) : borel C q :=
  ⟨_, hB.phi_mem i m⟩

/-- The element `x⁻_{i,1}` of the Borel algebra. -/
noncomputable def xNeg (hB : BorelModes C q) (i : I) : borel C q :=
  ⟨toLoop C q (x C q (-1) i 1),
    hB.negative_le (Submodule.subset_span ⟨_, _, NegMonomial.gen i 0⟩)⟩

variable (hB : BorelModes C q)

/-- The first Cartan current is `k_i`. -/
theorem phiPos_zero (i : I) : phiPos hB i 0 = Borel.k C q 1 i :=
  Subtype.ext (by
    show toLoop C q (phi C q 1 i ((0 : ℕ) : ℤ)) = toLoop C q (k C q 1 i)
    simp [phi_zero])

/-- The first raising current is `e_i`. -/
theorem xPos_zero (i : I) : xPos hB i 0 = Borel.e C q i :=
  Subtype.ext (by
    show toLoop C q (x C q 1 i ((0 : ℕ) : ℤ)) = toLoop C q (x C q 1 i 0)
    simp)

/-- The `x⁺_{i,r}` are raising vectors. -/
theorem xPos_mem_posPart (i : I) (r : ℕ) : xPos hB i r ∈ posPart C q (Pi.single i 1) := by
  refine Submodule.subset_span ?_
  have h := PosMonomial.cons (C := C) (q := q) i r PosMonomial.one
  rw [zero_add, mul_one] at h
  exact h

/-- The Cartan currents have weight zero. -/
theorem phiPos_mem_weightPart (i : I) (m : ℕ) : phiPos hB i m ∈ weightPart C q 0 :=
  mem_adWeight.2 fun j => by
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul]
    have h := map_phi_comm (π := toLoop C q) (toLoop_cHalf_one C q) 1 1 j i 0 (m : ℤ)
    rw [phi_zero] at h
    exact h.eq

/-- `h_{i,1}` has weight zero. -/
theorem hOne_mem_weightPart (i : I) : hOne hB i ∈ weightPart C q 0 :=
  mem_adWeight.2 fun j => by
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val]
    show toLoop C q (k C q 1 j) * toLoop C q _ = toLoop C q _ * toLoop C q (k C q 1 j)
    rw [← map_mul, ← map_mul, k_mul_h_comm]

/-- `h_{i,1}` shifts the raising currents. -/
theorem hOne_commutator_xPos (i j : I) (r : ℕ) :
    hOne hB i * xPos hB j r - xPos hB j r * hOne hB i =
      qInt (qPow C q i) (C.cartan i j) • xPos hB j (r + 1) := by
  refine Subtype.ext ?_
  have h := map_h_commutator_x (toLoop_cHalf_one C q) 1 i j ⟨1, one_ne_zero⟩ (r : ℤ)
  simp only [Units.val_one, Int.cast_one, inv_one, one_mul,
    show (1 : ℤ) + (r : ℤ) = ((r + 1 : ℕ) : ℤ) by omega] at h
  exact h

/-- `h_{i,1}` commutes with the Cartan currents. -/
theorem hOne_commute_phiPos (i : I) (m : ℕ) : Commute (hOne hB i) (phiPos hB i m) := by
  refine Subtype.ext ?_
  have h := map_h_phi_comm (π := toLoop C q) (toLoop_cHalf_one C q) i i ⟨1, one_ne_zero⟩ 1 m
  rw [Units.val_one, one_mul] at h
  exact h.eq

/-- The commutator of `x⁺_{i,r}` and `x⁻_{i,1}`. -/
theorem xPos_commutator_xNeg (i : I) (r : ℕ) :
    xPos hB i r * xNeg hB i - xNeg hB i * xPos hB i r =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • phiPos hB i (r + 1) := by
  refine Subtype.ext ?_
  have h := map_x_commutator (toLoop_cHalf_one C q) i (r : ℤ) 1
  rw [phi_eq_zero i (s := -1) (n := (r : ℤ) + 1) (by simp; omega), map_zero, sub_zero,
    show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by omega] at h
  exact h

/-- Brackets with `h_{i,1}` keep the raising vectors. -/
theorem hOne_commutator_mem_posPart (i : I) {γ : I → ℤ} {y : borel C q}
    (hy : y ∈ posPart C q γ) : hOne hB i * y - y * hOne hB i ∈ posPart C q γ := by
  set H := toLoop C q (h C q i ⟨1, one_ne_zero⟩)
  set S := Submodule.span ℂ {z | PosMonomial C q γ z}
  suffices h : ∀ (γ : I → ℤ) (z : QuantumLoop C q), PosMonomial C q γ z →
      H * z - z * H ∈ Submodule.span ℂ {z | PosMonomial C q γ z} by
    exact (Submodule.span_le.2 (h γ) :
      S ≤ S.comap (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)) hy
  intro γ z hz
  induction hz with
  | one => simp
  | @cons j r γ z hz ih =>
    set a := toLoop C q (x C q 1 j (r : ℤ))
    rw [show H * (a * z) - a * z * H = (H * a - a * H) * z + a * (H * z - z * H) by noncomm_ring]
    refine add_mem ?_ ?_
    · rw [show H = toLoop C q (h C q i ⟨1, one_ne_zero⟩) from rfl,
        map_h_commutator_x (toLoop_cHalf_one C q), smul_mul_assoc,
        show (1 : ℤ) + (r : ℤ) = ((r + 1 : ℕ) : ℤ) by omega]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hz.cons j (r + 1)))
    · exact (Submodule.span_le.2 (fun w hw => Submodule.subset_span (hw.cons j r)) :
        Submodule.span ℂ {w | PosMonomial C q γ w} ≤
          (Submodule.span ℂ {w | PosMonomial C q (γ + Pi.single j 1) w}).comap
            (LinearMap.mulLeft ℂ a)) ih

/-- Raising vectors of a weight without `α_i` commute with `x⁻_{i,1}`, and the others give
weight vectors. -/
theorem commutator_xNeg_posPart (i : I) {γ : I → ℤ} {y : borel C q} (hy : y ∈ posPart C q γ) :
    y * xNeg hB i - xNeg hB i * y ∈ weightPart C q (γ - Pi.single i 1) ∧
      (γ i = 0 → y * xNeg hB i - xNeg hB i * y = 0) := by
  refine ⟨?_, fun hγ => ?_⟩
  · have hx : xNeg hB i ∈ weightPart C q (-Pi.single i 1) := by
      rw [mem_weightPart]
      show toLoop C q (x C q (-1) i 1) ∈ adWeight C (qPow C q) (kImage (toLoop C q)) _
      simpa using map_x_mem_adWeight (toLoop C q) (-1) i 1
    have h := posPart_le_weightPart γ hy
    refine sub_mem ?_ ?_
    · rw [sub_eq_add_neg]; exact mul_mem_weightPart h hx
    · rw [sub_eq_add_neg, add_comm]; exact mul_mem_weightPart hx h
  set X := toLoop C q (x C q (-1) i 1)
  suffices h : ∀ z, PosMonomial C q γ z → z * X = X * z by
    refine Subtype.ext (sub_eq_zero.2 ?_)
    change (y : QuantumLoop C q) * X = X * (y : QuantumLoop C q)
    exact (Submodule.span_le.2 (fun z hz => by
      simpa [sub_eq_zero] using h z hz) : Submodule.span ℂ {z | PosMonomial C q γ z} ≤
        LinearMap.ker (LinearMap.mulRight ℂ X - LinearMap.mulLeft ℂ X)) hy |> fun h' => by
      simpa [sub_eq_zero] using h'
  intro z hz
  clear hy
  induction hz with
  | one => rw [one_mul, mul_one]
  | @cons j r γ z hz ih =>
    have hne : j ≠ i := by
      rintro rfl
      have := hz.nonneg j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at *
      omega
    have hc : toLoop C q (x C q 1 j (r : ℤ)) * X = X * toLoop C q (x C q 1 j (r : ℤ)) := by
      rw [← map_mul, ← map_mul, x_mul_x_of_ne hne]
    rw [mul_assoc, ih (by simpa [Pi.single_eq_of_ne hne.symm] using hγ), ← mul_assoc, hc,
      mul_assoc]

namespace IsComulTriple

variable {A : Type*} [Ring A] [Algebra ℂ A] {j₁ j₂ Δ : borel C q →ₐ[ℂ] A}
  (hΔ : IsComulTriple j₁ j₂ Δ) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hind : C.IsIndecomposable)
include hΔ

/-- Brackets of split elements. -/
theorem commutator_split (a b c d : borel C q) :
    j₁ a * j₂ b * (j₁ c * j₂ d) - j₁ c * j₂ d * (j₁ a * j₂ b) =
      j₁ (a * c) * j₂ (b * d) - j₁ (c * a) * j₂ (d * b) := by
  rw [hΔ.mul_split, hΔ.mul_split]

include hC hq hind

/-- **The shape of `Δ h_{i,1}`.** -/
theorem map_hOne (i : I) :
    Δ (hOne hB i) - j₁ (hOne hB i) - j₂ (hOne hB i) -
        ((((qPow C q i) ^ (-2 : ℤ) : ℂˣ) : ℂ) - (((qPow C q i) ^ (2 : ℤ) : ℂˣ) : ℂ)) •
          (j₁ (xNeg hB i) * j₂ (Borel.e C q i)) ∈
      splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => posPart C q γ) (farSet i) := by
  have D := degreeOne_lowering (π := toLoop C q) (toLoop_cHalf_one C q) hC hq
  obtain ⟨hxo, hx⟩ := hΔ.map_xNeg hC hq hind i (xNeg hB i).2
  set α : I → ℤ := Pi.single i 1 with hα
  set E := Borel.e C q i
  set K := Borel.k C q 1 i
  set K' := Borel.k C q (-1) i
  have hh : raise C q i (xNeg hB i) = hOne hB i := Subtype.ext <| by
    rw [coe_raise]
    exact adRaise_lowering (toLoop_cHalf_one C q) hq i
  have hKK : K * K' = 1 := k_mul_k_neg_borel i
  have hw : ∀ {ν : I → ℤ} {z : borel C q}, z ∈ orbitPart C q ν → z ∈ weightPart C q ν :=
    fun {ν _} hz => adIntegrable_le _ (D.part_le ν hz)
  have hxw0 : xNeg hB i ∈ weightPart C q (-α) := hw hxo
  have hKE : K * E * K' = (((qPow C q i) ^ (2 : ℤ) : ℂˣ) : ℂ) • E := by
    rw [k_mul_mul_k_neg (e_mem_weightPart i), ChevalleyTriples.toWeight_single_apply,
      C.cartan_diag]
  have hxw : K * xNeg hB i * K' = (((qPow C q i) ^ (-2 : ℤ) : ℂˣ) : ℂ) • xNeg hB i := by
    rw [k_mul_mul_k_neg hxw0, C.toWeight_neg, Pi.neg_apply,
      ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
  set L : A →ₗ[ℂ] A := LinearMap.mulRight ℂ (Δ K') ∘ₗ
    (LinearMap.mulLeft ℂ (Δ E) - LinearMap.mulRight ℂ (Δ E))
  have htail : ∀ z ∈ splitSpan j₁ j₂ (fun γ => orbitPart C q (-α - γ))
      (fun γ => (posPart C q γ).map (LinearMap.mulRight ℂ K)) offSet,
      L z ∈ splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => posPart C q γ)
        (farSet i) := by
    intro z hz
    show z ∈ Submodule.comap L (splitSpan j₁ j₂ (fun γ => weightPart C q (-γ))
      (fun γ => posPart C q γ) (farSet i))
    refine splitSpan_le (fun γ hγ c hc b hb => ?_) hz
    obtain ⟨p, hp, rfl⟩ := hb
    show (Δ E * (j₁ c * j₂ (p * K)) - j₁ c * j₂ (p * K) * Δ E) * Δ K' ∈
      splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => posPart C q γ) (farSet i)
    rw [hΔ.raise_split]
    refine add_mem ?_ ?_
    · rw [mul_assoc p, hKK, mul_one]
      rcases eq_or_ne γ α with rfl | hne
      · have h0 : c = 0 := by
          have := orbitPart_two_eq_bot hC hq i
          exact (Submodule.mem_bot ℂ).1 (this ▸ hc)
        simp [h0, raise_apply]
      · refine mul_mem_splitSpan (Γ := farSet i) ⟨hγ.1, hγ.2, hne⟩ ?_ hp
        have h := (chevalleyTriples (toLoop C q)).adRaise_mem i (hw hc)
        rw [← hα, show -α - γ + α = -γ by abel] at h
        rw [mem_weightPart, coe_raise]
        exact h
    · have hfar : γ + α ∈ farSet i := by
        refine ⟨add_nonneg hγ.1 (Pi.single_nonneg.2 zero_le_one), fun h => ?_, fun h => ?_⟩
        · have := congrFun h i
          have := hγ.1 i
          simp [hα] at *
          omega
        · exact hγ.2 (add_eq_right.1 h)
      have hc' : c ∈ weightPart C q (-(γ + α)) := by
        rw [neg_add, add_comm, ← sub_eq_add_neg]; exact hw hc
      rw [k_mul_mul_k_neg hc', hKK, mul_one, map_smul, smul_mul_assoc]
      refine sub_mem (Submodule.smul_mem _ _ (mul_mem_splitSpan hfar hc' ?_))
        (mul_mem_splitSpan hfar hc' ?_)
      · rw [mul_assoc, mul_assoc, hKK, mul_one, add_comm]
        exact mul_mem_posPart (e_mem_posPart i) hp
      · rw [mul_assoc p, mul_assoc p, hKE, mul_smul_comm]
        exact Submodule.smul_mem _ _ (mul_mem_posPart hp (e_mem_posPart i))
  have h1 := hΔ.raise_split i 1 (xNeg hB i)
  have h2 := hΔ.raise_split i (xNeg hB i) K
  simp only [show raise C q i 1 = 0 by simp [raise_apply], map_zero, zero_mul, zero_add, mul_one,
    one_mul, k_mul_k_neg_borel, map_one] at h1
  rw [← map_sub, ← sub_mul,
    show (Borel.e C q i * xNeg hB i - xNeg hB i * Borel.e C q i) * Borel.k C q (-1) i =
      hOne hB i by rw [← hh, raise_apply]] at h1
  rw [hh, hKK, map_one, mul_one, hxw, mul_assoc (Borel.e C q i) K, hKK, mul_one, mul_one, hKE,
    map_smul, map_smul, smul_mul_assoc, mul_smul_comm, ← sub_smul] at h2
  have hz := htail _ hx
  simp only [L, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hz
  convert hz using 1
  change _ = (Δ E * (Δ (xNeg hB i) - j₂ (xNeg hB i) - j₁ (xNeg hB i) * j₂ K) -
    (Δ (xNeg hB i) - j₂ (xNeg hB i) - j₁ (xNeg hB i) * j₂ K) * Δ E) * Δ K'
  simp only [mul_sub, sub_mul] at h1 h2 ⊢
  rw [← hh, raise_apply, map_mul, map_sub, map_mul, map_mul, sub_mul, ← raise_apply, hh]
  rw [← h1, eq_sub_of_add_eq' h2.symm]
  abel

omit hC hq hind in
/-- Products with a far factor are far. -/
theorem mul_mem_far {i : I} {L₁ L₂ : (I → ℤ) → Submodule ℂ (borel C q)}
    {Γ₂ : Set (I → ℤ)} (hΓ : ∀ δ ∈ Γ₂, 0 ≤ δ) {μ : I → ℤ}
    (h₁ : ∀ γ, L₁ γ ≤ weightPart C q (-γ)) (h₂ : ∀ γ, L₂ γ ≤ weightPart C q (μ - γ)) {y z : A}
    (hy : y ∈ splitSpan j₁ j₂ L₁ (fun γ => posPart C q γ) (farSet i))
    (hz : z ∈ splitSpan j₁ j₂ L₂ (fun γ => posPart C q γ) Γ₂) :
    y * z ∈ splitSpan j₁ j₂ (fun γ => weightPart C q (μ - γ)) (fun γ => posPart C q γ)
        (farSet i) ∧
      z * y ∈ splitSpan j₁ j₂ (fun γ => weightPart C q (μ - γ)) (fun γ => posPart C q γ)
        (farSet i) := by
  set S := splitSpan j₁ j₂ (fun γ => weightPart C q (μ - γ)) (fun γ => posPart C q γ) (farSet i)
  have key : ∀ γ ∈ farSet i, ∀ a ∈ L₁ γ, ∀ b ∈ posPart C q γ, ∀ z' ∈
      splitSpan j₁ j₂ L₂ (fun γ => posPart C q γ) Γ₂,
      z' ∈ S.comap (LinearMap.mulLeft ℂ (j₁ a * j₂ b)) ⊓
        S.comap (LinearMap.mulRight ℂ (j₁ a * j₂ b)) := by
    intro γ hγ a ha b hb z' hz'
    refine splitSpan_le (S := S.comap (LinearMap.mulLeft ℂ (j₁ a * j₂ b)) ⊓
      S.comap (LinearMap.mulRight ℂ (j₁ a * j₂ b))) (fun δ hδ c hc d hd => ⟨?_, ?_⟩) hz'
    · show j₁ a * j₂ b * (j₁ c * j₂ d) ∈ S
      rw [hΔ.mul_split]
      refine mul_mem_splitSpan (add_mem_farSet hγ (hΓ δ hδ)) ?_ (mul_mem_posPart hb hd)
      have h := mul_mem_weightPart (h₁ γ ha) (h₂ δ hc)
      rwa [show -γ + (μ - δ) = μ - (γ + δ) by abel] at h
    · show j₁ c * j₂ d * (j₁ a * j₂ b) ∈ S
      rw [hΔ.mul_split]
      refine mul_mem_splitSpan (add_mem_farSet hγ (hΓ δ hδ)) ?_
        (add_comm δ γ ▸ mul_mem_posPart hd hb)
      have h := mul_mem_weightPart (h₂ δ hc) (h₁ γ ha)
      rwa [show μ - δ + -γ = μ - (γ + δ) by abel] at h
  have hle : splitSpan j₁ j₂ L₁ (fun γ => posPart C q γ) (farSet i) ≤
      S.comap (LinearMap.mulRight ℂ z) ⊓ S.comap (LinearMap.mulLeft ℂ z) :=
    splitSpan_le fun γ hγ a ha b hb => ⟨(key γ hγ a ha b hb z hz).1, (key γ hγ a ha b hb z hz).2⟩
  exact hle hy

/-- **The shape of `Δ x⁺_{i,r}`.** -/
theorem map_xPos (i : I) (r : ℕ) :
    Δ (xPos hB i r) - (j₁ (xPos hB i r) +
        ∑ s ∈ Finset.range (r + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r - s))) ∈
      splitSpan j₁ j₂ (fun γ => weightPart C q (Pi.single i 1 - γ)) (fun γ => posPart C q γ)
        (farSet i) := by
  have hH := hΔ.map_hOne hB hC hq hind i
  set α : I → ℤ := Pi.single i 1 with hα
  set Q := splitSpan j₁ j₂ (fun γ => weightPart C q (α - γ)) (fun γ => posPart C q γ) (farSet i)
  set S := splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => posPart C q γ) (farSet i)
  set F := splitSpan j₁ j₂ (fun γ => weightPart C q (α - γ)) (fun γ => posPart C q γ)
    {γ | 0 ≤ γ}
  have hQF : Q ≤ F := splitSpan_le fun γ hγ a ha b hb =>
    mul_mem_splitSpan (show γ ∈ {γ : I → ℤ | 0 ≤ γ} from hγ.1) ha hb
  induction r with
  | zero => simp [xPos_zero, phiPos_zero, hΔ.e]
  | succ r ih =>
    set M := j₁ (xPos hB i r) +
      ∑ s ∈ Finset.range (r + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r - s))
    set H := hOne hB i
    set E := Borel.e C q i
    set X := xNeg hB i
    set c : ℂ := (((qPow C q i) ^ (-2 : ℤ) : ℂˣ) : ℂ) - (((qPow C q i) ^ (2 : ℤ) : ℂˣ) : ℂ)
    set d : ℂ := qInt (qPow C q i) 2
    have hd : d ≠ 0 := qInt_two_ne_zero (hq i)
    have hHx : ∀ n, H * xPos hB i n - xPos hB i n * H = d • xPos hB i (n + 1) := fun n => by
      rw [hOne_commutator_xPos, C.cartan_diag]
    have hxphi : ∀ n, phiPos hB i n ∈ weightPart C q (α - α) := fun n => by
      rw [sub_self]; exact phiPos_mem_weightPart hB i n
    have hMF : M ∈ F := by
      refine add_mem ?_ (sum_mem fun s _ => ?_)
      · rw [← mul_one (j₁ (xPos hB i r)), ← map_one j₂]
        refine mul_mem_splitSpan (Γ := {γ : I → ℤ | 0 ≤ γ}) (γ := 0) (le_refl (0 : I → ℤ)) ?_
          one_mem_posPart
        rw [sub_zero]
        exact posPart_le_weightPart _ (xPos_mem_posPart hB i r)
      · exact mul_mem_splitSpan (Γ := {γ : I → ℤ | 0 ≤ γ}) (γ := α)
          (Pi.single_nonneg.2 zero_le_one) (hxphi s) (xPos_mem_posPart hB i (r - s))
    have hTF : Δ (xPos hB i r) ∈ F := by
      have := add_mem (hQF ih) hMF
      rwa [sub_add_cancel] at this
    set R := Δ H - j₁ H - j₂ H - c • (j₁ X * j₂ E)
    set P := Δ (xPos hB i r)
    have hS : R * P - P * R ∈ Q := by
      obtain ⟨h1, h2⟩ := hΔ.mul_mem_far (fun _ h => h) (fun _ => le_rfl) (fun _ => le_rfl) hH hTF
      exact sub_mem h1 h2
    set N := P - M
    have hprim : (j₁ H + j₂ H) * N - N * (j₁ H + j₂ H) ∈ Q := by
      refine (splitSpan_le fun γ hγ a ha b hb => ?_ : Q ≤ Q.comap
        (LinearMap.mulLeft ℂ (j₁ H + j₂ H) - LinearMap.mulRight ℂ (j₁ H + j₂ H))) ih
      show (j₁ H + j₂ H) * (j₁ a * j₂ b) - j₁ a * j₂ b * (j₁ H + j₂ H) ∈ Q
      have e1 : j₁ H = j₁ H * j₂ 1 := by rw [map_one, mul_one]
      have e2 : j₂ H = j₁ 1 * j₂ H := by rw [map_one, one_mul]
      rw [e1, e2]
      simp only [add_mul, mul_add, hΔ.mul_split, one_mul, mul_one]
      rw [show j₁ (H * a) * j₂ b + j₁ a * j₂ (H * b) - (j₁ (a * H) * j₂ b + j₁ a * j₂ (b * H)) =
        j₁ (H * a - a * H) * j₂ b + j₁ a * j₂ (H * b - b * H) by
          rw [map_sub, map_sub, sub_mul, mul_sub]; abel]
      refine add_mem (mul_mem_splitSpan hγ ?_ hb)
        (mul_mem_splitSpan hγ ha (hOne_commutator_mem_posPart hB i hb))
      have hl := mul_mem_weightPart (hOne_mem_weightPart hB i) ha
      have hr := mul_mem_weightPart ha (hOne_mem_weightPart hB i)
      rw [zero_add] at hl
      rw [add_zero] at hr
      exact sub_mem hl hr
    have hxw : X ∈ weightPart C q (-α) := by
      rw [mem_weightPart]
      show toLoop C q (x C q (-1) i 1) ∈ adWeight C (qPow C q) (kImage (toLoop C q)) _
      simpa using map_x_mem_adWeight (toLoop C q) (-1) i 1
    have hXE : ∀ γ : I → ℤ, 0 ≤ γ → γ ≠ 0 → ∀ a ∈ weightPart C q (α - γ), ∀ b ∈ posPart C q γ,
        j₁ X * j₂ E * (j₁ a * j₂ b) - j₁ a * j₂ b * (j₁ X * j₂ E) ∈ Q := by
      intro γ h0 h1 a ha b hb
      rw [hΔ.mul_split, hΔ.mul_split]
      have hfar : γ + α ∈ farSet i := by
        refine ⟨add_nonneg h0 (Pi.single_nonneg.2 zero_le_one), fun h => ?_,
          fun h => h1 (add_eq_right.1 h)⟩
        have := congrFun h i
        have := h0 i
        simp [hα] at *
        omega
      refine sub_mem (mul_mem_splitSpan hfar ?_ (by
        rw [add_comm]; exact mul_mem_posPart (e_mem_posPart i) hb))
        (mul_mem_splitSpan hfar ?_ (mul_mem_posPart hb (e_mem_posPart i)))
      · have h := mul_mem_weightPart hxw ha
        rwa [show -α + (α - γ) = α - (γ + α) by abel] at h
      · have h := mul_mem_weightPart ha hxw
        rwa [show α - γ + -α = α - (γ + α) by abel] at h
    have hXN : j₁ X * j₂ E * N - N * (j₁ X * j₂ E) ∈ Q :=
      (splitSpan_le fun γ hγ a ha b hb => hXE γ hγ.1 hγ.2.1 a ha b hb : Q ≤ Q.comap
        (LinearMap.mulLeft ℂ (j₁ X * j₂ E) - LinearMap.mulRight ℂ (j₁ X * j₂ E))) ih
    have hXM : j₁ X * j₂ E * M - M * (j₁ X * j₂ E) +
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (j₁ (phiPos hB i (r + 1)) * j₂ E) ∈ Q := by
      have h0 : j₁ X * j₂ E * j₁ (xPos hB i r) - j₁ (xPos hB i r) * (j₁ X * j₂ E) =
          -(((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
            (j₁ (phiPos hB i (r + 1)) * j₂ E)) := by
        rw [mul_assoc, ← (hΔ.commute _ E).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          ← sub_mul, ← map_sub, ← neg_sub, xPos_commutator_xNeg, map_neg, map_smul, neg_mul,
          smul_mul_assoc]
      simp only [M, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      rw [add_sub_add_comm, h0, add_right_comm, neg_add_cancel, zero_add, ← Finset.sum_sub_distrib]
      exact sum_mem fun s _ => hXE α (Pi.single_nonneg.2 zero_le_one) (by simp [hα]) _ (hxphi s)
        _ (xPos_mem_posPart hB i (r - s))
    have hmain : (j₁ H + j₂ H) * M - M * (j₁ H + j₂ H) = d • (j₁ (xPos hB i (r + 1)) +
        ∑ s ∈ Finset.range (r + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r + 1 - s))) := by
      have hterm : ∀ a b, (j₁ H + j₂ H) * (j₁ a * j₂ b) - j₁ a * j₂ b * (j₁ H + j₂ H) =
          j₁ (H * a - a * H) * j₂ b + j₁ a * j₂ (H * b - b * H) := by
        intro a b
        rw [show j₁ H + j₂ H = j₁ H * j₂ 1 + j₁ 1 * j₂ H by simp]
        simp only [add_mul, mul_add, hΔ.mul_split, one_mul, mul_one, map_sub, sub_mul, mul_sub]
        abel
      simp only [M]
      rw [mul_add, add_mul (j₁ (xPos hB i r)), add_sub_add_comm, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, smul_add, Finset.smul_sum]
      congr 1
      · have h := hterm (xPos hB i r) 1
        simp only [map_one, mul_one, one_mul, sub_self, map_zero, mul_zero, add_zero] at h
        rw [h, hHx, map_smul]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [hterm, (hOne_commute_phiPos hB i s).eq, sub_self, map_zero, zero_mul, zero_add, hHx,
          map_smul, mul_smul_comm, show r - s + 1 = r + 1 - s by
            have := Finset.mem_range.1 hs; omega]
    have hc : -(c * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹) = d := by
      have h0 : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
      simp only [d, c, qInt_two, zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val] at h0 ⊢
      rw [neg_eq_iff_eq_neg, ← div_eq_mul_inv, div_eq_iff h0, ← inv_pow]
      ring
    have key : d • (Δ (xPos hB i (r + 1)) - (j₁ (xPos hB i (r + 1)) +
        ∑ s ∈ Finset.range (r + 1 + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r + 1 - s)))) =
      (R * P - P * R) + ((j₁ H + j₂ H) * N - N * (j₁ H + j₂ H)) +
        c • (j₁ X * j₂ E * N - N * (j₁ X * j₂ E)) +
        c • (j₁ X * j₂ E * M - M * (j₁ X * j₂ E) +
          ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (j₁ (phiPos hB i (r + 1)) * j₂ E)) := by
      have hP : d • Δ (xPos hB i (r + 1)) = Δ H * P - P * Δ H := by
        rw [← map_smul, ← hHx, map_sub, map_mul, map_mul]
      rw [smul_sub, hP, Finset.sum_range_succ, ← add_assoc, smul_add, ← hmain, Nat.sub_self,
        xPos_zero, smul_add c, smul_smul, show c * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ = -d
          by rw [← hc, neg_neg], neg_smul]
      simp only [R, N, mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [← inv_smul_smul₀ hd (Δ (xPos hB i (r + 1)) - _), key]
    exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem hS hprim) (Submodule.smul_mem _ _ hXN))
      (Submodule.smul_mem _ _ hXM))

/-- **The Cartan currents are diagonal up to lowering in the first and raising in the second
factor.** -/
theorem map_phi (i : I) (m : ℕ) :
    Δ (phiPos hB i m) -
        ∑ s ∈ Finset.range (m + 1), j₁ (phiPos hB i s) * j₂ (phiPos hB i (m - s)) ∈
      splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => weightPart C q γ) offSet := by
  rcases m with - | r
  · simp [phiPos_zero, hΔ.k]
  have hT := hΔ.map_xPos hB hC hq hind i r
  obtain ⟨-, hX⟩ := hΔ.map_xNeg hC hq hind i (xNeg hB i).2
  have D := degreeOne_lowering (π := toLoop C q) (toLoop_cHalf_one C q) hC hq
  set α : I → ℤ := Pi.single i 1 with hα
  set Q := splitSpan j₁ j₂ (fun γ => weightPart C q (α - γ)) (fun γ => posPart C q γ) (farSet i)
  set F := splitSpan j₁ j₂ (fun γ => weightPart C q (α - γ)) (fun γ => posPart C q γ)
    {γ | 0 ≤ γ}
  set Off := splitSpan j₁ j₂ (fun γ => weightPart C q (-γ)) (fun γ => weightPart C q γ) offSet
  set X := xNeg hB i
  set K := Borel.k C q 1 i
  set P := Δ (xPos hB i r)
  set N := P - (j₁ (xPos hB i r) +
    ∑ s ∈ Finset.range (r + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r - s)))
  set R := Δ X - j₂ X - j₁ X * j₂ K
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : δ ≠ 0 := by
    show (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hα0 : α ≠ 0 := by simp [hα]
  have hxphi : ∀ n, phiPos hB i n ∈ weightPart C q (α - α) := fun n => by
    rw [sub_self]; exact phiPos_mem_weightPart hB i n
  have hxw : X ∈ weightPart C q (-α) := by
    rw [mem_weightPart]
    show toLoop C q (x C q (-1) i 1) ∈ adWeight C (qPow C q) (kImage (toLoop C q)) _
    simpa using map_x_mem_adWeight (toLoop C q) (-1) i 1
  -- a lowering factor and a raising factor against `x ⊗ k`
  have hXK : ∀ γ : I → ℤ, 0 ≤ γ → γ ≠ 0 → ∀ a ∈ weightPart C q (α - γ), ∀ b ∈ posPart C q γ,
      j₁ a * j₂ b * (j₁ X * j₂ K) - j₁ X * j₂ K * (j₁ a * j₂ b) ∈ Off := by
    intro γ h0 h1 a ha b hb
    rw [hΔ.mul_split, hΔ.mul_split]
    have hb' := posPart_le_weightPart γ hb
    refine sub_mem (mul_mem_splitSpan (Γ := offSet) ⟨h0, h1⟩ ?_ ?_)
      (mul_mem_splitSpan (Γ := offSet) ⟨h0, h1⟩ ?_ ?_)
    · have h := mul_mem_weightPart ha hxw
      rwa [show α - γ + -α = -γ by abel] at h
    · have h := mul_mem_weightPart hb' (k_mem_weightPart (C := C) (q := q) 1 i)
      rwa [add_zero] at h
    · have h := mul_mem_weightPart hxw ha
      rwa [show -α + (α - γ) = -γ by abel] at h
    · have h := mul_mem_weightPart (k_mem_weightPart (C := C) (q := q) 1 i) hb'
      rwa [zero_add] at h
  have hPR : P * R - R * P ∈ Off := by
    have hPF : P ∈ F := by
      have hQF : Q ≤ F := splitSpan_le fun γ hγ a ha b hb =>
        mul_mem_splitSpan (show γ ∈ {γ : I → ℤ | 0 ≤ γ} from hγ.1) ha hb
      refine (add_sub_cancel (j₁ (xPos hB i r) + _) P) ▸ add_mem
          (add_mem ?_ (sum_mem fun s _ => ?_))
        (hQF hT)
      · rw [← mul_one (j₁ (xPos hB i r)), ← map_one j₂]
        refine mul_mem_splitSpan (Γ := {γ : I → ℤ | 0 ≤ γ}) (γ := 0) (le_refl (0 : I → ℤ)) ?_
          one_mem_posPart
        rw [sub_zero]
        exact posPart_le_weightPart _ (xPos_mem_posPart hB i r)
      · exact mul_mem_splitSpan (Γ := {γ : I → ℤ | 0 ≤ γ}) (γ := α)
          (Pi.single_nonneg.2 zero_le_one) (hxphi s) (xPos_mem_posPart hB i (r - s))
    refine (splitSpan_le fun γ hγ a ha b hb => ?_ : F ≤ Off.comap
      (LinearMap.mulRight ℂ R - LinearMap.mulLeft ℂ R)) hPF
    show j₁ a * j₂ b * R - R * (j₁ a * j₂ b) ∈ Off
    refine (splitSpan_le fun δ hδ c hc d hd => ?_ : _ ≤ Off.comap
      (LinearMap.mulLeft ℂ (j₁ a * j₂ b) - LinearMap.mulRight ℂ (j₁ a * j₂ b))) hX
    obtain ⟨p, hp, rfl⟩ := hd
    show j₁ a * j₂ b * (j₁ c * j₂ (p * K)) - j₁ c * j₂ (p * K) * (j₁ a * j₂ b) ∈ Off
    rw [hΔ.mul_split, hΔ.mul_split]
    have hoff : γ + δ ∈ offSet := by
      refine ⟨add_nonneg hγ hδ.1, fun h => hδ.2 (funext fun x => ?_)⟩
      have := congrFun h x
      have : 0 ≤ γ x := hγ x
      have := hδ.1 x
      simp only [Pi.add_apply, Pi.zero_apply] at *
      omega
    have hcw : c ∈ weightPart C q (-α - δ) := adIntegrable_le _ (D.part_le _ hc)
    have hpw : p * K ∈ weightPart C q δ := by
      have h := mul_mem_weightPart (posPart_le_weightPart δ hp)
        (k_mem_weightPart (C := C) (q := q) 1 i)
      rwa [add_zero] at h
    have hbw := posPart_le_weightPart γ hb
    refine sub_mem (mul_mem_splitSpan hoff ?_ (mul_mem_weightPart hbw hpw))
      (mul_mem_splitSpan hoff ?_ (add_comm δ γ ▸ mul_mem_weightPart hpw hbw))
    · have h := mul_mem_weightPart ha hcw
      rwa [show α - γ + (-α - δ) = -(γ + δ) by abel] at h
    · have h := mul_mem_weightPart hcw ha
      rwa [show -α - δ + (α - γ) = -(γ + δ) by abel] at h
  have hNX : N * j₂ X - j₂ X * N ∈ Off := by
    refine (splitSpan_le fun γ hγ a ha b hb => ?_ : Q ≤ Off.comap
      (LinearMap.mulRight ℂ (j₂ X) - LinearMap.mulLeft ℂ (j₂ X))) hT
    show j₁ a * j₂ b * j₂ X - j₂ X * (j₁ a * j₂ b) ∈ Off
    rw [mul_assoc, ← mul_assoc (j₂ X), ← (hΔ.commute a X).eq, mul_assoc, ← map_mul, ← map_mul,
      ← mul_sub, ← map_sub]
    obtain ⟨hw, h0⟩ := commutator_xNeg_posPart hB i hb
    rcases eq_or_ne (γ i) 0 with hi | hi
    · rw [h0 hi, map_zero, mul_zero]
      exact zero_mem _
    · refine mul_mem_splitSpan (Γ := offSet) (γ := γ - α) ⟨fun x => ?_, sub_ne_zero.2 hγ.2.2⟩ ?_ hw
      · have := hγ.1 x
        have := hγ.1 i
        rcases eq_or_ne x i with rfl | hx <;> simp_all; omega
      · rwa [neg_sub]
  have hNK : N * (j₁ X * j₂ K) - j₁ X * j₂ K * N ∈ Off :=
    (splitSpan_le fun γ hγ a ha b hb => hXK γ hγ.1 hγ.2.1 a ha b hb : Q ≤ Off.comap
      (LinearMap.mulRight ℂ (j₁ X * j₂ K) - LinearMap.mulLeft ℂ (j₁ X * j₂ K))) hT
  set M₂ := ∑ s ∈ Finset.range (r + 1), j₁ (phiPos hB i s) * j₂ (xPos hB i (r - s))
  have hM2K : M₂ * (j₁ X * j₂ K) - j₁ X * j₂ K * M₂ ∈ Off := by
    simp only [M₂, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun s _ => hXK α (Pi.single_nonneg.2 zero_le_one) hα0 _ (hxphi s) _
      (xPos_mem_posPart hB i (r - s))
  have hxK : j₁ (xPos hB i r) * (j₁ X * j₂ K) - j₁ X * j₂ K * j₁ (xPos hB i r) =
      δ⁻¹ • (j₁ (phiPos hB i (r + 1)) * j₂ (phiPos hB i 0)) := by
    rw [mul_assoc _ (j₂ K), ← (hΔ.commute _ K).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      ← sub_mul, ← map_sub, xPos_commutator_xNeg, map_smul, smul_mul_assoc, phiPos_zero]
  have hxX : j₁ (xPos hB i r) * j₂ X - j₂ X * j₁ (xPos hB i r) = 0 :=
    sub_eq_zero.2 (hΔ.commute _ X).eq
  have hM2X : M₂ * j₂ X - j₂ X * M₂ = δ⁻¹ • ∑ s ∈ Finset.range (r + 1),
      j₁ (phiPos hB i s) * j₂ (phiPos hB i (r + 1 - s)) := by
    simp only [M₂, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_assoc, ← mul_assoc (j₂ X), ← (hΔ.commute _ X).eq, mul_assoc, ← map_mul, ← map_mul,
      ← mul_sub, ← map_sub, xPos_commutator_xNeg, map_smul, mul_smul_comm,
      show r - s + 1 = r + 1 - s by have := Finset.mem_range.1 hs; omega]
  have key : δ⁻¹ • (Δ (phiPos hB i (r + 1)) -
      ∑ s ∈ Finset.range (r + 1 + 1), j₁ (phiPos hB i s) * j₂ (phiPos hB i (r + 1 - s))) =
      (P * R - R * P) + (N * j₂ X - j₂ X * N) + (N * (j₁ X * j₂ K) - j₁ X * j₂ K * N) +
        (M₂ * (j₁ X * j₂ K) - j₁ X * j₂ K * M₂) := by
    rw [smul_sub, ← map_smul, ← xPos_commutator_xNeg, map_sub, map_mul, map_mul,
      Finset.sum_range_succ, smul_add, ← hM2X, Nat.sub_self, ← hxK]
    simp only [R, N, mul_sub, sub_mul, add_mul, mul_add]
    linear_combination (norm := abel) hxX
  rw [← smul_inv_smul₀ hδ (Δ (phiPos hB i (r + 1)) - _), key]
  exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem hPR hNX) hNK) hM2K)

end IsComulTriple

end QuantumGroup.QuantumAffine.CategoryO
