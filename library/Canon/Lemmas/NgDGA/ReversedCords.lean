/-
The differential algebra of a braid with the words read backwards.
-/
import Canon.Lemmas.KnotContact.SliceGauge
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Coefficients
import Canon.Lemmas.NgDGA.Backwards
import Canon.Lemmas.NgDGA.GeneratorCount

/-!
# The knot differential algebra read backwards

When the words of its differential are read backwards, the differential algebra of a braid becomes
that of the same braid with the cords reversed.  Only the units change: the framed algebra of a knot
with the variables `λ`, `μ`, `U` becomes that with `U / λ`, `U / μ` and `U`.

* `Supplements.isStableTameIsomorphic_backwards_differentialGen`
-/

noncomputable section

namespace Supplements

open KnotContact Matrix NgDGA
open FurtherTheorems.ConormalAugmentation (isSemifree_differentialGen)

variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}

/-- The cord that runs from the end of a cord to its beginning. -/
def reversePair (p : OffDiag ι) : OffDiag ι := ⟨p.1.swap, p.2.symm⟩

/-- The words of cords are read backwards, each cord being run in the other direction. -/
def reverseCords (θ : R →+* S) : CordAlg R ι →ₛₗ[θ] CordAlg S ι :=
  (rename S reversePair).toLinearMap ∘ₛₗ backwards θ

variable {θ : R →+* S}

/-- A single cord is run in the other direction. -/
@[simp]
theorem reverseCords_ι (p : OffDiag ι) :
    reverseCords θ (FreeAlgebra.ι R p) = FreeAlgebra.ι S (reversePair p) := by
  simp [reverseCords]

/-- The empty word. -/
@[simp]
theorem reverseCords_one : reverseCords θ (1 : CordAlg R ι) = 1 := by
  simp [reverseCords]

/-- Products are taken in the other order. -/
@[simp]
theorem reverseCords_mul (p q : CordAlg R ι) :
    reverseCords θ (p * q) = reverseCords θ q * reverseCords θ p := by
  simp [reverseCords]

/-- A scalar is changed by `θ`. -/
@[simp]
theorem reverseCords_algebraMap (r : R) :
    reverseCords θ (algebraMap R (CordAlg R ι) r) = algebraMap S _ (θ r) := by
  simp [reverseCords]

/-- Running a cord in the other direction twice. -/
@[simp]
theorem reversePair_reversePair (p : OffDiag ι) : reversePair (reversePair p) = p := rfl

/-- The twist of the reversed cords. -/
def reverseTwist (θ : R →+* S) (t : Twist R ι) : Twist S ι where
  φ := FreeAlgebra.lift S fun p => reverseCords θ (t.φ (FreeAlgebra.ι R (reversePair p)))
  L := (t.R'.map (reverseCords θ))ᵀ
  R' := (t.L.map (reverseCords θ))ᵀ

/-- The endomorphism of the twist of the reversed cords. -/
theorem reverseTwist_φ (t : Twist R ι) (x : CordAlg R ι) :
    (reverseTwist θ t).φ (reverseCords θ x) = reverseCords θ (t.φ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [reverseTwist]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Reversing the cords in a matrix after the endomorphism of a twist. -/
theorem map_reverseTwist_φ (t : Twist R ι) (M : Matrix ι ι (CordAlg R ι)) :
    ((M.map t.φ).map (reverseCords θ))ᵀ = ((M.map (reverseCords θ))ᵀ).map (reverseTwist θ t).φ := by
  ext i j
  simp [reverseTwist_φ]

section

variable [DecidableEq ι]

/-- Reversing the cords in the identity twist. -/
theorem reverseTwist_one : reverseTwist θ (1 : Twist R ι) = 1 := by
  refine Twist.ext ?_ ?_ ?_
  · ext p
    simp [reverseTwist]
  · ext i j
    by_cases h : i = j <;> simp [reverseTwist, h]
  · ext i j
    by_cases h : i = j <;> simp [reverseTwist, h]

/-- For the reversed cords a scaling becomes its inverse. -/
theorem reverseTwist_scaleTwist (v : ι → Rˣ) :
    reverseTwist θ (scaleTwist v) = scaleTwist fun i => (Units.map θ (v i))⁻¹ := by
  refine Twist.ext ?_ ?_ ?_
  · ext p
    simp [reverseTwist, scaleTwist, reversePair, mul_comm]
  · ext i j
    by_cases h : i = j <;> simp [reverseTwist, scaleTwist, h]
  · ext i j
    by_cases h : i = j <;> simp [reverseTwist, scaleTwist, h]

/-- The twist of a crossing is the same for the reversed cords. -/
theorem reverseTwist_swapTwist {p q : ι} (hpq : p ≠ q) :
    reverseTwist θ (swapTwist R hpq) = swapTwist S hpq := by
  have hL (x : OffDiag ι) : ((swapMat p q (FreeAlgebra.ι R x)).map (reverseCords θ))ᵀ =
      swapMat p q (FreeAlgebra.ι S (reversePair x)) := by
    ext i j
    have h : i = Equiv.swap p q j ↔ j = Equiv.swap p q i := by
      rw [← Equiv.swap_apply_eq_iff, eq_comm]
    simp [swapMat, apply_ite (reverseCords θ), h, and_comm]
  refine Twist.ext ?_ (hL _) (hL _)
  ext x
  obtain ⟨⟨i, j⟩, hij⟩ := x
  simp only [Function.comp_apply, reverseTwist, swapTwist, FreeAlgebra.lift_ι_apply, swapVal,
    reversePair, Prod.swap_prod_mk]
  by_cases hip : i = p
  · subst hip
    by_cases hjq : j = q
    · subst hjq
      simp [reversePair]
    · simp [reversePair, hjq, hpq, Ne.symm hij]
  · by_cases hjp : j = p
    · subst hjp
      by_cases hiq : i = q
      · subst hiq
        simp [reversePair]
      · simp [reversePair, hiq, hpq, hip]
    · simp [reversePair, hip, hjp]

variable [Fintype ι]

omit [DecidableEq ι] in
/-- Reversing the cords in a product of matrices. -/
theorem map_reverseCords_mul (M N : Matrix ι ι (CordAlg R ι)) :
    ((M * N).map (reverseCords θ))ᵀ = (N.map (reverseCords θ))ᵀ * (M.map (reverseCords θ))ᵀ := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq ι] in
/-- Reversing the cords in a composite. -/
theorem reverseTwist_mul (g h : Twist R ι) :
    reverseTwist θ (g * h) = reverseTwist θ g * reverseTwist θ h := by
  refine Twist.ext ?_ ?_ ?_
  · ext p
    simp only [Function.comp_apply, Twist.mul_φ, AlgHom.comp_apply]
    rw [← reversePair_reversePair p, ← reverseCords_ι (θ := θ), reverseTwist_φ, reverseTwist_φ,
      reverseTwist_φ]
    rfl
  · rw [Twist.mul_L]
    change (((g * h).R').map _)ᵀ = _
    rw [Twist.mul_R', map_reverseCords_mul, map_reverseTwist_φ]
    rfl
  · rw [Twist.mul_R']
    change (((g * h).L).map _)ᵀ = _
    rw [Twist.mul_L, map_reverseCords_mul, map_reverseTwist_φ]
    rfl

/-- The twist of a braid is the same for the reversed cords. -/
theorem reverseTwist_braidTwist {n : ℕ} (β : Braid.BraidGroup n) :
    reverseTwist θ (braidTwist R n β : Twist R (Fin n)) = braidTwist S n β := by
  induction β using braid_induction with
  | h1 => simp [reverseTwist_one]
  | hmul a b ha hb => rw [map_mul, map_mul, Units.val_mul, Units.val_mul, reverseTwist_mul, ha, hb]
  | hσ i => rw [braidTwist_σ, braidTwist_σ, reverseTwist_swapTwist]
  | hσ' i => rw [braidTwist_σ_inv, braidTwist_σ_inv, reverseTwist_swapTwist]

/-- The generators of the reversed cords: `c i j` and `d j i` change places, and so do `e i j` and
`f j i`. -/
def reverseGen (ι : Type*) : Gen ι ≃ Gen ι where
  toFun
    | .a p => .a (reversePair p)
    | .b p => .b (reversePair p)
    | .c i j => .d j i
    | .d i j => .c j i
    | .e i j => .f j i
    | .f i j => .e j i
  invFun
    | .a p => .a (reversePair p)
    | .b p => .b (reversePair p)
    | .c i j => .d j i
    | .d i j => .c j i
    | .e i j => .f j i
    | .f i j => .e j i
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

/-- The factors of the generators: `k₁` for `d` and `f`, `k₂` for `c` and `e`. -/
def reverseScale (k₁ k₂ : Sˣ) : Gen ι → Sˣ
  | .a _ | .b _ => 1
  | .c _ _ | .e _ _ => k₂
  | .d _ _ | .f _ _ => k₁

/-- **The algebra of a twist with the words read backwards** is that of the twist of the reversed
cords. -/
theorem isStableTameIsomorphic_backwards_dGen {w : Weight R ι} {w' : Weight S ι} {t : Twist R ι}
    {t' : Twist S ι} (k₁ k₂ : Sˣ) (hα : ∀ i j, i ≠ j → θ (w.α j i) = k₂ * w'.β i j)
    (hδ : θ w.δ = k₂ * w'.γ) (hβ : ∀ i j, i ≠ j → θ (w.β j i) = k₁ * w'.α i j)
    (hγ : θ w.γ = k₁ * w'.δ) (hφ : t'.φ = (reverseTwist θ t).φ)
    (hL : (k₂ : S) • t'.L = (k₁ : S) • (reverseTwist θ t).L)
    (hR : (k₁ : S) • t'.R' = (k₂ : S) • (reverseTwist θ t).R') :
    IsStableTameIsomorphic Gen.deg (fun g => backwards θ (t.dGen w g)) Gen.deg (t'.dGen w') := by
  refine isStableTameIsomorphic_of_scale (reverseGen ι) (fun g => by cases g <;> rfl)
    (reverseScale k₁ k₂) fun g => ?_
  set F := FreeAlgebra.lift S fun g : Gen ι =>
    (reverseScale k₁ k₂ (reverseGen ι g) : S) • FreeAlgebra.ι S (reverseGen ι g) with hF
  let Ψ : Alg R ι →ₛₗ[θ] Alg S ι := F.toLinearMap ∘ₛₗ backwards θ
  have hΨ (g : Gen ι) : Ψ (FreeAlgebra.ι R g) =
      (reverseScale k₁ k₂ (reverseGen ι g) : S) • FreeAlgebra.ι S (reverseGen ι g) := by
    simp [Ψ, F]
  have hs (r : R) : Ψ (algebraMap R _ r) = algebraMap S _ (θ r) := by simp [Ψ]
  have hincl (x : CordAlg R ι) : Ψ (incl x) = incl (reverseCords θ x) := by
    induction x using FreeAlgebra.induction with
    | grade0 r => simp [hs]
    | grade1 p => simp [hΨ, reverseScale, reverseGen]
    | mul a b ha hb =>
      simp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at ha hb ⊢
      simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hmul (M N : Matrix ι ι (Alg R ι)) :
      ((M * N).map Ψ)ᵀ = (N.map Ψ)ᵀ * (M.map Ψ)ᵀ := by
    ext i j
    simp [Ψ, Matrix.mul_apply]
  have hM (M : Matrix ι ι (CordAlg R ι)) :
      ((M.map incl).map Ψ)ᵀ = ((M.map (reverseCords θ))ᵀ).map incl := by
    ext i j
    simp [hincl]
  have hW (k : Sˣ) {α : ι → ι → R} {δ : R} {α' : ι → ι → S} {δ' : S}
      (hα : ∀ i j, i ≠ j → θ (α j i) = k * α' i j) (hδ : θ δ = k * δ') {v : OffDiag ι → Alg R ι}
      {v' : OffDiag ι → Alg S ι} (hv : ∀ p, Ψ (v p) = v' (reversePair p)) :
      ((weighted α δ v).map Ψ)ᵀ = (k : S) • weighted α' δ' v' := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [hs, hδ, Algebra.smul_def]
    · simp [weighted_ne _ _ _ h, weighted_ne _ _ _ (Ne.symm h), map_smulₛₗ, hα i j h, hv, smul_smul,
        reversePair]
  have hA : (w.gA.map Ψ)ᵀ = (k₂ : S) • w'.gH := by
    rw [Weight.gA, Weight.gH, Weight.mA, Weight.mH, weighted_map, weighted_map]
    exact hW k₂ hα hδ fun p => by simp [hΨ, reverseScale, reverseGen]
  have hH : (w.gH.map Ψ)ᵀ = (k₁ : S) • w'.gA := by
    rw [Weight.gA, Weight.gH, Weight.mA, Weight.mH, weighted_map, weighted_map]
    exact hW k₁ hβ hγ fun p => by simp [hΨ, reverseScale, reverseGen]
  have hB : (w.gB.map Ψ)ᵀ = (k₂ : S) • w'.gBH :=
    hW k₂ hα (by simp) fun p => by simp [hΨ, reverseScale, reverseGen]
  have hBH : (w.gBH.map Ψ)ᵀ = (k₁ : S) • w'.gB :=
    hW k₁ hβ (by simp) fun p => by simp [hΨ, reverseScale, reverseGen]
  have hC : (gC.map Ψ)ᵀ = (k₁ : S) • gD := by
    ext i j
    simp [gC, gD, hΨ, reverseGen, reverseScale]
  have hD : (gD.map Ψ)ᵀ = (k₂ : S) • gC := by
    ext i j
    simp [gC, gD, hΨ, reverseGen, reverseScale]
  have hL' : ((t.L.map incl).map Ψ)ᵀ = (reverseTwist θ t).R'.map incl := hM t.L
  have hR' : ((t.R'.map incl).map Ψ)ᵀ = (reverseTwist θ t).L.map incl := hM t.R'
  have hsmul (k : S) (M : Matrix ι ι (CordAlg S ι)) : (k • M).map incl = k • M.map incl := by
    ext i j
    simp
  have eL := congrArg (fun M : Matrix ι ι (CordAlg S ι) => M.map incl) hL
  have eR := congrArg (fun M : Matrix ι ι (CordAlg S ι) => M.map incl) hR
  simp only [hsmul] at eL eR
  cases g with
  | a p => simp [Twist.dGen, reverseGen]
  | b p =>
    change Ψ (incl _) = (1 : S) • incl _
    rw [hincl, map_sub, reverseCords_ι, one_smul, hφ, ← reverseTwist_φ, reverseCords_ι]
  | c i j =>
    change (((w.gH - t.L.map incl * w.gA).map Ψ)ᵀ) j i =
      ((k₁ : S) • (w'.gA - w'.gH * t'.R'.map incl)) j i
    rw [Matrix.map_sub _ (map_sub _), Matrix.transpose_sub, hmul, hH, hA, hL', smul_sub,
      ← Matrix.mul_smul, eR, Matrix.smul_mul, Matrix.mul_smul]
  | d i j =>
    change (((w.gA - w.gH * t.R'.map incl).map Ψ)ᵀ) j i =
      ((k₂ : S) • (w'.gH - t'.L.map incl * w'.gA)) j i
    rw [Matrix.map_sub _ (map_sub _), Matrix.transpose_sub, hmul, hH, hA, hR', smul_sub,
      ← Matrix.smul_mul, eL, Matrix.smul_mul, Matrix.mul_smul]
  | e i j =>
    change (((w.gBH - gC - t.L.map incl * gD).map Ψ)ᵀ) j i =
      ((k₁ : S) • (w'.gB - gD - gC * t'.R'.map incl) : Matrix ι ι (Alg S ι)) j i
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.transpose_sub,
      Matrix.transpose_sub, hmul, hBH, hC, hD, hL', smul_sub, smul_sub, ← Matrix.mul_smul, eR,
      Matrix.smul_mul, Matrix.mul_smul]
  | f i j =>
    change (((w.gB - gD - gC * t.R'.map incl).map Ψ)ᵀ) j i =
      ((k₂ : S) • (w'.gBH - gC - t'.L.map incl * gD) : Matrix ι ι (Alg S ι)) j i
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.transpose_sub,
      Matrix.transpose_sub, hmul, hB, hC, hD, hR', smul_sub, smul_sub, ← Matrix.smul_mul, eL,
      Matrix.smul_mul, Matrix.mul_smul]

/-- **The algebra of a braid with the words read backwards** is that of the same braid with other
scalars. -/
theorem isStableTameIsomorphic_backwards_braidGen {n : ℕ} (β : Braid.BraidGroup n)
    {x y x' y' : Rˣ} {a b a' b' : Sˣ} (k₁ k₂ : Sˣ) (hx : Units.map θ x = k₂ * b')
    (hy : Units.map θ y = k₂ * a') (hx' : Units.map θ x' = k₁ * b) (hy' : Units.map θ y' = k₁ * a)
    (v : Fin n → Rˣ) :
    IsStableTameIsomorphic Gen.deg (fun g => backwards θ (braidGen x y x' y' β v g)) Gen.deg
      (braidGen a b a' b' β fun i => k₁ * k₂⁻¹ * (Units.map θ (v i))⁻¹) := by
  have h {u : Rˣ} {u' : Sˣ} (h : Units.map θ u = u') : θ (u : R) = u' := by rw [← h]; rfl
  have hlt {i j : Fin n} (hij : i ≠ j) : ¬ j < i ↔ i < j := by omega
  refine isStableTameIsomorphic_backwards_dGen k₁ k₂ (fun i j hij => ?_) ?_ (fun i j hij => ?_) ?_
    ?_ ?_ ?_
  · by_cases hji : j < i <;> simp [braidWeight, hji, h hx, h hy, ← hlt hij]
  · simp [braidWeight, h hx, h hy, mul_add, add_comm]
  · by_cases hji : j < i <;> simp [braidWeight, hji, h hx', h hy', ← hlt hij]
  · simp [braidWeight, h hx', h hy', mul_add, add_comm]
  · rw [reverseTwist_mul, reverseTwist_braidTwist, reverseTwist_scaleTwist, Twist.mul_φ,
      Twist.mul_φ]
    congr 1
    ext p
    simp only [scaleTwist, Function.comp_apply, FreeAlgebra.lift_ι_apply, ← div_eq_mul_inv,
      div_div_div_cancel_left, inv_div_inv]
  · rw [reverseTwist_mul, reverseTwist_braidTwist, reverseTwist_scaleTwist, Twist.mul_L,
      Twist.mul_L, ← Matrix.smul_mul, ← Matrix.smul_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [scaleTwist, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
        AlgHom.commutes, Algebra.smul_def, ← map_mul, ← Units.val_mul]
      rw [mul_comm k₁, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    · simp [scaleTwist, hij]
  · rw [reverseTwist_mul, reverseTwist_braidTwist, reverseTwist_scaleTwist, Twist.mul_R',
      Twist.mul_R', ← Matrix.mul_smul, ← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [scaleTwist, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
        AlgHom.commutes, Algebra.smul_def, ← map_mul, ← Units.val_mul]
      rw [mul_inv, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel_left]
    · simp [scaleTwist, hij]

end

/-- The unit on the first strand for the variables `U / λ` and `U / μ`. -/
private theorem pow_mul_inv_longitudeUnit {lam μ U lam' μ' : Sˣ} (hlam : lam * lam' = U)
    (hμ : μ * μ' = U) {m : ℕ} {e : ℤ} (he : Even (e - (m + 1 : ℕ) + 1)) :
    U ^ (m + 1) * (longitudeUnit lam μ U 1 (m + 1) e)⁻¹ = longitudeUnit lam' μ' U 1 (m + 1) e := by
  obtain ⟨k, hk⟩ := he
  rw [← two_mul] at hk
  obtain rfl : lam' = lam⁻¹ * U := by rw [← hlam, inv_mul_cancel_left]
  obtain rfl : μ' = μ⁻¹ * U := by rw [← hμ, inv_mul_cancel_left]
  have h : U ^ (m + 1) * U ^ k = U * U ^ e * U ^ (-k) := by
    rw [← zpow_natCast, ← zpow_add, ← zpow_one_add, ← zpow_add]
    congr 1
    push_cast at hk ⊢
    omega
  rw [longitudeUnit, longitudeUnit, hk, Int.mul_ediv_cancel_left _ two_ne_zero, inv_one, mul_one,
    mul_zpow, inv_zpow]
  calc _ = lam⁻¹ * (μ ^ e)⁻¹ * (U ^ (m + 1) * U ^ k) := by
        rw [mul_inv, mul_inv, zpow_neg, inv_inv]
        ac_rfl
    _ = _ := by rw [h, ← mul_assoc (lam⁻¹ * (μ ^ e)⁻¹), mul_mul_mul_comm]

/-- **The framed knot algebra with the words read backwards** is stable tame isomorphic to that with
the variables `U / λ`, `U / μ` and `U`. -/
theorem isStableTameIsomorphic_backwards_differentialGen {n : ℕ} {θ : R →+* S} {lam μ U : Rˣ}
    {lam' μ' U' : Sˣ} (hlam : Units.map θ lam * lam' = U') (hμ : Units.map θ μ * μ' = U')
    (hU : Units.map θ U = U') {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) :
    IsStableTameIsomorphic Generator.degree
      (fun g => backwards θ (differentialGen n lam μ U 1 w g)) Generator.degree
      (differentialGen n lam' μ' U' 1 w) := by
  obtain ⟨hn, hw⟩ := hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  set β := Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) with hβ
  have : Finite (Generator (Fin (m + 1))) := Finite.of_equiv _ (genEquiv _)
  have h1 := isStableTameIsomorphic_backwards θ
    (chainEquiv_differentialGen (m + 1) lam μ U 1 w).stableEquiv.isStableTameIsomorphic
    (fun g => by cases g <;> simp [Gen.deg]) (fun g => Twist.dGen_mem_homog g)
    (fun g hg => by cases g <;> simp_all [Gen.deg, knotGen, braidGen, Twist.dGen])
    Generator.degree_le_two (isSemifree_differentialGen lam μ U 1 w).mem_homog
    (isSemifree_differentialGen lam μ U 1 w).eq_zero
  have hneg (u : Rˣ) : Units.map (θ : R →* S) (-u) = -Units.map (θ : R →* S) u :=
    Units.ext (by simp)
  have h2 := isStableTameIsomorphic_backwards_braidGen (θ := θ) β (x := 1) (y := -(1 * μ))
    (x' := U) (y' := -μ) (a := 1) (b := -(1 * μ')) (a' := U') (b' := -μ') (-Units.map θ μ) (-μ'⁻¹)
    (by simp) (by rw [hneg, one_mul, neg_mul, ← hμ, mul_comm _ μ', inv_mul_cancel_left])
    (by simp [hμ, hU]) (by rw [hneg, mul_one]) (longitudeDiagonal (m + 1) lam μ U 1 w)
  have h3 := chainEquiv_differentialGen (m + 1) lam' μ' U' 1 w
  refine isStableTameIsomorphic_trans (isStableTameIsomorphic_symm h1)
    (isStableTameIsomorphic_trans h2 (ChainEquiv.trans
      (chainEquiv_braidGen_prod hw ?_) h3).stableEquiv.isStableTameIsomorphic)
  rw [prod_firstScale, ← pow_mul_inv_longitudeUnit hlam hμ (even_exponentSum_sub β hw),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, ← map_prod]
  congr 1
  · rw [neg_mul, inv_neg, mul_neg, neg_neg, inv_inv, hμ]
  · rw [show ∏ i, longitudeDiagonal (m + 1) lam μ U 1 w i = longitudeUnit lam μ U 1 (m + 1)
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (m + 1) β)) from prod_firstScale _]
    simp [longitudeUnit, hU]

end Supplements
