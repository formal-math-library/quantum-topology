/-
The crossing of two bundles, between intertwiners, is the braiding of their sources.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.BlockOperator
import Canon.Lemmas.QuantumInvariant.TypeACabling.PairMatrix
import Canon.Lemmas.QuantumInvariant.TorusKnot.FullTwist
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.LowestWeight

/-!
# The crossing of two bundles between intertwiners

Let `ρ'` be a sum of highest weight modules and `A`, `A'` intertwiners from two of its blocks to
the `a`-th and the `b`-th tensor power of `ρ`.  Carrying the first bundle past the second after
`A ⊗ A'` is the braiding of `ρ'` followed by `A' ⊗ A`
(`QuantumInvariant.bundleCross_mul_pairMat`).  Both sides intertwine, and they agree on `z ⊗ y`
when `z` is killed by every `F_i`; as the block of `z` is irreducible they agree.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix σ σ K}

omit [DecidableEq σ] in
/-- The Kronecker product of matrices on a product of vectors. -/
theorem kronecker_mulVec_prod (P Q : Matrix σ σ K) (x y : σ → K) :
    (P ⊗ₖ Q).mulVec (fun p => x p.1 * y p.2) = fun p => P.mulVec x p.1 * Q.mulVec y p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- An intertwiner of two bundles intertwines the coproduct. -/
theorem slot_mul_pairMat {M a b : ℕ} (hM : M = a + b) (φ₁ : Fin a → Fin M) (φ₂ : Fin b → Fin M)
    (h₁ : ∀ i, (φ₁ i).val = i.val) (h₂ : ∀ i, (φ₂ i).val = a + i.val)
    {A : Matrix (Fin a → ι) σ K} {A' : Matrix (Fin b → ι) σ K}
    (hA : ∀ u, tensorPowRep C s ρ a u * A = A * ρ' u)
    (hA' : ∀ u, tensorPowRep C s ρ b u * A' = A' * ρ' u) :
    (∀ i, slotE C s ρ i M * pairMat φ₁ φ₂ A A' = pairMat φ₁ φ₂ A A' * tensorE C s ρ' i) ∧
    (∀ i, slotF C s ρ i M * pairMat φ₁ φ₂ A A' = pairMat φ₁ φ₂ A A' * tensorF C s ρ' i) ∧
    ∀ γ, (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)) :
        Matrix (Fin M → ι) (Fin M → ι) K) * pairMat φ₁ φ₂ A A' =
      pairMat φ₁ φ₂ A A' * tensorK C s ρ' γ := by
  subst hM
  obtain rfl : φ₁ = Fin.castAdd b := funext fun i => Fin.ext (h₁ i)
  obtain rfl : φ₂ = Fin.natAdd a := funext fun i => Fin.ext (h₂ i)
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_⟩
  · rw [mul_pairMat_eq (fun f f' g g' => slotE_append C s ρ i f g f' g'), tensorE, Matrix.mul_add, pairMat_mul_kronecker,
      pairMat_mul_kronecker, ← tensorPowRep_E, ← tensorPowRep_E, ← tensorPowRep_K, hA, hA, hA',
      Matrix.one_mul, Matrix.mul_one]
  · rw [mul_pairMat_eq (fun f f' g g' => slotF_append C s ρ i f g f' g'), tensorF, Matrix.mul_add, pairMat_mul_kronecker,
      pairMat_mul_kronecker, ← tensorPowRep_F, ← tensorPowRep_F, ← tensorPowRep_K, hA, hA', hA',
      Matrix.one_mul, Matrix.mul_one]
  · have h : ∀ f f' g g', powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))
        (Fin.append f f') (Fin.append g g') =
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)) :
          Matrix (Fin a → ι) (Fin a → ι) K) f g *
          (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)) :
            Matrix (Fin b → ι) (Fin b → ι) K) f' g' + (0 : Matrix (Fin a → ι) (Fin a → ι) K) f g *
          (0 : Matrix (Fin b → ι) (Fin b → ι) K) f' g' := fun f f' g g' => by
      rw [powOp_append]
      simp
    rw [mul_pairMat_eq h, tensorK, pairMat_mul_kronecker, ← tensorPowRep_K, ← tensorPowRep_K, hA,
      hA', Matrix.zero_mul, Matrix.zero_mul]
    simp [pairMat, Matrix.ext_iff.symm]

/-- The vectors that an intertwiner of the coproduct kills tensored with everything form a
submodule. -/
theorem mulVec_prod_eq_zero_of_intertwiner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {D : Matrix κ (σ × σ) K} {TE TF : I → Matrix κ κ K} {TK : (I →₀ ℤ) → Matrix κ κ K}
    (hE : ∀ i, TE i * D = D * tensorE C s ρ' i) (hF : ∀ i, TF i * D = D * tensorF C s ρ' i)
    (hK : ∀ γ, TK γ * D = D * tensorK C s ρ' γ) (u : Uq K (s ^ C.index) (RootDatum.rootLattice C))
    {x : σ → K} (hx : ∀ y : σ → K, D.mulVec (fun p => x p.1 * y p.2) = 0) (y : σ → K) :
    D.mulVec (fun p => (ρ' u).mulVec x p.1 * y p.2) = 0 := by
  have hKx : ∀ γ (x : σ → K), (∀ y : σ → K, D.mulVec (fun p => x p.1 * y p.2) = 0) →
      ∀ y : σ → K, D.mulVec (fun p => (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
        γ)).mulVec x p.1 * y p.2) = 0 := by
    intro γ x hx y
    obtain ⟨y', rfl⟩ : ∃ y', y = (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)).mulVec y' :=
      ⟨(ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-γ))).mulVec y, by
        rw [Matrix.mulVec_mulVec, ← map_mul, Uq.K_mul_K_neg, map_one, Matrix.one_mulVec]⟩
    rw [← kronecker_mulVec_prod, Matrix.mulVec_mulVec]
    show (D * tensorK C s ρ' γ).mulVec _ = 0
    rw [← hK, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  refine Uq.induction_on (P := fun u => ∀ (x : σ → K),
    (∀ y : σ → K, D.mulVec (fun p => x p.1 * y p.2) = 0) →
      ∀ y : σ → K, D.mulVec (fun p => (ρ' u).mulVec x p.1 * y p.2) = 0) u ?_ ?_ ?_ hKx ?_ ?_ x hx y
  · intro r x hx y
    have : (fun p : σ × σ => (ρ' (algebraMap K _ r)).mulVec x p.1 * y p.2) =
        r • fun p => x p.1 * y p.2 := by
      funext p
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [mul_assoc]
    rw [this, Matrix.mulVec_smul, hx, smul_zero]
  · intro i x hx y
    have h := congrArg (fun Z : Matrix κ (σ × σ) K => Z.mulVec fun p => x p.1 * y p.2) (hE i)
    simp only [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, tensorE, Matrix.add_mulVec,
      Matrix.mulVec_add, kronecker_mulVec_prod, Matrix.one_mulVec] at h
    rwa [hKx _ x hx, add_zero, eq_comm] at h
  · intro i x hx y
    obtain ⟨y', rfl⟩ : ∃ y', y = (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
        (-Finsupp.single i 1))).mulVec y' :=
      ⟨(ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))).mulVec y, by
        rw [Matrix.mulVec_mulVec, ← map_mul, Uq.K_neg_mul_K, map_one, Matrix.one_mulVec]⟩
    have h := congrArg (fun Z : Matrix κ (σ × σ) K => Z.mulVec fun p => x p.1 * y' p.2) (hF i)
    simp only [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, tensorF, Matrix.add_mulVec,
      Matrix.mulVec_add, kronecker_mulVec_prod, Matrix.one_mulVec] at h
    rwa [add_zero, eq_comm] at h
  · intro u v hu hv x hx y
    have : (fun p : σ × σ => (ρ' (u + v)).mulVec x p.1 * y p.2) =
        (fun p : σ × σ => (ρ' u).mulVec x p.1 * y p.2) +
          fun p => (ρ' v).mulVec x p.1 * y p.2 := by
      funext p
      simp [map_add, Matrix.add_mulVec, add_mul]
    rw [this, Matrix.mulVec_add, hu x hx y, hv x hx y, add_zero]
  · intro u v hu hv x hx y
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact hu _ (hv x hx) y

/-- The operator of a bundle crossing commutes with the quantum group. -/
theorem isIntertwiner_bundleCross {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det)
    (hbr : IsBraiding C s ρ c)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c) (a b : ℕ) :
    IsIntertwiner C s ρ (a + b) (bundleCross c a b) := by
  have h := braidOp_blockProd c hc hybe (o := 0) (id : Fin (a + b) → Fin (a + b))
    fun i => (Nat.zero_add _).symm
  rw [embedOp_id] at h
  obtain ⟨w, hw⟩ := exists_wordOp_eq_braidOp c hc hybe
    (ArtinFamily.blockProd (ArtinFamily.shift 0 (Braid.BraidGroup.σNat (a + b))) b a)
  rw [← h, hw]
  exact isIntertwiner_wordOp hbr.1 hbr.2.1 hbr.2.2.1 w

/-- Carrying a bundle past another sends `z ⊗ y` to `Λ y ⊗ z` when `z` is killed by every `F_i`. -/
theorem bundleCross_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
    (hbr : IsBraiding C s ρ c) {a b : ℕ} {κ ν : I → ℤ} {z : (Fin a → ι) → K}
    (hz : IsWeightVector C s (tensorPowRep C s ρ a) κ z)
    (hzF : ∀ i, (slotF C s ρ i a).mulVec z = 0) {y : (Fin b → ι) → K}
    (hy : IsWeightVector C s (tensorPowRep C s ρ b) ν y) :
    (bundleCross c a b).mulVec
        (fun g => z (fun i => g (Fin.castAdd b i)) * y (fun i => g (Fin.natAdd a i))) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun f : Fin (a + b) → ι =>
        y (fun i : Fin b => f ⟨i, by omega⟩) * z (fun i : Fin a => f ⟨b + i, by omega⟩) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · funext f
    simp [Matrix.mulVec, dotProduct]
  cases a with
  | zero =>
    have hκ : κ = 0 := by
      funext i
      by_contra hκi
      have h := hz i
      rw [tensorPowRep_K, powOp_fin_zero, Matrix.one_mulVec] at h
      obtain ⟨g, hg⟩ := Function.ne_iff.1 hz0
      have h1 := congrFun h g
      rw [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (s ^ C.index) ^ ((C.d i : ℤ) * κ i) = 1 :=
        Units.ext (mul_right_cancel₀ hg (h1.symm.trans (one_mul _).symm))
      have hne : (C.d i : ℤ) * κ i ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (C.d_pos i).ne') hκi
      rcases Int.natAbs_eq ((C.d i : ℤ) * κ i) with h3 | h3
      · rw [h3, zpow_natCast] at h2
        exact hq _ (Int.natAbs_ne_zero.2 hne) h2
      · rw [h3, zpow_neg, inv_eq_one, zpow_natCast] at h2
        exact hq _ (Int.natAbs_ne_zero.2 hne) h2
    funext f
    have h0 : C.scaledWeightForm 0 ν = 0 := by
      have h0 := C.scaledWeightForm_smul_left 0 0 ν
      simpa using h0
    rw [bundleCross, Matrix.one_mulVec, hκ, h0, zpow_zero, Units.val_one, one_smul, mul_comm]
    congr 1
    · exact congrArg y (funext fun i => congrArg f (Fin.ext (Nat.zero_add _)))
    · exact congrArg z (funext fun i => i.elim0)
  | succ p =>
    have hW := hρ.iSup_weightVectors_eq_top hq
    obtain ⟨Λ, hΛ⟩ := exists_matrix_mulVec_weightVectors hq hW
      fun μ => ((s ^ C.scaledWeightForm κ μ : Kˣ) : K)
    have hT := ascProd_siteNat_mulVec_of_forall_F_eq_zero hq hρ hbr hz hzF hΛ
    have hy' := powOp_mulVec_of_isWeightVector hq hW (G := Λ)
      (y := fun μ => ((s ^ C.scaledWeightForm κ μ : Kˣ) : K)) (by
        have h0 := C.scaledWeightForm_smul_left 0 0 κ
        rw [C.scaledWeightForm_comm] at h0
        simp at h0
        simp [h0]) (fun u v => by
        rw [C.scaledWeightForm_comm, C.scaledWeightForm_add_left, zpow_add, Units.val_mul,
          C.scaledWeightForm_comm u, C.scaledWeightForm_comm v]) hΛ hy
    funext f
    refine (carryOp_mulVec hT b y f).trans ?_
    rw [hy', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- **The crossing of two bundles between intertwiners is the braiding.** -/
theorem bundleCross_mul_pairMat (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {col : ι → I → ℤ} (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsUnit c.det) (hbr : IsBraiding C s ρ c) {col' : σ → I → ℤ}
    (hρ' : IsHighestWeightSum C s ρ' col') {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {a b : ℕ} {μ ν : I → ℤ} {A : Matrix (Fin a → ι) σ K} {A' : Matrix (Fin b → ι) σ K}
    (hA : ∀ u, tensorPowRep C s ρ a u * A = A * ρ' u)
    (hA' : ∀ u, tensorPowRep C s ρ b u * A' = A' * ρ' u)
    (hAμ : ∀ f q, col' q ≠ μ → A f q = 0) (hA'ν : ∀ f q, col' q ≠ ν → A' f q = 0) :
    bundleCross c a b * pairMat (Fin.castAdd b) (Fin.natAdd a) A A' =
      pairMat (fun i : Fin b => (⟨i, by omega⟩ : Fin (a + b)))
          (fun i : Fin a => ⟨b + i, by omega⟩) A' A *
        braiding C s ρ' ρ' w₀ := by
  set cS := braiding C s ρ' ρ' w₀ with hcS
  have hybe := IsBraiding.yangBaxter C s ρ hq col hρ hbr
  have hbr' := isBraiding_braiding C s hq ρ' col' hρ' w₀ hw₀
  obtain ⟨hexch, -⟩ := braiding_exchange_and_isUnit C s ρ' hq hρ' w₀ hw₀
  rw [← sub_eq_zero]
  set D := bundleCross c a b * pairMat (Fin.castAdd b) (Fin.natAdd a) A A' -
    pairMat (fun i : Fin b => (⟨i, by omega⟩ : Fin (a + b)))
      (fun i : Fin a => ⟨b + i, by omega⟩) A' A * cS with hD
  obtain ⟨hLE, hLF, hLK⟩ := slot_mul_pairMat (C := C) (s := s) (ρ := ρ) (ρ' := ρ') rfl
    (Fin.castAdd b) (Fin.natAdd a) (fun i => rfl) (fun i => rfl) hA hA'
  obtain ⟨hRE, hRF, hRK⟩ := slot_mul_pairMat (C := C) (s := s) (ρ := ρ) (ρ' := ρ')
    (Nat.add_comm a b) (fun i : Fin b => (⟨i, by omega⟩ : Fin (a + b)))
    (fun i : Fin a => ⟨b + i, by omega⟩) (fun i => rfl) (fun i => rfl) hA' hA
  obtain ⟨hXE, hXF, hXK⟩ := isIntertwiner_bundleCross hc hbr hybe a b
  have hDint : ∀ {T : Matrix (Fin (a + b) → ι) (Fin (a + b) → ι) K}
      {T' : Matrix (σ × σ) (σ × σ) K}, Commute (bundleCross c a b) T → cS * T' = T' * cS →
      T * pairMat (Fin.castAdd b) (Fin.natAdd a) A A' =
        pairMat (Fin.castAdd b) (Fin.natAdd a) A A' * T' →
      T * pairMat (fun i : Fin b => (⟨i, by omega⟩ : Fin (a + b)))
          (fun i : Fin a => ⟨b + i, by omega⟩) A' A =
        pairMat (fun i : Fin b => (⟨i, by omega⟩ : Fin (a + b)))
          (fun i : Fin a => ⟨b + i, by omega⟩) A' A * T' →
      T * D = D * T' := by
    intro T T' hX hc' hL hR
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← hX.eq, Matrix.mul_assoc, hL,
      ← Matrix.mul_assoc T, hR, Matrix.mul_assoc _ T' cS, ← hc', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have hzero : ∀ q : σ × σ, ¬ (col' q.1 = μ ∧ col' q.2 = ν) → ∀ f, D f q = 0 := by
    intro q hq' f
    rw [hD, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero]
    rw [Finset.sum_eq_zero fun g _ => ?_, Finset.sum_eq_zero fun p _ => ?_]
    · rw [pairMat, Matrix.of_apply]
      by_cases h : cS p q = 0
      · rw [h, mul_zero]
      · obtain ⟨h1, h2⟩ := hexch p q h
        by_cases hμ : col' q.1 = μ
        · rw [hA'ν _ p.1 (fun e => hq' ⟨hμ, h1.symm.trans e⟩), zero_mul, zero_mul]
        · rw [hAμ _ p.2 (fun e => hμ (h2.symm.trans e)), mul_zero, zero_mul]
    · rw [pairMat, Matrix.of_apply]
      by_cases hμ : col' q.1 = μ
      · rw [hA'ν _ q.2 (fun e => hq' ⟨hμ, e⟩), mul_zero, mul_zero]
      · rw [hAμ _ q.1 hμ, zero_mul, mul_zero]
  suffices h : ∀ x : σ → K, (∀ q, col' q ≠ μ → x q = 0) →
      ∀ y : σ → K, D.mulVec (fun p => x p.1 * y p.2) = 0 by
    ext f ⟨p, q⟩
    by_cases hp : col' p = μ ∧ col' q = ν
    · have h1 := congrFun (h (Pi.single p 1)
        (fun r hr => Pi.single_eq_of_ne (fun e => hr (by rw [e]; exact hp.1)) _) (Pi.single q 1)) f
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (p, q)] at h1
      · simpa using h1
      · rintro ⟨p', q'⟩ _ hne
        rcases eq_or_ne p' p with rfl | hp'
        · have : q' ≠ q := fun e => hne (by rw [e])
          simp [this]
        · simp [hp']
      · exact fun hh => absurd (Finset.mem_univ _) hh
    · exact hzero (p, q) hp f
  intro x hx
  by_cases hne : Nonempty {r : σ // col' r = μ}
  swap
  · intro y
    have hx0 : x = 0 := funext fun r => hx r fun e => hne ⟨⟨r, e⟩⟩
    rw [show (fun p : σ × σ => x p.1 * y p.2) = 0 by funext p; simp [hx0], Matrix.mulVec_zero]
  obtain ⟨ρb, hρb, hρbsum, -⟩ := exists_blockRep C s ρ' hq col' hρ' μ
  obtain ⟨κ, z₁, hz₁0, hz₁, hz₁F, -⟩ :=
    exists_isWeightVector_forall_F_mulVec_eq_zero hq hρbsum hw₀
  let z : σ → K := fun r => if h : col' r = μ then z₁ ⟨r, h⟩ else 0
  have hzext : ∀ u r, (ρ' u).mulVec z r =
      if h : col' r = μ then (ρb u).mulVec z₁ ⟨r, h⟩ else 0 := by
    intro u r
    by_cases hr : col' r = μ
    · rw [dif_pos hr, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        ← Fintype.sum_subtype_add_sum_subtype (fun r' => col' r' = μ) fun r' => ρ' u r r' * z r',
        Finset.sum_eq_zero (s := (Finset.univ : Finset {r' // ¬ col' r' = μ}))
          (fun r' _ => by simp [z, r'.2]), add_zero]
      exact Finset.sum_congr rfl fun r' _ => by simp [z, r'.2, hρb]
    · rw [dif_neg hr, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun r' _ => ?_
      by_cases hr' : col' r' = μ
      · rw [hρ'.1 u r r' (fun e => hr (e.trans hr')), zero_mul]
      · simp [z, hr']
  have hzwt : IsWeightVector C s ρ' κ z := by
    intro i
    funext r
    rw [hzext, Pi.smul_apply]
    by_cases hr : col' r = μ
    · rw [dif_pos hr, hz₁ i, Pi.smul_apply]
      simp [z, hr]
    · rw [dif_neg hr]
      simp [z, hr]
  have hzF : ∀ i, (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0 := fun i => by
    funext r
    rw [hzext]
    by_cases hr : col' r = μ
    · rw [dif_pos hr, hz₁F i]
      rfl
    · rw [dif_neg hr]
      rfl
  have hbase : ∀ y : σ → K, D.mulVec (fun p => z p.1 * y p.2) = 0 := by
    intro y
    have hy : y ∈ ⨆ ρν, weightVectors C s ρ' ρν := by
      rw [hρ'.iSup_weightVectors_eq_top hq]
      exact Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | mem ρν y hy =>
      have hwtA : ∀ {m : ℕ} {B : Matrix (Fin m → ι) σ K},
          (∀ u, tensorPowRep C s ρ m u * B = B * ρ' u) → ∀ {μ' : I → ℤ} {v : σ → K},
          IsWeightVector C s ρ' μ' v →
            IsWeightVector C s (tensorPowRep C s ρ m) μ' (B.mulVec v) := by
        intro m B hB μ' v hv i
        rw [Matrix.mulVec_mulVec, hB, ← Matrix.mulVec_mulVec, hv i, Matrix.mulVec_smul]
      have hAzF : ∀ i, (slotF C s ρ i a).mulVec (A.mulVec z) = 0 := fun i => by
        rw [Matrix.mulVec_mulVec, ← tensorPowRep_F, hA, ← Matrix.mulVec_mulVec, hzF i,
          Matrix.mulVec_zero]
      have hL := bundleCross_mulVec hq hρ hbr (hwtA hA hzwt) hAzF (hwtA hA' hy)
      have hR := braiding_mulVec_of_forall_F_eq_zero C s hq ρ' col' hρ' w₀ hw₀ κ ρν z y hzwt hy hzF
      rw [hD, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pairMat_mulVec,
        hR, Matrix.mulVec_smul, pairMat_mulVec, sub_eq_zero]
      exact hL
    | zero =>
      rw [show (fun p : σ × σ => z p.1 * (0 : σ → K) p.2) = 0 by funext p; simp,
        Matrix.mulVec_zero]
    | add y y' _ _ hy hy' =>
      rw [show (fun p : σ × σ => z p.1 * (y + y') p.2) = (fun p : σ × σ => z p.1 * y p.2) +
          fun p => z p.1 * y' p.2 by funext p; simp [mul_add], Matrix.mulVec_add, hy, hy', add_zero]
  obtain ⟨r₀⟩ := hne
  obtain ⟨u, rfl⟩ := (hρ'.2 r₀.1).2 z (fun e => hz₁0 (funext fun r => by
      have := congrFun e r.1
      simpa [z, r.2] using this))
    (fun r hr => by simp [z, r₀.2 ▸ hr]) x (fun r hr => hx r (r₀.2 ▸ hr))
  exact mulVec_prod_eq_zero_of_intertwiner (TE := fun i => slotE C s ρ i (a + b))
    (TF := fun i => slotF C s ρ i (a + b))
    (TK := fun γ => powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)))
    (fun i => hDint (hXE i) (hbr'.1 i) (hLE i) (hRE i))
    (fun i => hDint (hXF i) (hbr'.2.1 i) (hLF i) (hRF i))
    (fun γ => hDint (hXK γ) (hbr'.2.2.1 γ) (hLK γ) (hRK γ)) u hbase

end QuantumInvariant
