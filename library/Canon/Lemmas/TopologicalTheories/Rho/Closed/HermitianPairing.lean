/-
Hermitian sesquilinear pairings over a group algebra and reduction by an isotropic submodule.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Canon.Lemmas.TopologicalFour.LTwoSignature.StableSignature

/-!
# Reduction of a pairing by isotropic vectors

A hermitian pairing on a right module over `ℂ[Γ]` is conjugate linear in the first argument.  If a
submodule is isotropic, the pairing on its orthogonal has the signature of the pairing: up to
nonzero factors every vector is an element orthogonal to both halves of a hyperbolic part plus an
element of that part.

## Main results

* `FarTopology.Rho.HermitianPairing.hasPairingSignature_orth`: the reduction.
-/

open GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

variable {Γ : Type} [Group Γ]

/-- A sum of products `v v̄` vanishes only if all `v` do. -/
theorem eq_zero_of_sum_mul_adjointElement_eq_zero {ι : Type*} [Fintype ι]
    {v : ι → MonoidAlgebra ℂ Γ} (h : ∑ i, v i * adjointElement (v i) = 0) : v = 0 := by
  have key : ∀ a b : MonoidAlgebra ℂ Γ,
      (a * b).coeff 1 = a.coeff.sum fun g c => c * b.coeff g⁻¹ := fun a b => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, MonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun g => zero_mul _) fun g c d => add_mul _ _ _]
    | single g c => simp [MonoidAlgebra.coeff_single_mul_apply, Finsupp.sum_single_index]
  have hi : ∀ i, ((v i * adjointElement (v i)).coeff 1).re =
      (v i).coeff.sum fun _ c => Complex.normSq c := fun i => by
    rw [key, Finsupp.sum, Complex.re_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coeff_adjointElement, inv_inv, Complex.mul_conj, Complex.ofReal_re]
  have h0 : ∑ i, (v i).coeff.sum (fun _ c => Complex.normSq c) = 0 := by
    simp_rw [← hi, ← Complex.re_sum]
    have h1 := congrArg (fun r : MonoidAlgebra ℂ Γ => r.coeff 1) h
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    simp [h1]
  funext i
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    Finset.sum_nonneg fun g _ => Complex.normSq_nonneg _).1 h0 i (Finset.mem_univ i)
  by_cases hg : g ∈ (v i).coeff.support
  · simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h1 g hg
  · simpa using hg

/-- The equation `T a + M f = 0` has a solution with `a` nonzero when the hermitian matrix `M`
kills no nonzero row. -/
theorem exists_mul_add_mulVec_eq_zero (hΓ : HasFolnerSets Γ)
    {r : ℕ} (M : Fin r → Fin r → MonoidAlgebra ℂ Γ) (hM : ∀ i j, M i j = adjointElement (M j i))
    (hinj : ∀ c : Fin r → MonoidAlgebra ℂ Γ, (∀ j, ∑ i, c i * M i j = 0) → c = 0)
    (T : Fin r → MonoidAlgebra ℂ Γ) :
    ∃ a ≠ 0, ∃ f : Fin r → MonoidAlgebra ℂ Γ, ∀ i, T i * a + ∑ m, M i m * f m = 0 := by
  obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hΓ (ι := Fin r ⊕ Unit) (κ := Fin r) (by simp)
    (fun u j => u.elim (fun i => M i j) fun _ => adjointElement (T j))
  have hcol : ∀ j, ∑ i, x (Sum.inl i) * M i j + x (Sum.inr ()) * adjointElement (T j) = 0 :=
    fun j => by
      have h := congrFun hx0 j
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using h
  refine ⟨adjointElement (x (Sum.inr ())), fun h => hx ?_,
    fun m => adjointElement (x (Sum.inl m)), fun i => ?_⟩
  · rw [adjointElement_eq_zero] at h
    funext u
    rcases u with u | u
    · exact congrFun (hinj (fun i => x (Sum.inl i)) fun j => by simpa [h] using hcol j) u
    · exact h
  · have h := congrArg (adjointAddHom (Γ := Γ)) (hcol i)
    simp only [map_add, map_sum, map_zero, adjointAddHom_apply, adjointElement_mul,
      adjointElement_adjointElement] at h
    rw [add_comm, ← h]
    exact congrArg (· + _) (Finset.sum_congr rfl fun m _ => by rw [← hM i m])

variable {α : Type*} [AddCommGroup α] [Module (MonoidAlgebra ℂ Γ)ᵐᵒᵖ α]

/-- A hermitian pairing on a right module: conjugate linear in the first argument. -/
structure HermitianPairing (B : α → α → MonoidAlgebra ℂ Γ) : Prop where
  /-- Exchanging the arguments conjugates the value. -/
  symm : ∀ x y, B x y = adjointElement (B y x)
  /-- The pairing is additive in the first argument. -/
  add_left : ∀ x x' y, B (x + x') y = B x y + B x' y
  /-- Scalars leave the first argument conjugated, on the left. -/
  smul_left : ∀ (r : MonoidAlgebra ℂ Γ) x y,
    B (MulOpposite.op r • x) y = adjointElement r * B x y

namespace HermitianPairing

variable {B : α → α → MonoidAlgebra ℂ Γ} (hB : HermitianPairing B)
include hB

/-- The zero vector pairs to zero. -/
theorem zero_left (y : α) : B 0 y = 0 := by
  simpa using hB.add_left 0 0 y

/-- The zero vector pairs to zero from the right. -/
theorem zero_right (x : α) : B x 0 = 0 := by
  rw [hB.symm, hB.zero_left, adjointElement_zero]

/-- The pairing is additive in the second argument. -/
theorem add_right (x y y' : α) : B x (y + y') = B x y + B x y' := by
  rw [hB.symm, hB.add_left, adjointElement_add, ← hB.symm, ← hB.symm]

/-- Scalars leave the second argument on the right. -/
theorem smul_right (r : MonoidAlgebra ℂ Γ) (x y : α) :
    B x (MulOpposite.op r • y) = B x y * r := by
  rw [hB.symm, hB.smul_left, adjointElement_mul, adjointElement_adjointElement, ← hB.symm]

/-- The pairing of a combination on the left. -/
theorem sum_smul_left {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℂ Γ) (x : ι → α) (y : α) :
    B (∑ i ∈ s, MulOpposite.op (f i) • x i) y = ∑ i ∈ s, adjointElement (f i) * B (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB.zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, hB.add_left, hB.smul_left,
      Finset.sum_insert hi, ih]

/-- The pairing of a combination on the right. -/
theorem sum_smul_right {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℂ Γ) (x : α) (y : ι → α) :
    B x (∑ i ∈ s, MulOpposite.op (f i) • y i) = ∑ i ∈ s, B x (y i) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB.zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hB.add_right, hB.smul_right, Finset.sum_insert hi, ih]

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

omit hB [AddCommGroup α] [Module (MonoidAlgebra ℂ Γ)ᵐᵒᵖ α] in
/-- With a spanning family of `k` vectors no larger family has independent rows. -/
theorem not_rowsIndependent_of_isSpanning (hΓ : HasFolnerSets Γ) {k : ℕ} {y : Fin k → α}
    (hy : IsSpanning B y) {m : ℕ} (hm : k < m) (x : Fin m → α) : ¬RowsIndependent B x := by
  intro hx
  choose r hr d hd using fun i => hy (x i)
  obtain ⟨c, hc, hc0⟩ := exists_vecMul_eq_zero hΓ (ι := Fin m) (κ := Fin k) (by simpa using hm)
    fun i j => d i j
  refine hc (funext fun i => (mul_eq_zero.1 (congrFun (hx (fun i => c i * r i) fun z => ?_) i))
    |>.resolve_right (hr i))
  simp only [mul_assoc, hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := congrFun hc0 j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
  simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

/-- For an isotropic submodule there are finitely many of its vectors spanning its rows, and as
many vectors pairing with them by a hermitian matrix without kernel. -/
theorem exists_dualFamilies (hΓ : HasFolnerSets Γ) {k : ℕ} {y : Fin k → α}
    (hy : IsSpanning B y) (L : Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ α) :
    ∃ (r : ℕ) (l u : Fin r → α), (∀ i, l i ∈ L) ∧
      (∀ z ∈ L, ∃ c ≠ 0, ∃ d : Fin r → MonoidAlgebra ℂ Γ,
        ∀ w, c * B z w = ∑ i, d i * B (l i) w) ∧
      (∀ i j, B (l i) (u j) = adjointElement (B (l j) (u i))) ∧
      ∀ c : Fin r → MonoidAlgebra ℂ Γ, (∀ j, ∑ i, c i * B (l i) (u j) = 0) → c = 0 := by
  classical
  let P : ℕ → Prop := fun r => ∃ l : Fin r → α, (∀ i, l i ∈ L) ∧ RowsIndependent B l
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun c _ => funext fun i => i.elim0⟩
  set r := Nat.findGreatest P k with hr
  obtain ⟨l, hlL, hl⟩ : P r := Nat.findGreatest_spec (Nat.zero_le k) h0
  have hmax : ∀ z ∈ L, ¬RowsIndependent B (Fin.snoc l z : Fin (r + 1) → α) := fun z hz hind => by
    have hle : r + 1 ≤ k :=
      not_lt.1 fun h => not_rowsIndependent_of_isSpanning hΓ hy h _ hind
    refine Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨_, ?_, hind⟩
    exact Fin.lastCases (by simpa using hz) fun i => by simpa using hlL i
  let u : Fin r → α := fun m => ∑ j, MulOpposite.op (adjointElement (B (l m) (y j))) • y j
  have hM : ∀ i m, B (l i) (u m) = ∑ j, B (l i) (y j) * adjointElement (B (l m) (y j)) :=
    fun i m => hB.sum_smul_right _ _ _ _
  refine ⟨r, l, u, hlL, fun z hz => exists_mul_eq_sum hl (hmax z hz), fun i m => ?_, fun c hc => ?_⟩
  · rw [hM, hM, ← adjointAddHom_apply, map_sum]
    simp [adjointElement_mul]
  · refine hl c fun z => ?_
    have hy0 : (fun j => ∑ i, c i * B (l i) (y j)) = 0 := by
      refine eq_zero_of_sum_mul_adjointElement_eq_zero ?_
      have e : ∀ j, adjointElement (∑ i, c i * B (l i) (y j)) =
          ∑ m, adjointElement (B (l m) (y j)) * adjointElement (c m) := fun j => by
        rw [← adjointAddHom_apply, map_sum]
        simp [adjointElement_mul]
      calc ∑ j, (∑ i, c i * B (l i) (y j)) * adjointElement (∑ i, c i * B (l i) (y j))
          = ∑ m, (∑ i, c i * B (l i) (u m)) * adjointElement (c m) := by
            simp only [e, hM, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = 0 := by simp [hc]
    obtain ⟨a, ha, d, hd⟩ := hy z
    have hcol : ∀ i, B (l i) z * adjointElement a = ∑ j, B (l i) (y j) * adjointElement (d j) :=
      fun i => by
        have h := congrArg (adjointAddHom (Γ := Γ)) (hd (l i))
        simp only [map_sum, adjointAddHom_apply, adjointElement_mul, ← hB.symm] at h
        exact h
    refine (mul_eq_zero.1 (?_ : (∑ i, c i * B (l i) z) * adjointElement a = 0)).resolve_right
      fun h => ha (adjointElement_eq_zero.1 h)
    simp only [Finset.sum_mul, mul_assoc, hcol, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, congrFun hy0 j, Pi.zero_apply, zero_mul]

/-- **Reduction by an isotropic submodule**: the vectors orthogonal to it carry the signature of
the pairing. -/
theorem hasPairingSignature_orth (hΓ : HasFolnerSets Γ) {s : ℝ} (hs : HasPairingSignature B s)
    (L : Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ α) (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0) :
    HasPairingSignature (fun p q : {x // ∀ l ∈ L, B x l = 0} => B p q) s := by
  classical
  obtain ⟨k, y₀, hy₀, -⟩ := id hs
  obtain ⟨r, l, u, hlL, hspanL, hsymm, hinj⟩ := hB.exists_dualFamilies hΓ hy₀ L
  have hinjR : ∀ g : Fin r → MonoidAlgebra ℂ Γ, (∀ i, ∑ m, B (l i) (u m) * g m = 0) → g = 0 :=
    fun g hg => funext fun m => adjointElement_eq_zero.1 (congrFun
      (hinj (fun m => adjointElement (g m)) fun j => by
        have h := congrArg (adjointAddHom (Γ := Γ)) (hg j)
        simp only [map_sum, map_zero, adjointAddHom_apply, adjointElement_mul, ← hsymm] at h
        exact h) m)
  have hul : ∀ i m, B (u i) (l m) = B (l i) (u m) := fun i m => by
    rw [hB.symm, hsymm i m]
  have hll : ∀ i m, B (l i) (l m) = 0 := fun i m => hL _ (hlL i) _ (hlL m)
  -- every vector splits, up to a nonzero factor, off the part spanned by the two families
  have hdec : ∀ z : α, ∃ a : MonoidAlgebra ℂ Γ, a ≠ 0 ∧ ∃ g h : Fin r → MonoidAlgebra ℂ Γ,
      let p := MulOpposite.op a • z +
        ((∑ m, MulOpposite.op (g m) • u m) + ∑ m, MulOpposite.op (h m) • l m)
      (∀ i, B p (l i) = 0) ∧ (∀ i, B p (u i) = 0) := by
    intro z
    obtain ⟨a₁, ha₁, g, hg⟩ := exists_mul_add_mulVec_eq_zero hΓ (fun i m => B (l i) (u m)) hsymm
      hinj fun i => B (l i) z
    set z₁ := MulOpposite.op a₁ • z + ∑ m, MulOpposite.op (g m) • u m with hz₁
    have hlz₁ : ∀ i, B (l i) z₁ = 0 := fun i => by
      rw [hz₁, hB.add_right, hB.smul_right, hB.sum_smul_right]
      exact hg i
    obtain ⟨a₂, ha₂, h, hh⟩ := exists_mul_add_mulVec_eq_zero hΓ (fun i m => B (l i) (u m)) hsymm
      hinj fun i => B (u i) z₁
    refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun m => g m * a₂, h, ?_⟩
    have hp : MulOpposite.op (a₁ * a₂) • z +
        ((∑ m, MulOpposite.op (g m * a₂) • u m) + ∑ m, MulOpposite.op (h m) • l m) =
        MulOpposite.op a₂ • z₁ + ∑ m, MulOpposite.op (h m) • l m := by
      simp only [hz₁, smul_add, Finset.smul_sum, smul_smul, MulOpposite.op_mul, add_assoc]
    simp only [hp]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hB.symm, hB.add_right, hB.smul_right, hlz₁, hB.sum_smul_right]
      simp [hll]
    · rw [hB.symm, hB.add_right, hB.smul_right, hB.sum_smul_right]
      simp only [hul]
      rw [hh i, adjointElement_zero]
  -- the part orthogonal to both families
  let N := {x : α // (∀ i, B x (l i) = 0) ∧ ∀ i, B x (u i) = 0}
  obtain ⟨s', k', y, hy, hys⟩ := HasPairingSignature.exists_of_rank
    (B := fun p q : N => B p q) (fun p q => hB.symm _ _) (N := k) fun x hx =>
      not_rowsIndependent_of_isSpanning hΓ hy₀ (Nat.lt_succ_self k) (fun i => (x i).1)
        fun c hc => hx c fun q => hc q
  -- rows of vectors of that part are spanned on all vectors
  have hrow : ∀ p : N, ∃ c ≠ 0, ∃ d : Fin k' → MonoidAlgebra ℂ Γ,
      ∀ w, c * B p w = ∑ i, d i * B (y i) w := by
    intro p
    obtain ⟨c, hc, d, hd⟩ := hy p
    refine ⟨c, hc, d, fun w => ?_⟩
    obtain ⟨b, hb, g, h, hql, hqu⟩ := hdec w
    have hval : ∀ x : N, B x (MulOpposite.op b • w +
        ((∑ m, MulOpposite.op (g m) • u m) + ∑ m, MulOpposite.op (h m) • l m)) = B x w * b :=
      fun x => by
        simp [hB.add_right, hB.smul_right, hB.sum_smul_right, x.2.1, x.2.2]
    have h1 := hd ⟨_, hql, hqu⟩
    simp only [hval, ← mul_assoc, ← Finset.sum_mul] at h1
    exact mul_right_cancel₀ hb h1
  have hmem : ∀ {x : α}, (∀ i, B x (l i) = 0) → ∀ z ∈ L, B x z = 0 := fun {x} hx z hz => by
    obtain ⟨c, hc, d, hd⟩ := hspanL z hz
    have hz0 : c * B z x = 0 := by
      rw [hd x]
      exact Finset.sum_eq_zero fun i _ => by rw [hB.symm, hx, adjointElement_zero, mul_zero]
    rw [hB.symm, (mul_eq_zero.1 hz0).resolve_left hc, adjointElement_zero]
  have hss : s' = s := by
    refine HasPairingSignature.unique hΓ hB.symm ?_ hs
    refine ⟨k' + (r + r), Fin.append (fun i => (y i).1) (Fin.append u l), fun z => ?_, ?_⟩
    · obtain ⟨a, ha, g, h, hpl, hpu⟩ := hdec z
      obtain ⟨c, hc, d, hd⟩ := hrow ⟨_, hpl, hpu⟩
      refine ⟨c * adjointElement a, mul_ne_zero hc fun h0 => ha (adjointElement_eq_zero.1 h0),
        Fin.append d (Fin.append (fun m => -(c * adjointElement (g m)))
          fun m => -(c * adjointElement (h m))), fun w => ?_⟩
      have h1 := hd w
      simp only [hB.add_left, hB.smul_left, hB.sum_smul_left, mul_add, Finset.mul_sum,
        ← mul_assoc] at h1
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul,
        Finset.sum_neg_distrib, ← h1]
      abel
    · have hblock : GroupRing.IsL2Signature
          (fun i j => B (Fin.append u l i) (Fin.append u l j)) 0 := by
        refine isL2Signature_zero_of_vanishes_on_half (fun i j => hB.symm _ _)
          (s := Finset.univ.map (Fin.natAddEmb r)) ?_ (by simp; omega)
          (regularOperator_injective hΓ _ fun x hx => ?_)
        · intro i hi j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
          simp [hll, -Fin.natAdd_eq_addNat]
        · have hcol : ∀ j, ∑ i, x (Fin.castAdd r i) * B (u i) (Fin.append u l j) +
              ∑ i, x (Fin.natAdd r i) * B (l i) (Fin.append u l j) = 0 := fun j => by
            have h := congrFun hx j
            simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_add, -Fin.natAdd_eq_addNat] using h
          have hu0 := hinj (fun i => x (Fin.castAdd r i)) fun j => by
            simpa [hll, hul, -Fin.natAdd_eq_addNat] using hcol (Fin.natAdd r j)
          have hl0 := hinj (fun i => x (Fin.natAdd r i)) fun j => by
            simpa [congrFun hu0, -Fin.natAdd_eq_addNat] using hcol (Fin.castAdd r j)
          exact funext (Fin.addCases (congrFun hu0) (congrFun hl0))
      refine (congrArg (GroupRing.IsL2Signature · s') (Matrix.ext fun i j => ?_)).mpr
        (by simpa using isL2Signature_fromBlocks finSumFinEquiv hys hblock)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [Matrix.fromBlocks, -Fin.natAdd_eq_addNat]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [Matrix.fromBlocks, (y i).2.1, (y i).2.2, -Fin.natAdd_eq_addNat]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp [Matrix.fromBlocks, hB.symm _ (y j).1, (y j).2.1, (y j).2.2, -Fin.natAdd_eq_addNat]
      · simp [Matrix.fromBlocks, -Fin.natAdd_eq_addNat]
  subst hss
  refine ⟨k', fun i => ⟨(y i).1, hmem (y i).2.1⟩, fun z => ?_, hys⟩
  obtain ⟨a, ha, g, h, hpl, hpu⟩ := hdec z.1
  obtain ⟨c, hc, d, hd⟩ := hrow ⟨_, hpl, hpu⟩
  have hg : g = 0 := hinjR g fun i => by
    have h1 := congrArg (adjointElement (Γ := Γ)) (hpl i)
    rw [← hB.symm, adjointElement_zero, hB.add_right, hB.add_right, hB.smul_right,
      hB.sum_smul_right, hB.sum_smul_right,
      show B (l i) z.1 = 0 by rw [hB.symm, z.2 _ (hlL i), adjointElement_zero]] at h1
    simpa [hll] using h1
  refine ⟨c * adjointElement a, mul_ne_zero hc fun h0 => ha (adjointElement_eq_zero.1 h0), d,
    fun w => ?_⟩
  have h1 := hd w.1
  have hlw : ∀ i, B (l i) w.1 = 0 := fun i => by
    rw [hB.symm, w.2 _ (hlL i), adjointElement_zero]
  simpa [hB.add_left, hB.smul_left, hB.sum_smul_left, hg, hlw, mul_assoc] using h1

end HermitianPairing

end FarTopology.Rho

end
