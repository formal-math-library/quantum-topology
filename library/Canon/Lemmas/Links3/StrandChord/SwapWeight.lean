import Canon.Lemmas.StrandChord.LieWeight.Basic

/-!
# A weight of chord diagrams by exchanges of strands

The skew-symmetric matrices `E_ab - E_ba` with `a < b` are an invariant family, the orthogonal Lie
algebra in its vector representation. So chord diagrams on a finite set of strands act on the tensor
power of the vector representation. On a basis vector with different entries a chord acts as minus
the exchange of the entries at its two strands.

## Main definitions

* `Published3.SwapWeight.weight`: the action of chord diagrams, as a map to matrices.

## Main results

* `Published3.SwapWeight.isInvariantFamily`: the family is invariant.
* `Published3.SwapWeight.weight_chord`: a chord exchanges its strands, up to sign.
-/

namespace Published3.SwapWeight

open StrandChord

noncomputable section

variable (R : Type*) [CommRing R] {m : ℕ}

/-- One for equal indices, zero otherwise. -/
def delta (i j : Fin m) : R := if i = j then 1 else 0

/-- The indices may be exchanged. -/
theorem delta_comm (i j : Fin m) : delta R i j = delta R j i := by
  simp only [delta, eq_comm]

/-- One for a pair in increasing order, zero otherwise. -/
def increasing (c : Fin m × Fin m) : R := if c.1 < c.2 then 1 else 0

/-- The skew-symmetric matrix `E_ab - E_ba` of a pair `a < b`, and zero for the other pairs. -/
def skew (c : Fin m × Fin m) : Matrix (Fin m) (Fin m) R :=
  .of fun i j => increasing R c * (delta R c.1 i * delta R c.2 j - delta R c.2 i * delta R c.1 j)

/-- A combination of the skew-symmetric matrices with given coefficients. -/
theorem sum_skew_mul (g : Fin m → Fin m → R) (i j : Fin m) :
    ∑ c : Fin m × Fin m, g c.1 c.2 * skew R c i j =
      (if i < j then g i j else 0) - (if j < i then g j i else 0) := by
  simp [Fintype.sum_prod_type, skew, increasing, delta, mul_sub, Finset.sum_sub_distrib]

/-- The entries of a product. -/
theorem skew_mul_skew (a b : Fin m × Fin m) (i j : Fin m) :
    (skew R a * skew R b) i j = increasing R a * increasing R b *
      (delta R a.1 i * delta R a.2 b.1 * delta R b.2 j
        - delta R a.1 i * delta R a.2 b.2 * delta R b.1 j
        - delta R a.2 i * delta R a.1 b.1 * delta R b.2 j
        + delta R a.2 i * delta R a.1 b.2 * delta R b.1 j) := by
  have h (x y : Fin m) : ∑ k, delta R x k * delta R y k = delta R x y := by
    simp [delta]
  have h' (k : Fin m) : skew R a i k * skew R b k j = increasing R a * increasing R b *
      (delta R a.1 i * delta R b.2 j * (delta R a.2 k * delta R b.1 k)
        - delta R a.1 i * delta R b.1 j * (delta R a.2 k * delta R b.2 k)
        - delta R a.2 i * delta R b.2 j * (delta R a.1 k * delta R b.1 k)
        + delta R a.2 i * delta R b.1 j * (delta R a.1 k * delta R b.2 k)) := by
    simp only [skew, Matrix.of_apply]
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => h' k, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

/-- The structure constants: the coefficient at `c` of the commutator of `a` and `b`. -/
def constant (a b c : Fin m × Fin m) : R :=
  increasing R c * (skew R a * skew R b - skew R b * skew R a) c.1 c.2

/-- The structure constants are skew in the first and the last index. -/
theorem constant_symm (a b c : Fin m × Fin m) : constant R c b a = -constant R a b c := by
  simp only [constant, Matrix.sub_apply, skew_mul_skew]
  rw [delta_comm R c.1 a.1, delta_comm R c.1 a.2, delta_comm R c.2 a.1, delta_comm R c.2 a.2,
    delta_comm R c.1 b.1, delta_comm R c.1 b.2, delta_comm R c.2 b.1, delta_comm R c.2 b.2,
    delta_comm R b.1 a.1, delta_comm R b.1 a.2, delta_comm R b.2 a.1, delta_comm R b.2 a.2]
  ring

/-- Transposition reverses a product. -/
theorem skew_mul_skew_swap (a b : Fin m × Fin m) (i j : Fin m) :
    (skew R a * skew R b) j i = (skew R b * skew R a) i j := by
  rw [skew_mul_skew, skew_mul_skew, delta_comm R b.1 a.1, delta_comm R b.1 a.2,
    delta_comm R b.2 a.1, delta_comm R b.2 a.2]
  ring

/-- The commutators are combinations of the family. -/
theorem commutator_eq_sum (a b : Fin m × Fin m) :
    skew R a * skew R b - skew R b * skew R a = ∑ c, constant R a b c • skew R c := by
  ext i j
  have h (c : Fin m × Fin m) : increasing R c * skew R c i j = skew R c i j := by
    simp only [skew, increasing, Matrix.of_apply]
    split_ifs <;> simp
  have h' : ∑ c, constant R a b c * skew R c i j =
      ∑ c : Fin m × Fin m, (skew R a * skew R b - skew R b * skew R a) c.1 c.2 * skew R c i j :=
    Finset.sum_congr rfl fun c _ => by
      rw [constant, mul_comm (increasing R c), mul_assoc, h]
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (h'.trans (sum_skew_mul R _ i j)).symm
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp [skew_mul_skew_swap R a b i i]
  · simp [hij, hij.not_gt, skew_mul_skew_swap R _ _ i j]

/-- The family of the skew-symmetric matrices is invariant. -/
theorem isInvariantFamily :
    Raw.IsInvariantFamily R fun a : Fin (m * m) => skew R (finProdFinEquiv.symm a) :=
  ⟨fun a b c => constant R (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)
    (finProdFinEquiv.symm c), fun _ _ _ => constant_symm R _ _ _,
    fun _ _ => (commutator_eq_sum R _ _).trans (finProdFinEquiv.symm.sum_comp
      fun c => constant R _ _ c • skew R c).symm⟩

/-- The entries of the invariant tensor of the family. -/
theorem sum_skew_mul_skew (p q p' q' : Fin m) :
    ∑ c, skew R c p q * skew R c p' q' =
      delta R p p' * delta R q q' - delta R p q' * delta R q p' := by
  refine (sum_skew_mul R (fun a b => skew R (a, b) p q) p' q').trans ?_
  rcases lt_trichotomy p' q' with h | rfl | h
  · simp [h, h.not_gt, skew, increasing, delta_comm]
  · simp
  · simp [h, h.not_gt, skew, increasing, delta_comm]

/-- The Kronecker product of a family of square matrices of one size, on their tensor power. -/
def kronecker (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PiTensorProduct R (fun _ : ι => Matrix (Fin m) (Fin m) R) →ₐ[R]
      Matrix (ι → Fin m) (ι → Fin m) R :=
  PiTensorProduct.liftAlgHom
    ((Matrix.ofLinearEquiv R).toLinearMap.compMultilinearMap <| MultilinearMap.pi fun p =>
      MultilinearMap.pi fun q => (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i =>
        Matrix.entryLinearMap R R (p i) (q i))
    (by
      ext p q
      change ∏ i, (1 : Matrix (Fin m) (Fin m) R) (p i) (q i) = _
      simp only [Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
      simp)
    (fun a b => by
      ext p q
      simp [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib])

/-- The entries of a Kronecker product are the products of entries. -/
theorem kronecker_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin m) (Fin m) R) (p q : ι → Fin m) :
    kronecker R ι (PiTensorProduct.tprod R M) p q = ∏ i, M i (p i) (q i) := by
  simp [kronecker]

variable (m) in
/-- The action of chord diagrams on the tensor power of the vector representation of the orthogonal
Lie algebra, with one factor for each strand. -/
def weight (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ChordAlgebra R ι →ₐ[R] Matrix (ι → Fin m) (ι → Fin m) R :=
  (kronecker R ι).comp (ChordAlgebra.lieWeight R (isInvariantFamily R))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A chord exchanges its two strands**, up to sign, on a basis vector with different entries. -/
theorem weight_chord {i j : ι} (hij : i ≠ j) (p : ι → Fin m) {q : ι → Fin m}
    (hq : Function.Injective q) :
    weight R m ι (ChordAlgebra.of R ι (Diagram.chord i j)) p q =
      if p = q ∘ Equiv.swap i j then -1 else 0 := by
  have h (a : Fin (m * m)) : kronecker R ι (PiTensorProduct.tprod R (Function.update
      (Function.update (fun _ => (1 : Matrix (Fin m) (Fin m) R)) i
        (skew R (finProdFinEquiv.symm a))) j (skew R (finProdFinEquiv.symm a)))) p q =
      skew R (finProdFinEquiv.symm a) (p i) (q i) * skew R (finProdFinEquiv.symm a) (p j) (q j) *
        ∏ s ∈ (Finset.univ.erase j).erase i, (1 : Matrix (Fin m) (Fin m) R) (p s) (q s) := by
    rw [kronecker_tprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩),
      Function.update_self, Function.update_of_ne hij, Function.update_self, ← mul_assoc,
      mul_comm (skew R _ (p i) (q i))]
    refine congrArg _ (Finset.prod_congr rfl fun s hs => ?_)
    rw [Finset.mem_erase, Finset.mem_erase] at hs
    rw [Function.update_of_ne hs.2.1, Function.update_of_ne hs.1]
  rw [weight, AlgHom.comp_apply, ChordAlgebra.lieWeight_chord _ hij, map_sum, Matrix.sum_apply,
    Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul,
    finProdFinEquiv.symm.sum_comp fun c => skew R c (p i) (q i) * skew R c (p j) (q j),
    sum_skew_mul_skew, delta, delta, if_neg (hq.ne hij), mul_zero, zero_sub]
  split_ifs with hp
  · subst hp
    have h₁ : ∏ s ∈ (Finset.univ.erase j).erase i,
        (1 : Matrix (Fin m) (Fin m) R) ((q ∘ Equiv.swap i j) s) (q s) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hs
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hs.1 hs.2.1, Matrix.one_apply_eq]
    rw [h₁]
    simp [delta]
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hp
    rcases eq_or_ne s i with rfl | hi
    · simp [delta, show p s ≠ q j by simpa using hs]
    rcases eq_or_ne s j with rfl | hj
    · simp [delta, show q i ≠ p s by simpa using hs.symm]
    · have h₁ : (1 : Matrix (Fin m) (Fin m) R) (p s) (q s) = 0 :=
        Matrix.one_apply_ne (by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using hs)
      rw [Finset.prod_eq_zero (i := s) (by simp [hi, hj]) h₁, mul_zero]

end

end Published3.SwapWeight
