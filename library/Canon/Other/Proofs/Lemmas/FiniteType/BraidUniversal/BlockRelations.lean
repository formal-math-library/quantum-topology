import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Blocks
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal

/-!
# Relations between associators and half-twists of blocks of strands

The defining equations of a Drinfeld series, transported to arbitrary disjoint blocks of strands,
and the commutation of series inside one block with associators and half-twists that see this
block as a whole.

## Main results

* `Canon.FiniteType.StrandBlocks.assoc_pentagon`
* `Canon.FiniteType.StrandBlocks.assoc_hexagon`
* `Canon.FiniteType.StrandBlocks.assoc_hexagon'`
* `Canon.FiniteType.StrandBlocks.commute_assoc_of_mem`
-/

noncomputable section

namespace Canon

open Finset GradedCompletion

namespace HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m n p : ℕ}

/-- A sum over the preimages of the preimages of a strand is a sum over its preimages under the
composite. -/
theorem sum_preimage_bind {M : Type*} [AddCommMonoid M] (f : Fin p → Option (Fin n))
    (g : Fin n → Option (Fin m)) (i : Fin m) (F : Fin p → M) :
    ∑ a with g a = some i, ∑ c with f c = some a, F c = ∑ c with (f c).bind g = some i, F c := by
  rw [Finset.sum_comm' (s' := fun c => (f c).toFinset)
    (t' := Finset.univ.filter fun c => (f c).bind g = some i) (fun a c => ?_)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    cases h : f c with
    | none => simp [h] at hc
    | some a => simp
  · cases h : f c with
    | none => simp [h]
    | some b => aesop

/-- Strand maps compose as the assignments of strands do. -/
theorem strandMap_strandMap (f : Fin p → Option (Fin n)) (g : Fin n → Option (Fin m))
    (x : HorizontalChordAlgebra R m) :
    strandMap f (strandMap g x) = strandMap (fun c => (f c).bind g) x := by
  refine AlgHom.congr_fun (algHom_ext (f := (strandMap f).comp (strandMap g)) fun i j => ?_) x
  rw [AlgHom.comp_apply, strandMap_chord, strandMap_chord, blockChord, blockChord]
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [if_neg h, if_neg h, ← sum_preimage_bind f g i]
  simp only [map_sum, strandMap_chord]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr (s₁ := Finset.univ.filter fun c => f c = some a) rfl
    fun c _ => (sum_preimage_bind f g j fun d => chord c d).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hab : a ≠ b := fun e => h (Option.some_injective _ (ha.symm.trans (by rw [e, hb])))
  rw [blockChord, if_neg hab]

/-- Renaming the strands along a permutation takes a chord to a chord. -/
theorem strandMap_symm_chord (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    strandMap (R := R) (fun s => some (σ.symm s)) (chord i j) = chord (σ i) (σ j) := by
  rw [strandMap_chord, blockChord]
  split_ifs with h
  · subst h
    exact (chord_self _).symm
  · simp only [Option.some.injEq, Equiv.symm_apply_eq, Finset.filter_eq', Finset.mem_univ,
      if_true, Finset.sum_singleton]

/-- A component of a strand map of series is the strand map of the component. -/
theorem component_strandMapSeries' (f : Fin n → Option (Fin m))
    (x : gradedCompletion (degree R m)) (k : ℕ) :
    component k (strandMapSeries f x) = strandMap f (component k x) :=
  component_map _ _ x k

/-- Strand maps of series compose as the assignments of strands do. -/
theorem strandMapSeries_strandMapSeries (f : Fin p → Option (Fin n)) (g : Fin n → Option (Fin m))
    (x : gradedCompletion (degree R m)) :
    strandMapSeries f (strandMapSeries g x) = strandMapSeries (fun c => (f c).bind g) x :=
  GradedCompletion.ext fun k => by simp [component_strandMapSeries', strandMap_strandMap]

/-- An algebra map sends everything into a subalgebra if it sends every chord there. -/
theorem algHom_mem {B : Type*} [Semiring B] [Algebra R B]
    (φ : HorizontalChordAlgebra R m →ₐ[R] B) (S : Subalgebra R B)
    (h : ∀ i j, φ (chord i j) ∈ S) (x : HorizontalChordAlgebra R m) : φ x ∈ S := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 q => exact h q.1 q.2
  | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
  | mul a b ha hb => rw [map_mul, map_mul]; exact S.mul_mem ha hb

/-- A chord between two strands with the same image commutes with every image of a strand map. -/
theorem commute_chord_strandMap {i j : Fin n} (f : Fin n → Option (Fin m)) (h : f i = f j)
    (x : HorizontalChordAlgebra R m) : Commute (chord i j) (strandMap f x) := by
  have key := algHom_mem (strandMap f) (Subalgebra.centralizer R {chord i j}) ?_ x
  · exact Subalgebra.mem_centralizer_iff R |>.1 key _ rfl
  intro u v
  rw [strandMap_chord, Subalgebra.mem_centralizer_iff]
  rintro _ rfl
  show Commute (chord i j) (blockChord f u v)
  rcases eq_or_ne u v with rfl | huv
  · simp [blockChord]
  rcases eq_or_ne i j with rfl | hij
  · simp
  suffices H : ∀ u v : Fin m, u ≠ v → f i ≠ some v →
      Commute (chord i j) (∑ a with f a = some u, ∑ b with f b = some v,
        (chord a b : HorizontalChordAlgebra R n)) by
    rw [blockChord, if_neg huv]
    by_cases hv : f i = some v
    · rw [Finset.sum_comm]
      simp only [chord_comm (R := R) _ (_ : Fin n)]
      convert H v u huv.symm (by rw [hv]; simpa using huv.symm) using 3
    · exact H u v huv hv
  intro u v huv hv
  rw [Finset.sum_comm]
  refine Commute.sum_right _ _ _ fun d hd => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  have hid : i ≠ d := by rintro rfl; exact hv hd
  have hjd : j ≠ d := by rintro rfl; exact hv (h.trans hd)
  by_cases hu : f i = some u
  · have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter fun a => f a = some u := by
      simp [Finset.insert_subset_iff, hu, ← h]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hij]
    refine Commute.add_right (Commute.sum_right _ _ _ fun a ha => ?_) (commute_chord_add hid hjd)
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at ha
    exact commute_chord (Ne.symm ha.2.1) hid (Ne.symm ha.2.2) hjd
  · refine Commute.sum_right _ _ _ fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact commute_chord (by rintro rfl; exact hu ha) hid (by rintro rfl; exact hu (h.trans ha))
      hjd

end HorizontalChordAlgebra

namespace GradedCompletion

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- Series commute if all their components do. -/
theorem commute_of_component {x y : gradedCompletion 𝒜}
    (h : ∀ k l, Commute (component k x) (component l y)) : Commute x y :=
  GradedCompletion.ext fun k => by
    rw [component_mul, component_mul]
    exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun p => by simp [add_comm])
      fun p _ => (h p.1 p.2).eq

/-- The linear term of a power series evaluated at a series without constant term. -/
theorem component_one_evalSeries (x : gradedCompletion 𝒜) (hx : component 0 x = 0)
    (f : PowerSeries R) :
    component 1 (evalSeries x hx f) = PowerSeries.coeff 1 f • component 1 x := by
  rw [component_evalSeries, Finset.sum_range_succ, Finset.sum_range_one]
  simp [component_one]

end GradedCompletion

namespace FiniteType.StrandBlocks

open HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m n : ℕ} {A B C D S T : Finset (Fin m)}
  {Φ : FreeSeries R (Fin 2)}

/-- A permutation of the strands, as an operation on series: the strand `a` is renamed `s a`. -/
def relabel (s : Equiv.Perm (Fin m)) :
    gradedCompletion (degree R m) →ₐ[R] gradedCompletion (degree R m) :=
  strandMapSeries fun c => some (s.symm c)

/-- Renaming by a product of permutations renames by the right factor first. -/
theorem relabel_relabel (s t : Equiv.Perm (Fin m)) (x : gradedCompletion (degree R m)) :
    relabel s (relabel t x) = relabel (s * t) x := by
  rw [relabel, relabel, strandMapSeries_strandMapSeries]
  rfl

/-- Renaming by the identity changes nothing. -/
@[simp]
theorem relabel_one (x : gradedCompletion (degree R m)) : relabel 1 x = x := by
  refine GradedCompletion.ext fun k => ?_
  rw [relabel, component_strandMapSeries']
  refine AlgHom.congr_fun (algHom_ext (g := AlgHom.id R _) fun i j => ?_) _
  rw [strandMap_chord, AlgHom.id_apply, blockChord]
  split_ifs with h
  · subst h; simp
  · simp [Finset.sum_filter, Equiv.Perm.one_def]

/-- The strands over some of the strands of an assignment. -/
def preimage (f : Fin n → Option (Fin m)) (A : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun c => (f c).any fun a => decide (a ∈ A)

/-- Membership in the preimage of a set of strands. -/
theorem mem_preimage {f : Fin n → Option (Fin m)} {A : Finset (Fin m)} {c : Fin n} :
    c ∈ preimage f A ↔ ∃ a ∈ A, f c = some a := by
  cases h : f c <;> simp [preimage, h]

/-- The preimage of a set under a renaming is its image. -/
theorem preimage_relabel (s : Equiv.Perm (Fin m)) (A : Finset (Fin m)) :
    preimage (fun c => some (s.symm c)) A = A.map s.toEmbedding := by
  ext c
  simp [mem_preimage, Finset.mem_map_equiv]

/-- A strand map sends an associator of blocks to that of their preimages. -/
theorem strandMapSeries_assoc (f : Fin n → Option (Fin m)) (A B C : Finset (Fin m)) :
    strandMapSeries f (assoc A B C Φ) =
      assoc (preimage f A) (preimage f B) (preimage f C) Φ := by
  rw [assoc, assoc, strandMapSeries_strandMapSeries]
  congr 2
  funext c
  cases h : f c <;> simp [blockMap, mem_preimage, h]

/-- Renaming sends an associator of blocks to that of their images. -/
theorem relabel_assoc (s : Equiv.Perm (Fin m)) (A B C : Finset (Fin m)) :
    relabel s (assoc A B C Φ) =
      assoc (A.map s.toEmbedding) (B.map s.toEmbedding) (C.map s.toEmbedding) Φ := by
  simp only [relabel, strandMapSeries_assoc, preimage_relabel]

/-- The chord between two strands goes to the chords between their fibres. -/
theorem strandMapSeries_chordSeries (f : Fin n → Option (Fin m)) {i j : Fin m} (h : i ≠ j) :
    strandMapSeries f (chordSeries (R := R) i j) =
      pairChord (Finset.univ.filter fun a => f a = some i)
        (Finset.univ.filter fun b => f b = some j) := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_strandMapSeries', pairChord, chordSeries, component_of]
  simp only [map_sum, chordSeries, component_of]
  split_ifs with hk
  · rw [strandMap_chord, blockChord, if_neg h]
  · simp

/-- The preimage of one strand. -/
@[simp]
theorem preimage_singleton (f : Fin n → Option (Fin m)) (i : Fin m) :
    preimage f {i} = Finset.univ.filter fun a => f a = some i := by
  ext c
  simp [mem_preimage]

/-- The series of a chord has no first end. -/
theorem chordSeries_comm (i j : Fin m) : chordSeries (R := R) i j = chordSeries j i := by
  refine GradedCompletion.ext fun k => ?_
  simp [chordSeries, chord_comm i j]

/-- The chords between two blocks do not depend on their order. -/
theorem pairChord_comm (A B : Finset (Fin m)) :
    pairChord (R := R) A B = pairChord B A := by
  rw [pairChord, pairChord, Finset.sum_comm]
  simp only [chordSeries_comm]

/-- The chords to a union of disjoint blocks split. -/
theorem pairChord_union_right (A : Finset (Fin m)) (h : Disjoint B C) :
    pairChord (R := R) A (B ∪ C) = pairChord A B + pairChord A C := by
  simp only [pairChord, Finset.sum_union h, Finset.sum_add_distrib]

/-- A strand map sends the chords between two disjoint blocks to those between their
preimages. -/
theorem strandMapSeries_pairChord (f : Fin n → Option (Fin m)) (h : Disjoint A B) :
    strandMapSeries f (pairChord (R := R) A B) = pairChord (preimage f A) (preimage f B) := by
  have hd : ∀ X : Finset (Fin m), preimage f X = X.biUnion fun a => preimage f {a} := fun X => by
    ext c
    simp [mem_preimage]
  have hp : ∀ X : Finset (Fin m), (X : Set (Fin m)).PairwiseDisjoint fun a => preimage f {a} :=
    fun X a _ b _ hab => Finset.disjoint_left.2 fun c ha hb => by simp_all
  rw [hd A, hd B, pairChord, pairChord, Finset.sum_biUnion (hp A), map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.sum_biUnion (hp B), map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := by rintro rfl; exact Finset.disjoint_left.1 h ha hb
  simp [strandMapSeries_chordSeries f hab, pairChord]

/-- The assignment of three disjoint blocks has these blocks as its fibres. -/
theorem preimage_blockMap (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    preimage (blockMap A B C) {0} = A ∧ preimage (blockMap A B C) {1} = B ∧
      preimage (blockMap A B C) {2} = C := by
  simp only [Finset.disjoint_left] at hAB hAC hBC
  refine ⟨?_, ?_, ?_⟩ <;> ext c <;>
    simp only [mem_preimage, blockMap, Finset.mem_singleton, exists_eq_left] <;>
    split_ifs <;> simp_all +decide

variable [Algebra ℚ R]

/-- A half-twist depends only on its chords. -/
theorem expHalf_congr {x y : gradedCompletion (degree R m)} (h : x = y) (hx : component 0 x = 0) :
    expHalf x hx = expHalf y (h ▸ hx) := by
  subst h; rfl

/-- A strand map sends the exponential of half a series to that of its image. -/
theorem strandMapSeries_expHalf (f : Fin n → Option (Fin m))
    (x : gradedCompletion (degree R m)) (hx : component 0 x = 0) :
    strandMapSeries f (expHalf x hx) =
      expHalf (strandMapSeries f x) (by rw [component_strandMapSeries', hx, map_zero]) := by
  refine (map_evalSeries (strandMap f) (fun k _ => strandMap_mem_degree f k) _ _ _).trans ?_
  exact evalSeries_congr (map_smul (strandMapSeries f) _ x) _ _

/-- A strand map sends a half-twist of two disjoint blocks to that of their preimages. -/
theorem strandMapSeries_halfBraid (f : Fin n → Option (Fin m)) (h : Disjoint A B) (c : ℤ) :
    strandMapSeries f (halfBraid (R := R) A B c) =
      halfBraid (preimage f A) (preimage f B) c := by
  rw [halfBraid, strandMapSeries_expHalf, halfBraid]
  exact expHalf_congr (by rw [map_smul, strandMapSeries_pairChord f h]) _

/-- Renaming sends a half-twist of two blocks to that of their images. -/
theorem relabel_halfBraid (s : Equiv.Perm (Fin m)) (A B : Finset (Fin m)) (c : ℤ) :
    relabel s (halfBraid (R := R) A B c) =
      halfBraid (A.map s.toEmbedding) (B.map s.toEmbedding) c := by
  rw [relabel, halfBraid, strandMapSeries_expHalf, halfBraid]
  refine expHalf_congr ?_ _
  simp only [map_smul, pairChord, map_sum, Finset.sum_map, Equiv.coe_toEmbedding]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  rcases eq_or_ne a b with rfl | hab
  · refine GradedCompletion.ext fun k => ?_
    rw [component_strandMapSeries']
    simp [chordSeries]
  · rw [strandMapSeries_chordSeries _ hab, pairChord]
    simp [Equiv.symm_apply_eq, Finset.filter_eq']

/-- A half-twist does not depend on the order of its blocks. -/
theorem halfBraid_comm (A B : Finset (Fin m)) (c : ℤ) :
    halfBraid (R := R) A B c = halfBraid B A c :=
  expHalf_congr (by rw [pairChord_comm]) _

/-- Half-twists of the same blocks compose by adding their exponents. -/
theorem halfBraid_mul (A B : Finset (Fin m)) (c d : ℤ) :
    halfBraid (R := R) A B c * halfBraid A B d = halfBraid A B (c + d) := by
  rw [halfBraid, halfBraid, halfBraid, expHalf, expHalf, expHalf,
    ← exp_add_of_commute _ _ ((((Commute.refl (pairChord (R := R) A B)).smul_left _).smul_right
      _).smul_left _ |>.smul_right _)]
  exact exp_congr (by rw [← smul_add, ← add_smul, Int.cast_add]) _

/-- A half-twist of exponent zero is one. -/
@[simp]
theorem halfBraid_zero (A B : Finset (Fin m)) : halfBraid (R := R) A B 0 = 1 := by
  rw [halfBraid, expHalf, exp_congr (y := 0) (by simp)]
  exact exp_zero

/-- A half-twist and its opposite cancel. -/
theorem halfBraid_mul_neg (A B : Finset (Fin m)) (c : ℤ) :
    halfBraid (R := R) A B c * halfBraid A B (-c) = 1 := by
  simp [halfBraid_mul]

/-- The opposite of a half-twist and the half-twist cancel. -/
theorem halfBraid_neg_mul (A B : Finset (Fin m)) (c : ℤ) :
    halfBraid (R := R) A B (-c) * halfBraid A B c = 1 := by
  simp [halfBraid_mul]

/-- A half-twist starts with one. -/
theorem component_zero_halfBraid (A B : Finset (Fin m)) (c : ℤ) :
    component 0 (halfBraid (R := R) A B c) = 1 := by
  simp [halfBraid, expHalf, exp, component_zero_evalSeries]

/-- The linear part of a half-twist. -/
theorem component_one_halfBraid (A B : Finset (Fin m)) (c : ℤ) :
    component 1 (halfBraid (R := R) A B c) =
      ((c : R) * algebraMap ℚ R (1 / 2)) • component 1 (pairChord A B) := by
  rw [halfBraid, expHalf, exp, component_one_evalSeries, map_smul, map_smul, smul_smul, smul_smul]
  simp [mul_comm]

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The constant term of an associator of blocks is one. -/
theorem component_zero_assoc (A B C : Finset (Fin m)) : component 0 (assoc A B C Φ) = 1 := by
  rw [assoc, component_strandMapSeries', component_onThreeStrands, hΦ.isGroupLike.1, map_one,
    map_one]

/-- An associator of blocks has no linear term. -/
theorem component_one_assoc (A B C : Finset (Fin m)) : component 1 (assoc A B C Φ) = 0 := by
  have h1 : component 1 Φ = 0 := by
    rw [FreeSeries.component_eq_sum, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [Equiv.funUnique, uniqueElim, hΦ.linear_eq_zero]
  rw [assoc, component_strandMapSeries', component_onThreeStrands, h1, map_zero, map_zero]

/-- The reversed associator is inverse to the associator. -/
theorem assoc_mul_rev (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    assoc A B C Φ * assoc C B A Φ = 1 := by
  have h := congrArg (strandMapSeries (blockMap A B C)) hΦ.skew
  rw [map_mul, map_one, strandMapSeries_strandMapSeries] at h
  convert h using 2
  · rfl
  · rw [assoc]
    congr 2
    funext c
    simp only [Finset.disjoint_left] at hAB hAC hBC
    simp only [blockMap]
    split_ifs <;> simp_all +decide

/-- The pentagon for four disjoint blocks. -/
theorem assoc_pentagon (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hCD : Disjoint C D) :
    assoc B C D Φ * assoc A (B ∪ C) D Φ * assoc A B C Φ =
      assoc A B (C ∪ D) Φ * assoc (A ∪ B) C D Φ := by
  simp only [Finset.disjoint_left] at hAB hAC hAD hBC hCD
  let f : Fin m → Option (Fin 4) := fun a =>
    if a ∈ A then some 0 else if a ∈ B then some 1 else if a ∈ C then some 2
    else if a ∈ D then some 3 else none
  have h := congrArg (strandMapSeries f) hΦ.pentagon
  simp only [pentagonLeft, pentagonRight, map_mul, strandMapSeries_strandMapSeries] at h
  convert h using 3 <;>
    · rw [assoc]
      congr 2
      funext c
      simp only [blockMap, f, Finset.mem_union]
      split_ifs <;> simp_all +decide

/-- The hexagon for three disjoint blocks. -/
theorem assoc_hexagon (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    assoc B C A Φ * halfBraid A (B ∪ C) 1 * assoc A B C Φ =
      halfBraid A C 1 * assoc B A C Φ * halfBraid A B 1 := by
  obtain ⟨h0, h1, h2⟩ := preimage_blockMap hAB hAC hBC
  rw [preimage_singleton] at h0 h1 h2
  have h := congrArg (strandMapSeries (blockMap A B C)) hΦ.hexagon
  simp only [hexagonLeft, hexagonRight, map_mul, strandMapSeries_strandMapSeries,
    strandMapSeries_expHalf] at h
  have hd : ∀ {X Y Z : Finset (Fin m)} (g : Fin 3 → Option (Fin 3)),
      (∀ c, (blockMap A B C c).bind g = blockMap X Y Z c) →
      strandMapSeries (fun c => (blockMap A B C c).bind g) (onThreeStrands Φ) = assoc X Y Z Φ :=
    fun g e => by rw [assoc, funext e]
  simp only [Finset.disjoint_left] at hAB hAC hBC
  rw [hd (X := B) (Y := C) (Z := A) _ fun c => by simp only [blockMap]; split_ifs <;> simp_all,
    hd (X := B) (Y := A) (Z := C) _ fun c => by simp only [blockMap]; split_ifs <;> simp_all] at h
  convert h using 3
  all_goals first
    | rfl
    | (rw [halfBraid]
       refine expHalf_congr ?_ _
       simp [map_add, strandMapSeries_chordSeries, h0, h1, h2,
         pairChord_union_right A (Finset.disjoint_left.2 hBC)])

/-- The half-twist of a block past two others is that past the first followed by that past the
second, regrouped by associators. -/
theorem assoc_hexagon' (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    halfBraid A (B ∪ C) 1 = assoc A B C Φ * halfBraid A B 1 * assoc C A B Φ *
      halfBraid A C 1 * assoc B C A Φ := by
  have h := assoc_hexagon hΦ hAC hAB hBC.symm
  calc halfBraid A (B ∪ C) 1
      = assoc A B C Φ * assoc C B A Φ * halfBraid A (C ∪ B) 1 *
          (assoc A C B Φ * assoc B C A Φ) := by
        rw [assoc_mul_rev hΦ hAB hAC hBC, assoc_mul_rev hΦ hAC hAB hBC.symm, Finset.union_comm]
        simp
    _ = assoc A B C Φ * (assoc C B A Φ * halfBraid A (C ∪ B) 1 * assoc A C B Φ) *
          assoc B C A Φ := by simp only [mul_assoc]
    _ = _ := by rw [h]; simp only [mul_assoc]

/-- An associator with an empty first block is one. -/
theorem assoc_empty_left : assoc ∅ B C Φ = 1 := by
  have e := congrArg (strandMapSeries fun a => if a ∈ B then some (0 : Fin 2)
    else if a ∈ C then some 1 else none) (deleteStrand_onThreeStrands hΦ 0)
  rw [strandMapSeries_strandMapSeries, map_one] at e
  rw [← e, assoc]
  congr 2
  funext c
  simp only [blockMap]
  split_ifs <;> simp_all +decide

/-- An associator with an empty middle block is one. -/
theorem assoc_empty_middle : assoc A ∅ C Φ = 1 := by
  have e := congrArg (strandMapSeries fun a => if a ∈ A then some (0 : Fin 2)
    else if a ∈ C then some 1 else none) (deleteStrand_onThreeStrands hΦ 1)
  rw [strandMapSeries_strandMapSeries, map_one] at e
  rw [← e, assoc]
  congr 2
  funext c
  simp only [blockMap]
  split_ifs <;> simp_all +decide

/-- An associator with an empty last block is one. -/
theorem assoc_empty_right : assoc A B ∅ Φ = 1 := by
  have e := congrArg (strandMapSeries fun a => if a ∈ A then some (0 : Fin 2)
    else if a ∈ B then some 1 else none) (deleteStrand_onThreeStrands hΦ 2)
  rw [strandMapSeries_strandMapSeries, map_one] at e
  rw [← e, assoc]
  congr 2
  funext c
  simp only [blockMap]
  split_ifs <;> simp_all +decide

omit hΦ

section Inside

omit [Algebra ℚ R]

/-- A chord between strands of a set is built inside the set. -/
theorem chord_mem_chordsInside {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) :
    chord i j ∈ chordsInside (R := R) S :=
  Algebra.subset_adjoin ⟨i, hi, j, hj, rfl⟩

/-- More strands carry more chord words. -/
theorem chordsInside_mono (h : S ⊆ T) : chordsInside (R := R) S ≤ chordsInside T :=
  Algebra.adjoin_mono fun _ ⟨i, hi, j, hj, e⟩ => ⟨i, h hi, j, h hj, e⟩

/-- More strands carry more series. -/
theorem seriesInside_mono (h : S ⊆ T) : seriesInside (R := R) S ≤ seriesInside T :=
  fun _ hx k => chordsInside_mono h (hx k)

/-- A strand map lands inside any set that contains all the strands which it assigns. -/
theorem strandMapSeries_mem_seriesInside (f : Fin m → Option (Fin n))
    (hf : ∀ c, f c ≠ none → c ∈ S) (x : gradedCompletion (degree R n)) :
    strandMapSeries f x ∈ seriesInside (R := R) S := by
  intro k
  rw [component_strandMapSeries']
  refine algHom_mem _ _ (fun i j => ?_) _
  rw [strandMap_chord, blockChord]
  split_ifs
  · exact zero_mem _
  · refine sum_mem fun a ha => sum_mem fun b hb => chord_mem_chordsInside (hf a ?_) (hf b ?_) <;>
      simp_all

/-- An associator is built from chords inside the union of its blocks. -/
theorem assoc_mem_seriesInside (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) :
    assoc A B C Φ ∈ seriesInside (R := R) S :=
  strandMapSeries_mem_seriesInside _ (fun c hc => by
    simp only [blockMap] at hc
    split_ifs at hc with h₁ h₂ h₃
    exacts [hA h₁, hB h₂, hC h₃, (hc rfl).elim]) _

/-- The chords between two blocks are built inside any set containing both. -/
theorem pairChord_mem_seriesInside (hA : A ⊆ S) (hB : B ⊆ S) :
    pairChord A B ∈ seriesInside (R := R) S := by
  refine sum_mem fun a ha => sum_mem fun b hb k => ?_
  simp only [chordSeries, component_of]
  split_ifs
  · exact chord_mem_chordsInside (hA ha) (hB hb)
  · exact zero_mem _

/-- Evaluating a power series at a series built inside a set stays inside it. -/
theorem evalSeries_mem_seriesInside {x : gradedCompletion (degree R m)}
    (hx : x ∈ seriesInside (R := R) S) (h0 : component 0 x = 0) (f : PowerSeries R) :
    evalSeries x h0 f ∈ seriesInside (R := R) S := fun k => by
  rw [component_evalSeries]
  exact sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem hx i k) _

/-- Series built inside a set on which an assignment is constant commute with its image. -/
theorem commute_strandMapSeries (f : Fin m → Option (Fin n))
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b) {x : gradedCompletion (degree R m)}
    (hx : x ∈ seriesInside (R := R) S) (y : gradedCompletion (degree R n)) :
    Commute x (strandMapSeries f y) := by
  refine commute_of_component fun k l => ?_
  rw [component_strandMapSeries']
  have hz := hx k
  revert hz
  generalize component k x = z
  intro hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hz
    exact commute_chord_strandMap f (hf i hi j hj) _
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | add a b _ _ ha hb => exact ha.add_left hb
  | mul a b _ _ ha hb => exact ha.mul_left hb

/-- A series built inside one of three disjoint blocks commutes with their associator. -/
theorem commute_assoc_of_mem {x : gradedCompletion (degree R m)}
    (hx : x ∈ seriesInside (R := R) S) (hS : S ⊆ A ∨ S ⊆ B ∨ S ⊆ C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) : Commute x (assoc A B C Φ) := by
  refine commute_strandMapSeries _ (fun a ha b hb => ?_) hx _
  simp only [Finset.disjoint_left] at hAB hAC hBC
  rcases hS with h | h | h <;>
    · have := h ha
      have := h hb
      simp only [blockMap]
      split_ifs <;> simp_all +decide

/-- Series built inside disjoint sets commute. -/
theorem commute_of_disjoint {x y : gradedCompletion (degree R m)}
    (hx : x ∈ seriesInside (R := R) S) (hy : y ∈ seriesInside (R := R) T) (h : Disjoint S T) :
    Commute x y := by
  refine commute_of_component fun k l => ?_
  have hz := hx k
  revert hz
  generalize component k x = z
  intro hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hz
    have hw := hy l
    revert hw
    generalize component l y = w
    intro hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      exact commute_chord (fun e => Finset.disjoint_left.1 h hi (e ▸ hu))
        (fun e => Finset.disjoint_left.1 h hi (e ▸ hv))
        (fun e => Finset.disjoint_left.1 h hj (e ▸ hu))
        (fun e => Finset.disjoint_left.1 h hj (e ▸ hv))
    | algebraMap r => exact Algebra.commute_algebraMap_right r _
    | add a b _ _ ha hb => exact ha.add_right hb
    | mul a b _ _ ha hb => exact ha.mul_right hb
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | add a b _ _ ha hb => exact ha.add_left hb
  | mul a b _ _ ha hb => exact ha.mul_left hb

end Inside

/-- A half-twist is built from chords inside the union of its two blocks. -/
theorem halfBraid_mem_seriesInside (hA : A ⊆ S) (hB : B ⊆ S) (c : ℤ) :
    halfBraid A B c ∈ seriesInside (R := R) S :=
  evalSeries_mem_seriesInside
    (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (pairChord_mem_seriesInside hA hB) _) _) _ _

/-- A series built inside one of two disjoint blocks commutes with their half-twist. -/
theorem commute_halfBraid_of_mem {x : gradedCompletion (degree R m)}
    (hx : x ∈ seriesInside (R := R) S) (hS : S ⊆ A ∨ S ⊆ B) (hAB : Disjoint A B) (c : ℤ) :
    Commute x (halfBraid A B c) := by
  have e : halfBraid (R := R) A B c =
      strandMapSeries (blockMap A B ∅) (halfBraid ({0} : Finset (Fin 3)) {1} c) := by
    obtain ⟨h0, h1, -⟩ := preimage_blockMap hAB (Finset.disjoint_empty_right A)
      (Finset.disjoint_empty_right B)
    rw [strandMapSeries_halfBraid _ (by decide), h0, h1]
  rw [e]
  refine commute_strandMapSeries _ (fun a ha b hb => ?_) hx _
  simp only [Finset.disjoint_left] at hAB
  rcases hS with h | h <;>
    · have := h ha
      have := h hb
      simp only [blockMap]
      split_ifs <;> simp_all +decide

end FiniteType.StrandBlocks

end Canon

end
