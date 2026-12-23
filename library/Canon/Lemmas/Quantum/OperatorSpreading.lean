import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Quantum.QubitSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.List.FinRange

/-!
# How far unitaries spread the supports of operators

Conjugating by a unitary built from gates of small diameter enlarges the support of an operator by
no more than the sum of the diameters of the gates met on the way. This file states this light-cone
bound as the property `Quantum.Spreads dist ρ U`: conjugation by `U` or by its adjoint carries an
operator supported on `A` to one supported on the `ρ`-neighbourhood of `A`. The property composes
additively, holds with `ρ = 0` for strings of Pauli operators, and therefore passes to commutators
with such strings at the cost of doubling `ρ`.

## Main results

* `Quantum.spreads_layer_prod`, `Quantum.spreads_list_prod`: light cones of layers and of circuits.
* `Quantum.Spreads.supportedOn_commutator`: the support of a commutator with a Pauli string.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `ρ`-neighbourhood of a set `A` of qubits for a distance `dist`. -/
def ballOf (dist : ι → ι → ℕ) (ρ : ℕ) (A : Finset ι) : Finset ι :=
  {i | ∃ a ∈ A, dist a i ≤ ρ}

omit [DecidableEq ι] in
/-- Membership in a neighbourhood. -/
theorem mem_ballOf {dist : ι → ι → ℕ} {ρ : ℕ} {A : Finset ι} {i : ι} :
    i ∈ ballOf dist ρ A ↔ ∃ a ∈ A, dist a i ≤ ρ := by
  simp [ballOf]

omit [DecidableEq ι] in
/-- A set lies in each of its neighbourhoods. -/
theorem subset_ballOf {dist : ι → ι → ℕ} (hself : ∀ a, dist a a = 0) (ρ : ℕ) (A : Finset ι) :
    A ⊆ ballOf dist ρ A :=
  fun a ha => mem_ballOf.mpr ⟨a, ha, by simp [hself]⟩

omit [DecidableEq ι] in
/-- Neighbourhoods grow with the radius. -/
theorem ballOf_mono {dist : ι → ι → ℕ} {ρ σ : ℕ} (h : ρ ≤ σ) (A : Finset ι) :
    ballOf dist ρ A ⊆ ballOf dist σ A := fun i hi => by
  obtain ⟨a, ha, hd⟩ := mem_ballOf.mp hi
  exact mem_ballOf.mpr ⟨a, ha, hd.trans h⟩

omit [DecidableEq ι] in
/-- The `ρ`-neighbourhood of the `σ`-neighbourhood lies in the `(σ + ρ)`-neighbourhood. -/
theorem ballOf_ballOf_subset {dist : ι → ι → ℕ}
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) (ρ σ : ℕ) (A : Finset ι) :
    ballOf dist ρ (ballOf dist σ A) ⊆ ballOf dist (σ + ρ) A := fun i hi => by
  obtain ⟨b, hb, hbi⟩ := mem_ballOf.mp hi
  obtain ⟨a, ha, hab⟩ := mem_ballOf.mp hb
  exact mem_ballOf.mpr ⟨a, ha, (htri a b i).trans (Nat.add_le_add hab hbi)⟩

/-- Conjugation by `U` and by its adjoint carries every operator supported on a set `A` to an
operator supported on the `ρ`-neighbourhood of `A`. -/
def Spreads (dist : ι → ι → ℕ) (ρ : ℕ) (U : QubitSpace ι →L[ℂ] QubitSpace ι) : Prop :=
  ∀ (A : Finset ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι), SupportedOn A O →
    SupportedOn (ballOf dist ρ A) (U * O * star U) ∧
      SupportedOn (ballOf dist ρ A) (star U * O * U)

variable {dist : ι → ι → ℕ} {ρ σ : ℕ} {U V K P : QubitSpace ι →L[ℂ] QubitSpace ι}

/-- The adjoint spreads as far as the operator. -/
theorem Spreads.star (h : Spreads dist ρ U) : Spreads dist ρ (star U) := fun A O hO => by
  obtain ⟨h1, h2⟩ := h A O hO
  rw [star_star]
  exact ⟨h2, h1⟩

/-- Spreading bounds may be weakened. -/
theorem Spreads.mono (h : Spreads dist ρ U) (hρ : ρ ≤ σ) : Spreads dist σ U := fun A O hO =>
  ⟨(h A O hO).1.mono (ballOf_mono hρ A), (h A O hO).2.mono (ballOf_mono hρ A)⟩

/-- Spreading bounds add under products. -/
theorem Spreads.mul (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hU : Spreads dist ρ U) (hV : Spreads dist σ V) : Spreads dist (ρ + σ) (U * V) := by
  intro A O hO
  have e1 : U * V * O * Star.star (U * V) = U * (V * O * Star.star V) * Star.star U := by
    simp only [star_mul, mul_assoc]
  have e2 : Star.star (U * V) * O * (U * V) = Star.star V * (Star.star U * O * U) * V := by
    simp only [star_mul, mul_assoc]
  rw [e1, e2]
  exact ⟨((hU _ _ (hV A O hO).1).1).mono
      ((ballOf_ballOf_subset htri ρ σ A).trans (ballOf_mono (Nat.add_comm σ ρ).le A)),
    ((hV _ _ (hU A O hO).2).2).mono (ballOf_ballOf_subset htri σ ρ A)⟩

/-- A multiple by a phase spreads as far as the operator. -/
theorem Spreads.smul (h : Spreads dist ρ U) (c : ℂ) : Spreads dist ρ (c • U) := by
  intro A O hO
  have e1 : c • U * O * Star.star (c • U) = (c * Star.star c) • (U * O * Star.star U) := by
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have e2 : Star.star (c • U) * O * (c • U) = (Star.star c * c) • (Star.star U * O * U) := by
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [e1, e2]
  exact ⟨(h A O hO).1.smul _, (h A O hO).2.smul _⟩

/-- The identity does not spread supports. -/
theorem spreads_one (hself : ∀ a, dist a a = 0) (ρ : ℕ) : Spreads dist ρ (1 :
    QubitSpace ι →L[ℂ] QubitSpace ι) :=
  fun A O hO => by
    simp only [star_one, one_mul, mul_one]
    exact ⟨hO.mono (subset_ballOf hself ρ A), hO.mono (subset_ballOf hself ρ A)⟩

/-- A product of unitaries that each spread by `ρ` spreads by `ρ` times their number. -/
theorem spreads_list_prod (hself : ∀ a, dist a a = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) :
    ∀ l : List (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)), (∀ u ∈ l, Spreads dist ρ (u :
        QubitSpace ι →L[ℂ] QubitSpace ι)) →
      Spreads dist (l.length * ρ) (l.prod : QubitSpace ι →L[ℂ] QubitSpace ι)
  | [], _ => by simpa using spreads_one hself (0 * ρ)
  | u :: l, h => by
    have h1 := Spreads.mul htri (h u List.mem_cons_self)
      (spreads_list_prod hself htri l fun v hv => h v (List.mem_cons_of_mem u hv))
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact h1

/-- The support of a conjugate by a product of commuting gates on pairwise disjoint sets `A j`:
an operator supported on `S` goes to one supported on `S` and the sets `A j` that meet `S`. -/
theorem supportedOn_layer_conj {κ : Type*} [DecidableEq κ] (g : κ → unitary
    (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A : κ → Finset ι) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hg : ∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) {S : Finset ι} {O :
        QubitSpace ι →L[ℂ] QubitSpace ι} (hO : SupportedOn S O) :
    ∀ l : List κ, l.Nodup →
      SupportedOn (S ∪ (l.toFinset.filter fun j => ¬Disjoint (A j) S).biUnion A)
        ((l.map g).prod * O * star ((l.map g).prod : QubitSpace ι →L[ℂ] QubitSpace ι))
  | [], _ => by simpa using hO
  | j :: l, hl => by
    obtain ⟨hjl, hl'⟩ := List.nodup_cons.mp hl
    have ih := supportedOn_layer_conj g A hA hg hO l hl'
    set B := S ∪ (l.toFinset.filter fun i => ¬Disjoint (A i) S).biUnion A with hB
    set O' := (l.map g).prod * O * star ((l.map g).prod : QubitSpace ι →L[ℂ] QubitSpace ι) with hO'
    have e : ((j :: l).map g).prod * O * star (((j :: l).map g).prod :
        QubitSpace ι →L[ℂ] QubitSpace ι) =
        g j * O' * star (g j : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      simp only [hO', List.map_cons, List.prod_cons, Submonoid.coe_mul, star_mul, mul_assoc]
    rw [e]
    by_cases hd : Disjoint (A j) S
    · have hdB : Disjoint (A j) B := by
        rw [hB, Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        refine ⟨hd, fun i hi => hA ?_⟩
        rintro rfl
        exact hjl (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1)
      rw [((hg j).commute_of_disjoint ih hdB).eq, mul_assoc, Unitary.mul_star_self_of_mem (g j).2,
        mul_one]
      refine ih.mono (Finset.union_subset_union subset_rfl
        (Finset.biUnion_subset_biUnion_of_subset_left A ?_))
      exact Finset.filter_subset_filter _ fun i hi => by simp [List.mem_toFinset.mp hi]
    · refine (((hg j).mul ih).mul (hg j).star).mono ?_
      intro i hi
      simp only [hB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
        List.mem_cons] at hi ⊢
      rcases hi with (h | h | ⟨k, ⟨hk, hkS⟩, hik⟩) | h
      · exact Or.inr ⟨j, ⟨Or.inl rfl, hd⟩, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, ⟨Or.inr hk, hkS⟩, hik⟩
      · exact Or.inr ⟨j, ⟨Or.inl rfl, hd⟩, h⟩

/-- A layer of gates on pairwise disjoint sets of diameter at most `w` spreads supports by at most
`w`. -/
theorem spreads_layer_prod {κ : Type*} (hself : ∀ a, dist a a = 0) {w : ℕ} (g : κ → unitary
    (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A : κ → Finset ι) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hg : ∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) (hw : ∀ j, ∀ a ∈ A j,
        ∀ b ∈ A j, dist a b ≤ w)
    (l : List κ) (hl : l.Nodup) : Spreads dist w ((l.map g).prod : QubitSpace ι →L[ℂ] QubitSpace ι)
        := by
  classical
  intro S O hO
  have hsub : ∀ l' : List κ, S ∪ (l'.toFinset.filter fun j => ¬Disjoint (A j) S).biUnion A ⊆
      ballOf dist w S := fun l' => by
    refine Finset.union_subset (subset_ballOf hself w S) fun i hi => ?_
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨a, haj, haS⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
    exact mem_ballOf.mpr ⟨a, haS, hw j a haj i hij⟩
  refine ⟨(supportedOn_layer_conj g A hA hg hO l hl).mono (hsub l), ?_⟩
  have hstar : ∀ l' : List κ,
      star ((l'.map g).prod) = (l'.reverse.map fun j => star (g j)).prod := by
    intro l'
    induction l' with
    | nil => simp
    | cons j t ih =>
      rw [List.map_cons, List.prod_cons, star_mul, ih, List.reverse_cons, List.map_append,
        List.prod_append]
      simp
  have h2 := supportedOn_layer_conj (fun j => star (g j)) A hA
    (fun j => (hg j).star) hO l.reverse (List.nodup_reverse.mpr hl)
  rw [← hstar l, Unitary.coe_star, star_star] at h2
  exact h2.mono (hsub l.reverse)

/-- A layer of gates, indexed by `Fin m`, of diameter at most `w` spreads supports by at most
`w`. -/
theorem spreads_ofFn_prod (hself : ∀ a, dist a a = 0) {w m : ℕ} (g : Fin m → unitary
    (QubitSpace ι →L[ℂ] QubitSpace ι))
    (A : Fin m → Finset ι) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hg : ∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) (hw : ∀ j, ∀ a ∈ A j,
        ∀ b ∈ A j, dist a b ≤ w) :
    Spreads dist w ((List.ofFn g).prod : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  rw [List.ofFn_eq_map]
  exact spreads_layer_prod hself g A hA hg hw _ (List.nodup_finRange m)

/-- An `x`-string does not spread supports. -/
theorem spreads_pauliXString (hself : ∀ a, dist a a = 0) (c : ι → ZMod 2) :
    Spreads dist 0 (pauliXString c) := by
  intro A O hO
  have hmat : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliXString c) =
      Matrix.of fun x y : ι → ZMod 2 => if x = y + c then (1 : ℂ) else 0 := by
    simp [pauliXString]
  have hconj : SupportedOn A (pauliXString c * O * pauliXString c) := by
    rw [supportedOn_iff] at hO ⊢
    have hentry : ∀ x y,
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliXString c * O * pauliXString c) x y =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (x + c) (y + c) := by
      intro x y
      simp only [map_mul, hmat, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (y + c), Finset.sum_eq_single (x + c)]
      · simp [add_assoc, ZModModule.add_self]
      · intro z _ hz
        rw [if_neg fun he => hz (eq_add_iff_eq_add.mp he), zero_mul]
      · simp
      · intro z _ hz
        rw [if_neg hz, mul_zero]
      · simp
    simp only [hentry]
    refine ⟨fun x y hxy => hO.1 _ _ fun h => hxy fun i hi => ?_, fun x y t ht => ?_⟩
    · simpa using h i hi
    · rw [add_right_comm x, add_right_comm y, hO.2 _ _ t ht]
  rw [star_pauliXString]
  exact ⟨hconj.mono (subset_ballOf hself 0 A), hconj.mono (subset_ballOf hself 0 A)⟩

/-- A `z`-string does not spread supports. -/
theorem spreads_pauliZString (hself : ∀ a, dist a a = 0) (c : ι → ZMod 2) :
    Spreads dist 0 (pauliZString c) := by
  intro A O hO
  have hmat : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZString c) =
      Matrix.diagonal fun x : ι → ZMod 2 => if c ⬝ᵥ x = 0 then (1 : ℂ) else -1 := by
    simp [pauliZString]
  have hconj : SupportedOn A (pauliZString c * O * pauliZString c) := by
    rw [supportedOn_iff] at hO ⊢
    have hentry : ∀ x y,
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZString c * O * pauliZString c) x y =
        (if c ⬝ᵥ (x + y) = 0 then 1 else -1) * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y := by
      intro x y
      simp only [map_mul, hmat, Matrix.mul_diagonal, Matrix.diagonal_mul, dotProduct_add]
      rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) (c ⬝ᵥ x) with hx | hx <;>
        rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) (c ⬝ᵥ y) with hy | hy <;>
        simp [hx, hy, (by decide : (1 : ZMod 2) + 1 = 0)]
    simp only [hentry]
    refine ⟨fun x y hxy => by rw [hO.1 x y hxy, mul_zero], fun x y t ht => ?_⟩
    rw [hO.2 x y t ht, add_add_add_comm x t y t, ZModModule.add_self, add_zero]
  rw [star_pauliZString]
  exact ⟨hconj.mono (subset_ballOf hself 0 A), hconj.mono (subset_ballOf hself 0 A)⟩

/-- A multiple of a product of an `x`-string and a `z`-string does not spread supports. -/
theorem spreads_pauli (hself : ∀ a, dist a a = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) (z : ℂ) (a b : ι → ZMod 2) :
    Spreads dist 0 (z • (pauliXString a * pauliZString b)) :=
  ((spreads_pauliXString hself a).mul htri (spreads_pauliZString hself b)).smul z

/-- Conjugation by a multiple of a product of an `x`-string and a `z`-string keeps every
support, qubit by qubit. -/
theorem supportedOn_pauli_conj {A : Finset ι} {O : QubitSpace ι →L[ℂ] QubitSpace ι}
    (hO : SupportedOn A O) (z : ℂ) (a b : ι → ZMod 2) :
    SupportedOn A (star (z • (pauliXString a * pauliZString b)) * O *
      (z • (pauliXString a * pauliZString b))) := by
  let d : ι → ι → ℕ := fun i j => if i = j then 0 else 1
  have htri : ∀ i j k, d i k ≤ d i j + d j k := fun i j k => by
    dsimp only [d]
    split_ifs <;> first | omega | simp_all
  refine ((spreads_pauli (dist := d) (fun i => if_pos rfl) htri z a b A O hO).2).mono fun i hi => ?_
  obtain ⟨j, hj, hd⟩ := mem_ballOf.mp hi
  by_cases hji : j = i
  · exact hji ▸ hj
  · simp [d, hji] at hd

/-- The commutator of `K` with an operator that does not spread spreads by at most twice the
bound of `K`. -/
theorem Spreads.commutator (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hP : Spreads dist 0 P) (hK : Spreads dist ρ K) :
    Spreads dist (2 * ρ) (Star.star P * K * P * Star.star K) :=
  (((hP.star.mul htri hK).mul htri hP).mul htri hK.star).mono (by omega)

/-- For `K` supported on `S` and spreading by at most `ρ`, and `P` supported on `T` such that
conjugation by `P` keeps supports, the commutator of the two is supported on the part of `S`
within distance `ρ` of `T`. -/
theorem Spreads.supportedOn_commutator (hself : ∀ a, dist a a = 0)
    (hP : ∀ (A : Finset ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι),
      SupportedOn A O → SupportedOn A (Star.star P * O * P))
    (hK : Spreads dist ρ K) {S T : Finset ι} (hKS : SupportedOn S K) (hPT : SupportedOn T P) :
    SupportedOn (S ∩ ballOf dist ρ T) (Star.star P * K * P * Star.star K) := by
  refine SupportedOn.inter ?_ ?_
  · exact ((hP S K hKS).mul hKS.star).mono (by simp)
  · have e : Star.star P * K * P * Star.star K = Star.star P * (K * P * Star.star K) := by
      simp only [mul_assoc]
    rw [e]
    exact (hPT.star.mul (hK T P hPT).1).mono
      (Finset.union_subset (subset_ballOf hself ρ T) subset_rfl)

end Quantum
