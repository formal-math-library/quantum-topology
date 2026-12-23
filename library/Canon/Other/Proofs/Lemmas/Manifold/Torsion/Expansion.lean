import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlockSwap
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Elementary expansions of based chain complexes

The expansion of a based complex adds elementary pairs of basis vectors, each in two adjacent
degrees with the differential carrying the upper one to the lower. It has the same homology, and
its sign-refined torsion differs by a sign that only depends on the ranks.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

/-- The number of the upper vectors of the pairs in a degree. -/
@[reducible]
def pairTops (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => r i

section CommRing

variable {R : Type*} [CommRing R] (C : BasedChainComplex R) (r : ℕ → ℕ) {L : ℕ}

/-- The rank of the expansion. -/
abbrev expandRank (i : ℕ) : ℕ :=
  r i + C.rank i + pairTops r i

/-- The three groups of basis vectors of the expansion: bottoms of pairs, old vectors, tops. -/
def expandPart (i : ℕ) :
    Fin (C.expandRank r i) ≃ (Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- The differential of the expansion, by groups of basis vectors. -/
def expandMatrix (i : ℕ) :
    Matrix ((Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i))
      ((Fin (r (i + 1)) ⊕ Fin (C.rank (i + 1))) ⊕ Fin (pairTops r (i + 1))) R :=
  fromBlocks (fromBlocks 0 0 0 (C.differential i))
    (Matrix.of (Sum.elim (fun k j => if (k : ℕ) = j then 1 else 0) 0)) 0 0

/-- The matrices of the expansion compose to zero. -/
theorem expandMatrix_mul (i : ℕ) : C.expandMatrix r i * C.expandMatrix r (i + 1) = 0 := by
  have h : (fromBlocks (0 : Matrix (Fin (r i)) (Fin (r (i + 1))) R) 0 0 (C.differential i)) *
      (Matrix.of (Sum.elim (fun (k : Fin (r (i + 1))) (j : Fin (pairTops r (i + 2))) =>
        if (k : ℕ) = j then (1 : R) else 0) 0) :
        Matrix (Fin (r (i + 1)) ⊕ Fin (C.rank (i + 1))) (Fin (pairTops r (i + 2))) R) = 0 := by
    ext k j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases k with k | k <;> simp
  simp [expandMatrix, fromBlocks_multiply, C.differential_mul i, h]

/-- The expansion of a based complex by elementary pairs. -/
@[reducible]
def expand (hL : C.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0) : BasedChainComplex R where
  length := L
  rank := C.expandRank r
  rank_eq_zero i hi := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [expandRank, pairTops, hr _ hi.le, hr j (by omega), C.rank_eq_zero _ (hL.trans_lt hi)]
  differential i := (C.expandMatrix r i).submatrix (C.expandPart r i) (C.expandPart r (i + 1))
  differential_mul i := by
    rw [Matrix.submatrix_mul_equiv, expandMatrix_mul]
    rfl

variable {C r}

/-- The chain of the expansion with given components. -/
def join {i : ℕ} (a : Fin (r i) → R) (c : C.Chains i) (b : Fin (pairTops r i) → R) :
    Fin (C.expandRank r i) → R :=
  fun k => Sum.elim (Sum.elim a c) b (C.expandPart r i k)

/-- Every chain of the expansion is given by its three components. -/
theorem join_surjective {i : ℕ} (x : Fin (C.expandRank r i) → R) :
    ∃ a c b, join (C := C) (r := r) a c b = x :=
  ⟨fun j => x ((C.expandPart r i).symm (.inl (.inl j))),
    fun j => x ((C.expandPart r i).symm (.inl (.inr j))),
    fun j => x ((C.expandPart r i).symm (.inr j)), funext fun k => by
      conv_rhs => rw [← (C.expandPart r i).symm_apply_apply k]
      rw [join]
      rcases C.expandPart r i k with (j | j) | j <;> rfl⟩

/-- The components of a chain of the expansion are determined by it. -/
theorem join_inj {i : ℕ} {a a' : Fin (r i) → R} {c c' : C.Chains i}
    {b b' : Fin (pairTops r i) → R} (h : join a c b = join a' c' b') :
    a = a' ∧ c = c' ∧ b = b' := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · simpa [join] using congrFun h ((C.expandPart r i).symm (.inl (.inl j)))
  · simpa [join] using congrFun h ((C.expandPart r i).symm (.inl (.inr j)))
  · simpa [join] using congrFun h ((C.expandPart r i).symm (.inr j))

/-- The components add. -/
theorem join_add {i : ℕ} (a a' : Fin (r i) → R) (c c' : C.Chains i)
    (b b' : Fin (pairTops r i) → R) :
    join a c b + join a' c' b' = join (a + a') (c + c') (b + b') := by
  funext k
  simp only [join, Pi.add_apply]
  rcases C.expandPart r i k with (j | j) | j <;> rfl

/-- The chain with zero components is zero. -/
theorem join_zero {i : ℕ} : join (C := C) (r := r) (i := i) (R := R) 0 0 0 = 0 := by
  funext k
  simp only [join]
  rcases C.expandPart r i k with (j | j) | j <;> rfl

variable (hL : C.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)

/-- The differential of the expansion moves tops to bottoms and is the old one on the rest. -/
theorem d_join (i : ℕ) (a : Fin (r (i + 1)) → R) (c : C.Chains (i + 1))
    (b : Fin (pairTops r (i + 1)) → R) :
    (C.expand r hL hr).d i (join a c b) = join (r := r) (i := i) b (C.d i c) 0 := by
  funext k
  change ((C.expandMatrix r i).submatrix (C.expandPart r i) (C.expandPart r (i + 1)) *ᵥ
    join a c b) k = _
  rw [show join (C := C) (r := r) a c b = Sum.elim (Sum.elim a c) b ∘ C.expandPart r (i + 1) from
    rfl, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]
  simp only [Function.comp_apply, join, expandMatrix, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
  rcases C.expandPart r i k with (j | j) | j
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply, zero_add, mulVec, dotProduct]
    rw [Finset.sum_eq_single (⟨j, j.2⟩ : Fin (pairTops r (i + 1)))
      (fun q _ hq => by simp [show (j : ℕ) ≠ q from fun h => hq (Fin.ext h.symm)])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp [d, mulVec, dotProduct]
  · simp

/-- The inclusion of a complex in its expansion, on chains. -/
def expandIncl (i : ℕ) : C.Chains i →ₗ[R] (C.expand r hL hr).Chains i where
  toFun c := join 0 c 0
  map_add' c c' := by rw [join_add, add_zero, add_zero]
  map_smul' m c := funext fun k => by
    change _ = m * _
    simp only [join]
    rcases C.expandPart r i k with (j | j) | j <;> simp

/-- The inclusion commutes with the differentials. -/
theorem d_expandIncl (i : ℕ) (c : C.Chains (i + 1)) :
    (C.expand r hL hr).d i (expandIncl hL hr (i + 1) c) = expandIncl hL hr i (C.d i c) :=
  d_join hL hr i 0 c 0

/-- The inclusion preserves cycles. -/
theorem expandIncl_mem_cycles {i : ℕ} {c : C.Chains i} (hc : c ∈ C.cycles i) :
    expandIncl hL hr i c ∈ (C.expand r hL hr).cycles i := by
  cases i with
  | zero => trivial
  | succ i =>
    show (C.expand r hL hr).d i _ = 0
    rw [d_expandIncl, show C.d i c = 0 from hc, map_zero]

/-- A cycle of the expansion has no tops, and its old component is a cycle. -/
theorem mem_cycles_expand {i : ℕ} {a : Fin (r i) → R} {c : C.Chains i}
    {b : Fin (pairTops r i) → R} :
    join a c b ∈ (C.expand r hL hr).cycles i ↔ b = 0 ∧ c ∈ C.cycles i := by
  cases i with
  | zero => exact ⟨fun _ => ⟨funext fun j => j.elim0, trivial⟩, fun _ => trivial⟩
  | succ i =>
    refine ⟨fun h => ?_, fun ⟨hb, hc⟩ => ?_⟩
    · have h' : join (r := r) (i := i) b (C.d i c) 0 = join (C := C) (r := r) 0 0 0 := by
        rw [join_zero, ← d_join hL hr i a c b]
        exact h
      exact ⟨(join_inj h').1, (join_inj h').2.1⟩
    · show (C.expand r hL hr).d i _ = 0
      subst hb
      rw [d_join, show C.d i c = 0 from hc]
      exact join_zero

/-- The boundaries of the expansion. -/
theorem mem_boundaries_expand {i : ℕ} {a : Fin (r i) → R} {c : C.Chains i}
    {b : Fin (pairTops r i) → R} :
    join a c b ∈ (C.expand r hL hr).boundaries i ↔ b = 0 ∧ c ∈ C.boundaries i := by
  refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨hb, y, hy⟩ => ⟨join 0 y a, ?_⟩⟩
  · obtain ⟨a', c', b', rfl⟩ := join_surjective (i := i + 1) y
    rw [d_join] at hy
    exact ⟨(join_inj hy).2.2.symm, c', (join_inj hy).2.1⟩
  · subst hb hy
    exact d_join hL hr i 0 y a

/-- The map on homology induced by the inclusion in the expansion. -/
def expandHomology (i : ℕ) : C.Homology i →ₗ[R] (C.expand r hL hr).Homology i :=
  Submodule.mapQ _ _
    ((expandIncl hL hr i).restrict fun _ hc => expandIncl_mem_cycles hL hr hc)
    fun _ hc => (mem_boundaries_expand hL hr).2 ⟨rfl, hc⟩

/-- The inclusion is bijective on homology. -/
theorem bijective_expandHomology (i : ℕ) : Function.Bijective (expandHomology hL hr i) := by
  refine ⟨?_, fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx'' : Submodule.Quotient.mk (p := ((C.expand r hL hr).boundaries i).comap
        ((C.expand r hL hr).cycles i).subtype)
        (⟨_, expandIncl_mem_cycles hL hr c.2⟩ : (C.expand r hL hr).cycles i) = 0 := hx
    have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx''
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_boundaries_expand hL hr).1 hx').2
  · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, c, b, rfl⟩ := join_surjective z
    obtain ⟨rfl, hc⟩ := (mem_cycles_expand hL hr).1 hz
    refine ⟨C.homologyMk i ⟨c, hc⟩, (Submodule.Quotient.eq _).2 ?_⟩
    show expandIncl hL hr i c - join a c 0 ∈ (C.expand r hL hr).boundaries i
    rw [show expandIncl hL hr i c - join a c 0 = join (-a) 0 0 from
      sub_eq_of_eq_add (by rw [join_add]; simp [expandIncl])]
    exact (mem_boundaries_expand hL hr).2 ⟨rfl, zero_mem _⟩

/-- The homology of an expansion is that of the complex. -/
def expandHomologyEquiv (i : ℕ) : C.Homology i ≃ₗ[R] (C.expand r hL hr).Homology i :=
  LinearEquiv.ofBijective (expandHomology hL hr i) (bijective_expandHomology hL hr i)

end CommRing

section Field

variable {F : Type*} [Field F] {C : BasedChainComplex F} {r : ℕ → ℕ} {L : ℕ}
  (hL : C.length ≤ L) (hr : ∀ i, L ≤ i → r i = 0)

/-- An expansion has the Betti numbers of the complex. -/
theorem betti_expand (i : ℕ) : (C.expand r hL hr).betti i = C.betti i :=
  (expandHomologyEquiv hL hr i).finrank_eq.symm

/-- The boundaries of an expansion gain one dimension for each pair. -/
theorem boundaryRank_expand (i : ℕ) :
    (C.expand r hL hr).boundaryRank i = C.boundaryRank i + r i := by
  induction i with
  | zero =>
    have h := (C.expand r hL hr).rank_eq 0
    have h' := C.rank_eq 0
    rw [betti_expand] at h
    simp only [expand, expandRank, pairTops, prevRank] at h h' ⊢
    omega
  | succ i ih =>
    have h := (C.expand r hL hr).rank_eq (i + 1)
    have h' := C.rank_eq (i + 1)
    rw [betti_expand] at h
    simp only [prevRank] at h h'
    rw [ih] at h
    simp only [expand, expandRank, pairTops] at h ⊢
    omega

/-- The boundaries one degree below gain one dimension for each pair. -/
theorem prevRank_expand : ∀ i,
    (C.expand r hL hr).prevRank i = C.prevRank i + pairTops r i
  | 0 => rfl
  | i + 1 => boundaryRank_expand hL hr i

/-- The basis of the homology of the expansion induced by one of the complex. -/
def expandBasis (hb : C.HomologyBasis) : (C.expand r hL hr).HomologyBasis := fun i =>
  ((hb i).map (expandHomologyEquiv hL hr i)).reindex (finCongr (betti_expand hL hr i).symm)

/-- The adapted lifts of an expansion: old lifts, then tops of pairs. -/
def AdaptedLifts.expand {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) :
    (C.expand r hL hr).AdaptedLifts (expandBasis hL hr hb) where
  cycle i j := ⟨expandIncl hL hr i (A.cycle i (Fin.cast (betti_expand hL hr i) j)),
    expandIncl_mem_cycles hL hr (A.cycle i _).2⟩
  homologyMk_cycle i j := by
    rw [expandBasis, Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply,
      ← A.homologyMk_cycle]
    rfl
  lift i j := Fin.append (fun j => expandIncl hL hr (i + 1) (A.lift i j))
    (fun j => BasedChainComplex.join (C := C) (r := r) (i := i + 1) 0 0 (Pi.single j 1))
    (Fin.cast (boundaryRank_expand hL hr i) j)
  span_lift i := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)) ?_
    intro x hx
    obtain ⟨a, c, b, rfl⟩ := join_surjective x
    obtain ⟨rfl, hc⟩ := (mem_boundaries_expand hL hr).1 hx
    set g := fun j : Fin ((C.expand r hL hr).boundaryRank i) => (C.expand r hL hr).d i
      (Fin.append (fun j => expandIncl hL hr (i + 1) (A.lift i j))
      (fun j => BasedChainComplex.join (C := C) (r := r) (i := i + 1) 0 0 (Pi.single j 1))
      (Fin.cast (boundaryRank_expand hL hr i) j))
    have hcast : ∀ q, Fin.cast (boundaryRank_expand hL hr i)
        (Fin.cast (boundaryRank_expand hL hr i).symm q) = q := fun q => Fin.ext rfl
    have h1 : expandIncl hL hr i c ∈ Submodule.span F (Set.range g) := by
      clear hx
      rw [← A.span_lift i] at hc
      induction hc using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        refine Submodule.subset_span
          ⟨Fin.cast (boundaryRank_expand hL hr i).symm (Fin.castAdd _ j), ?_⟩
        simp only [g, hcast, Fin.append_left, d_expandIncl]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul m y _ hy => rw [map_smul]; exact Submodule.smul_mem _ m hy
    have h2 : ∀ a : Fin (r i) → F,
        BasedChainComplex.join (C := C) (r := r) a 0 0 ∈ Submodule.span F (Set.range g) :=
          fun a => by
      let φ : (Fin (r i) → F) →ₗ[F] (C.expand r hL hr).Chains i :=
        { toFun := fun a => BasedChainComplex.join a 0 0
          map_add' := fun a a' => by rw [join_add, add_zero, add_zero]
          map_smul' := fun m a => funext fun k => by
            change _ = m * _
            simp only [BasedChainComplex.join]
            rcases C.expandPart r i k with (j | j) | j <;> simp }
      suffices h : (⊤ : Submodule F (Fin (r i) → F)) ≤ (Submodule.span F (Set.range g)).comap φ from
        h (x := a) trivial
      rw [← (Pi.basisFun F (Fin (r i))).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span
        ⟨Fin.cast (boundaryRank_expand hL hr i).symm (Fin.natAdd _ j), ?_⟩
      simp only [g, hcast, Fin.append_right]
      rw [d_join, map_zero, Pi.basisFun_apply]
      rfl
    have := add_mem (h2 a) h1
    rw [show expandIncl hL hr i c = BasedChainComplex.join 0 c 0 from rfl, join_add] at this
    simpa using this

/-- The lifts below a degree in an expansion. -/
theorem AdaptedLifts.prevLift_expand {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) : ∀ i j,
    (A.expand hL hr).prevLift i (Fin.cast (prevRank_expand hL hr i).symm j) =
      Fin.append (fun j => expandIncl hL hr i (A.prevLift i j))
        (fun j => BasedChainComplex.join (C := C) (r := r) 0 0 (Pi.single j 1)) j
  | 0, j => j.elim0
  | _ + 1, _ => rfl

/-- The determinant of an adapted basis of an expansion. -/
theorem det_matrix_expand {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) (i : ℕ) :
    ((A.expand hL hr).matrix i).det =
      (-1) ^ (C.boundaryRank i * r i) * (A.matrix i).det := by
  have hrC := C.rank_eq i
  have hb₁ := boundaryRank_expand hL hr i
  have hb₂ := betti_expand hL hr i
  have hb₃ := prevRank_expand hL hr i
  obtain ⟨s, hs⟩ : ∃ s, C.expandRank r i = C.boundaryRank i + r i + s :=
    ⟨C.betti i + C.prevRank i + pairTops r i, by simp only [expandRank]; omega⟩
  let σ : Equiv.Perm (Fin (C.boundaryRank i + r i)) :=
    finAddFlip.trans (finCongr (Nat.add_comm _ _))
  let e : Fin (C.boundaryRank i + r i) ⊕ Fin s ≃ Fin ((C.expand r hL hr).rank i) :=
    finSumFinEquiv.trans (finCongr hs.symm)
  let P : Equiv.Perm (Fin ((C.expand r hL hr).rank i)) := e.permCongr (σ.sumCongr 1)
  have hsign : Equiv.Perm.sign P = (-1) ^ (C.boundaryRank i * r i) := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
    exact sign_finAddFlip _ _
  have hP₁ : ∀ k : Fin ((C.expand r hL hr).rank i),
    (k : ℕ) < C.boundaryRank i → (P k : ℕ) = r i + k := by
    intro k hk
    obtain ⟨x, rfl⟩ := e.surjective k
    rcases x with x | x <;> simp [e] at hk
    · simp [P, σ, e, Equiv.permCongr_apply]
      rw [show x = ⟨x, x.2⟩ from rfl, finAddFlip_apply_mk_left hk]
    · omega
  have hP₂ : ∀ k : Fin ((C.expand r hL hr).rank i), C.boundaryRank i ≤ (k : ℕ) →
      (k : ℕ) < C.boundaryRank i + r i → (P k : ℕ) = k - C.boundaryRank i := by
    intro k hk hk'
    obtain ⟨x, rfl⟩ := e.surjective k
    rcases x with x | x <;> simp [e] at hk hk'
    simp [P, σ, e, Equiv.permCongr_apply]
    rw [show x = ⟨x, x.2⟩ from rfl, finAddFlip_apply_mk_right hk]
  have hP₃ : ∀ k : Fin ((C.expand r hL hr).rank i),
    C.boundaryRank i + r i ≤ (k : ℕ) → (P k : ℕ) = k := by
    intro k hk
    obtain ⟨x, rfl⟩ := e.surjective k
    rcases x with x | x <;> simp [e] at hk
    · exact absurd x.2 (by omega)
    · simp [P, e, Equiv.permCongr_apply]
  let M : Matrix ((Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i))
      ((Fin (r i) ⊕ Fin (C.rank i)) ⊕ Fin (pairTops r i)) F :=
    fromBlocks (fromBlocks 1 0 0 (A.matrix i)) 0 0 1
  have hM : (A.expand hL hr).matrix i =
      (M.submatrix (C.expandPart r i) (C.expandPart r i)).submatrix P id := by
    ext k l
    obtain ⟨x, rfl⟩ := ((C.expand r hL hr).blockEquiv i).symm.surjective k
    simp only [AdaptedLifts.matrix, Matrix.of_apply, Equiv.apply_symm_apply, submatrix_apply, id]
    rcases x with (j | j) | j
    · obtain ⟨j', rfl⟩ := (finCongr hb₁).symm.surjective j
      induction j' using Fin.addCases with
      | left j' =>
        have : P (((C.expand r hL hr).blockEquiv i).symm
          (.inl (.inl ((finCongr hb₁).symm (Fin.castAdd _ j'))))) =
            (C.expandPart r i).symm (.inl (.inr ((C.blockEquiv i).symm (.inl (.inl j'))))) := by
          ext
          rw [hP₁ _ (by simp [BasedChainComplex.blockEquiv])]
          simp [BasedChainComplex.blockEquiv, expandPart]
        rw [this, Equiv.apply_symm_apply]
        simp only [AdaptedLifts.vec, Sum.elim_inl, AdaptedLifts.expand, finCongr_symm,
          finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, d_expandIncl]
        show join 0 (C.d i (A.lift i j')) 0 l = _
        simp only [join]
        rcases C.expandPart r i l with (q | q) | q <;>
          simp [M, AdaptedLifts.matrix, AdaptedLifts.vec]
      | right j' =>
        have : P (((C.expand r hL hr).blockEquiv i).symm
          (.inl (.inl ((finCongr hb₁).symm (Fin.natAdd _ j'))))) =
            (C.expandPart r i).symm (.inl (.inl j')) := by
          ext
          rw [hP₂ _ (by simp [BasedChainComplex.blockEquiv])
            (by simp [BasedChainComplex.blockEquiv])]
          simp [BasedChainComplex.blockEquiv, expandPart]
        rw [this, Equiv.apply_symm_apply]
        simp only [AdaptedLifts.vec, Sum.elim_inl, AdaptedLifts.expand, finCongr_symm,
          finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, d_join, map_zero]
        show join (Pi.single j' 1) 0 0 l = _
        simp only [join]
        rcases C.expandPart r i l with (q | q) | q <;>
          simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
    · obtain ⟨j', rfl⟩ := (finCongr hb₂).symm.surjective j
      have : P (((C.expand r hL hr).blockEquiv i).symm (.inl (.inr ((finCongr hb₂).symm j')))) =
          (C.expandPart r i).symm (.inl (.inr ((C.blockEquiv i).symm (.inl (.inr j'))))) := by
        ext
        rw [hP₃ _ (by simp [BasedChainComplex.blockEquiv, hb₁])]
        simp [BasedChainComplex.blockEquiv, expandPart, hb₁]
        omega
      rw [this, Equiv.apply_symm_apply]
      simp only [AdaptedLifts.vec, Sum.elim_inl, Sum.elim_inr, AdaptedLifts.expand, finCongr_symm,
        finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      show join 0 (A.cycle i j' : C.Chains i) 0 l = _
      simp only [join]
      rcases C.expandPart r i l with (q | q) | q <;>
        simp [M, AdaptedLifts.matrix, AdaptedLifts.vec]
    · obtain ⟨j', rfl⟩ := (finCongr hb₃).symm.surjective j
      simp only [AdaptedLifts.vec, Sum.elim_inr, finCongr_symm, finCongr_apply,
        AdaptedLifts.prevLift_expand]
      induction j' using Fin.addCases with
      | left j' =>
        have : P (((C.expand r hL hr).blockEquiv i).symm
          (.inr (Fin.cast hb₃.symm (Fin.castAdd _ j')))) =
            (C.expandPart r i).symm (.inl (.inr ((C.blockEquiv i).symm (.inr j')))) := by
          ext
          rw [hP₃ _ (by simp [BasedChainComplex.blockEquiv, hb₁]; omega)]
          simp [BasedChainComplex.blockEquiv, expandPart, hb₁, hb₂]
          omega
        rw [this, Equiv.apply_symm_apply, Fin.append_left]
        show join 0 (A.prevLift i j') 0 l = _
        simp only [join]
        rcases C.expandPart r i l with (q | q) | q <;>
          simp [M, AdaptedLifts.matrix, AdaptedLifts.vec]
      | right j' =>
        have : P (((C.expand r hL hr).blockEquiv i).symm
          (.inr (Fin.cast hb₃.symm (Fin.natAdd _ j')))) =
            (C.expandPart r i).symm (.inr j') := by
          ext
          rw [hP₃ _ (by simp [BasedChainComplex.blockEquiv, hb₁]; omega)]
          simp [BasedChainComplex.blockEquiv, expandPart, hb₁, hb₂]
          omega
        rw [this, Equiv.apply_symm_apply, Fin.append_right]
        show join 0 0 (Pi.single j' 1) l = _
        simp only [join]
        rcases C.expandPart r i l with (q | q) | q <;>
          simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hM, Matrix.det_permute, Matrix.det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one, hsign]
  push_cast
  rfl

/-- The boundary rank in a degree has the parity of the ranks and Betti numbers up to it. -/
theorem even_boundaryRank_add (C : BasedChainComplex F) (i : ℕ) :
    Even (C.boundaryRank i + ∑ j ∈ range (i + 1), C.betti j + ∑ j ∈ range (i + 1), C.rank j) := by
  induction i with
  | zero =>
    have h := C.rank_eq 0
    simp only [prevRank] at h
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    exact ⟨C.rank 0, by omega⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    have h := C.rank_eq (i + 1)
    simp only [prevRank] at h
    rw [sum_range_succ _ (i + 1), sum_range_succ C.rank (i + 1)]
    exact ⟨q + C.rank (i + 1) - C.boundaryRank i, by omega⟩

/-- The cumulative ranks of an expansion. -/
theorem sum_rank_expand (i : ℕ) :
    ∑ j ∈ range (i + 1), (C.expand r hL hr).rank j =
      ∑ j ∈ range (i + 1), C.rank j + 2 * ∑ j ∈ range i, r j + r i := by
  induction i with
  | zero =>
    simp [expandRank, pairTops]
    omega
  | succ i ih =>
    rw [sum_range_succ _ (i + 1), ih, sum_range_succ C.rank (i + 1), sum_range_succ r i]
    simp only [expandRank, pairTops]
    omega

/-- An expansion multiplies the sign-refined torsion by a sign that only depends on the ranks. -/
theorem signRefinedTorsion_expand (hev : Even (∑ i ∈ range (C.length + 1), C.rank i))
    (hb : C.HomologyBasis) :
    (C.expand r hL hr).signRefinedTorsion (expandBasis hL hr hb) =
      (-1) ^ (∑ i ∈ range (L + 1), r i * ∑ j ∈ range (i + 1), C.rank j) *
        C.signRefinedTorsion hb := by
  obtain ⟨A⟩ := C.nonempty_adaptedLifts hb
  have hevE : Even (∑ i ∈ range ((C.expand r hL hr).length + 1), (C.expand r hL hr).rank i) := by
    show Even (∑ i ∈ range (L + 1), (C.expand r hL hr).rank i)
    rw [sum_rank_expand, hr L le_rfl, add_zero,
      ← sum_subset (range_subset_range.2 (Nat.succ_le_succ hL)) fun j _ hj =>
        C.rank_eq_zero j (by simp at hj; omega)]
    exact hev.add (even_two_mul _)
  rw [signRefinedTorsion, signRefinedTorsion, ← (A.expand hL hr).value_eq_torsion,
    ← A.value_eq_torsion, AdaptedLifts.value, A.value_eq_prod_range hL,
    neg_one_pow_signExponent (L := L) le_rfl hevE, neg_one_pow_signExponent hL hev]
  have hsq : ∀ a i : ℕ, ((-1 : F) ^ a) ^ ((-1 : ℤ) ^ i) = (-1) ^ a := fun a i => by
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rcases neg_one_pow_eq_or F a with h' | h' <;>
      simp [h, h']
  rw [Finset.prod_congr rfl fun i _ => by
    rw [det_matrix_expand hL hr A i, mul_zpow, hsq]]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum, betti_expand, sum_rank_expand hL hr]
  show _ * ((-1 : F) ^ _ * _) = _
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
  congr 1
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q, hq⟩ := even_boundaryRank_add C i
  have hq' := congrArg (Nat.cast (R := ZMod 2)) hq
  push_cast at hq'
  linear_combination (r i : ZMod 2) * hq' +
    ((∑ j ∈ range i, (r j : ZMod 2)) * (∑ j ∈ range (i + 1), (C.betti j : ZMod 2)) +
      (r i : ZMod 2) * q - (r i : ZMod 2) * (∑ j ∈ range (i + 1), (C.rank j : ZMod 2))) * h2

end Field

end Canon.BasedChainComplex
