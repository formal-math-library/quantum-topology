/-
Generic twisted pairs of unitary representations of the two sides of a separating curve.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.CommutatorOpen
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.Symmetric
import Canon.Lemmas.JonesRep.UnitaryExp
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Generic twisted pairs

A twisted pair consists of representations in `SU(n)` of the free groups of the two sides of a
separating curve whose values at the curve multiply to a given central element.  Near a pair made
of a diagonal matrix and the shift the value at the curve is open, so the representations of one
side that occur in a pair fill an open set of unitary tuples, and some pair is in general position
for given elements of the two sides.

## Main results

* `LowDimensionalTopology.SUnKernel.exists_isOpen_relatorValue`: openness of the value at the curve.
* `LowDimensionalTopology.SUnKernel.exists_isOpen_extends`: one side of twisted pairs.
* `LowDimensionalTopology.SUnKernel.exists_generic_pair`: a pair in general position.
-/

open Matrix Set Filter Topology Port.SurfaceWord
open scoped commutatorElement

noncomputable section

namespace LowDimensionalTopology.SUnKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p pA pB l : ℕ}

/-- The product of the commutators of a tuple, inverses read as adjoints. -/
def relatorValue (z : Fin p × Fin 2 → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (List.ofFn fun i => unitaryComm (z (i, 0)) (z (i, 1))).prod

/-- The first factor splits off. -/
theorem relatorValue_succ (z : Fin (p + 1) × Fin 2 → Matrix κ κ ℂ) :
    relatorValue z = unitaryComm (z (0, 0)) (z (0, 1)) *
      relatorValue fun q : Fin p × Fin 2 => z (q.1.succ, q.2) := by
  rw [relatorValue, List.ofFn_succ, List.prod_cons]
  rfl

/-- The product of the commutators is continuous. -/
theorem continuous_relatorValue :
    Continuous (relatorValue : (Fin p × Fin 2 → Matrix κ κ ℂ) → Matrix κ κ ℂ) := by
  induction p with
  | zero =>
    exact (continuous_const : Continuous fun _ => (1 : Matrix κ κ ℂ)).congr
      fun z => by simp [relatorValue]
  | succ p ih =>
    rw [show (relatorValue : (Fin (p + 1) × Fin 2 → Matrix κ κ ℂ) → Matrix κ κ ℂ) = _ from
      funext relatorValue_succ]
    simp only [unitaryComm]
    have h0 : Continuous fun z : Fin (p + 1) × Fin 2 → Matrix κ κ ℂ => z (0, 0) :=
      continuous_apply _
    have h1 : Continuous fun z : Fin (p + 1) × Fin 2 → Matrix κ κ ℂ => z (0, 1) :=
      continuous_apply _
    have ht : Continuous fun z : Fin (p + 1) × Fin 2 → Matrix κ κ ℂ =>
        fun q : Fin p × Fin 2 => z (q.1.succ, q.2) :=
      continuous_pi fun q => continuous_apply _
    exact (((h0.mul h1).mul h0.star).mul h1.star).mul (ih.comp ht)

/-- At unitary tuples the product of the commutators is special unitary. -/
theorem relatorValue_mem {z : Fin p × Fin 2 → Matrix κ κ ℂ}
    (hz : ∀ q, z q ∈ unitaryGroup κ ℂ) : relatorValue z ∈ specialUnitaryGroup κ ℂ :=
  Submonoid.list_prod_mem _ fun W hW => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hW
    exact unitaryComm_mem (hz _) (hz _)

/-- Multiples by scalars of modulus one have the same product of commutators. -/
theorem relatorValue_smul {c : Fin p × Fin 2 → ℂ} (hc : ∀ q, ‖c q‖ = 1)
    (z : Fin p × Fin 2 → Matrix κ κ ℂ) :
    relatorValue (fun q => c q • z q) = relatorValue z := by
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
  simp only [unitaryComm, star_smul, smul_mul_smul_comm]
  rw [show c (i, 0) * c (i, 1) * star (c (i, 0)) * star (c (i, 1)) =
    (star (c (i, 0)) * c (i, 0)) * (star (c (i, 1)) * c (i, 1)) by ring]
  simp [← starRingEnd_apply, Complex.conj_mul', hc]

/-- The value of a representation at the relator. -/
theorem coe_map_orientableWord
    (σ : FreeGroup (Fin p × Fin 2) →* specialUnitaryGroup κ ℂ) :
    (σ (orientableWord p) : Matrix κ κ ℂ) =
      relatorValue fun q => (σ (.of q) : Matrix κ κ ℂ) := by
  rw [orientableWord, map_list_prod, List.map_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn,
    relatorValue]
  congr 2
  funext i
  simp only [Function.comp_apply, commutatorElement_def, unitaryComm]
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  rfl

/-- A unitary tuple has a multiple in the special unitary group. -/
theorem exists_special_smul [Nonempty κ] {z : Fin p × Fin 2 → Matrix κ κ ℂ}
    (hz : ∀ q, z q ∈ unitaryGroup κ ℂ) :
    ∃ (σ : FreeGroup (Fin p × Fin 2) →* specialUnitaryGroup κ ℂ) (c : Fin p × Fin 2 → ℂ),
      (∀ q, ‖c q‖ = 1) ∧ ∀ q, (σ (.of q) : Matrix κ κ ℂ) = c q • z q := by
  have hd : ∀ q, ∃ c : ℂ, ‖c‖ = 1 ∧ c • z q ∈ specialUnitaryGroup κ ℂ := by
    intro q
    have h1 : (z q).det * star (z q).det = 1 := by
      rw [← det_conjTranspose, ← det_mul, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff.1 (hz q), det_one]
    have hdn : ‖(z q).det‖ = 1 := by
      have := congrArg norm h1
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (z q).det]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (z q).det⁻¹ (Fintype.card_pos (α := κ))
    have hcn : ‖c‖ = 1 := by
      have := congrArg norm hc
      rw [norm_pow, norm_inv, hdn, inv_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) Fintype.card_pos.ne').1 this
    refine ⟨c, hcn, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩⟩
    · rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 (hz q)]
      simp [← starRingEnd_apply, Complex.mul_conj', hcn]
    · rw [det_smul, hc, inv_mul_cancel₀]
      exact fun h => by simp [h] at hdn
  choose c hc hcz using hd
  exact ⟨FreeGroup.lift fun q => ⟨_, hcz q⟩, c, hc, fun q => by simp⟩

/-- The tuple with a given first pair and the identity elsewhere. -/
def baseTuple (X Y : Matrix κ κ ℂ) (q : Fin (p + 1) × Fin 2) : Matrix κ κ ℂ :=
  Fin.cases (if q.2 = 0 then X else Y) (fun _ => 1) q.1

/-- A base tuple of a diagonal matrix with entries of modulus one and the shift is unitary. -/
theorem baseTuple_mem {x : Fin (l + 1) → ℂ} (hx : ∀ i, ‖x i‖ = 1) (q : Fin (p + 1) × Fin 2) :
    baseTuple (diagonal x) (shiftMatrix l) q ∈ unitaryGroup (Fin (l + 1)) ℂ := by
  obtain ⟨i, j⟩ := q
  cases i using Fin.cases with
  | zero =>
    fin_cases j
    · show diagonal x ∈ _
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal]
      simp [← starRingEnd_apply, Complex.conj_mul', hx]
    · exact shiftMatrix_mem_unitaryGroup l
  | succ i => exact one_mem _

/-- The product of the commutators of a base tuple. -/
theorem relatorValue_baseTuple (X Y : Matrix κ κ ℂ) :
    relatorValue (baseTuple (p := p) X Y) = unitaryComm X Y := by
  rw [relatorValue_succ, show relatorValue (fun q : Fin p × Fin 2 => baseTuple (p := p) X Y
    (q.1.succ, q.2)) = 1 from List.prod_eq_one fun W hW => ?_, mul_one]
  · rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hW
    simp [baseTuple, unitaryComm]

/-- **The value at the curve is open** near a base tuple of a diagonal matrix with distinct
entries and the shift. -/
theorem exists_isOpen_relatorValue {x : Fin (l + 1) → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hinj : Function.Injective x) :
    ∃ V : Set (Fin (p + 1) × Fin 2 → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ), IsOpen V ∧
      baseTuple (diagonal x) (shiftMatrix l) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → ∃ O : Set (Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ), IsOpen O ∧
        ∀ W ∈ specialUnitaryGroup (Fin (l + 1)) ℂ, W ∈ O ↔
          ∃ z ∈ V', (∀ q, z q ∈ unitaryGroup (Fin (l + 1)) ℂ) ∧ relatorValue z = W := by
  set M := Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ
  obtain ⟨V₀, hV₀, hbase, hV₀open⟩ := exists_isOpen_commutator hx hinj
  refine ⟨(fun z => (z (0, 0), z (0, 1))) ⁻¹' V₀,
    hV₀.preimage ((continuous_apply _).prodMk (continuous_apply _)), hbase, fun V' hV' hV'o => ?_⟩
  let cons : (Fin p × Fin 2 → M) → M × M → Fin (p + 1) × Fin 2 → M := fun z' AB q =>
    Fin.cases (if q.2 = 0 then AB.1 else AB.2) (fun j => z' (j, q.2)) q.1
  have hcons : ∀ z', Continuous (cons z') := fun z' => continuous_pi fun q => by
    obtain ⟨i, j⟩ := q
    cases i using Fin.cases with
    | zero =>
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
    | succ i => exact continuous_const
  have hself : ∀ z : Fin (p + 1) × Fin 2 → M,
      cons (fun q => z (q.1.succ, q.2)) (z (0, 0), z (0, 1)) = z := fun z => by
    funext ⟨i, j⟩
    cases i using Fin.cases with
    | zero => fin_cases j <;> rfl
    | succ i => rfl
  choose O₀ hO₀ hO₀W using fun z' => hV₀open (V₀ ∩ cons z' ⁻¹' V')
    inter_subset_left (hV₀.inter (hV'o.preimage (hcons z')))
  refine ⟨⋃ (z' : Fin p × Fin 2 → M) (_ : ∀ q, z' q ∈ unitaryGroup (Fin (l + 1)) ℂ),
      (fun W => W * star (relatorValue z')) ⁻¹' O₀ z',
    isOpen_iUnion fun z' => isOpen_iUnion fun _ =>
      (hO₀ z').preimage (continuous_id.mul continuous_const), fun W hW => ?_⟩
  simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨z', hz', hWz⟩
    have hmem : W * star (relatorValue z') ∈ specialUnitaryGroup (Fin (l + 1)) ℂ :=
      mul_mem hW (star (⟨_, relatorValue_mem hz'⟩ : specialUnitaryGroup (Fin (l + 1)) ℂ)).2
    obtain ⟨A, B, ⟨-, hAB⟩, hA, hB, hAB'⟩ := (hO₀W z' _ hmem).1 hWz
    refine ⟨cons z' (A, B), hAB, fun q => ?_, ?_⟩
    · obtain ⟨i, j⟩ := q
      cases i using Fin.cases with
      | zero => fin_cases j <;> assumption
      | succ i => exact hz' _
    · rw [relatorValue_succ]
      show unitaryComm A B * relatorValue z' = W
      rw [hAB', mul_assoc, mem_unitaryGroup_iff'.1
        (mem_specialUnitaryGroup_iff.1 (relatorValue_mem hz')).1, mul_one]
  · rintro ⟨z, hz, hzu, rfl⟩
    refine ⟨fun q => z (q.1.succ, q.2), fun q => hzu _, ?_⟩
    rw [relatorValue_succ z, mul_assoc, mem_unitaryGroup_iff.1
      (mem_specialUnitaryGroup_iff.1 (relatorValue_mem (p := p) fun q => hzu _)).1, mul_one]
    refine (hO₀W _ _ (unitaryComm_mem (hzu _) (hzu _))).2
      ⟨_, _, ⟨hV' hz, ?_⟩, hzu _, hzu _, rfl⟩
    rwa [mem_preimage, hself]

/-- Two diagonal matrices with distinct entries whose commutators with the shift multiply to a
given root of unity. -/
theorem exists_base (l : ℕ) {ζ : ℂ} (hζ : ζ ^ (l + 1) = 1) :
    ∃ x x' : Fin (l + 1) → ℂ, (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧ (∀ i, ‖x' i‖ = 1) ∧
      Function.Injective x' ∧
      unitaryComm (diagonal x) (shiftMatrix l) * unitaryComm (diagonal x') (shiftMatrix l) =
        ζ • 1 := by
  set M := (l + 1) * (l + 1) + 1
  set ω := Complex.exp (2 * Real.pi * Complex.I / M)
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M (Nat.succ_ne_zero _)
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one (Nat.succ_ne_zero _)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ l.succ_ne_zero
  have hω1 : ω * (starRingEnd ℂ) ω = 1 := by simp [Complex.mul_conj', hωn]
  refine ⟨fun i => ω ^ (i : ℕ), fun i => (starRingEnd ℂ) ω ^ (i : ℕ) * ζ ^ (i : ℕ),
    fun i => by simp [hωn], fun i j h => Fin.ext (hω.pow_inj ?_ ?_ h), fun i => by
      simp [hωn, hζn], fun i j h => ?_, ?_⟩
  · exact lt_of_lt_of_le i.2 (by simp only [M]; nlinarith)
  · exact lt_of_lt_of_le j.2 (by simp only [M]; nlinarith)
  · have h1 := congrArg (fun c : ℂ => c ^ (l + 1) * ω ^ ((i : ℕ) * (l + 1) + (j : ℕ) * (l + 1))) h
    have hk : ∀ a b : ℕ, ((starRingEnd ℂ) ω ^ a * ζ ^ a) ^ (l + 1) *
        ω ^ (a * (l + 1) + b) = ω ^ b := fun a b => by
      rw [mul_pow, ← pow_mul, ← pow_mul ζ, mul_comm a (l + 1), pow_mul ζ, hζ, one_pow, mul_one,
        pow_add, ← mul_assoc, ← mul_pow, mul_comm _ ω, hω1, one_pow, one_mul]
    simp only [hk] at h1
    rw [show (i : ℕ) * (l + 1) + (j : ℕ) * (l + 1) = (j : ℕ) * (l + 1) + (i : ℕ) * (l + 1) from
      add_comm _ _, hk] at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right l.succ_pos (hω.pow_inj
      (by simp only [M]; nlinarith [j.2]) (by simp only [M]; nlinarith [i.2]) h1).symm)
  · rw [commutator_diagonal_shift, commutator_diagonal_shift, diagonal_mul_diagonal,
      smul_one_eq_diagonal]
    congr 1
    funext i
    set t := (finRotate (l + 1)).symm i
    have hshift : ζ ^ (i : ℕ) * (starRingEnd ℂ) ζ ^ (t : ℕ) = ζ := by
      have hc : ∀ a : ℕ, ζ ^ a * (starRingEnd ℂ) ζ ^ a = 1 := fun a => by
        simp [← mul_pow, Complex.mul_conj', hζn]
      rcases eq_or_ne i 0 with rfl | hi
      · have ht : (t : ℕ) = l := by simp [t, finRotate_symm_apply]
        rw [ht, Fin.val_zero, pow_zero, one_mul]
        calc (starRingEnd ℂ) ζ ^ l = ζ ^ (l + 1) * (starRingEnd ℂ) ζ ^ l := by rw [hζ, one_mul]
          _ = ζ * (ζ ^ l * (starRingEnd ℂ) ζ ^ l) := by rw [pow_succ]; ring
          _ = ζ := by rw [hc, mul_one]
      · rw [show (i : ℕ) = (t : ℕ) + 1 from ?_, pow_succ, mul_comm _ ζ, mul_assoc, hc, mul_one]
        rw [show (t : ℕ) = _ from coe_finRotate_symm_of_ne_zero hi]
        exact (Nat.sub_add_cancel (Fin.pos_iff_ne_zero.2 hi)).symm
    simp only [map_pow, map_mul, Complex.conj_conj]
    calc ω ^ (i : ℕ) * (starRingEnd ℂ) ω ^ (t : ℕ) *
          ((starRingEnd ℂ) ω ^ (i : ℕ) * ζ ^ (i : ℕ) * (ω ^ (t : ℕ) * (starRingEnd ℂ) ζ ^ (t : ℕ)))
        = (ω * (starRingEnd ℂ) ω) ^ (i : ℕ) * (ω * (starRingEnd ℂ) ω) ^ (t : ℕ) *
            (ζ ^ (i : ℕ) * (starRingEnd ℂ) ζ ^ (t : ℕ)) := by ring
      _ = ζ := by rw [hω1, one_pow, one_pow, hshift, one_mul, one_mul]

section Pairs

variable {ζ : ℂ}

/-- Representations of the two sides whose values at the curve multiply to `ζ`. -/
def IsTwistedPair (ζ : ℂ) (σA : FreeGroup (Fin pA × Fin 2) →* specialUnitaryGroup κ ℂ)
    (σB : FreeGroup (Fin pB × Fin 2) →* specialUnitaryGroup κ ℂ) : Prop :=
  (σA (orientableWord pA) : Matrix κ κ ℂ) * (σB (orientableWord pB) : Matrix κ κ ℂ) = ζ • 1

/-- The partner of a value at the curve is special unitary. -/
theorem smul_star_mem (hζ : ζ ^ Fintype.card κ = 1) [Nonempty κ] {W : Matrix κ κ ℂ}
    (hW : W ∈ specialUnitaryGroup κ ℂ) : ζ • star W ∈ specialUnitaryGroup κ ℂ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hW
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ Fintype.card_pos.ne'
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_smul, star_star, smul_mul_smul_comm, mem_unitaryGroup_iff'.1 hu]
    simp [← starRingEnd_apply, Complex.mul_conj', hn]
  · rw [det_smul, hζ, one_mul, star_eq_conjTranspose, det_conjTranspose, hd, star_one]

/-- Being a twisted pair, in terms of the values at the curve. -/
theorem isTwistedPair_of_eq {zA : Fin pA × Fin 2 → Matrix κ κ ℂ}
    {zB : Fin pB × Fin 2 → Matrix κ κ ℂ} (hA : ∀ q, zA q ∈ unitaryGroup κ ℂ)
    {σA : FreeGroup (Fin pA × Fin 2) →* specialUnitaryGroup κ ℂ}
    {σB : FreeGroup (Fin pB × Fin 2) →* specialUnitaryGroup κ ℂ}
    {cA : Fin pA × Fin 2 → ℂ} {cB : Fin pB × Fin 2 → ℂ} (hcA : ∀ q, ‖cA q‖ = 1)
    (hcB : ∀ q, ‖cB q‖ = 1) (hσA : ∀ q, (σA (.of q) : Matrix κ κ ℂ) = cA q • zA q)
    (hσB : ∀ q, (σB (.of q) : Matrix κ κ ℂ) = cB q • zB q)
    (h : relatorValue zB = ζ • star (relatorValue zA)) : IsTwistedPair ζ σA σB := by
  rw [IsTwistedPair, coe_map_orientableWord, coe_map_orientableWord, funext hσA, funext hσB,
    relatorValue_smul hcA, relatorValue_smul hcB, h, Matrix.mul_smul,
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (relatorValue_mem hA)).1]

/-- Nearby unitary tuples of either side occur in twisted pairs, and the values of the other side
near the base fill an open set. -/
theorem exists_isOpen_partner {x x' : Fin (l + 1) → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (hxi : Function.Injective x) (hx' : ∀ i, ‖x' i‖ = 1) (hxi' : Function.Injective x')
    (hζ : ζ ^ (l + 1) = 1)
    (hbase : unitaryComm (diagonal x) (shiftMatrix l) * unitaryComm (diagonal x') (shiftMatrix l) =
      ζ • 1) :
    ∃ (VA : Set (Fin (pA + 1) × Fin 2 → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ))
      (VB : Set (Fin (pB + 1) × Fin 2 → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ)),
      IsOpen VA ∧ IsOpen VB ∧ baseTuple (diagonal x) (shiftMatrix l) ∈ VA ∧
      (∀ V' ⊆ VA, IsOpen V' → ∃ O, IsOpen O ∧
        ∀ W ∈ specialUnitaryGroup (Fin (l + 1)) ℂ, W ∈ O ↔
          ∃ z ∈ V', (∀ q, z q ∈ unitaryGroup (Fin (l + 1)) ℂ) ∧ relatorValue z = W) ∧
      ∀ z ∈ VA, (∀ q, z q ∈ unitaryGroup (Fin (l + 1)) ℂ) →
        ∃ z' ∈ VB, (∀ q, z' q ∈ unitaryGroup (Fin (l + 1)) ℂ) ∧
          relatorValue z' = ζ • star (relatorValue z) := by
  have hζc : ζ ^ Fintype.card (Fin (l + 1)) = 1 := by simpa using hζ
  obtain ⟨VA, hVA, hA0, hAopen⟩ := exists_isOpen_relatorValue (p := pA) hx hxi
  obtain ⟨VB, hVB, hB0, hBopen⟩ := exists_isOpen_relatorValue (p := pB) hx' hxi'
  obtain ⟨OB, hOB, hOBW⟩ := hBopen VB subset_rfl hVB
  refine ⟨VA ∩ (fun z => ζ • star (relatorValue z)) ⁻¹' OB, VB,
    hVA.inter (hOB.preimage (continuous_relatorValue.star.const_smul ζ)), hVB, ⟨hA0, ?_⟩,
    fun V' hV' => hAopen V' (hV'.trans inter_subset_left), fun z hz hzu => ?_⟩
  · refine (hOBW _ (smul_star_mem hζc (relatorValue_mem (baseTuple_mem hx)))).2
      ⟨_, hB0, baseTuple_mem hx', ?_⟩
    rw [relatorValue_baseTuple, relatorValue_baseTuple]
    have := congrArg (fun N => star (unitaryComm (diagonal x) (shiftMatrix l)) * N) hbase
    simpa [← mul_assoc, mem_unitaryGroup_iff'.1
      (mem_specialUnitaryGroup_iff.1 (unitaryComm_mem (A := diagonal x) (B := shiftMatrix l)
        (baseTuple_mem (p := 0) hx (0, 0)) (shiftMatrix_mem_unitaryGroup l))).1] using this
  · exact (hOBW _ (smul_star_mem hζc (relatorValue_mem hzu))).1 hz.2

/-- **One side of twisted pairs.** Up to scalars every unitary tuple in some open set, which
contains one, is a side of a twisted pair. -/
theorem exists_isOpen_extends (pA pB : ℕ) (hζ : ζ ^ (l + 1) = 1) :
    ∃ V : Set (Fin (pA + 1) × Fin 2 → Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ), IsOpen V ∧
      (∃ z ∈ V, ∀ q, z q ∈ unitaryGroup (Fin (l + 1)) ℂ) ∧
      ∀ (σA : FreeGroup (Fin (pA + 1) × Fin 2) →* specialUnitaryGroup (Fin (l + 1)) ℂ) (z) (c :
        Fin (pA + 1) × Fin 2 → ℂ), z ∈ V → (∀ q, z q ∈ unitaryGroup (Fin (l + 1)) ℂ) →
        (∀ q, ‖c q‖ = 1) → (∀ q, (σA (.of q) : Matrix _ _ ℂ) = c q • z q) →
        ∃ σB : FreeGroup (Fin (pB + 1) × Fin 2) →* specialUnitaryGroup (Fin (l + 1)) ℂ,
          IsTwistedPair ζ σA σB := by
  obtain ⟨x, x', hx, hxi, hx', hxi', hbase⟩ := exists_base l hζ
  obtain ⟨VA, VB, hVA, -, hA0, -, hpart⟩ :=
    exists_isOpen_partner (pA := pA) (pB := pB) hx hxi hx' hxi' hζ hbase
  refine ⟨VA, hVA, ⟨_, hA0, baseTuple_mem hx⟩, fun σA z c hz hzu hc hσ => ?_⟩
  obtain ⟨z', -, hz'u, hz'⟩ := hpart z hz hzu
  obtain ⟨σB, c', hc', hσB⟩ := exists_special_smul hz'u
  exact ⟨σB, isTwistedPair_of_eq hzu hc hc' hσ hσB hz'⟩

/-- The values at an element of proportional tuples are proportional. -/
theorem exists_coe_eq_smul {z : Fin p × Fin 2 → Matrix κ κ ℂ}
    {σ : FreeGroup (Fin p × Fin 2) →* specialUnitaryGroup κ ℂ} {c : Fin p × Fin 2 → ℂ}
    (hc : ∀ q, ‖c q‖ = 1) (hσ : ∀ q, (σ (.of q) : Matrix κ κ ℂ) = c q • z q)
    (y : FreeGroup (Fin p × Fin 2)) :
    ∃ a : ℂ, a ≠ 0 ∧ adjWord z y = a • (σ y : Matrix κ κ ℂ) := by
  let emb : specialUnitaryGroup κ ℂ →* GL κ ℂ := MonoidHom.toHomUnits
    (Submonoid.subtype (specialUnitaryGroup κ ℂ))
  have hc0 : ∀ q, c q ≠ 0 := fun q h => by simpa [h] using hc q
  obtain ⟨a, ha, e⟩ := exists_adjWord_eq_smul (fun q => emb (σ (.of q))) (fun q => (c q)⁻¹)
    (fun q => inv_ne_zero (hc0 q)) (Z := z)
    (fun q => by
      show z q = (c q)⁻¹ • (σ (.of q) : Matrix κ κ ℂ)
      rw [hσ, smul_smul, inv_mul_cancel₀ (hc0 q), one_smul]) y
  refine ⟨a, ha, e.trans ?_⟩
  rw [show FreeGroup.lift (fun q => emb (σ (.of q))) = emb.comp σ from
    FreeGroup.ext_hom _ _ fun q => by simp]
  rfl

/-- The test polynomial of finitely many elements and exponents. -/
def testPoly (q p : ℕ) (xs : Finset (FreeGroup (Fin (p + 1) × Fin 2))) (K : Finset ℕ) :
    MvPolynomial ((Fin (p + 1) × Fin 2) × Fin (q + 1 + 1) × Fin (q + 1 + 1)) ℂ :=
  ∏ x ∈ xs, ∏ k ∈ K,
    pairDet k (adjWord (genTuple _ _ ℂ) (orientableWord (p + 1))) (adjWord (genTuple _ _ ℂ) x)

/-- Where the test polynomial is non-zero the proportional representation is in general
position. -/
theorem pairDet_ne_zero_of_testPoly {q : ℕ} {xs : Finset (FreeGroup (Fin (p + 1) × Fin 2))}
    {K : Finset ℕ} {z : Fin (p + 1) × Fin 2 → Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ}
    (h : MvPolynomial.eval (entries z) (testPoly q p xs K) ≠ 0)
    {σ : FreeGroup (Fin (p + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ}
    {c : Fin (p + 1) × Fin 2 → ℂ} (hc : ∀ r, ‖c r‖ = 1)
    (hσ : ∀ r, (σ (.of r) : Matrix _ _ ℂ) = c r • z r) {x} (hx : x ∈ xs) {k} (hk : k ∈ K) :
    pairDet k (σ (orientableWord (p + 1)) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)
      (σ x : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ≠ 0 := by
  rw [testPoly, map_prod, Finset.prod_ne_zero_iff] at h
  have h1 := h x hx
  rw [map_prod, Finset.prod_ne_zero_iff] at h1
  have h2 := h1 k hk
  rw [map_pairDet, map_adjWord, map_adjWord] at h2
  have hgen : (fun r => (genTuple (Fin (p + 1) × Fin 2) (Fin (q + 1 + 1)) ℂ r).map
      (MvPolynomial.eval (entries z))) = z := funext fun r => map_genTuple _ z r
  rw [hgen] at h2
  obtain ⟨a, ha, e⟩ := exists_coe_eq_smul hc hσ (orientableWord (p + 1))
  obtain ⟨b, hb, e'⟩ := exists_coe_eq_smul hc hσ x
  rw [e, e', pairDet_smul_ne_zero_iff ha hb] at h2
  exact h2

/-- **A pair in general position.**  For finitely many elements of the two sides outside the
powers of the curve there is a twisted pair in which the curve is diagonal with eigenvalues whose
`k`-th powers are distinct, and the elements have no zero entry off the diagonal. -/
theorem exists_generic_pair (q pA pB : ℕ) (hζ : ζ ^ (q + 1 + 1) = 1)
    (as : Finset (FreeGroup (Fin (pA + 1) × Fin 2)))
    (bs : Finset (FreeGroup (Fin (pB + 1) × Fin 2)))
    (has : ∀ a ∈ as, a ∉ Subgroup.zpowers (orientableWord (pA + 1)))
    (hbs : ∀ b ∈ bs, b ∉ Subgroup.zpowers (orientableWord (pB + 1)))
    (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) :
    ∃ (σA : FreeGroup (Fin (pA + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
      (σB : FreeGroup (Fin (pB + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
      (μ : Fin (q + 1 + 1) → ℂ), IsTwistedPair ζ σA σB ∧
      (σA (orientableWord (pA + 1)) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) = diagonal μ ∧
      (as.Nonempty → ∀ k ∈ K, ∀ i j, i ≠ j → μ i ^ k ≠ μ j ^ k) ∧
      (K.Nonempty → ∀ a ∈ as, ∀ i j, i ≠ j →
        (σA a : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) i j ≠ 0) ∧
      (K.Nonempty → ∀ b ∈ bs, ∀ i j, i ≠ j →
        (σB b : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) i j ≠ 0) := by
  obtain ⟨x, x', hx, hxi, hx', hxi', hbase⟩ := exists_base (q + 1) hζ
  obtain ⟨VA, VB, hVA, hVB, hA0, hAopen, hpart⟩ :=
    exists_isOpen_partner (pA := pA) (pB := pB) hx hxi hx' hxi' hζ hbase
  have hne : ∀ {p} {xs : Finset (FreeGroup (Fin (p + 1) × Fin 2))},
      (∀ x ∈ xs, x ∉ Subgroup.zpowers (orientableWord (p + 1))) → testPoly q p xs K ≠ 0 :=
    fun h => Finset.prod_ne_zero_iff.2 fun y hy => Finset.prod_ne_zero_iff.2 fun k hk =>
      pairDet_genTuple_ne_zero q (h y hy) (hK k hk)
  have hA0u := baseTuple_mem (p := pA) hx
  obtain ⟨z₁, hz₁, hz₁u, hz₁p⟩ := exists_unitary_eval_ne_zero (hne has) hVA hA0 hA0u
  set GA := VA ∩ {z | MvPolynomial.eval (entries z) (testPoly q pA as K) ≠ 0}
  have hcont : ∀ {p} (f : MvPolynomial ((Fin (p + 1) × Fin 2) × Fin (q + 1 + 1) × Fin (q + 1 + 1))
      ℂ), Continuous fun z : Fin (p + 1) × Fin 2 → Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ =>
        MvPolynomial.eval (entries z) f := fun f =>
    (MvPolynomial.continuous_eval f).comp (continuous_pi fun v =>
      ((continuous_apply v.2.2).comp ((continuous_apply v.2.1).comp (continuous_apply v.1))))
  obtain ⟨O₁, hO₁, hO₁W⟩ := hAopen GA inter_subset_left
    (hVA.inter (isOpen_ne.preimage (hcont _)))
  obtain ⟨z₂, hz₂, hz₂u, hz₂W⟩ := hpart z₁ hz₁ hz₁u
  have hζc : ζ ^ Fintype.card (Fin (q + 1 + 1)) = 1 := by simpa using hζ
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (Nat.succ_ne_zero _)
  have hζs : ζ * star ζ = 1 := by simp [← starRingEnd_apply, Complex.mul_conj', hζn]
  obtain ⟨zB, ⟨-, hzB⟩, hzBu, hzBp⟩ := exists_unitary_eval_ne_zero (hne hbs)
    (hVB.inter (hO₁.preimage (continuous_relatorValue.star.const_smul ζ))) (U₀ := z₂)
    ⟨hz₂, (hO₁W _ (smul_star_mem hζc (relatorValue_mem hz₂u))).2 ⟨z₁, ⟨hz₁, hz₁p⟩, hz₁u, by
      rw [hz₂W, star_smul, star_star, smul_smul, hζs, one_smul]⟩⟩ hz₂u
  obtain ⟨zA, ⟨-, hzAp⟩, hzAu, hzAW⟩ :=
    (hO₁W _ (smul_star_mem hζc (relatorValue_mem hzBu))).1 hzB
  obtain ⟨τA, cA, hcA, hτA⟩ := exists_special_smul hzAu
  obtain ⟨τB, cB, hcB, hτB⟩ := exists_special_smul hzBu
  have hpair : IsTwistedPair ζ τA τB := isTwistedPair_of_eq hzAu hcA hcB hτA hτB (by
    rw [hzAW, star_smul, star_star, smul_smul, hζs, one_smul])
  obtain ⟨U, θ, hUU, hUU', hdiag⟩ := JonesRep.exists_unitary_diagonalization
    (mem_specialUnitaryGroup_iff.1 (τA (orientableWord (pA + 1))).2).1
  set μ : Fin (q + 1 + 1) → ℂ := fun j => Complex.exp (θ j * Complex.I)
  have hμ : ∀ j, ‖μ j‖ = 1 := fun j => Complex.norm_exp_ofReal_mul_I _
  obtain ⟨ν, c, hc, hν⟩ := exists_special_smul (p := 1) (z := fun _ => U)
    fun _ => mem_unitaryGroup_iff.2 hUU
  set k₀ : specialUnitaryGroup (Fin (q + 1 + 1)) ℂ := (ν (.of (0, 0)))⁻¹
  have hconj : ∀ (y : specialUnitaryGroup (Fin (q + 1 + 1)) ℂ),
      ((MulAut.conj k₀ y : specialUnitaryGroup _ ℂ) : Matrix _ _ ℂ) =
        star U * (y : Matrix _ _ ℂ) * U := fun y => by
    rw [MulAut.conj_apply, inv_inv]
    show star (ν (.of (0, 0)) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) *
      (y : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) *
      (ν (.of (0, 0)) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) = _
    rw [hν, star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [← starRingEnd_apply, Complex.conj_mul', hc]
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hUU
  have hUdet : IsUnit U.det := IsUnit.of_mul_eq_one _
    (by rw [← det_mul, hUU, det_one] : U.det * (star U).det = 1)
  have hCA : (τA (orientableWord (pA + 1)) : Matrix _ _ ℂ) * U = U * diagonal μ := by
    rw [hdiag, mul_assoc, hUU', mul_one]
  set μB : Fin (q + 1 + 1) → ℂ := fun j => ζ * (starRingEnd ℂ) (μ j)
  have hCB : (τB (orientableWord (pB + 1)) : Matrix _ _ ℂ) * U = U * diagonal μB := by
    have h1 := congrArg (fun N => star (τA (orientableWord (pA + 1)) : Matrix _ _ ℂ) * N) hpair
    rw [← mul_assoc, mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1
      (τA (orientableWord (pA + 1))).2).1, one_mul, Matrix.mul_smul, mul_one, hdiag] at h1
    rw [h1, show (diagonal μB : Matrix _ _ ℂ) = ζ • star (diagonal μ) by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, ← diagonal_smul]; rfl]
    simp only [star_mul, star_star, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hUU', mul_one]
  refine ⟨(MulAut.conj k₀).toMonoidHom.comp τA, (MulAut.conj k₀).toMonoidHom.comp τB, μ, ?_, ?_,
    fun hne' k hk i j hij => ?_, fun hK' a ha i j hij h0 => ?_, fun hK' b hb i j hij h0 => ?_⟩
  · show (MulAut.conj k₀ _ : specialUnitaryGroup _ ℂ).1 *
      (MulAut.conj k₀ _ : specialUnitaryGroup _ ℂ).1 = ζ • 1
    rw [hconj, hconj, show ∀ A B : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ,
      star U * A * U * (star U * B * U) = star U * (A * B) * U from fun A B => by
        simp only [mul_assoc]; rw [← mul_assoc U (star U), hUU, one_mul], hpair,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU']
  · show (MulAut.conj k₀ _ : specialUnitaryGroup _ ℂ).1 = _
    rw [hconj, mul_assoc, hCA, ← mul_assoc, hUU', one_mul]
  · obtain ⟨a, ha⟩ := hne'
    exact ((pairDet_ne_zero_iff hUdet hCA k).1
      (pairDet_ne_zero_of_testPoly hzAp hcA hτA ha hk)).2.1 ⟨(i, j), hij⟩
  · obtain ⟨k, hk⟩ := hK'
    have h := ((pairDet_ne_zero_iff hUdet hCA k).1
      (pairDet_ne_zero_of_testPoly hzAp hcA hτA ha hk)).2.2 ⟨(i, j), hij⟩
    rw [hUinv, ← hconj] at h
    exact left_ne_zero_of_mul h h0
  · obtain ⟨k, hk⟩ := hK'
    have h := ((pairDet_ne_zero_iff hUdet hCB k).1
      (pairDet_ne_zero_of_testPoly hzBp hcB hτB hb hk)).2.2 ⟨(i, j), hij⟩
    rw [hUinv, ← hconj] at h
    exact left_ne_zero_of_mul h h0

end Pairs

end LowDimensionalTopology.SUnKernel
