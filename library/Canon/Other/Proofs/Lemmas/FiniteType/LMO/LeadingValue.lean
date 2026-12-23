import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KnotValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingSum
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.PureClosureValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.TripodValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.YGraphVanishing
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Matching
import Canon.Other.Proofs.Lemmas.LinearAlgebra.IsotropicBlock

/-!
# The leading LMO value of the standard insertions of a matching

Surgery on the standard configuration of a matching gives a homology sphere: the linking matrix
is unimodular and vanishes on the rings, so half of its squares are positive. The part `n` of the
LMO invariant of the alternating sum over its `2n` insertions is the graph of the matching times a
non-zero number that depends on `n` and the linking numbers alone.

## Main definitions

* `Canon.FiniteType.LMO.leadingValue`: the number.
* `Canon.FiniteType.LMO.slotForm`: the linking matrix of the configuration.

## Main results

* `Canon.FiniteType.LMO.linearCombination_lmo_insertionProduct_slots`.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FiniteType

open StrandBlocks HorizontalChordAlgebra _root_.Canon.FiniteType.Gluing BraidGroup CupTree

/-- The degree of the graph of a matching of `6 n` slots. -/
theorem degree_matchingDiagram {n : ℕ} (p : Equiv.Perm (Fin (2 * n) × Fin 3))
    (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a) : (matchingDiagram p hp hne).degree = n := by
  have h := (matchingDiagram p hp hne).two_mul_degree
  have hs : ∀ x, (matchingDiagram p hp hne).numPoints x = 0 := fun _ => rfl
  simp only [show (matchingDiagram p hp hne).numLegs = 0 from rfl,
    show (matchingDiagram p hp hne).numVertices = 2 * n from rfl, hs, Finset.sum_const_zero] at h
  omega

/-- A factor acts on a graph of top degree by the weight of its part of degree zero. -/
theorem TruncatedTrivalentAlgebra.component_mul_mk {R : Type} [CommRing R] {n : ℕ}
    (u : TruncatedTrivalentAlgebra R n) {D : JacobiDiagram (Skeleton.circles 0) Empty}
    (hD : D.degree = n) :
    component R n n
        (u * Ideal.Quotient.mk (degreeGTIdeal R n) (JacobiModule.mk D trivial : TrivalentSpace R)) =
      trivalentWeight R (component R n 0 u) • (JacobiModule.mk D trivial : TrivalentSpace R) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  set y : TrivalentSpace R := JacobiModule.mk D trivial with hy
  have hmem : (x - algebraMap R _ r) * y ∈ degreeGTIdeal R n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Ideal.mul_mem_right _ _ hr
    · have hy' : y ∈ degreeGTIdeal R (n - 1) := Ideal.subset_span ⟨D, by omega, rfl⟩
      have := degreeGTIdeal_mul_le 0 (n - 1) (Ideal.mul_mem_mul hr hy')
      rwa [show 0 + (n - 1) + 1 = n by omega] at this
  have hprod : Ideal.Quotient.mk (degreeGTIdeal R n) x * Ideal.Quotient.mk (degreeGTIdeal R n) y =
      Ideal.Quotient.mk (degreeGTIdeal R n) (r • y) := by
    rw [← map_mul, Ideal.Quotient.eq, Algebra.smul_def, ← sub_mul]
    exact hmem
  rw [hprod, component_zero_mk hr, map_smul (trivalentWeight R), trivalentWeight_one, smul_eq_mul,
    mul_one]
  show (if n ≤ n then TrivalentSpace.degreeProj R n else 0) (r • y) = r • y
  rw [if_pos le_rfl, map_smul, hy, TrivalentSpace.degreeProj_mk, if_pos hD]

/-- The trivial permutation with each strand started once closes to one circle for each strand. -/
theorem CupTree.isGluing_closureGluing_one {m k : ℕ} {x : Fin k → Fin m}
    (hx : Function.Bijective x) : Gluing.IsGluing (closureGluing 1 x) := fun s => by
  have h : ∀ c, (closureGluing 1 x c).map Prod.fst = [leftStrand (x c), rightStrand (x c)] :=
    fun c => by
      rw [closureGluing, show Function.minimalPeriod ⇑(1 : Equiv.Perm (Fin m)) (x c) = 1 from
        Function.minimalPeriod_id]
      simp
  simp only [h]
  induction s using Fin.addCases with
  | left q =>
    obtain ⟨c, rfl⟩ := hx.2 q
    rw [Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)]
    · simp [leftStrand, rightStrand, Fin.ext_iff, (x c).pos.ne']
    · have : x d ≠ x c := hx.1.ne hd
      simp [List.count_cons, leftStrand, rightStrand, Fin.ext_iff] at this ⊢
      omega
  | right q =>
    obtain ⟨c, rfl⟩ := hx.2 q
    rw [Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)]
    · simp [leftStrand, rightStrand, Fin.ext_iff, (x c).pos.ne']
    · have : x d ≠ x c := hx.1.ne hd
      simp [List.count_cons, leftStrand, rightStrand, Fin.ext_iff] at this ⊢
      omega

namespace LMO

/-- The leading value of the standard insertions, `a` and `b` being the linking numbers of a ring
with its meridian and of two meridians of a pair. -/
def leadingValue (n : ℕ) (a b : ℤ) : ℚ :=
  if h : 0 < n then
    leadingWeight n a b * slotFactor (-(2 * n : ℚ)) (⟨0, by omega⟩ : Fin (2 * n)) ^ (3 * (2 * n))
  else 1

/-- The leading value is not zero for non-zero linking numbers. -/
theorem leadingValue_ne_zero (n : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    leadingValue n a b ≠ 0 := by
  rw [leadingValue]
  split_ifs with h
  · exact mul_ne_zero (leadingWeight_ne_zero n ha hb) (pow_ne_zero _ (isUnit_slotFactor _).ne_zero)
  · exact one_ne_zero

variable {S : Type} [DecidableEq S] (p : Equiv.Perm S) (a b : ℤ)

/-- The linking matrix of rings and meridians at slots paired by `p`: each ring links its meridian
`a` times, the meridians of a pair link `b` times, and all framings are `0`. -/
def slotForm : Matrix (S ⊕ S) (S ⊕ S) ℤ :=
  Matrix.fromBlocks 0 (Matrix.diagonal fun _ => a) (Matrix.diagonal fun _ => a)
    (Matrix.of fun s t => if p s = t then b else 0)

variable {p a b}

theorem isSymm_slotForm (hp : Function.Involutive p) : (slotForm p a b).IsSymm := by
  refine Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (Matrix.diagonal_transpose _)
    (Matrix.IsSymm.ext fun s t => ?_)
  simp only [Matrix.of_apply]
  exact if_congr ⟨fun h => by rw [← h, hp], fun h => by rw [← h, hp]⟩ rfl rfl

/-- With rings linking their meridians once the matrix is unimodular. -/
theorem isUnit_det_slotForm [Fintype S] (ha : IsUnit a) : IsUnit (slotForm p a b).det := by
  have h2 : a * a = 1 := Int.isUnit_mul_self ha
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.fromBlocks
    (-(Matrix.of fun s t => if p s = t then b else 0)) (Matrix.diagonal fun _ => a)
    (Matrix.diagonal fun _ => a) 0) ?_
  rw [slotForm, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.diagonal_mul_diagonal,
    h2, Matrix.diagonal_one]
  refine Matrix.fromBlocks_inj.2 ⟨rfl, rfl, ?_, rfl⟩
  ext s t
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

/-- Half of the squares are positive. -/
theorem sigPos_slotForm [Fintype S] (hp : Function.Involutive p) (ha : IsUnit a) :
    sigPos (IntegralForm.realForm (slotForm p a b)) = Fintype.card S :=
  (IntegralForm.sigPos_eq_of_isotropic (isSymm_slotForm hp) (isUnit_det_slotForm ha).ne_zero
    (Matrix.toBlocks_fromBlocks₁₁ _ _ _ _) rfl).1

end LMO

end Canon.FiniteType

namespace Canon

open BraidGroup FiniteType CupTree

/-- A pure word has one component at each position, and surgery on its closure is governed by the
matrix of half the counts of crossings and the numbers. -/
theorem BraidWord.exists_linkingMatrix_eq_submatrix {n : ℕ} {u : BraidWord n} {κ : Type*}
    (hu : toPerm (ofWord u) = 1) (f : Fin n ≃ κ) {A : Matrix κ κ ℤ}
    (ho : ∀ i j, i ≠ j → 2 * A (f i) (f j) = crossingCount (ofWord u) id s(i, j))
    {a : Fin u.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i, IsFraming (u.closedLink.curve i) (a i))
    (hd : ∀ i, SpatialFramedLink.framingNumber ⟨u.closedLink, a, ha⟩ (u.componentAt i) =
      A (f i) (f i)) :
    ∃ e : Fin u.closedLink.numComponents ≃ κ,
      (⟨u.closedLink, a, ha⟩ : SpatialFramedLink).linkingMatrix = A.submatrix e e := by
  have hinj : Function.Injective u.componentAt := fun i j h => by
    have := (u.componentAt_eq_iff _ _).1 h
    rw [hu] at this
    exact Equiv.Perm.sameCycle_one.1 this
  let c := Equiv.ofBijective _ ⟨hinj, u.componentAt_surjective⟩
  refine ⟨c.symm.trans f, Matrix.ext fun i j => ?_⟩
  obtain ⟨i, rfl⟩ := c.surjective i
  obtain ⟨j, rfl⟩ := c.surjective j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [← hd]
    exact dif_pos rfl
  · obtain ⟨hg, hl⟩ := u.exists_isLabelledClosure_closedLink
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [ho i j hij, ← crossingCount_comp (ofWord u) id hinj s(i, j), Sym2.map_mk,
      Function.comp_id]
    exact ((congrArg (2 * ·) ((dif_neg (c.injective.ne hij)).trans
      (dif_neg (c.injective.ne hij)).symm)).symm.trans
        (hl.crossingCount_eq (c.injective.ne hij)).symm)

namespace FiniteType.LMO

open StrandBlocks HorizontalChordAlgebra

variable {n m : ℕ} {pos : (Fin (2 * n) × Fin 3) × Bool → Fin m}
  {p : Equiv.Perm (Fin (2 * n) × Fin 3)} {a b : ℤ}

/-- The linking numbers of the configuration of a matching are the entries of its matrix. -/
theorem two_mul_slotForm_eq (hpos : Function.Bijective pos) (hp : Function.Involutive p)
    {u : BraidWord m}
    (hcount : ∀ z, crossingCount (ofWord u) id z =
      if z ∈ Finset.univ.image (ringLink pos) then 2 * a
      else if z ∈ Finset.univ.image (pairLink pos p) then 2 * b else 0)
    (f : Fin m ≃ (Fin (2 * n) × Fin 3) ⊕ (Fin (2 * n) × Fin 3))
    (hf : ∀ s, f (pos (s, false)) = .inl s ∧ f (pos (s, true)) = .inr s) (i j : Fin m)
    (hij : i ≠ j) : 2 * slotForm p a b (f i) (f j) = crossingCount (ofWord u) id s(i, j) := by
  obtain ⟨⟨s, β⟩, rfl⟩ := hpos.2 i
  obtain ⟨⟨t, γ⟩, rfl⟩ := hpos.2 j
  rw [hcount]
  have hr : ∀ r, ringLink pos r = s(pos (s, β), pos (t, γ)) ↔ r = s ∧ r = t ∧ β ≠ γ := fun r => by
    cases β <;> cases γ <;> simp [ringLink, hpos.1.eq_iff, Prod.ext_iff] <;> aesop
  have hq : ∀ r, pairLink pos p r = s(pos (s, β), pos (t, γ)) ↔
      β = true ∧ γ = true ∧ (r = s ∧ p r = t ∨ r = t ∧ p r = s) := fun r => by
    cases β <;> cases γ <;> simp [pairLink, hpos.1.eq_iff, Prod.ext_iff]
  have hr' : s(pos (s, β), pos (t, γ)) ∈ Finset.univ.image (ringLink pos) ↔ s = t ∧ β ≠ γ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hr]
    exact ⟨fun ⟨r, h₁, h₂, h₃⟩ => ⟨h₁.symm.trans h₂, h₃⟩, fun h => ⟨s, rfl, h.1, h.2⟩⟩
  have hq' : s(pos (s, β), pos (t, γ)) ∈ Finset.univ.image (pairLink pos p) ↔
      β = true ∧ γ = true ∧ p s = t := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hq]
    constructor
    · rintro ⟨r, h₁, h₂, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · exact ⟨h₁, h₂, h⟩
      · exact ⟨h₁, h₂, by rw [← h, hp]⟩
    · exact fun ⟨h₁, h₂, h⟩ => ⟨s, h₁, h₂, .inl ⟨rfl, h⟩⟩
  have hst : β = γ → s ≠ t := fun h e => hij (by rw [h, e])
  simp only [hr', hq']
  cases β <;> cases γ <;>
    simp only [(hf s).1, (hf s).2, (hf t).1, (hf t).2, slotForm, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_apply] <;>
    simp [mul_ite, hst]

/-- The part `n` of the LMO invariant of the standard insertions of a matching is its graph times
the leading value, granted the invariance of `Ω_n`. -/
theorem linearCombination_lmo_insertionProduct_slots
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', IsOmega N L x → IsOmega N L' x' → x = x')
    {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)))
    (hn : 0 < n) (hpos : Function.Bijective pos) (hp : Function.Involutive p)
    (hne : ∀ s, p s ≠ s) (ha : IsUnit a) {β : BraidGroup m} (hβ : toPerm β = 1)
    (hcount : ∀ z, crossingCount β id z =
      if z ∈ Finset.univ.image (ringLink pos) then 2 * a
      else if z ∈ Finset.univ.image (pairLink pos p) then 2 * b else 0)
    (g : Fin (2 * n) → BraidGroup m)
    (hg : ∀ i (h0 : 0 < m) (h1 : 1 < m) (h2 : 2 < m),
      toPerm (g i) ⟨1, h1⟩ = pos ((i, 0), false) ∧ toPerm (g i) ⟨2, h2⟩ = pos ((i, 1), false) ∧
        toPerm (g i) ⟨0, h0⟩ = pos ((i, 2), false)) :
    Finsupp.linearCombination ℚ (fun c => Z c n) (classMap m (fun _ => 0) (insertionProduct β g)) =
      leadingValue n a b • JacobiModule.mk (matchingDiagram p hp hne) trivial := by
  classical
  let S := Fin (2 * n) × Fin 3
  let E : S × Bool ≃ S ⊕ S := (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum S)
  let P := Equiv.ofBijective pos hpos
  let f : Fin m ≃ S ⊕ S := P.symm.trans E
  have hf : ∀ s, f (pos (s, false)) = .inl s ∧ f (pos (s, true)) = .inr s := fun s => by
    constructor <;> simp [f, P, E, Equiv.ofBijective_symm_apply_apply]
  have hm : m = Fintype.card (S × Bool) := by
    rw [Fintype.card_congr P, Fintype.card_fin]
  have hm3 : 3 ≤ m := by
    simp [S] at hm
    omega
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  have ho := fun i j => two_mul_slotForm_eq hpos hp hcount f hf i j
  have hdiag : ∀ i, slotForm p a b (f i) (f i) = 0 := fun i => by
    rcases hfi : f i with s | s <;> simp [slotForm, hne s]
  have hlab : IsComponentLabelling (ofWord u) f :=
    { apply_toPerm := fun i => by rw [hβ, Equiv.Perm.one_apply]
      mem_iff := fun S' _ i j hij => by rw [f.injective hij] }
  obtain ⟨c, hc⟩ := (exists_isClosureClass_iff (φ := fun _ => 0) hlab f.surjective hdiag
    fun i j hij => by
      obtain ⟨i, rfl⟩ := f.surjective i
      obtain ⟨j, rfl⟩ := f.surjective j
      rw [ho i j (fun e => hij (congrArg f e)),
        ← crossingCount_comp (ofWord u) id f.injective s(i, j), Sym2.map_mk,
        Function.comp_id]).2 (isUnit_det_slotForm ha)
  obtain ⟨w, hw, M, hφ, -, -⟩ := hc.exists_closedLink rfl
  obtain ⟨e, he⟩ := u.exists_linkingMatrix_eq_submatrix hβ f ho hw
    fun i => by rw [hφ, hdiag]
  have hσ : SpatialFramedLink.sigmaPos ⟨u.closedLink, w, hw⟩ = 2 * (3 * n) := by
    unfold SpatialFramedLink.sigmaPos
    rw [he, (IntegralForm.sigPos_sigNeg_realForm_submatrix _ e).1, sigPos_slotForm hp ha]
    simp
    ring
  choose v hv hvK hvT using fun i =>
    exists_placeValue_conj_sub_mem isDrinfeldSeries_kzSeries hm3 (g i)
  obtain ⟨U, J, A, -, hU, hUf, hJ, hJA, hA0⟩ := exists_unit_iotaSeries_unknot n one_ne_zero
  obtain ⟨U', J', A', -, hU', hUf', hJ', hJA', hA0'⟩ :=
    exists_unit_iotaSeries_unknot n (f := -1) (by norm_num)
  have hA : IsUnknotValue n 1 (A : TruncatedTrivalentAlgebra ℂ n) :=
    ⟨U, hU, hUf, U, J, U.isIsotopic_refl, hJ, hJA⟩
  have hA' : IsUnknotValue n (-1) (A' : TruncatedTrivalentAlgebra ℂ n) :=
    ⟨U', hU', hUf', U', J', U'.isIsotopic_refl, hJ', hJA'⟩
  let x : Fin (Fintype.card (S × Bool)) → Fin m := fun c => pos ((Fintype.equivFin _).symm c)
  have hx : Function.Bijective x := hpos.comp (Equiv.bijective _)
  have hglue : Gluing.IsGluing (closureGluing 1 x) :=
    isGluing_closureGluing_one hx
  obtain ⟨T, -, hT, hTv⟩ := exists_linearMap_isIotaValue_of_pure n hβ hglue
  have hmem : ∑ s, BracketWord.sign s • braidValue kzAssociator
      (insertWord (Fin.cons u fun _ => []) v s) ∈ bracketSeries ℂ (m + m) (2 * n) :=
    kzAssociator_eq ▸ CupTree.sum_braidValue_insertWord_mem_bracketSeries
      isDrinfeldSeries_kzSeries _ v hvK
  refine JacobiModule.mapCoeff_injective (algebraMap ℚ ℂ) ?_
  rw [mapCoeff_linearCombination_lmo_insertionProduct hinv hZ hn hc hw hφ hTv hA hA' g v
      fun i => hv i,
    hT _ hmem, kzAssociator_eq,
    iotaSeries_glue_sum_insertWord isDrinfeldSeries_kzSeries hpos.1 hp hne hglue
      (Fintype.equivFin _).symm (fun _ => rfl) hcount hn hβ v hvK fun i => by
        obtain ⟨h₁, h₂, h₀⟩ := hg i (by omega) (by omega) (by omega)
        have := hvT i
        rwa [h₁, h₂, h₀] at this,
    mul_smul_comm, map_smul,
    TruncatedTrivalentAlgebra.component_mul_mk _ (degree_matchingDiagram p hp hne),
    Units.val_mul, TruncatedTrivalentAlgebra.trivalentWeight_component_zero_mul,
    trivalentWeight_component_zero_inv_pow A hA0, trivalentWeight_component_zero_inv_pow A' hA0',
    hσ, smul_smul, LinearMap.map_smulₛₗ, JacobiModule.mapCoeff_mk]
  refine congrArg (· • _) ?_
  have hsf : ∀ (c : ℚ) (z : Fin (2 * n)),
      algebraMap ℚ ℂ (slotFactor c z) = slotFactor (algebraMap ℚ ℂ c) z := fun c z => by
    simp [slotFactor, map_sum, map_pow]
  rw [leadingValue, dif_pos hn, map_mul, map_pow, hsf]
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp [pow_mul, hsq]

end FiniteType.LMO

end Canon

end
