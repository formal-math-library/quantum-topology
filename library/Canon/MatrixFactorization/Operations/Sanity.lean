import Canon.MatrixFactorization.Operations
import Canon.MatrixFactorization.Basic.Sanity
import Canon.MatrixFactorization.CohomologyFunctor
import Canon.Lemmas.MatrixFactorization.Computations

/-!
# Tests for the operations on graded factorizations

The shift exchanges the two parities and changes the sign of the differential: it is computed on
the rank one factorizations `{a, b}`, it exchanges the even and the odd cohomology, shifting twice
gives the factorization back, and the factorization with maps `x` and `xⁿ` is not isomorphic to
its shift. The grading shift by `k` raises degrees by `k` and keeps the differential: it is computed
on `{a, b}`, moves the cohomology up by `k`, turns multiplication by a polynomial of degree `k` into
a homomorphism, and the factorization with maps `x` and `xⁿ` is not isomorphic to its nontrivial
grading shifts. The homomorphisms from it are the maps of degree `k` from the factorization. The
direct sum is the coproduct of its summands: the inclusions and the projections of the summands
are homomorphisms, and both shifts commute with direct sums. A direct sum is contractible exactly
when its summands are, so the direct sums of the rank one factorizations with maps `1` and `xⁿ⁺¹`
and of their shifts are contractible, and a factorization is a direct sum of two others exactly
when an idempotent endomorphism `e` and `1 - e` factor through them. The identity map is not a
homomorphism from a nonzero factorization to its shift.
-/

namespace MatrixFactorization

section

open CategoryTheory MvPolynomial

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Property. Shifting twice gives the factorization back, whatever the degrees of the variables. -/
theorem GradedFactorization.shift_shift {wt : ι → ℤ} (M : GradedFactorization ι n w wt) :
    M.shift.shift = M := by
  obtain ⟨carrier, Gen, basis, parity, deg, d, hg, hs⟩ := M
  have hp : (fun g => parity g + 1 + 1) = parity := by
    funext g
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  have hd : - -d = d := neg_neg d
  unfold GradedFactorization.shift
  congr 1

/-- Property. The grading shift by `0` changes nothing. -/
theorem GradedFactorization.gradingShift_zero (M : GradedFactorization ι n w) :
    M.gradingShift 0 = M := by
  obtain ⟨carrier, Gen, basis, parity, deg, d, hg, hs⟩ := M
  unfold GradedFactorization.gradingShift
  congr 1
  funext g
  exact add_zero _

/-- Property. Grading shifts add up. -/
theorem GradedFactorization.gradingShift_gradingShift (M : GradedFactorization ι n w) (k l : ℤ) :
    (M.gradingShift k).gradingShift l = M.gradingShift (k + l) := by
  obtain ⟨carrier, Gen, basis, parity, deg, d, hg, hs⟩ := M
  unfold GradedFactorization.gradingShift
  congr 1
  funext g
  exact add_assoc _ _ _

/-- Property. The shift and the grading shifts commute. -/
theorem GradedFactorization.shift_gradingShift (M : GradedFactorization ι n w) (k : ℤ) :
    (M.gradingShift k).shift = M.shift.gradingShift k :=
  rfl

/-- Quotients of equal subspaces by equal subspaces are linearly equivalent. -/
theorem nonempty_quotient_linearEquiv_of_eq {V : Type} [AddCommGroup V] [Module ℚ V]
    {p p' q q' : Submodule ℚ V} (hp : p = p') (hq : q = q') :
    Nonempty ((↥p ⧸ q.submoduleOf p) ≃ₗ[ℚ] (↥p' ⧸ q'.submoduleOf p')) := by
  subst hp
  subst hq
  exact ⟨LinearEquiv.refl _ _⟩

/-- Property. The cohomology of the shift in one parity is the cohomology of the factorization in
the other parity. -/
theorem GradedFactorization.shift_cohomology (M : GradedFactorization ι n w) (ε : ZMod 2)
    (j : ℤ) : Nonempty (M.shift.cohomology ε j ≃ₗ[ℚ] M.cohomology (ε + 1) j) := by
  have hk : (LinearMap.ker M.shift.dBar : Submodule ℚ (M.Gen →₀ ℚ)) = LinearMap.ker M.dBar := by
    show LinearMap.ker (reduce M.basis M.basis (-M.d)) = LinearMap.ker (reduce M.basis M.basis M.d)
    rw [reduce_neg]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
  have hr : (LinearMap.range M.shift.dBar : Submodule ℚ (M.Gen →₀ ℚ))
      = LinearMap.range M.dBar := by
    show LinearMap.range (reduce M.basis M.basis (-M.d))
      = LinearMap.range (reduce M.basis M.basis M.d)
    rw [reduce_neg]
    exact LinearMap.range_neg _
  have hh : (M.shift.homogeneousPart ε j : Submodule ℚ (M.Gen →₀ ℚ))
      = M.homogeneousPart (ε + 1) j := by
    have hs : {g : M.Gen | M.parity g + 1 = ε ∧ M.deg g = j}
        = {g | M.parity g = ε + 1 ∧ M.deg g = j} := by
      ext g
      have key : ∀ a b : ZMod 2, a + 1 = b ↔ a = b + 1 := by decide
      simp only [Set.mem_ofPred_eq, key]
    show Finsupp.supported ℚ ℚ {g : M.Gen | M.parity g + 1 = ε ∧ M.deg g = j}
      = Finsupp.supported ℚ ℚ {g | M.parity g = ε + 1 ∧ M.deg g = j}
    rw [hs]
  exact nonempty_quotient_linearEquiv_of_eq (V := M.Gen →₀ ℚ) (congrArg₂ (· ⊓ ·) hk hh) hr

/-- Property. The cohomology of `M{k}` in degree `j` is the cohomology of `M` in degree
`j - k`. -/
theorem GradedFactorization.gradingShift_cohomology (M : GradedFactorization ι n w) (k : ℤ)
    (ε : ZMod 2) (j : ℤ) :
    Nonempty ((M.gradingShift k).cohomology ε j ≃ₗ[ℚ] M.cohomology ε (j - k)) := by
  have hh : ((M.gradingShift k).homogeneousPart ε j : Submodule ℚ (M.Gen →₀ ℚ))
      = M.homogeneousPart ε (j - k) := by
    have hs : {g : M.Gen | M.parity g = ε ∧ M.deg g + k = j}
        = {g | M.parity g = ε ∧ M.deg g = j - k} := by
      ext g
      simp only [Set.mem_ofPred_eq, eq_sub_iff_add_eq]
    show Finsupp.supported ℚ ℚ {g : M.Gen | M.parity g = ε ∧ M.deg g + k = j}
      = Finsupp.supported ℚ ℚ {g | M.parity g = ε ∧ M.deg g = j - k}
    rw [hs]
  have hk : (LinearMap.ker (M.gradingShift k).dBar : Submodule ℚ (M.Gen →₀ ℚ))
      = LinearMap.ker M.dBar := rfl
  have hr : (LinearMap.range (M.gradingShift k).dBar : Submodule ℚ (M.Gen →₀ ℚ))
      = LinearMap.range M.dBar := rfl
  exact nonempty_quotient_linearEquiv_of_eq (V := M.Gen →₀ ℚ) (congrArg₂ (· ⊓ ·) hk hh) hr

/-- Value. In the shift of `{a, b}` the basis element `0` is odd and the basis element `1` is
even. -/
theorem koszul_shift_parity (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    (koszul n a b k ha hb).shift.parity (0 : Fin 2) = 1
      ∧ (koszul n a b k ha hb).shift.parity (1 : Fin 2) = 0 := by
  show (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1) + 1 = 1
    ∧ (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) + 1 = 0
  decide

/-- Value. The differential of the shift of `{a, b}` is given by the multiplications by `-a` and
by `-b`. -/
theorem koszul_shift_d (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    (koszul n a b k ha hb).shift.d = Matrix.toLin' !![0, -b; -a, 0] := by
  show -Matrix.toLin' !![0, b; a, 0] = Matrix.toLin' !![0, -b; -a, 0]
  rw [← map_neg]
  congr 1
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp

/-- Value. The degrees of the two basis elements of `{a, b}{m}` are `m` and `n + 1 - k + m`. -/
theorem koszul_gradingShift_deg (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (m : ℤ) :
    ((koszul n a b k ha hb).gradingShift m).deg (0 : Fin 2) = m
      ∧ ((koszul n a b k ha hb).gradingShift m).deg (1 : Fin 2) = n + 1 - k + m :=
  ⟨zero_add m, rfl⟩

/-- Value. The two maps of `{a, b}{m}` are the multiplications by `a` and by `b`, as in `{a, b}`:
for odd `m` too they keep their signs. -/
theorem koszul_gradingShift_d (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (m : ℤ) :
    ((koszul n a b k ha hb).gradingShift m).d = Matrix.toLin' !![0, b; a, 0] :=
  rfl

/-- Property. The homomorphisms from `M{k}` to `N` are the maps from `M` to `N` that raise degrees
by `k`, keep the parity and commute with the differentials. -/
theorem GradedFactorization.mem_homs_gradingShift_iff (M N : GradedFactorization ι n w) (k : ℤ)
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) :
    f ∈ GradedFactorization.homs (M.gradingShift k) N ↔
      IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k ∧ f ∘ₗ M.d = N.d ∘ₗ f := by
  have h : IsGradedMap M.basis M.parity (fun g => M.deg g + k) N.basis N.parity N.deg f 0 0 ↔
      IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 k := by
    simp only [IsGradedMap, add_zero]
  exact and_congr h Iff.rfl

/-- The factorization with both maps `x`, the variable having degree `n + 1`. -/
noncomputable def heavyFactorization (n : ℕ) :
    GradedFactorization Unit n (MvPolynomial.X () * MvPolynomial.X ())
      (fun _ => ((n + 1 : ℕ) : ℤ)) where
  carrier := Fin 2 → MvPolynomial Unit ℚ
  Gen := Fin 2
  basis := Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2)
  parity g := if g = 0 then 0 else 1
  deg _ := 0
  d := Matrix.toLin' !![0, MvPolynomial.X (); MvPolynomial.X (), 0]
  d_graded := by
    have hX : HasDegree (MvPolynomial.X () : MvPolynomial Unit ℚ) (0 + ((n : ℤ) + 1) - 0)
        (fun _ => ((n + 1 : ℕ) : ℤ)) := by
      have h := MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => ((n + 1 : ℕ) : ℤ)) ()
      simpa [HasDegree] using h
    intro g h
    fin_cases g <;> fin_cases h
    · simp [HasDegree.zero]
    · exact ⟨fun hne => absurd rfl hne, by simpa using hX⟩
    · exact ⟨fun hne => absurd (by decide) hne, by simpa using hX⟩
    · simp [HasDegree.zero]
  d_sq m := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Value. In variables of degree other than `2` too, the shift exchanges the parities, keeps the
degrees and negates the differential. -/
theorem heavyFactorization_shift (n : ℕ) :
    ((heavyFactorization n).shift.parity (0 : Fin 2) = 1 ∧
        (heavyFactorization n).shift.parity (1 : Fin 2) = 0) ∧
      (heavyFactorization n).shift.deg = (fun _ => 0) ∧
      (heavyFactorization n).shift.d =
        Matrix.toLin' (!![0, -MvPolynomial.X (); -MvPolynomial.X (), 0] :
          Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ)) := by
  refine ⟨?_, rfl, ?_⟩
  · show (if (0 : Fin 2) = 0 then (0 : ZMod 2) else 1) + 1 = 1
      ∧ (if (1 : Fin 2) = 0 then (0 : ZMod 2) else 1) + 1 = 0
    decide
  · show -Matrix.toLin' (!![0, MvPolynomial.X (); MvPolynomial.X (), 0] :
      Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ)) = _
    rw [← map_neg]
    congr 1
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp

/-- A two by two matrix whose first column vanishes has no left inverse. -/
theorem toLin'_basisFun_zero_ne (A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ))
    (B : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ)) (h0 : A 0 0 = 0) (h1 : A 1 0 = 0) :
    Matrix.toLin' B ∘ₗ Matrix.toLin' A ≠ LinearMap.id := by
  intro h
  have hz : Matrix.toLin' A (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0) = 0 := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, h0, h1]
  have h2 := LinearMap.congr_fun h (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)
  rw [LinearMap.comp_apply, hz, map_zero] at h2
  have h3 := congrFun h2 0
  simp at h3

/-- Non-example. For `n ≥ 2` the factorization with maps `x` and `xⁿ` is not isomorphic to its
shift. -/
theorem not_iso_shift_xFactorization (n : ℕ) (hn : 2 ≤ n) :
    ¬ Nonempty (xFactorization n ≅ (xFactorization n).shift) := by
  rintro ⟨e⟩
  have hid : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id := congrArg Subtype.val e.hom_inv_id
  have hg := e.hom.2.1
  generalize e.hom.1 = f at hid hg
  generalize e.inv.1 = f' at hid
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), f = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' f).symm⟩
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), f' = Matrix.toLin' B :=
    ⟨LinearMap.toMatrix' f', (Matrix.toLin'_toMatrix' f').symm⟩
  have hA := (isGradedMap_toLin'_iff (G := Fin 2) (H := Fin 2) A
    (fun g => if g = 0 then 0 else 1) (fun g => if g = 0 then 0 else (n : ℤ) + 1 - 2)
    (fun g => (if g = 0 then 0 else 1) + 1) (fun g => if g = 0 then 0 else (n : ℤ) + 1 - 2)
    0 0).mp hg
  have h00 : A 0 0 = 0 := (hA 0 0).1 (by decide)
  have h10 : A 1 0 = 0 := HasDegree.eq_zero_of_neg (hA 0 1).2 (by
    simp only [if_true, one_ne_zero, if_false]
    omega)
  exact toLin'_basisFun_zero_ne A B h00 h10 hid

/-- Non-example. The factorization with maps `x` and `xⁿ` is not isomorphic to any of its
nontrivial grading shifts. -/
theorem not_iso_gradingShift_xFactorization (n : ℕ) (k : ℤ) (hk : k ≠ 0) :
    ¬ Nonempty (xFactorization n ≅ (xFactorization n).gradingShift k) := by
  rintro ⟨e⟩
  have hid : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id := congrArg Subtype.val e.hom_inv_id
  have hid' : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id := congrArg Subtype.val e.inv_hom_id
  have hg := e.hom.2.1
  have hg' := e.inv.2.1
  generalize e.hom.1 = f at hid hid' hg
  generalize e.inv.1 = f' at hid hid' hg'
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), f = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' f).symm⟩
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), f' = Matrix.toLin' B :=
    ⟨LinearMap.toMatrix' f', (Matrix.toLin'_toMatrix' f').symm⟩
  have hA := (isGradedMap_toLin'_iff (G := Fin 2) (H := Fin 2) A
    (fun g => if g = 0 then 0 else 1) (fun g => if g = 0 then 0 else (n : ℤ) + 1 - 2)
    (fun g => if g = 0 then 0 else 1) (fun g => (if g = 0 then 0 else (n : ℤ) + 1 - 2) + k)
    0 0).mp hg
  have hB := (isGradedMap_toLin'_iff (G := Fin 2) (H := Fin 2) B
    (fun g => if g = 0 then 0 else 1) (fun g => (if g = 0 then 0 else (n : ℤ) + 1 - 2) + k)
    (fun g => if g = 0 then 0 else 1) (fun g => if g = 0 then 0 else (n : ℤ) + 1 - 2)
    0 0).mp hg'
  rcases lt_or_gt_of_ne hk with hk | hk
  · have h00 : B 0 0 = 0 := HasDegree.eq_zero_of_neg (hB 0 0).2 (by
      simp only [if_true]
      omega)
    have h10 : B 1 0 = 0 := (hB 0 1).1 (by decide)
    exact toLin'_basisFun_zero_ne B A h00 h10 hid'
  · have h00 : A 0 0 = 0 := HasDegree.eq_zero_of_neg (hA 0 0).2 (by
      simp only [if_true]
      omega)
    have h10 : A 1 0 = 0 := (hA 0 1).1 (by decide)
    exact toLin'_basisFun_zero_ne A B h00 h10 hid

/-- Property. Multiplication by a polynomial homogeneous of degree `k` is a homomorphism from
`M{k}` to `M`. -/
theorem GradedFactorization.smul_id_mem_homs_gradingShift (M : GradedFactorization ι n w)
    {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ GradedFactorization.homs (M.gradingShift k) M := by
  refine ⟨?_, LinearMap.ext fun x => ?_⟩
  · intro g h
    change M.Gen at g
    have hid : (M.parity h ≠ M.parity g + 0 → M.basis.repr (M.basis g) h = 0)
        ∧ HasDegree (M.basis.repr (M.basis g) h) (M.deg g + 0 - M.deg h) :=
      (IsGradedMap.id (b := M.basis) (pb := M.parity) (db := M.deg)) g h
    have e : M.basis.repr ((p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier))
        (M.basis g)) h = p * M.basis.repr (M.basis g) h := by
      rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine ⟨fun hne => ?_, ?_⟩
    · show M.basis.repr ((p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier))
        (M.basis g)) h = 0
      rw [e, hid.1 hne, mul_zero]
    · show HasDegree (M.basis.repr ((p • (LinearMap.id :
        M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)) (M.basis g)) h) (M.deg g + k + 0 - M.deg h)
      rw [e]
      have h2 := hp.mul hid.2
      have e2 : k + (M.deg g + 0 - M.deg h) = M.deg g + k + 0 - M.deg h := by ring
      rw [e2] at h2
      exact h2
  · exact (M.d.map_smul p x).symm

/-- Value. The differential of a direct sum acts on each summand by the differential of that
summand. -/
theorem GradedFactorization.directSum_d_single {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (j : J) (x : (F j).carrier) :
    (GradedFactorization.directSum F).d (DFinsupp.single j x)
      = DFinsupp.single j ((F j).d x) := by
  show DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.single j x) = _
  rw [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]

/-- Property. The direct sum is the coproduct of its summands: a linear map out of the direct sum
is a homomorphism of graded factorizations exactly when its restriction to every summand is. -/
theorem GradedFactorization.mem_homs_directSum_iff {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (N : GradedFactorization ι n w)
    (f : (Π₀ j, (F j).carrier) →ₗ[MvPolynomial ι ℚ] N.carrier) :
    f ∈ GradedFactorization.homs (GradedFactorization.directSum F) N
      ↔ ∀ j, f ∘ₗ DFinsupp.lsingle j ∈ GradedFactorization.homs (F j) N := by
  constructor
  · rintro ⟨hg, hc⟩ j
    refine ⟨by simpa using (GradedFactorization.isGradedMap_lsingle F j).comp hg,
      LinearMap.ext fun x => ?_⟩
    have h : f ((GradedFactorization.directSum F).d (DFinsupp.single j x))
        = N.d (f (DFinsupp.single j x)) := LinearMap.congr_fun hc (DFinsupp.single j x)
    rw [GradedFactorization.directSum_d_single] at h
    exact h
  · intro h
    have hf : f = DFinsupp.lsum ℕ fun j => f ∘ₗ DFinsupp.lsingle j := by
      refine DFinsupp.lhom_ext fun j x => ?_
      rw [DFinsupp.lsum_single]
      rfl
    refine ⟨?_, DFinsupp.lhom_ext fun j x => ?_⟩
    · rw [hf]
      exact GradedFactorization.isGradedMap_lsum F _ fun j => (h j).1
    · show f ((GradedFactorization.directSum F).d (DFinsupp.single j x))
        = N.d (f (DFinsupp.single j x))
      rw [GradedFactorization.directSum_d_single]
      exact LinearMap.congr_fun (h j).2 x

/-- Property. A direct sum with a single summand is isomorphic to that summand. -/
theorem GradedFactorization.directSum_unit_iso (M : GradedFactorization ι n w) :
    Nonempty (GradedFactorization.directSum (fun _ : Unit => M) ≅ M) := by
  have h1 : ∀ j : Unit, (DFinsupp.lsum ℕ fun _ : Unit => (LinearMap.id :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)) ∘ₗ DFinsupp.lsingle j = LinearMap.id := by
    intro j
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lsum_single]
  have h2 : (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun _ : Unit => M.carrier) ())
      ∘ₗ (DFinsupp.lsum ℕ fun _ : Unit => (LinearMap.id :
        M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)) = LinearMap.id := by
    refine DFinsupp.lhom_ext fun j x => ?_
    rw [LinearMap.comp_apply, DFinsupp.lsum_single]
    rfl
  have hhom : (DFinsupp.lsum ℕ fun _ : Unit => (LinearMap.id :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier))
        ∈ GradedFactorization.homs (GradedFactorization.directSum fun _ : Unit => M) M := by
    refine (GradedFactorization.mem_homs_directSum_iff (fun _ : Unit => M) M _).mpr fun j => ?_
    rw [h1 j]
    exact (𝟙 M : M ⟶ M).2
  have hinv : (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun _ : Unit => M.carrier) ())
      ∈ GradedFactorization.homs M (GradedFactorization.directSum fun _ : Unit => M) :=
    (GradedFactorization.mem_homs_directSum_iff (fun _ : Unit => M)
      (GradedFactorization.directSum fun _ : Unit => M) LinearMap.id).mp
        ⟨IsGradedMap.id, rfl⟩ ()
  exact ⟨{ hom := ⟨_, hhom⟩
           inv := ⟨_, hinv⟩
           hom_inv_id := Subtype.ext h2
           inv_hom_id := Subtype.ext (h1 ()) }⟩

/-- Non-example. The direct sum of two copies of the factorization with maps `x` and `xⁿ` is not
isomorphic to one copy. -/
theorem not_iso_directSum_xFactorization (n : ℕ) :
    ¬ Nonempty (GradedFactorization.directSum (fun _ : Fin 2 => xFactorization n)
      ≅ xFactorization n) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := GradedFactorization.nonempty_gen_equiv_of_iso e
  have hf : Fintype.card (Σ _ : Fin 2, Fin 2) = Fintype.card (Fin 2) := Fintype.card_congr f
  simp at hf

/-- Property. The inclusion of a summand into a direct sum is a homomorphism of graded
factorizations. -/
theorem GradedFactorization.lsingle_mem_homs_directSum {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (j : J) :
    DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
      ∈ GradedFactorization.homs (F j) (GradedFactorization.directSum F) :=
  (GradedFactorization.mem_homs_directSum_iff F (GradedFactorization.directSum F)
    LinearMap.id).mp ⟨IsGradedMap.id, rfl⟩ j

/-- Property. The projection of a direct sum onto a summand is a homomorphism of graded
factorizations. -/
theorem GradedFactorization.lapply_mem_homs_directSum {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) (j : J) :
    DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
      ∈ GradedFactorization.homs (GradedFactorization.directSum F) (F j) := by
  refine (GradedFactorization.mem_homs_directSum_iff F (F j) _).mpr fun i => ?_
  by_cases hij : i = j
  · subst hij
    have e : DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) i
        ∘ₗ DFinsupp.lsingle i = LinearMap.id :=
      LinearMap.ext fun x => by simp
    rw [e]
    exact (𝟙 (F i) : F i ⟶ F i).2
  · have e : DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
        ∘ₗ DFinsupp.lsingle i = 0 :=
      LinearMap.ext fun x => by simp [hij]
    rw [e]
    exact (GradedFactorization.homs (F i) (F j)).zero_mem

/-- Property. The grading shift commutes with direct sums. -/
theorem GradedFactorization.directSum_gradingShift {J : Type}
    (F : J → GradedFactorization ι n w) (k : ℤ) :
    (GradedFactorization.directSum F).gradingShift k
      = GradedFactorization.directSum fun j => (F j).gradingShift k :=
  rfl

/-- Property. The shift commutes with direct sums. -/
theorem GradedFactorization.directSum_shift {J : Type}
    (F : J → GradedFactorization ι n w) :
    (GradedFactorization.directSum F).shift
      = GradedFactorization.directSum fun j => (F j).shift := by
  have hd : -(DFinsupp.mapRange.linearMap fun j => (F j).d)
      = DFinsupp.mapRange.linearMap fun j => -(F j).d := by
    classical
    refine DFinsupp.lhom_ext fun j x => ?_
    simp
  unfold GradedFactorization.shift GradedFactorization.directSum
  congr 1

/-- Property. A direct sum, possibly infinite, of factorizations is contractible exactly when
every summand is contractible. -/
theorem GradedFactorization.homotopic_id_zero_directSum_iff {J : Type} [DecidableEq J]
    (F : J → GradedFactorization ι n w) :
    GradedFactorization.Homotopic (𝟙 (GradedFactorization.directSum F)) 0
      ↔ ∀ j, GradedFactorization.Homotopic (𝟙 (F j)) 0 := by
  constructor
  · intro h j
    have h1 := (h.comp_right (⟨_, GradedFactorization.lapply_mem_homs_directSum F j⟩ :
      GradedFactorization.directSum F ⟶ F j)).comp_left
        (⟨_, GradedFactorization.lsingle_mem_homs_directSum F j⟩ :
          F j ⟶ GradedFactorization.directSum F)
    have e1 : (⟨_, GradedFactorization.lsingle_mem_homs_directSum F j⟩ :
        F j ⟶ GradedFactorization.directSum F) ≫ 𝟙 (GradedFactorization.directSum F)
          ≫ (⟨_, GradedFactorization.lapply_mem_homs_directSum F j⟩ :
            GradedFactorization.directSum F ⟶ F j) = 𝟙 (F j) :=
      Subtype.ext (LinearMap.ext fun x => by
        show DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
          (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j x) = x
        simp)
    rw [e1, Limits.zero_comp, Limits.comp_zero] at h1
    exact h1
  · intro h
    choose s hs he using h
    have hg : ∀ j, IsGradedMap (F j).basis (F j).parity (F j).deg
        (DFinsupp.basis fun j => (F j).basis) (fun x : Σ j, (F j).Gen => (F x.1).parity x.2)
        (fun x : Σ j, (F j).Gen => (F x.1).deg x.2)
        (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j ∘ₗ s j) 1
        (-(n + 1)) := fun j => by
      simpa using (hs j).comp (GradedFactorization.isGradedMap_lsingle F j)
    have hd : ∀ j (x : (F j).carrier),
        (DFinsupp.mapRange.linearMap fun j => (F j).d) (DFinsupp.single j x)
          = DFinsupp.single j ((F j).d x) := fun j x =>
      GradedFactorization.directSum_d_single F j x
    refine ⟨DFinsupp.lsum ℕ fun j => DFinsupp.lsingle j ∘ₗ s j,
      GradedFactorization.isGradedMap_lsum F _ hg, ?_⟩
    show (LinearMap.id : (Π₀ j, (F j).carrier) →ₗ[MvPolynomial ι ℚ] Π₀ j, (F j).carrier) - 0
      = (DFinsupp.lsum ℕ fun j => DFinsupp.lsingle j ∘ₗ s j)
          ∘ₗ (DFinsupp.mapRange.linearMap fun j => (F j).d)
        + (DFinsupp.mapRange.linearMap fun j => (F j).d)
          ∘ₗ (DFinsupp.lsum ℕ fun j => DFinsupp.lsingle j ∘ₗ s j)
    refine DFinsupp.lhom_ext fun j x => ?_
    have hj : x = s j ((F j).d x) + (F j).d (s j x) := by
      have := LinearMap.congr_fun (he j) x
      simpa using this
    rw [sub_zero, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hd, DFinsupp.lsum_single, DFinsupp.lsum_single,
      LinearMap.comp_apply, LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lsingle_apply,
      hd, ← DFinsupp.single_add, ← hj]

/-- Property. The shift of a contractible factorization is contractible. -/
theorem GradedFactorization.homotopic_id_zero_shift (M : GradedFactorization ι n w)
    (h : GradedFactorization.Homotopic (𝟙 M) 0) :
    GradedFactorization.Homotopic (𝟙 M.shift) 0 := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨-s, ?_, ?_⟩
  · intro g g'
    have h1 := hs.neg g g'
    exact ⟨fun hne => h1.1 (fun e => hne (by
        show M.parity g' + 1 = M.parity g + 1 + 1
        rw [e])), h1.2⟩
  · show (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) - 0
      = (-s) ∘ₗ (-M.d) + (-M.d) ∘ₗ (-s)
    have he' : (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) - 0
        = s ∘ₗ M.d + M.d ∘ₗ s := he
    rw [he']
    refine LinearMap.ext fun x => ?_
    simp

/-- Property. Every grading shift of a contractible factorization is contractible. -/
theorem GradedFactorization.homotopic_id_zero_gradingShift (M : GradedFactorization ι n w)
    (k : ℤ) (h : GradedFactorization.Homotopic (𝟙 M) 0) :
    GradedFactorization.Homotopic (𝟙 (M.gradingShift k)) 0 := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨s, fun g g' => ⟨(hs g g').1, ?_⟩, he⟩
  have h2 := (hs g g').2
  have e : M.deg g + k + -((n : ℤ) + 1) - (M.deg g' + k) = M.deg g + -((n : ℤ) + 1) - M.deg g' := by
    ring
  show HasDegree (M.basis.repr (s (M.basis g)) g') (M.deg g + k + -((n : ℤ) + 1) - (M.deg g' + k))
  rw [e]
  exact h2

/-- Example. Every direct sum, possibly infinite, of copies of the factorization `(6)` with maps
`1` and `xⁿ⁺¹` and of its shift with maps `-xⁿ⁺¹` and `-1`, which is the factorization `(7)` up
to sign, each with its degrees raised by any integer, is contractible. -/
theorem GradedFactorization.homotopic_id_zero_directSum_unitFactorization (n : ℕ) {J : Type}
    [DecidableEq J] (F : J → GradedFactorization Unit n (1 * X () ^ (n + 1)))
    (hF : ∀ j, ∃ k : ℤ, F j = (unitFactorization n).gradingShift k
      ∨ F j = ((unitFactorization n).gradingShift k).shift) :
    GradedFactorization.Homotopic (𝟙 (GradedFactorization.directSum F)) 0 := by
  refine (GradedFactorization.homotopic_id_zero_directSum_iff F).mpr fun j => ?_
  obtain ⟨k, h | h⟩ := hF j
  · rw [h]
    exact GradedFactorization.homotopic_id_zero_gradingShift _ k
      (GradedFactorization.homotopic_id_zero_unitFactorization n)
  · rw [h]
    exact GradedFactorization.homotopic_id_zero_shift _
      (GradedFactorization.homotopic_id_zero_gradingShift _ k
        (GradedFactorization.homotopic_id_zero_unitFactorization n))

/-- Non-example. For `n ≥ 1` no direct sum of copies of the factorization with maps `x` and `xⁿ`
over a nonempty index set is contractible. -/
theorem GradedFactorization.not_homotopic_id_zero_directSum_xFactorization (n : ℕ) (hn : 1 ≤ n)
    {J : Type} [DecidableEq J] [Nonempty J] :
    ¬ GradedFactorization.Homotopic
      (𝟙 (GradedFactorization.directSum fun _ : J => xFactorization n)) 0 := fun h =>
  GradedFactorization.not_homotopic_id_zero_xFactorization n hn
    ((GradedFactorization.homotopic_id_zero_directSum_iff _).mp h (Classical.arbitrary J))

/-- Property. Splitting of idempotents: a factorization `M` is isomorphic to the direct sum of two
factorizations `F 0` and `F 1` exactly when it has an idempotent endomorphism `e` such that `e`
is a projection onto `F 0` followed by an inclusion of `F 0`, and `1 - e` is a projection onto
`F 1` followed by an inclusion of `F 1`. -/
theorem GradedFactorization.nonempty_iso_directSum_iff (M : GradedFactorization ι n w)
    (F : Fin 2 → GradedFactorization ι n w) :
    Nonempty (M ≅ GradedFactorization.directSum F)
      ↔ ∃ (e : M ⟶ M) (i : ∀ j, F j ⟶ M) (p : ∀ j, M ⟶ F j),
          e ≫ e = e ∧ (∀ j, i j ≫ p j = 𝟙 (F j)) ∧ p 0 ≫ i 0 = e ∧ p 1 ≫ i 1 = 𝟙 M - e := by
  let inc : ∀ j, F j ⟶ GradedFactorization.directSum F := fun j =>
    ⟨_, GradedFactorization.lsingle_mem_homs_directSum F j⟩
  let pr : ∀ j, GradedFactorization.directSum F ⟶ F j := fun j =>
    ⟨_, GradedFactorization.lapply_mem_homs_directSum F j⟩
  have hip : ∀ j, inc j ≫ pr j = 𝟙 (F j) := fun j =>
    Subtype.ext (LinearMap.ext fun x => by
      show DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
        (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j x) = x
      simp)
  have hsum : pr 0 ≫ inc 0 + pr 1 ≫ inc 1 = 𝟙 (GradedFactorization.directSum F) :=
    Subtype.ext (DFinsupp.lhom_ext fun j x => by
      show DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) 0
          (DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) 0
            (DFinsupp.single j x))
        + DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) 1
          (DFinsupp.lapply (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) 1
            (DFinsupp.single j x)) = DFinsupp.single j x
      fin_cases j <;> simp)
  constructor
  · rintro ⟨φ⟩
    have h01 : (φ.hom ≫ pr 0) ≫ inc 0 ≫ φ.inv + (φ.hom ≫ pr 1) ≫ inc 1 ≫ φ.inv = 𝟙 M := by
      have : (φ.hom ≫ pr 0) ≫ inc 0 ≫ φ.inv + (φ.hom ≫ pr 1) ≫ inc 1 ≫ φ.inv
          = φ.hom ≫ (pr 0 ≫ inc 0 + pr 1 ≫ inc 1) ≫ φ.inv := by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      rw [this, hsum, Category.id_comp, φ.hom_inv_id]
    have hpi : ∀ j, (inc j ≫ φ.inv) ≫ φ.hom ≫ pr j = 𝟙 (F j) := fun j => by
      rw [Category.assoc, φ.inv_hom_id_assoc, hip]
    refine ⟨(φ.hom ≫ pr 0) ≫ inc 0 ≫ φ.inv, fun j => inc j ≫ φ.inv, fun j => φ.hom ≫ pr j,
      ?_, hpi, rfl, ?_⟩
    · have := hpi 0
      simp only [Category.assoc] at this ⊢
      rw [reassoc_of% this]
    · rw [← h01]
      abel
  · rintro ⟨e, i, p, -, hpi, h0, h1⟩
    have hs : p 0 ≫ i 0 + p 1 ≫ i 1 = 𝟙 M := by
      rw [h0, h1]
      abel
    have hie : i 0 ≫ e = i 0 := by
      rw [← h0, ← Category.assoc, hpi, Category.id_comp]
    have h10 : i 0 ≫ p 1 = 0 := by
      have h2 : i 0 ≫ p 1 ≫ i 1 = 0 := by
        rw [h1, Preadditive.comp_sub, Category.comp_id, hie, sub_self]
      have h3 : (i 0 ≫ p 1 ≫ i 1) ≫ p 1 = i 0 ≫ p 1 := by
        rw [Category.assoc, Category.assoc, hpi, Category.comp_id]
      rw [← h3, h2, Limits.zero_comp]
    have h01 : i 1 ≫ p 0 = 0 := by
      have h2 : i 1 ≫ p 0 ≫ i 0 = 0 := by
        have h4 : i 1 ≫ p 1 ≫ i 1 = i 1 := by
          rw [← Category.assoc, hpi, Category.id_comp]
        have h5 : i 1 ≫ (p 0 ≫ i 0 + p 1 ≫ i 1) = i 1 := by
          rw [hs, Category.comp_id]
        rw [Preadditive.comp_add, h4] at h5
        exact add_eq_right.mp h5
      have h3 : (i 1 ≫ p 0 ≫ i 0) ≫ p 0 = i 1 ≫ p 0 := by
        rw [Category.assoc, Category.assoc, hpi, Category.comp_id]
      rw [← h3, h2, Limits.zero_comp]
    have hl : ∀ j, (DFinsupp.lsum ℕ fun j => (i j).1) ∘ₗ DFinsupp.lsingle j = (i j).1 := fun j =>
      LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lsum_single]
    let inv : GradedFactorization.directSum F ⟶ M :=
      ⟨DFinsupp.lsum ℕ fun j => (i j).1,
        (GradedFactorization.mem_homs_directSum_iff F M _).mpr fun j => by
          rw [hl j]
          exact (i j).2⟩
    have hinc : ∀ j, inc j ≫ inv = i j := fun j => Subtype.ext (hl j)
    refine ⟨{ hom := p 0 ≫ inc 0 + p 1 ≫ inc 1
              inv := inv
              hom_inv_id := ?_
              inv_hom_id := ?_ }⟩
    · rw [Preadditive.add_comp, Category.assoc, Category.assoc, hinc, hinc, hs]
    · have key : ∀ j, inc j ≫ inv ≫ (p 0 ≫ inc 0 + p 1 ≫ inc 1) = inc j := by
        intro j
        rw [← Category.assoc, hinc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
        fin_cases j
        · show (i 0 ≫ p 0) ≫ inc 0 + (i 0 ≫ p 1) ≫ inc 1 = inc 0
          rw [hpi, h10, Limits.zero_comp, add_zero, Category.id_comp]
        · show (i 1 ≫ p 0) ≫ inc 0 + (i 1 ≫ p 1) ≫ inc 1 = inc 1
          rw [hpi, h01, Limits.zero_comp, zero_add, Category.id_comp]
      refine Subtype.ext (DFinsupp.lhom_ext fun j x => ?_)
      exact LinearMap.congr_fun (congrArg Subtype.val (key j)) x

/-- Non-example. The identity map is not a homomorphism from a factorization with a generator to
its shift: it does not preserve parity. -/
theorem GradedFactorization.id_not_mem_homs_shift (M : GradedFactorization ι n w) (g : M.Gen) :
    (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∉ GradedFactorization.homs M M.shift := by
  rintro ⟨hg, -⟩
  have h := (hg g g).1 (by
    show M.parity g + 1 ≠ M.parity g + 0
    intro e
    have h1 : (1 : ZMod 2) = 0 := by simpa using e
    exact absurd h1 (by decide))
  have h' : M.basis.repr (M.basis g) g = 0 := h
  simp at h'

/-- Property. Rewriting the potential along the trivial equality changes nothing. -/
theorem GradedFactorization.ofEq_rfl (M : GradedFactorization ι n w) : M.ofEq rfl = M :=
  rfl

end

end MatrixFactorization
