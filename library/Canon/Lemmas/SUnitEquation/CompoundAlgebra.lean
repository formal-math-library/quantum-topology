import Canon.Lemmas.SUnitEquation.Compound
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The algebra of compounds

The wedge of `q` vectors is the universal alternating function of `q` vectors: an alternating map
is the combination of its values at the increasing families of standard basis vectors, with the
coordinates of the wedge as coefficients. From this come the theorem of Cauchy and Binet for the
matrices of minors, the action of a compound matrix on wedges, the multiplicativity of compounds
and the independence of the wedges of independent vectors.

* `SUnitEquation.minors q X`: the matrix of the minors of order `q` of a rectangular matrix.
* `SUnitEquation.alternatingMap_eq_sum_wedge_smul`: an alternating map in terms of wedges.
* `SUnitEquation.minors_mul`: the theorem of Cauchy and Binet.
* `SUnitEquation.wedge_mulVec`: the compound of `L` takes the wedge of `y` to the wedge of `L y`.
* `SUnitEquation.compound_mul`, `SUnitEquation.compound_one`,
  `SUnitEquation.det_compound_ne_zero`: compounds are multiplicative and keep regularity.
* `SUnitEquation.linearIndependent_wedge`: the wedges of the increasing subfamilies of a linearly
  independent family are linearly independent.
* `SUnitEquation.wedge_sum_smul`, `SUnitEquation.wedge_mem_span_of_mem_span`: the wedge of
  combinations of a family of vectors in terms of the wedges of its increasing subfamilies.
* `SUnitEquation.wedgeAlternating`: the wedge as an alternating map.
* `SUnitEquation.exists_submodule_ne_top_of_wedge`: the points all of whose wedges lie in a
  proper subspace of the compound space lie in a proper subspace.
-/

open Finset
open scoped Matrix

namespace SUnitEquation

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Type*} [CommRing R] {q : ℕ}

/-- A sum over the injective families of `q` indices is a sum over the `q`-element subsets and
the orders in which their elements are listed. -/
theorem sum_injective_eq_sum_sub_perm {N : Type*} [AddCommMonoid N] (F : (Fin q → ι) → N) :
    ∑ g : Fin q → ι with Function.Injective g, F g =
      ∑ s : Sub ι q, ∑ τ : Equiv.Perm (Fin q), F fun a => s.1.orderEmbOfFin s.2 (τ a) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ a => p.1.1.orderEmbOfFin p.1.2 (p.2 a)) ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩
  · rintro ⟨s, τ⟩ _ ⟨s', τ'⟩ _ h
    have hs : s = s' := by
      apply Subtype.ext
      rw [← Finset.image_orderEmbOfFin_univ s.1 s.2,
        ← Finset.image_orderEmbOfFin_univ s'.1 s'.2]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨τ' (τ.symm a), by simpa using (congrFun h (τ.symm a)).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨τ (τ'.symm a), by simpa using congrFun h (τ'.symm a)⟩
    subst hs
    refine Prod.ext rfl (Equiv.ext fun a => ?_)
    exact (s.1.orderEmbOfFin s.2).injective (congrFun h a)
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hcard : (Finset.univ.image g).card = q := by
      rw [Finset.card_image_of_injective _ hg.2, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ a, g a ∈ Finset.univ.image g := fun a =>
      Finset.mem_image_of_mem g (Finset.mem_univ a)
    set τ₀ : Fin q → Fin q := fun a =>
      ((Finset.univ.image g).orderIsoOfFin hcard).symm ⟨g a, hmem a⟩ with hτ₀
    have hinj : Function.Injective τ₀ := fun a b hab => by
      have := ((Finset.univ.image g).orderIsoOfFin hcard).symm.injective hab
      exact hg.2 (congrArg Subtype.val this)
    refine ⟨(⟨Finset.univ.image g, hcard⟩,
      Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.1 hinj)), Finset.mem_univ _, ?_⟩
    funext a
    simp only [Equiv.ofBijective_apply, hτ₀, ← Finset.coe_orderIsoOfFin_apply,
      OrderIso.apply_symm_apply]
  · intro p _
    rfl

/-- **The wedge is the universal alternating function.** An alternating map of `q` vectors is
the combination of its values at the increasing families of standard basis vectors whose
coefficients are the coordinates of the wedge of the vectors. -/
theorem alternatingMap_eq_sum_wedge_smul {N : Type*} [AddCommGroup N] [Module R N]
    (f : (ι → R) [⋀^Fin q]→ₗ[R] N) (y : Fin q → ι → R) :
    f y = ∑ s : Sub ι q,
      wedge q y s • f fun a => Pi.single (s.1.orderEmbOfFin s.2 a) (1 : R) := by
  have hy : y = fun a => ∑ j, y a j • (Pi.single j (1 : R) : ι → R) :=
    funext fun a => pi_eq_sum_univ' (y a)
  have h1 : f y =
      ∑ g : Fin q → ι, (∏ a, y a (g a)) • f fun a => Pi.single (g a) (1 : R) := by
    conv_lhs => rw [hy]
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [AlternatingMap.coe_multilinearMap, f.map_smul_univ]
  rw [h1, ← Finset.sum_filter_of_ne (p := fun g : Fin q → ι => Function.Injective g),
    sum_injective_eq_sum_sub_perm]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hperm : ∀ τ : Equiv.Perm (Fin q),
        (f fun a => Pi.single (s.1.orderEmbOfFin s.2 (τ a)) (1 : R)) =
          ((Equiv.Perm.sign τ : ℤ) : R) •
            f fun a => Pi.single (s.1.orderEmbOfFin s.2 a) (1 : R) := by
      intro τ
      have := f.map_perm (fun a => (Pi.single (s.1.orderEmbOfFin s.2 a) (1 : R) : ι → R)) τ
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R] at this
      exact this
    simp_rw [hperm, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    rw [wedge, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_comm]
    rfl
  · intro g _ hg
    by_contra hinj
    exact hg (by rw [f.map_eq_zero_of_not_injective _ (fun h => hinj fun a b hab => h (by
      simp only [hab])), smul_zero])

variable {κ : Type*} [LinearOrder κ] {μ : Type*} [LinearOrder μ]

/-- The wedge of the images of `q` vectors under a linear map, in the coordinates of the wedge of
the vectors: the coefficients are the wedges of the images of the standard basis vectors. -/
theorem wedge_comp_linearMap (g : (ι → R) →ₗ[R] κ → R) (y : Fin q → ι → R)
    (s : Sub κ q) :
    wedge q (fun a => g (y a)) s =
      ∑ t : Sub ι q, wedge q y t *
        wedge q (fun a => g (Pi.single (t.1.orderEmbOfFin t.2 a) (1 : R))) s :=
  alternatingMap_eq_sum_wedge_smul
    ((Matrix.detRowAlternating (R := R) (n := Fin q)).compLinearMap
      ((LinearMap.funLeft R R (s.1.orderEmbOfFin s.2)).comp g)) y

/-- The matrix of the minors of order `q` of a rectangular matrix, the rows and the columns of a
minor taken in increasing order. For a square matrix this is its `q`-th compound. -/
def minors (q : ℕ) (X : Matrix κ ι R) : Matrix (Sub κ q) (Sub ι q) R :=
  fun s t => (X.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

omit [Fintype ι] in
/-- The matrix of the minors of the transpose is the transpose of the matrix of the minors. -/
theorem minors_transpose (X : Matrix κ ι R) : minors q X.transpose = (minors q X).transpose := by
  ext s t
  rw [Matrix.transpose_apply, minors, minors, ← Matrix.det_transpose]
  rfl

omit [Fintype ι] in
/-- The matrix of the minors of the image of a matrix under a ring homomorphism is the image of its
matrix of minors. -/
theorem minors_map {S : Type*} [CommRing S] (f : R →+* S) (X : Matrix κ ι R) :
    minors q (X.map f) = (minors q X).map f := by
  ext s t
  rw [Matrix.map_apply, minors, minors, RingHom.map_det]
  rfl

/-- The wedge of the combinations `y a ᵥ* X` of the rows of `X` is the combination of the wedges
of the rows of `X` with the coordinates of the wedge of the coefficients `y`. -/
theorem wedge_vecMul (X : Matrix ι κ R) (y : Fin q → ι → R) :
    wedge q (fun a => y a ᵥ* X) = wedge q y ᵥ* minors q X := by
  funext s
  rw [show (fun a => y a ᵥ* X) = fun a => Matrix.toLinearMapRight' X (y a) from rfl,
    wedge_comp_linearMap]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  funext a
  rw [Matrix.toLinearMapRight'_apply, Matrix.single_one_vecMul]
  rfl

/-- **The compound acts on wedges**: the wedge of the images `X *ᵥ y a` is the image of the wedge
under the matrix of minors of `X`. -/
theorem wedge_mulVec (X : Matrix κ ι R) (y : Fin q → ι → R) :
    wedge q (fun a => X *ᵥ y a) = minors q X *ᵥ wedge q y := by
  have h := wedge_vecMul X.transpose y
  simp_rw [Matrix.vecMul_transpose] at h
  rw [h, minors_transpose, Matrix.vecMul_transpose]

/-- The wedge of the images of `q` vectors under a square matrix is the image of their wedge
under the compound matrix. -/
theorem compound_mulVec_wedge (L : Matrix ι ι R) (y : Fin q → ι → R) :
    (compound q L).mulVec (wedge q y) = wedge q fun a => L.mulVec (y a) :=
  (wedge_mulVec L y).symm

/-- The wedge of the combinations `∑ k, c a k • x k` of a family of vectors `x` is the
combination of the wedges of the increasing subfamilies of `x` whose coefficients are the
coordinates of the wedge of the coefficients. -/
theorem wedge_sum_smul (x : ι → κ → R) (c : Fin q → ι → R) :
    wedge q (fun a => ∑ k, c a k • x k) =
      ∑ σ : Sub ι q, wedge q c σ • wedge q fun a => x (σ.1.orderEmbOfFin σ.2 a) := by
  have h := wedge_vecMul (Matrix.of x) c
  have h1 : (fun a => c a ᵥ* Matrix.of x) = fun a => ∑ k, c a k • x k := by
    funext a i
    simp [Matrix.vecMul, dotProduct]
  rw [h1] at h
  rw [h]
  funext t
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **The theorem of Cauchy and Binet**: the matrix of minors of a product is the product of the
matrices of minors. -/
theorem minors_mul (X : Matrix κ ι R) (Y : Matrix ι μ R) :
    minors q (X * Y) = minors q X * minors q Y := by
  funext s
  exact wedge_vecMul Y fun a => X (s.1.orderEmbOfFin s.2 a)

omit [Fintype ι] in
/-- The matrix of minors of the identity matrix is the identity matrix. -/
theorem minors_one : minors q (1 : Matrix ι ι R) = 1 := by
  ext s t
  rw [minors]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.submatrix_one _ (s.1.orderEmbOfFin s.2).injective, Matrix.det_one,
      Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hst]
    obtain ⟨i, his, hit⟩ : ∃ i ∈ s.1, i ∉ t.1 := by
      by_contra h
      push Not at h
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.2, t.2])))
    obtain ⟨a, rfl⟩ : ∃ a, s.1.orderEmbOfFin s.2 a = i := by
      have : i ∈ Set.range (s.1.orderEmbOfFin s.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact his
      exact this
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    rw [Matrix.submatrix_apply, Matrix.one_apply_ne]
    intro h
    exact hit (h ▸ Finset.orderEmbOfFin_mem t.1 t.2 b)

/-- Compounds are multiplicative. -/
theorem compound_mul (L M : Matrix ι ι R) : compound q (L * M) = compound q L * compound q M :=
  minors_mul L M

omit [Fintype ι] in
/-- The compound of the identity matrix is the identity matrix. -/
theorem compound_one : compound q (1 : Matrix ι ι R) = 1 :=
  minors_one

omit [Fintype ι] in
/-- The compound of the image of a matrix under a ring homomorphism is the image of its compound. -/
theorem compound_map {S : Type*} [CommRing S] (f : R →+* S) (L : Matrix ι ι R) :
    compound q (L.map f) = (compound q L).map f :=
  minors_map f L

omit [Fintype ι] in
/-- The wedge of an increasing family of standard basis vectors is a standard basis vector of
the compound space. -/
theorem wedge_single (s : Sub ι q) :
    wedge q (fun a => Pi.single (s.1.orderEmbOfFin s.2 a) (1 : R)) = Pi.single s 1 := by
  have h : wedge q (fun a => (1 : Matrix ι ι R) (s.1.orderEmbOfFin s.2 a)) =
      (1 : Matrix _ _ R) s :=
    congrFun (minors_one (ι := ι) (R := R) (q := q)) s
  have h1 : (fun a => (Pi.single (s.1.orderEmbOfFin s.2 a) (1 : R) : ι → R)) =
      fun a => (1 : Matrix ι ι R) (s.1.orderEmbOfFin s.2 a) := by
    funext a j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, h]
  funext t
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The compound of a matrix with invertible determinant has invertible determinant. -/
theorem isUnit_det_compound {L : Matrix ι ι R} (hL : IsUnit L.det) :
    IsUnit (compound q L).det := by
  have h : compound q L * compound q L⁻¹ = 1 := by
    rw [← compound_mul, Matrix.mul_nonsing_inv L hL, compound_one]
  exact Matrix.isUnit_det_of_right_inverse h

/-- The compound of a matrix with non-zero determinant over a domain has non-zero
determinant. -/
theorem det_compound_ne_zero [IsDomain R] {L : Matrix ι ι R} (hL : L.det ≠ 0) (q : ℕ) :
    (compound q L).det ≠ 0 := by
  intro h
  have hu : IsUnit (L.map (algebraMap R (FractionRing R))).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 fun h0 =>
      hL ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R (FractionRing R)) _ h0)
  have := isUnit_det_compound (q := q) hu
  rw [compound_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero] at this
  exact not_isUnit_zero this

/-- **The wedges of independent vectors are independent**: for a linearly independent family
of vectors indexed by a linear order, the wedges of its increasing subfamilies of `q` vectors are
linearly independent. -/
theorem linearIndependent_wedge {K : Type*} [Field K] [Fintype κ] (x : κ → ι → K)
    (hx : LinearIndependent K x) :
    LinearIndependent K fun σ : Sub κ q => wedge q fun a => x (σ.1.orderEmbOfFin σ.2 a) := by
  classical
  have hinj : Function.Injective (Matrix.toLinearMapRight' (Matrix.of x)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [Matrix.toLinearMapRight'_apply] at hc
    have hc' : ∑ k, c k • x k = 0 := by
      rw [← hc]
      funext i
      simp [Matrix.vecMul, dotProduct]
    exact funext (Fintype.linearIndependent_iff.1 hx c hc')
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  have hXZ : Matrix.of x * LinearMap.toMatrixRight' g = 1 := by
    have := LinearMap.toMatrixRight'_comp (Matrix.toLinearMapRight' (Matrix.of x)) g
    rw [hg, LinearMap.toMatrixRight'_id] at this
    rw [this]
    congr 1
    exact (LinearMap.toMatrixRight'.apply_symm_apply (Matrix.of x)).symm
  have hmin : minors q (Matrix.of x) * minors q (LinearMap.toMatrixRight' g) = 1 := by
    rw [← minors_mul, hXZ, minors_one]
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have h0 : c ᵥ* minors q (Matrix.of x) = 0 := by
    rw [← hc]
    funext t
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have := congrArg (fun v => v ᵥ* minors q (LinearMap.toMatrixRight' g)) h0
  simp only [Matrix.vecMul_vecMul, hmin, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  exact congrFun this σ

/-- A wedge one of whose vectors is a combination of the vectors `x k` with `k` in a set `P` is a
combination of the wedges of those increasing subfamilies of the spanning family `x` that
contain an index in `P`. -/
theorem wedge_mem_span_of_mem_span {K : Type*} [Field K] (x : ι → κ → K)
    (hx : Submodule.span K (Set.range x) = ⊤) (P : Set ι) (y : Fin q → κ → K) (a₀ : Fin q)
    (hy : y a₀ ∈ Submodule.span K (x '' P)) :
    wedge q y ∈ Submodule.span K
      ((fun σ : Sub ι q => wedge q fun a => x (σ.1.orderEmbOfFin σ.2 a)) ''
        {σ | ∃ k ∈ σ.1, k ∈ P}) := by
  classical
  have hc : ∀ a, ∃ c : ι → K, ∑ k, c k • x k = y a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hx ▸ Submodule.mem_top)
  choose c hc using hc
  obtain ⟨l, hl, hly⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hy
  have hl0 : ∀ k, k ∉ P → l k = 0 := fun k hk => by
    by_contra h
    exact hk (hl (Finsupp.mem_support_iff.2 h))
  have hly' : ∑ k, l k • x k = y a₀ := by
    rw [← hly, Finsupp.linearCombination_apply]
    exact (Finsupp.sum_fintype l (fun i a => a • x i) fun i => zero_smul K (x i)).symm
  set c' : Fin q → ι → K := fun a => if a = a₀ then ⇑l else c a with hc'
  have hy' : y = fun a => ∑ k, c' a k • x k := by
    funext a
    by_cases ha : a = a₀
    · subst ha
      simp only [hc', if_true, hly']
    · simp only [hc', if_neg ha, hc]
  rw [hy', wedge_sum_smul]
  refine Submodule.sum_mem _ fun σ _ => ?_
  by_cases hσ : ∃ k ∈ σ.1, k ∈ P
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hσ, rfl⟩)
  · have h0 : wedge q c' σ = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b => ?_
      simp only [Matrix.of_apply, hc', if_true]
      exact hl0 _ fun hP => hσ ⟨_, Finset.orderEmbOfFin_mem σ.1 σ.2 b, hP⟩
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

omit [Fintype ι] in
/-- The wedge of `q` vectors as an alternating map into the compound space. -/
def wedgeAlternating (q : ℕ) : (ι → R) [⋀^Fin q]→ₗ[R] (Sub ι q → R) :=
  AlternatingMap.pi fun s : Sub ι q =>
    (Matrix.detRowAlternating (R := R) (n := Fin q)).compLinearMap
      (LinearMap.funLeft R R (s.1.orderEmbOfFin s.2))

omit [Fintype ι] in
/-- The alternating map `wedgeAlternating q` takes a family of `q` vectors to its wedge. -/
@[simp]
theorem wedgeAlternating_apply (y : Fin q → ι → R) : wedgeAlternating q y = wedge q y :=
  rfl

/-- The points all of whose wedges lie in a proper subspace of the compound space lie in a
proper subspace. -/
theorem exists_submodule_ne_top_of_wedge {K : Type*} [Field K] {q : ℕ} (hq : 0 < q)
    (H : Submodule K (Sub ι q → K)) (hH : H ≠ ⊤) :
    ∃ T : Submodule K (ι → K), T ≠ ⊤ ∧
      ∀ y : ι → K,
        (∀ z : Fin q → ι → K, z ⟨0, hq⟩ = y → wedge q z ∈ H) → y ∈ T := by
  classical
  let T : Submodule K (ι → K) :=
    { carrier := {y | ∀ z : Fin q → ι → K, wedge q (Function.update z ⟨0, hq⟩ y) ∈ H}
      add_mem' := fun {y y'} hy hy' z => by
        rw [← wedgeAlternating_apply, AlternatingMap.map_update_add]
        exact H.add_mem (hy z) (hy' z)
      zero_mem' := fun z => by
        rw [← wedgeAlternating_apply, AlternatingMap.map_update_zero]
        exact H.zero_mem
      smul_mem' := fun a y hy z => by
        rw [← wedgeAlternating_apply, AlternatingMap.map_update_smul]
        exact H.smul_mem a (hy z) }
  refine ⟨T, fun hT => hH (eq_top_iff.2 fun v _ => ?_), fun y hy z =>
    hy _ (Function.update_self _ _ _)⟩
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  have hmem : (Pi.single (s.1.orderEmbOfFin s.2 ⟨0, hq⟩) (1 : K) : ι → K) ∈ T := by
    rw [hT]
    exact Submodule.mem_top
  have := hmem fun a => Pi.single (s.1.orderEmbOfFin s.2 a) (1 : K)
  rw [Function.update_eq_self, wedge_single] at this
  exact this

end SUnitEquation
