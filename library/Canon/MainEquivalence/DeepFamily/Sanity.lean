import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.MainEquivalence.DeepFamily

/-!
# Tests for deep families

Let `G` be the group of the matrices `[[a, b, v], [0, 1, w], [0, 0, 1]]` over a field `k` and let
`𝔾ₘ` scale `v` and `w`. Then `G` is the attractor, its Levi subgroup `M` is the group of the
matrices `[[a, b], [0, 1]]`, and the nilpotent radical is the standard representation of `M`. Over
an algebra `R` with an element `x` the transition matrix with `a = T²` and `b = x T` gives a family
of bundles for `M` on the projective line.

* Over a field the bundle is deep if and only if `x` is not zero.
* The family over `k[x]` is not deep, as its member at `x = 0` is not. The conditions on a deep
  bundle hold for it as a whole: it has no sections over `k[x]`. So they have to be asked of the
  members.
-/

namespace RefinedNotions.DeepFamily

noncomputable section

open TensorProduct HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands.BunG MainEquivalence
open ClassicalLanglands.Picard (TwoChartCurve)

variable (k : Type) [Field k]

section Group
/-- The functions on the group `G` of the matrices `[[a, b, v], [0, 1, w], [0, 0, 1]]`, with the
generators `a`, `a⁻¹`, `b`, `v` and `w`. -/
def Fn := MvPolynomial (Fin 5) k ⧸
  Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 5) k)}

instance : CommRing (Fn k) := inferInstanceAs (CommRing (_ ⧸ _))
instance : Algebra k (Fn k) := inferInstanceAs (Algebra k (_ ⧸ _))

variable {k}
/-- The polynomials in the entries as functions on `G`. -/
def mkFn : MvPolynomial (Fin 5) k →ₐ[k] Fn k := Ideal.Quotient.mkₐ k _

theorem mkFn_surjective : Function.Surjective (mkFn (k := k)) := Ideal.Quotient.mk_surjective

instance : Algebra.FiniteType k (Fn k) := Algebra.FiniteType.of_surjective mkFn mkFn_surjective

/-- The entries `a`, `a⁻¹`, `b`, `v` and `w`, as functions on `G`. -/
def gen (i : Fin 5) : Fn k := mkFn (MvPolynomial.X i)

theorem gen_mul : (gen 0 * gen 1 : Fn k) = 1 := by
  have h : mkFn (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 5) k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [map_sub, map_mul, map_one] at h
  exact sub_eq_zero.1 h

variable {S : Type*} [CommRing S] [Algebra k S]

/-- The map of algebras with the values `s` at the entries. -/
def hom (s : Fin 5 → S) (h : s 0 * s 1 = 1) : Fn k →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval s) fun a ha => by
    have : Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 5) k)} ≤
        RingHom.ker (MvPolynomial.aeval s : MvPolynomial (Fin 5) k →ₐ[k] S) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker, h]
    exact this ha

theorem hom_gen (s : Fin 5 → S) (h : s 0 * s 1 = 1) (i : Fin 5) : hom s h (gen i : Fn k) = s i :=
  MvPolynomial.aeval_X s i

theorem hom_ext {f g : Fn k →ₐ[k] S} (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  have : f.comp mkFn = g.comp mkFn := MvPolynomial.algHom_ext h
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mkFn_surjective x
  exact DFunLike.congr_fun this p

/-- The entries of the product of two matrices. -/
def comulVec : Fin 5 → Fn k ⊗[k] Fn k :=
  ![gen 0 ⊗ₜ gen 0, gen 1 ⊗ₜ gen 1, gen 0 ⊗ₜ gen 2 + gen 2 ⊗ₜ 1,
    gen 0 ⊗ₜ gen 3 + gen 2 ⊗ₜ gen 4 + gen 3 ⊗ₜ 1, 1 ⊗ₜ gen 4 + gen 4 ⊗ₜ 1]

theorem comulVec_mul : (comulVec 0 * comulVec 1 : Fn k ⊗[k] Fn k) = 1 := by
  simp [comulVec, gen_mul, Algebra.TensorProduct.one_def]

/-- The entries of the unit matrix. -/
def counitVec : Fin 5 → k := ![1, 1, 0, 0, 0]

theorem counitVec_mul : (counitVec 0 * counitVec 1 : k) = 1 := by simp [counitVec]

/-- The entries of the inverse matrix. -/
def antipodeVec : Fin 5 → Fn k :=
  ![gen 1, gen 0, -(gen 1 * gen 2), gen 1 * gen 2 * gen 4 - gen 1 * gen 3, -gen 4]

theorem antipodeVec_mul : (antipodeVec 0 * antipodeVec 1 : Fn k) = 1 := by
  simp [antipodeVec, mul_comm (gen 1), gen_mul]

instance : Bialgebra k (Fn k) := Bialgebra.ofAlgHom (hom comulVec comulVec_mul)
  (hom counitVec counitVec_mul)
  (hom_ext fun i => by
    fin_cases i <;>
      simp [comulVec, hom_gen, tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc]
    abel)
  (hom_ext fun i => by
    fin_cases i <;> simp [comulVec, counitVec, hom_gen])
  (hom_ext fun i => by
    fin_cases i <;> simp [comulVec, counitVec, hom_gen])

theorem comul_gen (i : Fin 5) : Coalgebra.comul (R := k) (gen i : Fn k) = comulVec i :=
  hom_gen _ comulVec_mul i

theorem counit_gen (i : Fin 5) : Coalgebra.counit (R := k) (gen i : Fn k) = counitVec i :=
  hom_gen _ counitVec_mul i

instance : HopfAlgebra k (Fn k) := HopfAlgebra.ofAlgHom (hom antipodeVec antipodeVec_mul)
  (hom_ext fun i => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      Bialgebra.counitAlgHom_apply, comul_gen, counit_gen]
    have h := gen_mul (k := k)
    fin_cases i <;> simp [antipodeVec, comulVec, counitVec, hom_gen]
    · linear_combination h
    · linear_combination h
    · ring)
  (hom_ext fun i => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      Bialgebra.counitAlgHom_apply, comul_gen, counit_gen]
    have h := gen_mul (k := k)
    fin_cases i <;> simp [antipodeVec, comulVec, counitVec, hom_gen]
    · linear_combination h
    · linear_combination h
    · linear_combination (-gen 2 : Fn k) * h
    · linear_combination (gen 2 * gen 4 - gen 3 : Fn k) * h)

theorem antipode_gen (i : Fin 5) : antipode k (gen i : Fn k) = antipodeVec i :=
  hom_gen _ antipodeVec_mul i
end Group

section Action
variable {k} {S : Type} [CommRing S] [Algebra k S]

theorem points_ext {g g' : Points k (Fn k) S} (h : ∀ i, pointHom g (gen i) = pointHom g' (gen i)) :
    g = g' :=
  Points.val_injective (hom_ext h)

theorem pointHom_mul_gen (g g' : Points k (Fn k) S) (i : Fin 5) : pointHom (g * g') (gen i) =
    (![pointHom g (gen 0) * pointHom g' (gen 0), pointHom g (gen 1) * pointHom g' (gen 1),
      pointHom g (gen 0) * pointHom g' (gen 2) + pointHom g (gen 2),
      pointHom g (gen 0) * pointHom g' (gen 3) + pointHom g (gen 2) * pointHom g' (gen 4) +
        pointHom g (gen 3), pointHom g' (gen 4) + pointHom g (gen 4)] : Fin 5 → S) i := by
  rw [pointHom_mul, comul_gen]
  fin_cases i <;> simp [comulVec]

/-- The point with the entries `v`, `w` scaled by `t`. -/
def scaleVec (t : S) (g : Points k (Fn k) S) : Fin 5 → S :=
  ![pointHom g (gen 0), pointHom g (gen 1), pointHom g (gen 2), t * pointHom g (gen 3),
    t * pointHom g (gen 4)]

theorem scaleVec_mul (t : S) (g : Points k (Fn k) S) : scaleVec t g 0 * scaleVec t g 1 = 1 := by
  change pointHom g (gen 0) * pointHom g (gen 1) = 1
  rw [← map_mul, gen_mul, map_one]

/-- The matrix with the entries `v` and `w` scaled by `t`. -/
def scalePoint (t : S) (g : Points k (Fn k) S) : Points k (Fn k) S :=
  Points.ofAlgHom k (Fn k) (hom (scaleVec t g) (scaleVec_mul t g))

theorem scalePoint_gen (t : S) (g : Points k (Fn k) S) (i : Fin 5) :
    pointHom (scalePoint t g) (gen i) = scaleVec t g i :=
  hom_gen _ (scaleVec_mul t g) i

variable (k) in
/-- The action of `𝔾ₘ` that scales `v` and `w`. -/
def act : CharacterAction k (Fn k) ℤ where
  act t g := scalePoint (t (Multiplicative.ofAdd 1)) g
  map_act φ t g := points_ext fun i => by
    refine Eq.trans (congrArg φ (scalePoint_gen _ g i)) ?_
    rw [scalePoint_gen]
    have h (i) : pointHom (pointsMap k (Fn k) φ g) (gen i) = φ (pointHom g (gen i)) := rfl
    fin_cases i <;> simp [scaleVec, h]
  act_mul t g g' := points_ext fun i => by
    rw [scalePoint_gen, pointHom_mul_gen]
    fin_cases i <;> simp [scaleVec, scalePoint_gen, pointHom_mul_gen] <;> ring
  act_one g := points_ext fun i => by
    rw [scalePoint_gen]
    fin_cases i <;> simp [scaleVec]
  act_act t t' g := points_ext fun i => by
    rw [scalePoint_gen, scalePoint_gen]
    fin_cases i <;> simp [scaleVec, scalePoint_gen, mul_assoc]

/-- Degrees of the generators. -/
def deg : Fin 5 → ℤ := ![0, 0, 0, 1, 1]

theorem gen_mem (i : Fin 5) : (gen i : Fn k) ∈ (act k).grading (deg i) := by
  rw [CharacterAction.mem_grading]
  refine (scalePoint_gen _ _ i).trans ?_
  have h (i) : pointHom (CharacterAction.genericPoint (k := k) (H := Fn k) (X := ℤ)) (gen i) =
    AddMonoidAlgebra.single 0 (gen i) := rfl
  fin_cases i <;> simp [scaleVec, h, deg]

/-- Tangent vectors are determined by the generators. -/
theorem exists_coeff (f : Fn k) : ∃ c : Fin 5 → k, ∀ ξ : PointDerivation k (Fn k),
    PointDerivation.toForm k _ ξ f = ∑ i, c i * PointDerivation.toForm k _ ξ (gen i) := by
  obtain ⟨q, rfl⟩ := mkFn_surjective f
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun ξ => ?_⟩
    have h : mkFn (MvPolynomial.C a) = a • (1 : Fn k) := by
      rw [← Algebra.algebraMap_eq_smul_one]; exact (mkFn (k := k)).commutes a
    rw [h, map_smul, PointDerivation.toForm_one]
    simp
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    exact ⟨c + d, fun ξ => by simp [hc, hd, add_mul, Finset.sum_add_distrib]⟩
  | mul_X p i hp =>
    obtain ⟨c, hc⟩ := hp
    refine ⟨fun j => counitVec i * c j +
      if j = i then Coalgebra.counit (R := k) (mkFn p : Fn k) else 0, fun ξ => ?_⟩
    have h : mkFn (p * MvPolynomial.X i) = mkFn p * (gen i : Fn k) := map_mul _ _ _
    rw [h, PointDerivation.toForm_mul, counit_gen, hc]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem conj_three {ξ : PointDerivation k (Fn k)} (h0 : PointDerivation.toForm k _ ξ (gen 0) = 0)
    (h2 : PointDerivation.toForm k _ ξ (gen 2) = 0) : conjugatedForm ξ (gen 3) =
      PointDerivation.toForm k _ ξ (gen 3) • gen 0 +
        PointDerivation.toForm k _ ξ (gen 4) • gen 2 := by
  have h : conjugationAlgHom k (Fn k) (gen 3) = pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeRight : Fn k →ₐ[k] Fn k ⊗[k] Fn k) *
    Points.ofAlgHom k (Fn k) Algebra.TensorProduct.includeLeft *
      (Points.ofAlgHom k (Fn k) Algebra.TensorProduct.includeRight)⁻¹) (gen 3) := rfl
  have hR (f : Fn k) : pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeRight : Fn k →ₐ[k] Fn k ⊗[k] Fn k)) f = 1 ⊗ₜ f := rfl
  have hL (f : Fn k) : pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeLeft : Fn k →ₐ[k] Fn k ⊗[k] Fn k)) f = f ⊗ₜ 1 := rfl
  rw [conjugatedForm_apply, h]
  simp [pointHom_mul_gen, pointHom_inv, hR, hL, antipode_gen, antipodeVec, h0, h2, add_mul, mul_sub,
    tmul_sub, tmul_neg, PointDerivation.toForm_one]

theorem conj_four (ξ : PointDerivation k (Fn k)) : conjugatedForm ξ (gen 4) =
      PointDerivation.toForm k _ ξ (gen 4) • 1 := by
  have h : conjugationAlgHom k (Fn k) (gen 4) = pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeRight : Fn k →ₐ[k] Fn k ⊗[k] Fn k) *
    Points.ofAlgHom k (Fn k) Algebra.TensorProduct.includeLeft *
      (Points.ofAlgHom k (Fn k) Algebra.TensorProduct.includeRight)⁻¹) (gen 4) := rfl
  have hR (f : Fn k) : pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeRight : Fn k →ₐ[k] Fn k ⊗[k] Fn k)) f = 1 ⊗ₜ f := rfl
  have hL (f : Fn k) : pointHom (Points.ofAlgHom k (Fn k)
    (Algebra.TensorProduct.includeLeft : Fn k →ₐ[k] Fn k ⊗[k] Fn k)) f = f ⊗ₜ 1 := rfl
  rw [conjugatedForm_apply, h]
  simp [pointHom_mul_gen, pointHom_inv, hR, hL, antipode_gen, antipodeVec, tmul_neg]
end Action

section Adjoint
variable {k}

/-- The one-parameter group that scales `v` and `w`. -/
abbrev wt : ℤ →+ ℤ := AddMonoidHom.id ℤ

variable (k) in
/-- Functions on the fixed points `M`, the group of the matrices `[[a, b], [0, 1]]`. -/
abbrev Lv := Fn k ⧸ fixedIdeal (act k) wt

/-- The restriction of functions to `M`. -/
def mkL : Fn k →ₐ[k] Lv k := Ideal.Quotient.mkₐ k _

/-- The entries of the matrix `1 + ε (x v + y w)`. -/
def derVec (x y : k) : Fin 5 → TrivSqZeroExt k k :=
  ![1, 1, 0, TrivSqZeroExt.inr x, TrivSqZeroExt.inr y]

theorem derVec_mul (x y : k) : derVec x y 0 * derVec x y 1 = 1 := by simp [derVec]

/-- The tangent vector `x ∂/∂v + y ∂/∂w`. -/
def der (x y : k) : PointDerivation k (Fn k) :=
  PointDerivation.mk (TrivSqZeroExt.sndHom k k ∘ₗ (hom (derVec x y) (derVec_mul x y)).toLinearMap)
    fun a b => by
      have h : (TrivSqZeroExt.fstHom k k k).comp (hom (derVec x y) (derVec_mul x y)) =
          Bialgebra.counitAlgHom k (Fn k) := hom_ext fun i => by
        rw [AlgHom.comp_apply, hom_gen, Bialgebra.counitAlgHom_apply, counit_gen]
        fin_cases i <;> simp [derVec, counitVec]
      have h' (f : Fn k) : (hom (derVec x y) (derVec_mul x y) f).fst =
          Coalgebra.counit (R := k) f :=
        DFunLike.congr_fun h f
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, h', smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

theorem der_gen (x y : k) (i : Fin 5) : PointDerivation.toForm k _ (der x y) (gen i) =
    (![0, 0, 0, x, y] : Fin 5 → k) i := by
  refine (congrArg TrivSqZeroExt.snd (hom_gen (derVec x y) (derVec_mul x y) i)).trans ?_
  fin_cases i <;> simp [derVec]

variable {n m : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k (Fn k))} {y : Fin n → ℤ}
  (hb : ∀ j, IsHomogeneous (act k) (b j) (y j))
include hb

theorem not_neg (j : Fin n) : ¬ y j < 0 := fun h => by
  refine b.ne_zero j (PointDerivation.ext fun f => ?_)
  obtain ⟨c, hc⟩ := exists_coeff f
  rw [hc, map_zero, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hb j (deg i) (by fin_cases i <;> simp [deg] <;> omega) _ (gen_mem i), mul_zero]

/-- The matrix of the nilpotent radical in any homogeneous basis: with
`u j = b_{s j} (v)`, `w j = b_{s j} (w)` and the dual coordinates `p`, `q`. -/
theorem exists_matrix {c : Fin n → Fin n → Fn k}
    (hc : ∀ j, adjointCoact k (Fn k) (b j) = ∑ i, b i ⊗ₜ c i j) {s : Fin m → Fin n}
    (hinj : Function.Injective s) (hs : ∀ i, i ∈ Set.range s ↔ 0 < y i) :
    ∃ u w p q : Fin m → k, (∀ i j, p i * u j + q i * w j = if i = j then 1 else 0) ∧
      ∑ j, u j * p j = 1 ∧ ∑ j, w j * p j = 0 ∧ ∑ j, u j * q j = 0 ∧ ∑ j, w j * q j = 1 ∧
      ∀ i j, antipode k (c (s j) (s i)) = (p j * u i) • gen 1 - (p j * w i) • (gen 1 * gen 2) +
        (q j * w i) • (1 : Fn k) := by
  let ξ (j : Fin m) := PointDerivation.toForm k _ (b (s j))
  have hpos (j : Fin m) : 0 < y (s j) := (hs _).1 ⟨j, rfl⟩
  have h0 (j : Fin m) (i : Fin 5) (hi : deg i = 0) : ξ j (gen i) = 0 :=
    hb (s j) (deg i) (by have := hpos j; omega) _ (gen_mem i)
  have hz (x : Fin n) (hx : x ∉ Set.range s) (i : Fin 5) (hi : deg i = 1) :
      PointDerivation.toForm k _ (b x) (gen i) = 0 :=
    hb x (deg i) (by have := (hs x).not.1 hx; omega) _ (gen_mem i)
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  choose cc hcc using fun i : Fin m => exists_coeff (a (s i))
  have hpq (i j : Fin m) :
      cc i 3 * ξ j (gen 3) + cc i 4 * ξ j (gen 4) = if i = j then 1 else 0 := by
    have h := (hcc i (b (s j))).symm.trans (ha (s j) (s i))
    rw [Fin.sum_univ_five] at h
    have e0 := h0 j 0 rfl
    have e1 := h0 j 1 rfl
    have e2 := h0 j 2 rfl
    simp only [ξ] at e0 e1 e2
    rw [e0, e1, e2] at h
    simpa [hinj.eq_iff, eq_comm] using h
  -- the coordinates of a vector `x ∂/∂v + y ∂/∂w`
  have hd (x z : k) (i : Fin 5) (hi : deg i = 1) :
      ∑ j, b.repr (der x z) (s j) * ξ j (gen i) = (![0, 0, 0, x, z] : Fin 5 → k) i := by
    rw [← der_gen]
    conv_rhs => rw [← b.sum_repr (der x z)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Fintype.sum_of_injective s hinj _ _ (fun x' hx' => ?_) fun j => rfl
    rw [hz x' hx' i hi, mul_zero]
  have hr (x z : k) (i : Fin m) : b.repr (der x z) (s i) = cc i 3 * x + cc i 4 * z := by
    have e3 := hd x z 3 rfl
    have e4 := hd x z 4 rfl
    have : ∑ j, b.repr (der x z) (s j) * (cc i 3 * ξ j (gen 3) + cc i 4 * ξ j (gen 4)) =
        cc i 3 * x + cc i 4 * z := by
      calc _ = cc i 3 * ∑ j, b.repr (der x z) (s j) * ξ j (gen 3) +
            cc i 4 * ∑ j, b.repr (der x z) (s j) * ξ j (gen 4) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [e3, e4]; rfl
    rw [← this]
    simp [hpq]
  have hu3 := hd 1 0 3 rfl
  have hu4 := hd 1 0 4 rfl
  have hw3 := hd 0 1 3 rfl
  have hw4 := hd 0 1 4 rfl
  simp only [hr, mul_one, mul_zero, add_zero, zero_add] at hu3 hu4 hw3 hw4
  refine ⟨fun j => ξ j (gen 3), fun j => ξ j (gen 4), fun i => cc i 3, fun i => cc i 4, hpq,
    by simpa [mul_comm] using hu3, by simpa [mul_comm] using hu4, by simpa [mul_comm] using hw3,
    by simpa [mul_comm] using hw4, fun i j => ?_⟩
  have r3 : ∑ l, ξ l (gen 3) • c (s l) (s i) = ξ i (gen 3) • gen 0 + ξ i (gen 4) • gen 2 := by
    rw [← conj_three (h0 i 0 rfl) (h0 i 2 rfl), conjugatedForm_basis b hc]
    refine Fintype.sum_of_injective s hinj _ _ (fun x hx => ?_) fun j => rfl
    rw [hz x hx 3 rfl, zero_smul]
  have r4 : ∑ l, ξ l (gen 4) • c (s l) (s i) = ξ i (gen 4) • 1 := by
    rw [← conj_four, conjugatedForm_basis b hc]
    refine Fintype.sum_of_injective s hinj _ _ (fun x hx => ?_) fun j => rfl
    rw [hz x hx 4 rfl, zero_smul]
  have r : c (s j) (s i) = cc j 3 • (ξ i (gen 3) • gen 0 + ξ i (gen 4) • gen 2) +
      cc j 4 • (ξ i (gen 4) • (1 : Fn k)) := by
    rw [← r3, ← r4, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, ← add_smul, hpq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [r]
  simp only [map_add, map_smul, antipode_gen, HopfAlgebra.antipode_one]
  simp only [antipodeVec, Matrix.cons_val]
  module
end Adjoint

section Torsor
variable {k} {L : Type} [CommRing L] [HopfAlgebra k L] {B B' B'' : Type} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']
open AffineTorsor

variable (k L B) in
/-- The trivial torsor. -/
def triv : AffineTorsor k L B := (unit k L).baseChange (Algebra.ofId k B)

variable (k L B) in
/-- The frame of the trivial torsor. -/
def frame : AffineTorsor.Hom (Algebra.ofId k B) (unit k L) (triv k L B) :=
  baseChangeHom (unit k L) (Algebra.ofId k B)

theorem exists_lift (ψ : B →ₐ[k] B') (g : Points k L B') :
    ∃ e : AffineTorsor.Hom ψ (triv k L B) (triv k L B'), e.toAlgHom.comp (frame k L B).toAlgHom =
      (translateLeft g (frame k L B')).toAlgHom :=
  ((frame k L B).existsUnique_extend (χ := ψ) (χ' := Algebra.ofId k B')
    (fun b => (ψ.commutes b).symm) (translateLeft g (frame k L B'))).exists

/-- The map of trivial torsors that moves the frame by a point of the group. -/
def lift (ψ : B →ₐ[k] B') (g : Points k L B') : AffineTorsor.Hom ψ (triv k L B) (triv k L B') :=
  (exists_lift ψ g).choose

theorem lift_frame (ψ : B →ₐ[k] B') (g : Points k L B') :
    (lift ψ g).toAlgHom.comp (frame k L B).toAlgHom = (translateLeft g (frame k L B')).toAlgHom :=
  (exists_lift ψ g).choose_spec

/-- The point of the frame. -/
abbrev fp (B : Type) [CommRing B] [Algebra k B] : Points k L (triv k L B).A :=
  homPoint (frame k L B)

theorem pointsMap_lift (ψ : B →ₐ[k] B') (g : Points k L B') :
    pointsMap k L (lift ψ g).toAlgHom (fp B) = pointsMap k L (triv k L B').baseMap g * fp B' := by
  rw [← homPoint_translateLeft]
  exact congrArg (Points.ofAlgHom k L) (lift_frame ψ g)

theorem lift_comp (ψ : B →ₐ[k] B') (g : Points k L B') (ψ' : B' →ₐ[k] B'') (g' : Points k L B'')
    (φ : B →ₐ[k] B'') (hφ : ∀ b, φ b = ψ' (ψ b)) :
    (lift ψ' g').toAlgHom.comp (lift ψ g).toAlgHom =
      (lift φ (pointsMap k L ψ' g * g')).toAlgHom := by
  have h : (lift ψ' g').comp (lift ψ g) hφ = lift φ (pointsMap k L ψ' g * g') := by
    refine (frame k L B).extend_unique ?_
    have h1 : pointsMap k L ((lift ψ' g').toAlgHom.comp (lift ψ g).toAlgHom) (fp B) =
        pointsMap k L (lift φ (pointsMap k L ψ' g * g')).toAlgHom (fp B) := by
      have e : pointsMap k L ((lift ψ' g').toAlgHom.comp (lift ψ g).toAlgHom) (fp B) =
        pointsMap k L (lift ψ' g').toAlgHom (pointsMap k L (lift ψ g).toAlgHom (fp B)) := rfl
      have e2 : pointsMap k L (lift ψ' g').toAlgHom (pointsMap k L (triv k L B').baseMap g) =
          pointsMap k L (triv k L B'').baseMap (pointsMap k L ψ' g) :=
        Points.val_injective (AlgHom.ext fun x => (lift ψ' g').map_algebraMap _)
      rw [e, pointsMap_lift, map_mul, e2, pointsMap_lift, pointsMap_lift, map_mul, mul_assoc]
    exact congrArg (fun u : Points k L (triv k L B'').A => u.val.ofConv) h1
  exact congrArg AffineTorsor.Hom.toAlgHom h

/-- A family of torsors glued by a point of the group over the overlap. -/
def glue (C : TwoChartCurve k) (R : Type) [CommRing R] [Algebra k R] (g : Points k L (R ⊗[k] C.A)) :
    TwoChartTorsor L C R where
  P₀ := triv k L _
  P₁ := triv k L _
  P := triv k L _
  ι₀ := lift _ 1
  ι₁ := lift _ g

/-- Base change of glued torsors. -/
def glueHom (C : TwoChartCurve k) {R R' : Type} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R']
    (f : R →ₐ[k] R') (g : Points k L (R ⊗[k] C.A)) (g' : Points k L (R' ⊗[k] C.A))
    (h : pointsMap k L (Algebra.TensorProduct.map f (AlgHom.id k C.A)) g = g') :
    TwoChartTorsor.Hom f (glue C R g) (glue C R' g') where
  map₀ := (lift (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) 1).toAlgHom
  map₁ := (lift (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) 1).toAlgHom
  map := (lift (Algebra.TensorProduct.map f (AlgHom.id k C.A)) 1).toAlgHom
  map_algebraMap₀ := AffineTorsor.Hom.map_algebraMap _
  map_algebraMap₁ := AffineTorsor.Hom.map_algebraMap _
  map_algebraMap := AffineTorsor.Hom.map_algebraMap _
  isEquivariant₀ := AffineTorsor.Hom.isEquivariant _
  isEquivariant₁ := AffineTorsor.Hom.isEquivariant _
  isEquivariant := AffineTorsor.Hom.isEquivariant _
  comm₀ := by
    have e (x) : (Algebra.TensorProduct.map f (AlgHom.id k C.A)) (C.res₀ R x) =
        C.res₀ R' (Algebra.TensorProduct.map f (AlgHom.id k C.A₀) x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a => simp
    refine (lift_comp ((C.res₀ R).restrictScalars k) 1
      (Algebra.TensorProduct.map f (AlgHom.id k C.A)) 1
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k))
      fun _ => rfl).trans
      (Eq.trans ?_ (lift_comp _ 1 ((C.res₀ R').restrictScalars k) 1
        ((Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k))
        fun b => e b).symm)
    simp only [map_one]
  comm₁ := by
    have e (x) : (Algebra.TensorProduct.map f (AlgHom.id k C.A)) (C.res₁ R x) =
        C.res₁ R' (Algebra.TensorProduct.map f (AlgHom.id k C.A₁) x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a => simp
    refine (lift_comp ((C.res₁ R).restrictScalars k) g
      (Algebra.TensorProduct.map f (AlgHom.id k C.A)) 1
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k))
      fun _ => rfl).trans
      (Eq.trans ?_ (lift_comp _ 1 ((C.res₁ R').restrictScalars k) g'
        ((Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k))
        fun b => e b).symm)
    rw [h, map_one, one_mul, mul_one]
end Torsor

section Line
open Polynomial LaurentPolynomial
variable {k}

theorem dedekind : IsDedekindDomain k[T;T⁻¹] :=
  IsLocalization.isDedekindDomain k[X] (M := Submonoid.powers X)
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero) _

variable (k) in
/-- The projective line. -/
def line : TwoChartCurve k where
  A₀ := k[X]
  A₁ := k[X]
  A := k[T;T⁻¹]
  isDedekind := dedekind
  t := X
  s := X
  i₀ := toLaurentAlg
  i₁ := (invert (R := k)).toAlgHom.comp toLaurentAlg
  injective₀ := toLaurent_injective
  injective₁ := (invert (R := k)).injective.comp toLaurent_injective
  exists_pow₀ a := by
    obtain ⟨n, f, hf⟩ := exists_T_pow a
    refine ⟨n, f, ?_⟩
    change toLaurent f = toLaurent X ^ n * a
    rw [hf, toLaurent_X, T_pow, mul_one, mul_comm]
  exists_pow₁ a := by
    obtain ⟨n, f, hf⟩ := exists_T_pow (invert a)
    refine ⟨n, f, ?_⟩
    change invert (toLaurent f) = invert (toLaurent X) ^ n * a
    rw [hf, toLaurent_X, map_mul, ← map_pow, T_pow, mul_one, mul_comm]
    congr 1
    exact (invert (R := k)).left_inv a
  mul_eq_one := by
    change toLaurent X * invert (toLaurent X) = 1
    rw [toLaurent_X, invert_T, ← T_add]
    simp
  finite₀ := by
    rw [aeval_X_left]
    exact RingHom.Finite.id _
  finite₁ := by
    rw [aeval_X_left]
    exact RingHom.Finite.id _
  transcendental₀ := transcendental_X k
  transcendental₁ := transcendental_X k

variable (R : Type) [CommRing R] [Algebra k R]

/-- The coefficient of `T ^ n`. -/
def coA (n : ℤ) : (line k).A →ₗ[k] k where
  toFun f := (show k[T;T⁻¹] from f).coeff n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k) in
/-- The function `T ^ n` on the overlap. -/
def tt (n : ℤ) : (line k).A := (T n : k[T;T⁻¹])

theorem tt_add (m n : ℤ) : tt k (m + n) = tt k m * tt k n := T_add m n

theorem coA_mul (n j : ℤ) (f : (line k).A) : coA n (tt k j * f) = coA (n - j) f := by
  change (T j * (show k[T;T⁻¹] from f)).coeff n = (show k[T;T⁻¹] from f).coeff (n - j)
  generalize (show k[T;T⁻¹] from f) = f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]; rfl
  | C_mul_T i a =>
    rw [mul_left_comm, ← T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

/-- The coefficient of `T ^ n` of a function on the overlap over `R`. -/
def co (n : ℤ) : R ⊗[k] (line k).A →ₗ[k] R :=
  (TensorProduct.rid k R).toLinearMap ∘ₗ LinearMap.lTensor R (coA n)

variable {R}

theorem co_tmul (n : ℤ) (r : R) (f : (line k).A) : co R n (r ⊗ₜ f) = coA n f • r := by
  simp [co]

theorem co_ext {x : R ⊗[k] (line k).A} (h : ∀ n, co R n x = 0) : x = 0 := by
  let e₀ : Module.Basis ℤ k k[T;T⁻¹] := ⟨AddMonoidAlgebra.coeffLinearEquiv k⟩
  let e : Module.Basis ℤ k (line k).A := e₀
  refine (Algebra.TensorProduct.basis R e).repr.injective (Finsupp.ext fun n => ?_)
  have : ∀ x, (Algebra.TensorProduct.basis R e).repr x n = co R n x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
    | tmul r f =>
      rw [Algebra.TensorProduct.basis_repr_tmul, co_tmul, Algebra.smul_def, mul_comm]
      rfl
  rw [this, h, map_zero, Finsupp.zero_apply]

theorem co_mul_T (n j : ℤ) (r : R) (x : R ⊗[k] (line k).A) :
    co R n ((r ⊗ₜ tt k j) * x) = r * co R (n - j) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | tmul r' f =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, co_tmul, co_tmul, mul_smul_comm, coA_mul]

theorem coeffL (f : k[X]) (n : ℤ) (hn : n < 0) : (toLaurent f).coeff n = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (by omega)]

theorem co_res₀ (n : ℤ) (hn : n < 0) (x : R ⊗[k] (line k).A₀) :
    co R n ((line k).res₀ R x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul r f =>
    exact (co_tmul n r ((line k).i₀ f)).trans
      ((congrArg (· • r) (coeffL f n hn)).trans (zero_smul k r))

theorem co_res₁ (n : ℤ) (hn : 0 < n) (x : R ⊗[k] (line k).A₁) :
    co R n ((line k).res₁ R x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul r f =>
    have h (f : k[X]) : (invert (toLaurent f)).coeff n = 0 := by
      have : (invert (toLaurent f)).coeff n = (toLaurent f).coeff (-n) := by simp [invert_apply]
      rw [this, coeffL f (-n) (by omega)]
    exact (co_tmul n r ((line k).i₁ f)).trans ((congrArg (· • r) (h f)).trans (zero_smul k r))

/-- The family has no sections: `q₁ = T² p₁ + x T p₂`, `q₂ = p₂` has no solution. -/
theorem no_solution {x : R} (hx : ∀ r, x * r = 0 → r = 0) {p₁ p₂ : R ⊗[k] (line k).A₀}
    {q₁ q₂ : R ⊗[k] (line k).A₁} (h₂ : (line k).res₁ R q₂ = (line k).res₀ R p₂)
    (h₁ : (line k).res₁ R q₁ = ((1 : R) ⊗ₜ[k] tt k 2) * (line k).res₀ R p₁ +
      (x ⊗ₜ[k] tt k 1) * (line k).res₀ R p₂) : p₁ = 0 ∧ p₂ = 0 ∧ q₁ = 0 ∧ q₂ = 0 := by
  have h (n : ℤ) : co R n ((line k).res₁ R q₁) = 1 * co R (n - 2) ((line k).res₀ R p₁) +
      x * co R (n - 1) ((line k).res₀ R p₂) := by
    rw [h₁, map_add, co_mul_T, co_mul_T]
  have e₂ : (line k).res₀ R p₂ = 0 := co_ext fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact co_res₀ n hn _
    · have := h 1
      rw [co_res₁ 1 one_pos, co_res₀ (1 - 2) (by norm_num), mul_zero, zero_add] at this
      exact hx _ (by simpa using this.symm)
    · rw [← h₂]; exact co_res₁ n hn _
  have hp₂ : p₂ = 0 := (line k).res₀_injective R (e₂.trans (map_zero _).symm)
  have hq₂ : q₂ = 0 := (line k).res₁_injective R ((h₂.trans e₂).trans (map_zero _).symm)
  have e₁ : (line k).res₀ R p₁ = 0 := co_ext fun n => by
    rcases lt_or_ge n 0 with hn | hn
    · exact co_res₀ n hn _
    · have := h (n + 2)
      rw [co_res₁ _ (by omega), e₂, map_zero, mul_zero, add_zero, one_mul,
        add_sub_cancel_right] at this
      exact this.symm
  have hp₁ : p₁ = 0 := (line k).res₀_injective R (e₁.trans (map_zero _).symm)
  refine ⟨hp₁, hp₂, (line k).res₁_injective R ?_, hq₂⟩
  rw [h₁, hp₁, hp₂, map_zero, mul_zero, mul_zero, add_zero, map_zero]
end Line

section Rows
open AffineTorsor
variable {k}

/-- Coordinates of the nilpotent radical in a basis. -/
structure Dat (k : Type) [Field k] (m : ℕ) where
  u : Fin m → k
  w : Fin m → k
  p : Fin m → k
  q : Fin m → k
  dual : ∀ i j, p i * u j + q i * w j = if i = j then 1 else 0
  up : ∑ j, u j * p j = 1
  wp : ∑ j, w j * p j = 0
  uq : ∑ j, u j * q j = 0
  wq : ∑ j, w j * q j = 1

/-- The entries, as functions on `M`. -/
abbrev lg (i : Fin 5) : Lv k := mkL (gen i)

theorem lg_mul : (lg 0 * lg 1 : Lv k) = 1 := by rw [← map_mul, gen_mul, map_one]

variable {m : ℕ} (d : Dat k m)

/-- The matrix of the nilpotent radical. -/
def Dat.N (i j : Fin m) : Lv k :=
  (d.p j * d.u i) • lg 1 - (d.p j * d.w i) • (lg 1 * lg 2) + (d.q j * d.w i) • 1

theorem mulL {S : Type} [CommRing S] [Algebra k S] (g g' : Points k (Lv k) S) (i : Fin 5) :
    pointHom (g * g') (lg i) =
    (![pointHom g (lg 0) * pointHom g' (lg 0), pointHom g (lg 1) * pointHom g' (lg 1),
      pointHom g (lg 0) * pointHom g' (lg 2) + pointHom g (lg 2),
      pointHom g (lg 0) * pointHom g' (lg 3) + pointHom g (lg 2) * pointHom g' (lg 4) +
        pointHom g (lg 3), pointHom g' (lg 4) + pointHom g (lg 4)] : Fin 5 → S) i := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (act k) wt)
  have h := pointHom_mul_gen (Points.comap π g) (Points.comap π g') i
  rw [← map_mul] at h
  exact h

section One
variable {B : Type} [CommRing B] [Algebra k B] {U : AffineTorsor k (Lv k) B}

/-- The combination of the members of `v` with the coefficients `a`. -/
def Z (a : Fin m → k) (v : Fin m → U.A) : U.A := ∑ j, a j • v j

theorem mem_rows {v : Fin m → U.A} : v ∈ U.rows d.N ↔ ∀ j, U.coaction.coact (v j) =
    d.p j • (Z d.u v ⊗ₜ lg 1 - Z d.w v ⊗ₜ (lg 1 * lg 2)) + d.q j • (Z d.w v ⊗ₜ[k] (1 : Lv k)) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).trans (forall_congr' fun j => ?_)
  have : ∑ i, v i ⊗ₜ[k] d.N i j = d.p j • (Z d.u v ⊗ₜ lg 1 - Z d.w v ⊗ₜ (lg 1 * lg 2)) +
      d.q j • (Z d.w v ⊗ₜ[k] (1 : Lv k)) := by
    simp only [Z, sum_tmul, smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Dat.N, tmul_add, tmul_sub, tmul_smul, ← smul_tmul', smul_smul]
  rw [this]

theorem eq_of_Z (v : Fin m → U.A) (i : Fin m) : v i = d.p i • Z d.u v + d.q i • Z d.w v := by
  simp only [Z, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul, d.dual, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable (φ : AffineTorsor.Hom (Algebra.ofId k B) (unit k (Lv k)) U)

theorem coact_frame (i : Fin 5) : U.isAlgebraCoaction.algHom (pointHom (homPoint φ) (lg i)) =
    pointHom (pointsMap k _ Algebra.TensorProduct.includeLeft (homPoint φ) *
      Points.ofAlgHom k _ (Algebra.TensorProduct.includeRight : Lv k →ₐ[k] U.A ⊗[k] Lv k)) (lg i) :=
  congrArg (fun u : Points k (Lv k) (U.A ⊗[k] Lv k) => pointHom u (lg i)) (algHom_homPoint φ)

theorem pl (f : Lv k) : pointHom (pointsMap k _ (Algebra.TensorProduct.includeLeft :
    U.A →ₐ[k] U.A ⊗[k] Lv k) (homPoint φ)) f = pointHom (homPoint φ) f ⊗ₜ 1 := rfl

omit φ in
theorem pr (f : Lv k) : pointHom (Points.ofAlgHom k _ (Algebra.TensorProduct.includeRight :
    Lv k →ₐ[k] U.A ⊗[k] Lv k)) f = 1 ⊗ₜ f := rfl

/-- The entries of the frame of a torsor. -/
abbrev fr (i : Fin 5) : U.A := pointHom (homPoint φ) (lg i)

theorem fr_mul : fr φ 0 * fr φ 1 = 1 := by rw [← map_mul, lg_mul, map_one]

theorem coact_zero : U.isAlgebraCoaction.algHom (fr φ 0) = fr φ 0 ⊗ₜ lg 0 := by
  refine (coact_frame φ 0).trans ?_
  rw [mulL]
  simp only [Matrix.cons_val, pl, pr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem coact_one : U.isAlgebraCoaction.algHom (fr φ 1) = fr φ 1 ⊗ₜ lg 1 := by
  refine (coact_frame φ 1).trans ?_
  rw [mulL]
  simp only [Matrix.cons_val, pl, pr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem coact_two : U.isAlgebraCoaction.algHom (fr φ 2) = fr φ 0 ⊗ₜ lg 2 + fr φ 2 ⊗ₜ 1 := by
  refine (coact_frame φ 2).trans ?_
  rw [mulL]
  simp only [Matrix.cons_val, pl, pr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The coordinates of a section in the frame. -/
theorem exists_coords {v : Fin m → U.A} (hv : v ∈ U.rows d.N) : ∃ e₁ e₂ : B,
    algebraMap B U.A e₁ = fr φ 0 * Z d.u v + fr φ 2 * Z d.w v ∧ algebraMap B U.A e₂ = Z d.w v := by
  have h := (mem_rows d).1 hv
  have hz (a : Fin m → k) : U.coaction.coact (Z a v) = (∑ j, a j * d.p j) •
      (Z d.u v ⊗ₜ lg 1 - Z d.w v ⊗ₜ (lg 1 * lg 2)) + (∑ j, a j * d.q j) •
        (Z d.w v ⊗ₜ[k] (1 : Lv k)) := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    conv_lhs => rw [Z, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h, smul_add, smul_smul, smul_smul]
  have h1 := hz d.u
  have h2 := hz d.w
  rw [d.up, d.uq, one_smul, zero_smul, add_zero] at h1
  rw [d.wp, d.wq, one_smul, zero_smul, zero_add] at h2
  have h1' : U.isAlgebraCoaction.algHom (Z d.u v) = _ := h1
  have h2' : U.isAlgebraCoaction.algHom (Z d.w v) = _ := h2
  obtain ⟨e₂, he₂⟩ := U.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 h2)
  have h3 : U.coaction.coact (fr φ 0 * Z d.u v + fr φ 2 * Z d.w v) =
      (fr φ 0 * Z d.u v + fr φ 2 * Z d.w v) ⊗ₜ 1 := by
    change U.isAlgebraCoaction.algHom _ = _
    rw [map_add, map_mul, map_mul, h1', h2', coact_zero, coact_two, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc (lg 0),
      lg_mul, one_mul, mul_one, mul_one, add_tmul]
    abel
  obtain ⟨e₁, he₁⟩ := U.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 h3)
  exact ⟨e₁, e₂, he₁, he₂⟩

theorem eq_zero_of_coords {v : Fin m → U.A} (h1 : fr φ 0 * Z d.u v + fr φ 2 * Z d.w v = 0)
    (h2 : Z d.w v = 0) : v = 0 := by
  rw [h2, mul_zero, add_zero] at h1
  have h3 : Z d.u v = 0 := by
    have := congrArg (fr φ 1 * ·) h1
    rwa [← mul_assoc, mul_comm (fr φ 1), fr_mul, one_mul, mul_zero] at this
  funext i
  rw [eq_of_Z d v i, h2, h3, smul_zero, smul_zero, add_zero]
  rfl

/-- The section with the coordinates `0, 1`. -/
def sec (j : Fin m) : U.A := d.p j • (-(fr φ 1 * fr φ 2)) + d.q j • 1

theorem Z_sec (a : Fin m → k) : Z a (sec d φ) =
    (∑ j, a j * d.p j) • (-(fr φ 1 * fr φ 2)) + (∑ j, a j * d.q j) • 1 := by
  simp only [Z, sec, Finset.sum_smul, ← Finset.sum_add_distrib, smul_add, smul_smul]

theorem sec_mem : sec d φ ∈ U.rows d.N := by
  refine (mem_rows d).2 fun j => ?_
  rw [Z_sec, Z_sec, d.up, d.uq, d.wp, d.wq, one_smul, zero_smul, zero_smul, one_smul, add_zero,
    zero_add]
  change U.isAlgebraCoaction.algHom _ = _
  rw [sec, map_add, map_smul, map_smul, map_one, map_neg, map_mul, coact_one, coact_two, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm (fr φ 1)
      (fr φ 0),
    fr_mul, mul_one, neg_tmul, Algebra.TensorProduct.one_def]
  congr 2
  abel
end One
end Rows

section Family
open AffineTorsor
variable {k} {R : Type} [CommRing R] [Algebra k R]

/-- The entries `a = T²`, `b = x T` of the transition matrix. -/
def transVec (x : R) : Fin 5 → R ⊗[k] (line k).A :=
  ![1 ⊗ₜ tt k 2, 1 ⊗ₜ tt k (-2), x ⊗ₜ tt k 1, 0, 0]

theorem transVec_mul (x : R) : (transVec x 0 * transVec x 1 : R ⊗[k] (line k).A) = 1 := by
  have h : tt k 2 * tt k (-2) = 1 := by
    rw [← tt_add]
    exact LaurentPolynomial.T_zero
  change (1 ⊗ₜ tt k 2) * (1 ⊗ₜ tt k (-2)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, h, one_mul]
  rfl

theorem trans_fixed (x : R) (f : Fn k) (hf : f ∈ fixedIdeal (act k) wt) :
    (hom (transVec x) (transVec_mul x) f : R ⊗[k] (line k).A) = 0 := by
  let g : Points k (Fn k) (R ⊗[k] (line k).A) :=
    Points.ofAlgHom k (Fn k) (hom (transVec x) (transVec_mul x))
  have hg (i) : pointHom g (gen i) = (transVec x i : R ⊗[k] (line k).A) :=
    hom_gen _ (transVec_mul x) i
  refine (forall_fixedIdeal_iff (act k) wt g).2 (fun a => ?_) f hf
  let C' : R ⊗[k] (line k).A →ₐ[k] LaurentPolynomial (R ⊗[k] (line k).A) :=
    IsScalarTower.toAlgHom k _ _
  have h : orbit (act k) wt g = pointsMap k _ C' g := points_ext fun i => by
    refine (scalePoint_gen _ _ i).trans ?_
    have h' (i) : pointHom (pointsMap k (Fn k) C' g) (gen i) = C' (transVec x i) :=
      congrArg C' (hg i)
    have h'' (i) : pointHom (pointsMap k (Fn k) (IsScalarTower.toAlgHom k (R ⊗[k] (line k).A)
      (LaurentPolynomial (R ⊗[k] (line k).A))) g) (gen i) = C' (transVec x i) := h' i
    rw [h']
    have e3 : (transVec x 3 : R ⊗[k] (line k).A) = 0 := rfl
    have e4 : (transVec x 4 : R ⊗[k] (line k).A) = 0 := rfl
    fin_cases i
    · exact h'' 0
    · exact h'' 1
    · exact h'' 2
    · refine (congrArg (_ * ·) (h'' 3)).trans ?_
      change _ = C' (transVec x 3)
      rw [e3, map_zero, mul_zero]
    · refine (congrArg (_ * ·) (h'' 4)).trans ?_
      change _ = C' (transVec x 4)
      rw [e4, map_zero, mul_zero]
  exact congrArg (fun u => pointHom u a) h

/-- The transition matrix, as a point of `M`. -/
def trans (x : R) : Points k (Lv k) (R ⊗[k] (line k).A) :=
  Points.ofAlgHom k (Lv k) (Ideal.Quotient.liftₐ _ (hom (transVec x) (transVec_mul x))
    (trans_fixed x))

theorem trans_lg (x : R) (i : Fin 5) :
    pointHom (trans x) (lg i) = (transVec x i : R ⊗[k] (line k).A) :=
  hom_gen _ (transVec_mul x) i

variable (k) in
/-- The family of bundles for `M` on the projective line. -/
def fam (x : R) : TwoChartTorsor (Lv k) (line k) R := glue (line k) R (trans x)

/-- Base change of the family. -/
def famHom {R' : Type} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') (x : R) :
    TwoChartTorsor.Hom f (fam k x) (fam k (f x)) :=
  glueHom (line k) f _ _ <| Points.val_injective <| Ideal.Quotient.algHom_ext k <|
    hom_ext fun i => by
    refine (congrArg (Algebra.TensorProduct.map f (AlgHom.id k (line k).A)) (trans_lg x i)).trans
      (Eq.trans ?_ (trans_lg (f x) i).symm)
    fin_cases i <;> simp [transVec]

theorem lift_fr {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (ψ : B →ₐ[k] B') (g : Points k (Lv k) B') (i : Fin 5) :
    (lift ψ g).toAlgHom (fr (frame k (Lv k) B) i) =
      pointHom (pointsMap k (Lv k) (triv k (Lv k) B').baseMap g * fp B') (lg i) :=
  congrArg (fun u : Points k (Lv k) (triv k (Lv k) B').A => pointHom u (lg i)) (pointsMap_lift ψ g)

theorem lift_zero {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (ψ : B →ₐ[k] B') (g : Points k (Lv k) B') : (lift ψ g).toAlgHom (fr (frame k (Lv k) B) 0) =
      algebraMap B' (triv k (Lv k) B').A (pointHom g (lg 0)) * fr (frame k (Lv k) B') 0 := by
  rw [lift_fr, mulL]; rfl

theorem lift_one {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (ψ : B →ₐ[k] B') (g : Points k (Lv k) B') : (lift ψ g).toAlgHom (fr (frame k (Lv k) B) 1) =
      algebraMap B' (triv k (Lv k) B').A (pointHom g (lg 1)) * fr (frame k (Lv k) B') 1 := by
  rw [lift_fr, mulL]; rfl

theorem lift_two {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (ψ : B →ₐ[k] B') (g : Points k (Lv k) B') : (lift ψ g).toAlgHom (fr (frame k (Lv k) B) 2) =
      algebraMap B' (triv k (Lv k) B').A (pointHom g (lg 0)) * fr (frame k (Lv k) B') 2 +
        algebraMap B' (triv k (Lv k) B').A (pointHom g (lg 2)) := by
  rw [lift_fr, mulL]; rfl

theorem unit_zero {B : Type} [CommRing B] [Algebra k B] :
    pointHom (1 : Points k (Lv k) B) (lg 0) = 1 := by
  rw [pointHom_one]
  have : Coalgebra.counit (R := k) (lg 0 : Lv k) = 1 := counit_gen 0
  rw [this, map_one]

theorem unit_one {B : Type} [CommRing B] [Algebra k B] :
    pointHom (1 : Points k (Lv k) B) (lg 1) = 1 := by
  rw [pointHom_one]
  have : Coalgebra.counit (R := k) (lg 1 : Lv k) = 1 := counit_gen 1
  rw [this, map_one]

theorem unit_two {B : Type} [CommRing B] [Algebra k B] :
    pointHom (1 : Points k (Lv k) B) (lg 2) = 0 := by
  rw [pointHom_one]
  have : Coalgebra.counit (R := k) (lg 2 : Lv k) = 0 := counit_gen 2
  rw [this, map_zero]

theorem map_Z {m : ℕ} {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {U : AffineTorsor k (Lv k) B} {U' : AffineTorsor k (Lv k) B'}
    (f : U.A →ₐ[k] U'.A) (a : Fin m → k) (v : Fin m → U.A) : f (Z a v) = Z (U := U') a (f ∘ v) := by
  simp [Z]

/-- The condition that two sections on the charts agree on the overlap. -/
theorem cech_eq_zero {m : ℕ} (N : Fin m → Fin m → Lv k) (W : TwoChartTorsor (Lv k) (line k) R)
    (v : W.P₀.rows N × W.P₁.rows N) : v ∈ W.sections N 0 ↔
      ∀ j, W.ι₀.toAlgHom ((v.1 : Fin m → W.P₀.A) j) = W.ι₁.toAlgHom ((v.2 : Fin m → W.P₁.A) j) := by
  rw [LinearMap.mem_ker]
  change W.ι₀.mapRows v.1 -
    (↑((line k).coord R ^ (0 : ℤ)) : R ⊗[k] (line k).A) • W.ι₁.mapRows v.2 = 0 ↔ _
  rw [zpow_zero, Units.val_one, one_smul, sub_eq_zero, Subtype.ext_iff, funext_iff]
  rfl

variable {m : ℕ} (d : Dat k m)

/-- The family has no sections if `x` is no zero divisor. -/
theorem sections_eq_bot {x : R} (hx : ∀ r, x * r = 0 → r = 0) : (fam k x).sections d.N 0 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  have hv' := (cech_eq_zero d.N (fam k x) v).1 hv
  let i₀ := (lift (L := Lv k) (((line k).res₀ R).restrictScalars k) 1).toAlgHom
  let i₁ := (lift (((line k).res₁ R).restrictScalars k) (trans x)).toAlgHom
  obtain ⟨⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩⟩ := v
  change ∀ j, i₀ (v₀ j) = i₁ (v₁ j) at hv'
  have hc : i₀ ∘ v₀ = i₁ ∘ v₁ := funext hv'
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := exists_coords d (frame k (Lv k) (R ⊗[k] (line k).A₀)) hv₀
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := exists_coords d (frame k (Lv k) (R ⊗[k] (line k).A₁)) hv₁
  have a₀ (b) : i₀ (algebraMap _ _ b) = algebraMap _ (triv k (Lv k) (R ⊗[k] (line k).A)).A
    ((line k).res₀ R b) := (lift _ _).map_algebraMap b
  have a₁ (b) : i₁ (algebraMap _ _ b) = algebraMap _ (triv k (Lv k) (R ⊗[k] (line k).A)).A
    ((line k).res₁ R b) := (lift _ _).map_algebraMap b
  have m₀ (a : Fin m → k) : i₀ (Z a v₀) = Z (U := triv k (Lv k) (R ⊗[k] (line k).A)) a (i₀ ∘ v₀) :=
    map_Z _ a v₀
  have m₁ (a : Fin m → k) : i₁ (Z a v₁) = Z (U := triv k (Lv k) (R ⊗[k] (line k).A)) a (i₀ ∘ v₀) :=
    hc ▸ map_Z _ a v₁
  have inj : Function.Injective (algebraMap (R ⊗[k] (line k).A)
      (triv k (Lv k) (R ⊗[k] (line k).A)).A) :=
    injective_baseMap _
  have P₁ := a₀ p₁
  rw [hp₁, map_add, map_mul, map_mul, m₀, m₀, lift_zero, lift_two, unit_zero, unit_two, map_one,
    map_zero, one_mul, one_mul, add_zero] at P₁
  have P₂ := a₀ p₂
  rw [hp₂, m₀] at P₂
  have Q₁ := a₁ q₁
  rw [hq₁, map_add, map_mul, map_mul, m₁, m₁, lift_zero, lift_two, trans_lg, trans_lg] at Q₁
  have Q₂ := a₁ q₂
  rw [hq₂, m₁] at Q₂
  have s := no_solution hx (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (inj (Q₂.symm.trans P₂))
    (inj (by
    rw [map_add, map_mul, map_mul, ← P₁, ← P₂, ← Q₁]
    change (algebraMap _ _ ((1 : R) ⊗ₜ[k] tt k 2) * _) * _ +
      (algebraMap _ _ ((1 : R) ⊗ₜ[k] tt k 2) * _ + algebraMap _ _ (x ⊗ₜ[k] tt k 1)) * _ = _
    ring))
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s
  rw [map_zero] at hp₁ hp₂ hq₁ hq₂
  have z₀ : v₀ = 0 := eq_zero_of_coords d _ hp₁.symm hp₂.symm
  have z₁ : v₁ = 0 := eq_zero_of_coords d _ hq₁.symm hq₂.symm
  subst z₀ z₁
  rfl

/-- The member at `x = 0` has a section. -/
theorem sections_ne_bot [Nontrivial R] : (fam k (0 : R)).sections d.N 0 ≠ ⊥ := by
  intro h
  let i₀ := (lift (L := Lv k) (((line k).res₀ R).restrictScalars k) 1).toAlgHom
  let i₁ := (lift (((line k).res₁ R).restrictScalars k) (trans (0 : R))).toAlgHom
  let s₀ := sec d (frame k (Lv k) (R ⊗[k] (line k).A₀))
  let s₁ := sec d (frame k (Lv k) (R ⊗[k] (line k).A₁))
  let s := sec d (frame k (Lv k) (R ⊗[k] (line k).A))
  have h₀ (j) : i₀ (s₀ j) = s j := by
    change i₀ (d.p j • _ + d.q j • 1) = _
    rw [map_add, map_smul, map_smul, map_one, map_neg, map_mul, lift_one, lift_two, unit_zero,
      unit_one, unit_two, map_one, map_zero, one_mul, one_mul, add_zero]
    rfl
  have h₁ (j) : i₁ (s₁ j) = s j := by
    change i₁ (d.p j • _ + d.q j • 1) = _
    have e2 : (transVec (0 : R) 2 : R ⊗[k] (line k).A) = 0 := zero_tmul _ _
    have e : ∀ a b y z : (triv k (Lv k) (R ⊗[k] (line k).A)).A,
        a * b = 1 → b * y * (a * z) = y * z := fun a b y z hab => by
          linear_combination (y * z) * hab
    rw [map_add, map_smul, map_smul, map_one, map_neg, map_mul, lift_one, lift_two, trans_lg,
      trans_lg,
      trans_lg, e2, map_zero, add_zero, e _ _ _ _ (by rw [← map_mul, transVec_mul, map_one])]
    rfl
  have hmem : ((⟨s₀, sec_mem d _⟩, ⟨s₁, sec_mem d _⟩) :
      (fam k (0 : R)).P₀.rows d.N × (fam k (0 : R)).P₁.rows d.N) ∈ (fam k (0 : R)).sections d.N 0 :=
    (cech_eq_zero d.N _ _).2 fun j => (h₀ j).trans (h₁ j).symm
  rw [h, Submodule.mem_bot] at hmem
  have hz : s₀ = 0 := congrArg (fun v => v.1.1) hmem
  have hs : s = 0 := funext fun j => by rw [← h₀, hz]; exact map_zero i₀
  have h1 := Z_sec d (frame k (Lv k) (R ⊗[k] (line k).A)) d.w
  rw [d.wp, d.wq, zero_smul, one_smul, zero_add] at h1
  change Z d.w s = 1 at h1
  rw [hs] at h1
  have h2 : (0 : (triv k (Lv k) (R ⊗[k] (line k).A)).A) = 1 := by rw [← h1]; simp [Z]
  have h3 : (0 : R ⊗[k] (line k).A) = 1 := injective_baseMap (triv k (Lv k) (R ⊗[k] (line k).A))
    (by rw [map_zero, map_one]; exact h2)
  have h4 : co R 0 (1 ⊗ₜ tt k 0) = (1 : R) := by
    rw [co_tmul]
    have : coA 0 (tt k 0) = 1 := by
      change (LaurentPolynomial.T 0 : LaurentPolynomial k).coeff 0 = 1
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [this, one_smul]
  have h5 : (1 : R) ⊗ₜ[k] tt k 0 = 1 := rfl
  rw [h5, ← h3, map_zero] at h4
  exact zero_ne_one h4

/-- The conditions on a deep bundle hold for the family as a whole if `x` is no zero divisor. -/
theorem isDeepBundle {x : R} (hx : ∀ r, x * r = 0 → r = 0) : IsDeepBundle (act k) wt (fam k x) := by
  intro n m b y hb c hc s hs
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have : IsEmpty (Fin m) := ⟨fun j => not_neg hb _ ((hr _).1 ⟨j, rfl⟩)⟩
    exact fun z => ⟨0, Subtype.ext (funext fun j => isEmptyElim j)⟩
  · obtain ⟨u, w, p, q, hd, h1, h2, h3, h4, hN⟩ := exists_matrix hb hc hs hr
    let d : Dat k m := ⟨u, w, p, q, hd, h1, h2, h3, h4⟩
    have e : (fun i j => inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (act k) wt)
        (normalComatrix (act k) wt c s i j)) = d.N := funext fun i => funext fun j => by
      change mkL (antipode k (c (s j) (s i))) = _
      rw [hN, map_add, map_sub, map_smul, map_smul, map_smul, map_mul, map_one]
      rfl
    rw [e]
    exact sections_eq_bot d hx

theorem exists_tensor {V H : Type} [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    {n : ℕ} (b : Module.Basis (Fin n) k V) (z : V ⊗[k] H) :
    ∃ c : Fin n → H, z = ∑ i, b i ⊗ₜ c i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [tmul_add, Finset.sum_add_distrib]⟩
  | tmul v h =>
    refine ⟨fun i => b.repr v i • h, ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    simp only [sum_tmul, smul_tmul]

/-- The member at `x = 0` is not deep. -/
theorem not_isDeepBundle [Nontrivial R] : ¬ IsDeepBundle (act k) wt (fam k (0 : R)) := by
  classical
  intro h
  obtain ⟨n, b, y, hb⟩ := exists_homogeneous_basis (act k)
  choose c' hc' using fun j => exists_tensor b (adjointCoact k (Fn k) (b j))
  let c : Fin n → Fin n → Fn k := fun i j => c' j i
  have hc : ∀ j, adjointCoact k (Fn k) (b j) = ∑ i, b i ⊗ₜ c i j := hc'
  let I := {i : Fin n // 0 < y i}
  let s : Fin (Fintype.card I) → Fin n := fun j => ((Fintype.equivFin I).symm j).1
  have hs : Function.Injective s := Subtype.val_injective.comp (Fintype.equivFin I).symm.injective
  have hr : ∀ i, i ∈ Set.range s ↔ 0 < wt (y i) := fun i =>
    ⟨by rintro ⟨j, rfl⟩; exact ((Fintype.equivFin I).symm j).2,
      fun hi => ⟨Fintype.equivFin I ⟨i, hi⟩, by simp [s]⟩⟩
  have h0 := (h hb hc s hs).2 hr
  obtain ⟨u, w, p, q, hd, h1, h2, h3, h4, hN⟩ := exists_matrix hb hc hs hr
  let d : Dat k _ := ⟨u, w, p, q, hd, h1, h2, h3, h4⟩
  have e : (fun i j => inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (act k) wt)
      (normalComatrix (act k) wt c s i j)) = d.N := funext fun i => funext fun j => by
    change mkL (antipode k (c (s j) (s i))) = _
    rw [hN, map_add, map_sub, map_smul, map_smul, map_smul, map_mul, map_one]
    rfl
  rw [e] at h0
  exact sections_ne_bot d h0

/-- **Example**: over a field the bundle with the transition matrix `[[T², x T], [0, 1]]` is deep if
and only if `x` is not zero. -/
theorem isDeepFamily_iff_ne_zero {K : Type} [Field K] [Algebra k K] (x : K) :
    IsDeepFamily (act k) wt (fam k x) ↔ x ≠ 0 := by
  rw [isDeepFamily_iff (Field.toIsField K)]
  refine ⟨?_, fun hx => isDeepBundle fun r hr => (mul_eq_zero.1 hr).resolve_left hx⟩
  rintro h rfl
  exact not_isDeepBundle h

variable (k) in
/-- **A family is deep only if its members are**: the family over `k[x]` is not deep, as its member
at
`x = 0` is not, though the conditions hold for its sections as a whole. -/
theorem not_isDeepFamily_X : IsDeepBundle (act k) wt (fam k (Polynomial.X : Polynomial k)) ∧
    ¬ IsDeepFamily (act k) wt (fam k (Polynomial.X : Polynomial k)) := by
  refine ⟨isDeepBundle fun r hr => (mul_eq_zero.1 hr).resolve_left Polynomial.X_ne_zero,
    fun h => ?_⟩
  have h' := h.of_hom (famHom (Polynomial.aeval (R := k) (0 : k)) Polynomial.X)
  rw [Polynomial.aeval_X] at h'
  exact (isDeepFamily_iff_ne_zero (0 : k)).1 h' rfl

end Family

end

end RefinedNotions.DeepFamily
