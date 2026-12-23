/-
Pairs of points of a linear group with a common centraliser.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Coefficients
import Canon.Lemmas.StatementNotions.SurfaceRelations.Extension
import Canon.Lemmas.StatementNotions.SurfaceRelations.TangentBound

/-!
# Pairs with a common centraliser

Let `Z` be the part of `L` that commutes with two invertible matrices `X` and `Y` over `K`.  If `Z`
is not zero, the logarithmic derivatives of the pair have rank less than `2 dim 𝔤 - dim Z`.  The
proof adjoins the coordinates of a generic element `z` of `Z` to the field.  A derivation that kills
`z` moves `X` and `Y` in the centraliser of `z`, and the tangent bound limits the derivatives of
`z`.

## Main definitions

* `StatementNotions.SurfaceRelations.entrywise`: a derivation acts on the entries of matrices.
* `StatementNotions.SurfaceRelations.motion`: the derivatives of one matrix.

## Main results

* `StatementNotions.SurfaceRelations.exists_finrank_range_add_le`: the rank of the pair and the
  derivatives of a generic element.
* `StatementNotions.SurfaceRelations.finrank_range_add_finrank_fixedPart_lt`: the bound.
-/

noncomputable section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace StatementNotions.SurfaceRelations

section LinearAlgebra

variable {E V P Q : Type*} [Field E] [AddCommGroup V] [Module E V] [AddCommGroup P] [Module E P]
  [AddCommGroup Q] [Module E Q] [FiniteDimensional E P] [FiniteDimensional E Q]

/-- The rank of a pair of linear maps is the rank of the first and that of the second on the kernel
of the first. -/
theorem finrank_range_prod (f : V →ₗ[E] P) (g : V →ₗ[E] Q) :
    finrank E (LinearMap.range (f.prod g)) =
      finrank E (LinearMap.range f) + finrank E ((LinearMap.ker f).map g) := by
  set R := LinearMap.range (f.prod g)
  let p : R →ₗ[E] P := (LinearMap.fst E P Q).domRestrict R
  let s : LinearMap.ker p →ₗ[E] Q :=
    (LinearMap.snd E P Q).comp (R.subtype.comp (LinearMap.ker p).subtype)
  have hp : LinearMap.range p = LinearMap.range f := by
    ext x
    constructor
    · rintro ⟨⟨_, v, rfl⟩, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨_, v, rfl⟩, rfl⟩
  have hs : LinearMap.range s = (LinearMap.ker f).map g := by
    ext x
    constructor
    · rintro ⟨⟨⟨_, v, rfl⟩, h⟩, rfl⟩
      exact ⟨v, h, rfl⟩
    · rintro ⟨v, h, rfl⟩
      exact ⟨⟨⟨_, v, rfl⟩, h⟩, rfl⟩
  have hi : Function.Injective s := fun a b hab => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ hab))
    exact (LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm
  rw [← hp, ← hs, LinearMap.finrank_range_of_inj hi, p.finrank_range_add_finrank_ker]

/-- The ranks of two linear maps, each also on the kernel of the other. -/
theorem finrank_range_add_finrank_map_ker (f : V →ₗ[E] P) (g : V →ₗ[E] Q) :
    finrank E (LinearMap.range f) + finrank E ((LinearMap.ker f).map g) =
      finrank E (LinearMap.range g) + finrank E ((LinearMap.ker g).map f) := by
  rw [← finrank_range_prod, ← finrank_range_prod,
    ← (LinearEquiv.prodComm E P Q).finrank_map_eq, ← LinearMap.range_comp]
  rfl

end LinearAlgebra

variable {N : ℕ} {k : Type*} {K : Type u} [Field k] [Field K] [Algebra k K]

/-- The derivative of a product of matrices. -/
theorem map_mul_derivation {R : Type*} [CommRing R] [Algebra k R] (D : Derivation k R R)
    (A B : Matrix (Fin N) (Fin N) R) : (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, mul_comm, add_comm]

section Entrywise

variable {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)}
  (hL : ∀ D : Derivation k K K, ∀ y ∈ L, (y.map D : Matrix (Fin N) (Fin N) K) ∈ L)

/-- A derivation of the field acts on the entries of the matrices of a Lie algebra. -/
def entrywise (D : Derivation k K K) : L →+ L :=
  AddMonoidHom.mk' (fun y => ⟨y.1.map D, hL D y.1 y.2⟩) fun _ _ =>
    Subtype.ext (Matrix.map_add _ (map_add D) _ _)

theorem entrywise_smul (D : Derivation k K K) (e : K) (y : L) :
    entrywise hL D (e • y) = D e • y + e • entrywise hL D y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp [entrywise, mul_comm, add_comm]

theorem entrywise_lie (D : Derivation k K K) (y y' : L) :
    entrywise hL D ⁅y, y'⁆ = ⁅entrywise hL D y, y'⁆ + ⁅y, entrywise hL D y'⁆ := by
  refine Subtype.ext ?_
  change ((y.1 * y'.1 - y'.1 * y.1).map D : Matrix (Fin N) (Fin N) K) =
    (y.1.map D * y'.1 - y'.1 * y.1.map D) + (y.1 * y'.1.map D - y'.1.map D * y.1)
  rw [Matrix.map_sub _ (map_sub D), map_mul_derivation, map_mul_derivation]
  abel

/-- The elements that the derivations make of one element of a Lie algebra of matrices. -/
def motion (z : L) : Derivation k K K →ₗ[K] L where
  toFun D := entrywise hL D z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Entrywise

/-- The matrices that commute with an element of a Lie algebra leave room for its brackets. -/
theorem finrank_commutant_add_le {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)}
    {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)} (h : L.toSubmodule ≤ 𝔤) (z : L) :
    finrank K (𝔤 ⊓ LinearMap.ker (LinearMap.mulLeft K z.1 - LinearMap.mulRight K z.1) :
        Submodule K (Matrix (Fin N) (Fin N) K)) +
      finrank K (LinearMap.range (LieAlgebra.ad K L z)) ≤ finrank K 𝔤 := by
  set a := LinearMap.mulLeft K z.1 - LinearMap.mulRight K z.1
  have h1 := (a.domRestrict 𝔤).finrank_range_add_finrank_ker
  have h2 : finrank K (LinearMap.ker (a.domRestrict 𝔤)) =
      finrank K (𝔤 ⊓ LinearMap.ker a : Submodule K (Matrix (Fin N) (Fin N) K)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 : finrank K (LinearMap.range (LieAlgebra.ad K L z)) ≤
      finrank K (LinearMap.range (a.domRestrict 𝔤)) := by
    refine (Submodule.finrank_map_subtype_eq L.toSubmodule
      (LinearMap.range (LieAlgebra.ad K L z))).symm.le.trans (Submodule.finrank_mono ?_)
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨y.1, h y.2⟩, rfl⟩
  omega

section Extension

variable {E : Type*} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E]

/-- A derivation of a larger field followed by a linear form is a derivation of the field. -/
def contract (D : Derivation k E E) (φ : E →ₗ[K] K) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k).comp
    ((D : E →ₗ[k] E).comp (IsScalarTower.toAlgHom k K E).toLinearMap)) fun a b => by
      change φ (D (algebraMap K E (a * b))) =
        a • φ (D (algebraMap K E b)) + b • φ (D (algebraMap K E a))
      rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, ← Algebra.smul_def,
        ← Algebra.smul_def, map_smul, map_smul]

theorem contract_apply (D : Derivation k E E) (φ : E →ₗ[K] K) (a : K) :
    contract D φ a = φ (D (algebraMap K E a)) := rfl

/-- Derivations preserve the matrices spanned by a space that they preserve. -/
theorem map_mem_extendScalars {S : Submodule K (Matrix (Fin N) (Fin N) K)}
    (hS : ∀ D : Derivation k K K, ∀ y ∈ S, (y.map D : Matrix (Fin N) (Fin N) K) ∈ S)
    (D : Derivation k E E) {y : Matrix (Fin N) (Fin N) E} (hy : y ∈ extendScalars E S) :
    (y.map D : Matrix (Fin N) (Fin N) E) ∈ extendScalars E S := by
  refine Submodule.span_induction (p := fun y _ => (y.map D : Matrix (Fin N) (Fin N) E) ∈
    extendScalars E S) ?_ ?_ (fun x y _ _ hx hy => ?_) (fun e y hye hy => ?_) hy
  · rintro _ ⟨l, hl, rfl⟩
    exact mem_extendScalars_iff.2 fun φ => hS (contract D φ) l hl
  · simp
  · rw [Matrix.map_add _ (map_add D)]
    exact add_mem hx hy
  · have h : ((e • y).map D : Matrix (Fin N) (Fin N) E) = D e • y + e • (y.map D) := by
      ext i j
      simp [mul_comm, add_comm]
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ hye) (Submodule.smul_mem _ _ hy)

omit [Algebra k K] [IsScalarTower k K E] in
/-- The logarithmic derivative of a matrix with entries in the smaller field. -/
theorem logDerivative_map (X : GL (Fin N) K) (D : Derivation k E E) :
    logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) X) D =
      (X⁻¹).val.map (algebraMap K E) * X.val.map (D ∘ algebraMap K E) := rfl

/-- The logarithmic derivatives over a larger field. -/
theorem logDerivative_mem_extendScalars {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)}
    {X : GL (Fin N) K} (hX : ∀ D : Derivation k K K, logDerivative X D ∈ 𝔤)
    (D : Derivation k E E) :
    logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) X) D ∈ extendScalars E 𝔤 := by
  refine mem_extendScalars_iff.2 fun φ => ?_
  convert hX (contract D φ) using 1
  ext i j
  rw [logDerivative_map, Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, ← Algebra.smul_def, map_smul]
  rfl

omit [IsScalarTower k K E] in
/-- A derivation and its extension have the same logarithmic derivatives. -/
theorem logDerivative_map_of_extends (X : GL (Fin N) K) {D : Derivation k K K}
    {D' : Derivation k E E} (h : ∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) :
    logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) X) D' =
      (logDerivative X D).map (algebraMap K E) := by
  rw [logDerivative_map, show D' ∘ algebraMap K E = algebraMap K E ∘ D from funext h]
  exact (Matrix.map_mul (f := algebraMap K E)).symm

omit [IsScalarTower k K E] in
/-- The rank of the logarithmic derivatives does not fall over a field to which the derivations
extend. -/
theorem finrank_range_logDerivative_le (hext : ∀ D : Derivation k K K, ∃ D' : Derivation k E E,
    ∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) (X Y : GL (Fin N) K) :
    finrank K (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) ≤
      finrank E (LinearMap.range ((logDerivative (k := k)
        (Matrix.GeneralLinearGroup.map (algebraMap K E) X)).prod
          (logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) Y)))) := by
  set R := LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))
  let b := finBasis K R
  choose D hD using fun i => (b i).2
  choose D' hD' using fun i => hext (D i)
  have hb : ∀ i, ((logDerivative (k := k) (Matrix.GeneralLinearGroup.map (algebraMap K E) X)).prod
      (logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) Y))) (D' i) =
      ((b i).1.1.map (algebraMap K E), (b i).1.2.map (algebraMap K E)) := fun i => by
    rw [← hD i]
    exact Prod.ext (logDerivative_map_of_extends X (hD' i)) (logDerivative_map_of_extends Y (hD' i))
  have hli : LinearIndependent E fun i => (⟨_, D' i, hb i⟩ : LinearMap.range
      ((logDerivative (k := k) (Matrix.GeneralLinearGroup.map (algebraMap K E) X)).prod
        (logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) Y)))) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    refine (Module.forall_dual_apply_eq_zero_iff K (g i)).1 fun φ => ?_
    refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => φ (g j)) ?_ i
    have hφ : ∀ (e : E) (a : K), φ (e * algebraMap K E a) = φ e * a := fun e a => by
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have h1 := congrArg (Submodule.subtype _) hg
    rw [map_sum] at h1
    refine Subtype.ext (Prod.ext (Matrix.ext fun p q => ?_) (Matrix.ext fun p q => ?_))
    · simpa [Prod.fst_sum, Matrix.sum_apply, hφ] using congrArg (fun m => φ (m.1 p q)) h1
    · simpa [Prod.snd_sum, Matrix.sum_apply, hφ] using congrArg (fun m => φ (m.2 p q)) h1
  exact (hli.fintype_card_le_finrank).trans' (by simp)

theorem extendScalars_mono {S T : Submodule K (Matrix (Fin N) (Fin N) K)} (h : S ≤ T) :
    extendScalars E S ≤ extendScalars E T :=
  Submodule.span_mono (Set.image_mono h)

omit [IsScalarTower k K E] [Algebra K E] [Field K] [Algebra k K] in
/-- If an element is constant and commutes with an invertible matrix, it commutes with the
logarithmic derivative. -/
theorem commute_logDerivative {X : GL (Fin N) E} {z : Matrix (Fin N) (Fin N) E}
    (h : X.val * z = z * X.val) {D : Derivation k E E}
    (hD : (z.map D : Matrix (Fin N) (Fin N) E) = 0) :
    z * logDerivative X D = logDerivative X D * z := by
  have h1 := congrArg (fun m : Matrix (Fin N) (Fin N) E => (m.map D : Matrix (Fin N) (Fin N) E)) h
  simp only [map_mul_derivation, hD, mul_zero, zero_mul, add_zero, zero_add] at h1
  have h2 : (X⁻¹).val * z = z * (X⁻¹).val := by
    rw [← mul_one ((X⁻¹).val * z), ← X.mul_inv, mul_assoc, ← mul_assoc z, ← h, mul_assoc X.val,
      ← mul_assoc (X⁻¹).val, X.inv_mul, one_mul]
  change z * ((X⁻¹).val * X.val.map D) = (X⁻¹).val * X.val.map D * z
  rw [mul_assoc, h1, ← mul_assoc, ← mul_assoc, h2]

variable {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)}
  {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)} (h : IsTangentPair k 𝔤 L)

include h in
/-- The derivations of the larger field preserve the larger Lie algebra. -/
theorem IsTangentPair.map_mem' (D : Derivation k E E) (y : Matrix (Fin N) (Fin N) E)
    (hy : y ∈ extendLie E L) : (y.map D : Matrix (Fin N) (Fin N) E) ∈ extendLie E L :=
  map_mem_extendScalars h.map_mem D hy

/-- The rank of a pair with a common centraliser, over a field with a generic element of it. -/
theorem exists_finrank_range_add_le_of_derivations
    (hext : ∀ D : Derivation k K K, ∃ D' : Derivation k E E,
      ∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) (X Y : GL (Fin N) K)
    (hX : ∀ D : Derivation k K K, logDerivative X D ∈ 𝔤)
    (hY : ∀ D : Derivation k K K, logDerivative Y D ∈ 𝔤)
    {m : ℕ} (b : Basis (Fin m) K (fixedPart L.toSubmodule X Y)) (t : Fin m → E)
    (δ : Fin m → Derivation K E E) (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0) :
    ∃ z : extendLie E L,
      (∀ y ∈ fixedPart L.toSubmodule X Y, ∃ D, (motion h.map_mem' z D).1 = y.map (algebraMap K E)) ∧
      finrank K (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) +
          finrank K (fixedPart L.toSubmodule X Y) +
          2 * finrank E (LinearMap.range (LieAlgebra.ad E (extendLie E L) z)) ≤
        finrank E (LinearMap.range (motion h.map_mem' z)) + 2 * finrank K 𝔤 := by
  set F := fixedPart L.toSubmodule X Y
  set X' := Matrix.GeneralLinearGroup.map (algebraMap K E) X
  set Y' := Matrix.GeneralLinearGroup.map (algebraMap K E) Y
  set f := (logDerivative (k := k) X').prod (logDerivative Y')
  have hbF : ∀ j, (b j).1.map (algebraMap K E) ∈ extendScalars E F := fun j =>
    Submodule.subset_span ⟨_, (b j).2, rfl⟩
  set z₀ : Matrix (Fin N) (Fin N) E := ∑ j, t j • (b j).1.map (algebraMap K E)
  have hz₀F : z₀ ∈ extendScalars E F := Submodule.sum_smul_mem _ _ fun j _ => hbF j
  let z : extendLie E L := ⟨z₀, extendScalars_mono (fun y (hy : y ∈ F) => hy.1) hz₀F⟩
  let v : Derivation k E E →ₗ[E] Matrix (Fin N) (Fin N) E :=
    (extendLie E L).toSubmodule.subtype ∘ₗ motion h.map_mem' z
  have hvδ : ∀ i, v ((δ i).restrictScalars k) = (b i).1.map (algebraMap K E) := fun i => by
    ext p q
    change δ i (z₀ p q) = _
    simp [z₀, Matrix.sum_apply, hδ]
  have hfδ : ∀ i, f ((δ i).restrictScalars k) = 0 := fun i => by
    have h0 : ∀ Z : GL (Fin N) K, logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) Z)
        ((δ i).restrictScalars k) = 0 := fun Z => by
      rw [logDerivative_map]
      ext p q
      simp [Matrix.mul_apply]
    exact Prod.ext (h0 X) (h0 Y)
  have hF : ∀ y ∈ F, ∃ D, f D = 0 ∧ v D = y.map (algebraMap K E) := fun y hy => by
    refine ⟨∑ j, algebraMap K E (b.repr ⟨y, hy⟩ j) • (δ j).restrictScalars k, ?_, ?_⟩
    · simp [map_sum, hfδ]
    · simp only [map_sum, map_smul, hvδ]
      have h6 := congrArg F.subtype (b.sum_repr ⟨y, hy⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at h6
      generalize b.repr ⟨y, hy⟩ = c at h6 ⊢
      ext p q
      simp [← h6, Matrix.sum_apply]
      simp only [Algebra.smul_def]
  have hc : ∀ Z : GL (Fin N) K, (∀ y ∈ F, Z.val * y = y * Z.val) →
      (Matrix.GeneralLinearGroup.map (algebraMap K E) Z).val * z₀ =
        z₀ * (Matrix.GeneralLinearGroup.map (algebraMap K E) Z).val := fun Z hZ => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul,
      show (Matrix.GeneralLinearGroup.map (algebraMap K E) Z).val = Z.val.map (algebraMap K E)
        from rfl, ← Matrix.map_mul, hZ _ (b j).2, Matrix.map_mul]
  refine ⟨z, fun y hy => (hF y hy).imp fun D hD => hD.2, ?_⟩
  have h1 : finrank E (LinearMap.range v) = finrank E (LinearMap.range (motion h.map_mem' z)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_subtype_eq (extendLie E L).toSubmodule _
  have h2 := finrank_commutant_add_le (extendScalars_mono (E := E) h.le) z
  have h3 := finrank_range_add_finrank_map_ker f v
  have h4 : _ ≤ finrank E (LinearMap.range f) := finrank_range_logDerivative_le hext X Y
  have h5 : finrank K F ≤ finrank E ((LinearMap.ker f).map v) := by
    rw [← finrank_extendScalars E F]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hF y hy
  set C : Submodule E (Matrix (Fin N) (Fin N) E) := extendScalars E 𝔤 ⊓
    LinearMap.ker (LinearMap.mulLeft E z.1 - LinearMap.mulRight E z.1)
  have h6 : finrank E ((LinearMap.ker v).map f) ≤ 2 * finrank E C := by
    rw [two_mul, ← finrank_prod]
    refine (Submodule.finrank_mono ?_).trans (LinearMap.finrank_range_le
      (C.subtype.prodMap C.subtype))
    rintro _ ⟨D, hD, rfl⟩
    have hC : ∀ Z : GL (Fin N) K, (∀ D : Derivation k K K, logDerivative Z D ∈ 𝔤) →
        (∀ y ∈ F, Z.val * y = y * Z.val) →
          logDerivative (Matrix.GeneralLinearGroup.map (algebraMap K E) Z) D ∈ C := fun Z hZ hZF =>
      ⟨logDerivative_mem_extendScalars hZ D, sub_eq_zero.2 (commute_logDerivative (hc Z hZF) hD)⟩
    exact ⟨(⟨_, hC X hX fun y hy => hy.2.1⟩, ⟨_, hC Y hY fun y hy => hy.2.2⟩), rfl⟩
  rw [finrank_extendScalars] at h2
  omega

end Extension

variable {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)}
  {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)} (h : IsTangentPair k 𝔤 L) (X Y : GL (Fin N) K)
  (hX : ∀ D : Derivation k K K, logDerivative X D ∈ 𝔤)
  (hY : ∀ D : Derivation k K K, logDerivative Y D ∈ 𝔤) (hne : fixedPart L.toSubmodule X Y ≠ ⊥)

include h hX hY hne

/-- The rank of a pair with a common centraliser, by the motions of a generic element of it. -/
theorem exists_finrank_range_add_le : ∃ (E : Type u) (_ : Field E) (_ : Algebra K E)
    (_ : Algebra k E) (_ : IsScalarTower k K E) (z : extendLie E L), z ≠ 0 ∧
    (∀ y ∈ fixedPart L.toSubmodule X Y, ∃ D, (motion h.map_mem' z D).1 = y.map (algebraMap K E)) ∧
    finrank K (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) +
        finrank K (fixedPart L.toSubmodule X Y) +
        2 * finrank E (LinearMap.range (LieAlgebra.ad E (extendLie E L) z)) ≤
      finrank E (LinearMap.range (motion h.map_mem' z)) + 2 * finrank K 𝔤 := by
  let m := finrank K (fixedPart L.toSubmodule X Y)
  let E := FractionRing (MvPolynomial (Fin m) K)
  have hδ (i j : Fin m) : (MvPolynomial.pderiv (R := K) i).fractionRing E
      (algebraMap (MvPolynomial (Fin m) K) E (MvPolynomial.X j)) = if i = j then 1 else 0 := by
    rw [Derivation.fractionRing_algebraMap, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all
  obtain ⟨z, hz, hle⟩ := exists_finrank_range_add_le_of_derivations (E := E) h
    exists_derivation_fractionRing X Y hX hY (finBasis K _) _ _ hδ
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, z, ?_, hz, hle⟩
  rintro rfl
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨D, hD⟩ := hz y hy
  exact hy0 (Matrix.map_injective (algebraMap K E).injective (hD.symm.trans
    ((congrArg Subtype.val (map_zero (entrywise h.map_mem' D))).trans (by simp))))

/-- **Two matrices with a common centraliser** have fewer parameters. -/
theorem finrank_range_add_finrank_fixedPart_lt [CharZero K] [LieAlgebra.IsKilling K L] :
    finrank K (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) +
      finrank K (fixedPart L.toSubmodule X Y) < 2 * finrank K 𝔤 := by
  obtain ⟨E, _, _, _, _, z, hz, -, h1⟩ := exists_finrank_range_add_le h X Y hX hY hne
  have := isKilling_extendLie E L
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have h2 := finrank_range_lt_two_mul (R := k) (E := E) LinearMap.id (entrywise h.map_mem')
    (entrywise_smul _) (entrywise_lie _) hz (motion h.map_mem' z) fun D => rfl
  omega

end StatementNotions.SurfaceRelations

end
