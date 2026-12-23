/-
Functions of the two points of a handle are no zero divisors on representations of a surface.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.AffineGroup
import Canon.Lemmas.StatementNotions.SurfaceRelations.Count
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension
import Canon.Lemmas.StatementNotions.SurfaceRelations.Generators
import Canon.Lemmas.StatementNotions.SurfaceRelations.Unmixed

/-!
# Functions of a handle are no zero divisors

Let `G` be a connected affine group over `ℂ` whose characters have a common kernel with a Killing
Lie algebra, for example a connected reductive group.  On the representations of the fundamental
group of a closed surface of genus at least two in `G`, a function of the two points of one handle
that is not zero is no zero divisor.

## Main results

* `StatementNotions.SurfaceRelations.exists_ringKrullDim_quotient_eq`
* `StatementNotions.SurfaceRelations.mem_relationIdeal_of_mul_mem`
-/

noncomputable section

open Module AffineGroup ChainFactorization.ClassicalCharacterVariety TensorProduct
open scoped commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

section Constant

variable {N : ℕ} {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem map_one_derivation (D : Derivation k K K) :
    ((1 : Matrix (Fin N) (Fin N) K).map D : Matrix (Fin N) (Fin N) K) = 0 := by
  ext i j
  simp [Matrix.one_apply, apply_ite D]

/-- The invertible matrices whose entries a derivation kills. -/
def constantMatrices (D : Derivation k K K) : Subgroup (GL (Fin N) K) where
  carrier := {X | (X.val.map D : Matrix (Fin N) (Fin N) K) = 0}
  one_mem' := map_one_derivation D
  mul_mem' := fun {X Y} (hX : _ = _) (hY : _ = _) => by
    change ((X.val * Y.val).map D : Matrix (Fin N) (Fin N) K) = 0
    rw [map_mul_derivation, hX, hY, mul_zero, zero_mul, add_zero]
  inv_mem' := fun {X} (hX : _ = _) => by
    have h := map_mul_derivation D X.val (X⁻¹).val
    rw [X.mul_inv, map_one_derivation, hX, zero_mul, zero_add] at h
    change ((X⁻¹).val.map D : Matrix (Fin N) (Fin N) K) = 0
    rw [← one_mul ((X⁻¹).val.map D : Matrix (Fin N) (Fin N) K), ← X.inv_mul, mul_assoc, ← h,
      mul_zero]

end Constant

/-- If all factors but one of a product belong to a subgroup that contains the product, so does the
last factor. -/
theorem mem_of_prod_ofFn_mem {Γ : Type*} [Group Γ] (U : Subgroup Γ) {g : ℕ} {f : Fin g → Γ}
    (h : (List.ofFn f).prod ∈ U) (n : Fin g) (hf : ∀ j, j ≠ n → f j ∈ U) : f n ∈ U := by
  obtain ⟨l, l', hl⟩ := List.append_of_mem (List.mem_finRange n)
  have hn := List.nodup_finRange g
  rw [hl, List.nodup_append, List.nodup_cons] at hn
  rw [List.ofFn_eq_map, hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons] at h
  have h1 : (l.map f).prod ∈ U := U.list_prod_mem fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hf j fun h0 => hn.2.2 _ hj n (List.mem_cons_self ..) h0
  have h2 : (l'.map f).prod ∈ U := U.list_prod_mem fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hf j fun h0 => hn.2.1.1 (h0 ▸ hj)
  exact (U.mul_mem_cancel_right h2).1 ((U.mul_mem_cancel_left h1).1 h)

section Points

variable {N : ℕ} {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {c : Fin N → Fin N → H}

/-- The matrices of the points of an affine group in a representation. -/
def pointMatrix (hc : FDComod.IsComatrix (k := k) c) (R : Type*) [CommRing R] [Algebra k R] :
    Points k H R →* GL (Fin N) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => (Matrix.of c).map x.hom
      map_one' := HopfAlgebra.map_comatrix_convOne hc
      map_mul' := HopfAlgebra.map_comatrix_convMul hc }

end Points

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- A derivation that kills the values of a map from `O(G ^ (2 g))` at generators kills all of
them. -/
theorem derivation_eq_zero {N g : ℕ} {c : Fin N → Fin N → H}
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤) {K : Type*}
    [Field K] [Algebra ℂ K] (φ : FramedRing H g →ₐ[ℂ] K) (D : Derivation ℂ K K)
    (h : ∀ i p q, D (φ ((universalPoint H g i).hom (c p q))) = 0) (a : FramedRing H g) :
    D (φ a) = 0 := by
  let S : Subalgebra ℂ (FramedRing H g) :=
    { carrier := {a | D (φ a) = 0}
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        change D (φ (a * b)) = 0
        rw [map_mul, D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        change D (φ (a + b)) = 0
        rw [map_add, map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => by
        change D (φ (algebraMap ℂ _ r)) = 0
        rw [AlgHom.commutes, D.map_algebraMap] }
  have hS : ∀ i x, (universalPoint H g i).hom x ∈ S := fun i x => by
    have h1 : (⊤ : Subalgebra ℂ H) ≤ S.comap (universalPoint H g i).hom := by
      rw [← hgen]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨p, rfl⟩
      exact h i p.1 p.2
    exact h1 (Algebra.mem_top (x := x))
  change a ∈ S
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    refine S.smul_mem ?_ r
    rw [← Finset.univ_prod_mulSingle f, PiTensorProduct.tprod_prod]
    exact S.prod_mem fun i _ => hS i (f i)
  | add a b ha hb => exact S.add_mem ha hb

/-- The points that the surface relations vanish at satisfy the surface relation. -/
theorem commutatorProduct_map_universalPoint {K : Type*} [CommRing K] [Algebra ℂ K] {g : ℕ}
    {φ : FramedRing H g →ₐ[ℂ] K} (hφ : ∀ a ∈ relationIdeal H g, φ a = 0) :
    commutatorProduct (fun i => Points.map φ (universalPoint H g i)) = 1 := by
  rw [← map_commutatorProduct]
  refine Points.ext fun f => ?_
  have h := hφ _ (Ideal.subset_span (Set.mem_range_self f))
  rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h

/-- A derivation that kills the matrices of all handles but one kills the commutator of that
handle. -/
theorem map_commutator_pointMatrix {N g : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := ℂ) c) {K : Type*} [Field K] [Algebra ℂ K]
    {x : Loops g → Points ℂ H K} (hx : commutatorProduct x = 1) (l : Fin g) (D : Derivation ℂ K K)
    (hD : ∀ i, i ≠ .inl l → i ≠ .inr l → (pointMatrix hc K (x i)).val.map D = 0) :
    (⁅pointMatrix hc K (x (.inl l)), pointMatrix hc K (x (.inr l))⁆ : GL (Fin N) K).val.map D =
      0 := by
  refine mem_of_prod_ofFn_mem (constantMatrices D) (g := g)
    (f := fun j => ⁅pointMatrix hc K (x (.inl j)), pointMatrix hc K (x (.inr j))⁆) ?_ l fun j hj =>
    Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator
      (hD (.inl j) (by simpa using hj) (by simp)) (hD (.inr j) (by simp) (by simpa using hj)))
  have h : commutatorProduct (fun i => pointMatrix hc K (x i)) = 1 := by
    rw [← map_commutatorProduct, hx, map_one]
  exact (h ▸ one_mem (constantMatrices D) :
    commutatorProduct (fun i => pointMatrix hc K (x i)) ∈ constantMatrices D)

/-- A derivation of the functions on a component that kills the matrices of the loops is zero. -/
theorem derivation_eq_zero_of_pointMatrix {N g : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤)
    (q : Ideal (FramedRing H g)) [q.IsPrime]
    (D : Derivation ℂ (FractionRing (FramedRing H g ⧸ q)) (FractionRing (FramedRing H g ⧸ q)))
    (hD : ∀ i, (pointMatrix hc _ (Points.map ((IsScalarTower.toAlgHom ℂ (FramedRing H g ⧸ q)
      (FractionRing (FramedRing H g ⧸ q))).comp (Ideal.Quotient.mkₐ ℂ q))
        (universalPoint H g i))).val.map D = 0) : D = 0 := by
  refine Derivation.ext fun y => Derivation.eq_zero_of_forall_algebraMap (A := FramedRing H g ⧸ q)
    _ D (fun a => ?_) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact derivation_eq_zero hgen ((IsScalarTower.toAlgHom ℂ (FramedRing H g ⧸ q) _).comp
    (Ideal.Quotient.mkₐ ℂ q)) D (fun i p r => congrFun (congrFun (hD i) p) r) a

/-- **The dimension of the representations** of a closed surface with two handles is at most the
expected one, and less where a function of one handle vanishes. -/
theorem exists_ringKrullDim_quotient_eq [IsDomain H] [Algebra.FiniteType ℂ H]
    (hH : LieAlgebra.IsKilling ℂ (characterKernel ℂ H)) {g : ℕ} {m n : Fin g} (hmn : m ≠ n)
    (q : Ideal (FramedRing H g)) [q.IsPrime] (hq : relationIdeal H g ≤ q) :
    ∃ e : ℕ, ringKrullDim (FramedRing H g ⧸ q) = e ∧
      e + finrank ℂ (characterKernel ℂ H) ≤ 2 * g * finrank ℂ (lieAlgebra ℂ H) ∧
      ∀ F : H ⊗[ℂ] H, F ≠ 0 → handleFunction n F ∈ q →
        e + finrank ℂ (characterKernel ℂ H) < 2 * g * finrank ℂ (lieAlgebra ℂ H) := by
  have := smooth_framedRing (H := H) g
  let K := FractionRing (FramedRing H g ⧸ q)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let φ : FramedRing H g →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (FramedRing H g ⧸ q) K).comp (Ideal.Quotient.mkₐ ℂ q)
  have hφ : ∀ a, a ∈ q → φ a = 0 := fun a ha => by
    change algebraMap (FramedRing H g ⧸ q) K (Ideal.Quotient.mk q a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  obtain ⟨N, c, hc, hgen⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top ℂ H
  obtain ⟨hL, hL', 𝔤, hp, h𝔤, hx⟩ := exists_isTangentPair hc hgen hH K
  let x : Loops g → Points ℂ H K := fun i => Points.map φ (universalPoint H g i)
  let X : Loops g → GL (Fin N) K := fun i => pointMatrix hc K (x i)
  have hcomm := map_commutator_pointMatrix hc
    (commutatorProduct_map_universalPoint fun a ha => hφ a (hq ha))
  have hinj := derivation_eq_zero_of_pointMatrix hc hgen q
  have hne : Function.Injective ![(Sum.inl n : Loops g), .inr n, .inl m, .inr m] := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hmn, hmn.symm]
  have h1 := finrank_derivation_add_le hp X (fun i => (hx (x i) (X i) rfl).1)
    (fun i => (hx (x i) (X i) rfl).2) hinj hne (hcomm n) (hcomm m)
  rw [hL', h𝔤, Fintype.card_sum, Fintype.card_fin, ← two_mul] at h1
  refine ⟨finrank K (Derivation ℂ K K), ?_, h1.1, fun F hF ha => h1.2 ?_⟩
  · rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential ℂ,
      ← (KaehlerDifferential.linearMapEquivDerivation ℂ K).finrank_eq, Subspace.dual_finrank_eq]
  · refine finrank_range_prod_lt (x (.inl n)) (x (.inr n)) _ _ rfl rfl hF ?_
    have h2 : Algebra.TensorProduct.productMap (x (.inl n)).hom (x (.inr n)).hom =
        φ.comp (handleFunction n) := by
      ext a <;> simp [handleFunction, x]
    rw [h2, AlgHom.comp_apply, hφ _ ha]

/-- **Functions of a handle are no zero divisors** on the representations of a closed surface with
another handle. -/
theorem mem_relationIdeal_of_mul_mem [IsDomain H] [Algebra.FiniteType ℂ H]
    (hH : LieAlgebra.IsKilling ℂ (characterKernel ℂ H)) {g : ℕ} {m n : Fin g} (hmn : m ≠ n)
    {F : H ⊗[ℂ] H} (hF : F ≠ 0) {f : FramedRing H g}
    (hf : f * handleFunction n F ∈ relationIdeal H g) : f ∈ relationIdeal H g := by
  have := isDomain_framedRing (H := H) g
  have := smooth_framedRing (H := H) g
  refine mem_of_mul_mem (k := ℂ) (ringKrullDim_framedRing g)
    (fun q _ hq => exists_generators g q hq) (fun q _ hq => ?_) hf
  obtain ⟨e, he, h₁, h₂⟩ := exists_ringKrullDim_quotient_eq hH hmn q hq
  exact ⟨e, he, h₁, h₂ F hF⟩

end StatementNotions.SurfaceRelations

end
