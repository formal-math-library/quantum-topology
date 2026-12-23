/-
The braiding of the R-matrix of the restricted quantum group is bijective on base changes of
lattice modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWord
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice

/-!
# The R-matrix of the restricted quantum group is invertible on lattice modules

The universal R-matrix `QuantumGroup.RestrictedUq.rMatrix C s ρ σ w` of two modules of the
restricted quantum group at `q = s ^ D` is given by the product formula `rMatrixAlong`: a
diagonal factor times one factor `∑_t c_t E_r^(t) ⊗ F_r^(t)` for each letter of the word, the
root vectors being conjugates of the divided powers of the generators by Lusztig's braid
elements of the modules.  This file proves that the product formula is a unit of
`End V ⊗ End W`, and the braiding bijective, on the modules of the source in every finite type:

* `QuantumGroup.isUnit_rMatrixFormula`: the product formula of two families of weight-graded
  divided-power data, in two algebras, is a unit when the braid elements are invertible.
* `IsTypeOne.weightProj_mul_self`, `IsTypeOne.weightProj_mul_of_ne`,
  `IsTypeOne.finsum_weightProj`: over every commutative ring the weight projections of a module
  of type 1 with finitely many weights are a complete family of orthogonal idempotents.
* `braidElt_mul_braidElt_inv_of_isDomain`: let `B₀` be a domain and `s₀` a unit such that
  `q₀ = s₀ ^ D` is not a root of unity (for instance `ℚ[T, T⁻¹]` and `T`).  On a module of
  type 1 on a free `B₀`-module of finite rank Lusztig's braid elements are invertible.
* `isUnit_rMatrixAlong_of_isDomain`: for two such modules the product formula along every word
  is a unit, with an inverse over `B₀`.
* `isUnit_rMatrixAlong_of_baseChange`: the same for all base changes of such modules along a
  ring homomorphism `φ : B₀ →+* B`, at the image `s` of `s₀`; here `q = s ^ D` may be a root
  of unity.
* `bijective_braiding_of_isUnit_rMatrixAlong`: where the product formula along a reduced word
  of the longest element is a unit, the braiding along that word is bijective.

The braid elements are inverted over the algebraic closure of the field of fractions of `B₀`
(`QuantumGroup.braidElt_mul_braidElt_inv_matrix`), where the matrices of the module embed; the
inverse of each factor of the product formula is then a finite geometric series over `B₀`
(`QuantumGroup.rMatrix_mem_and_exists_inverse`), and units pass to the base changes through the
matrices (`mapMatrixTensor_rMatrixAlong`).
-/

namespace QuantumGroup

open TensorProduct

section TwoAlgebras

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {I : Type*}

/-- **The product formula for the R-matrix of two families of data is a unit.**  Let `e`, `f`,
`P` and `e'`, `f'`, `P'` be weight-graded divided-power data in two algebras `A` and `B`: the
projections form finite complete families of orthogonal idempotents, the divided powers start
at `1`, vanish from the degree `N` on, the `e i t` and the `e' i t` multiply by Gaussian
binomial coefficients, and the braid elements are invertible with the expected inverses.  If
the values `χ μ ν` of the diagonal factor are units, the product formula along every word is a
unit of `A ⊗ B`: it is the image of the product formula of the data `(e, e')`, `(f, f')`,
`(P, P')` in the product algebra `A × B`, which is a unit of the tensor square. -/
theorem isUnit_rMatrixFormula (χ χ' : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ)
    (e f : I → ℕ → A) (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B)
    (hχ : ∀ μ ν, χ μ ν * χ' μ ν = 1)
    (hP : ∀ μ, P μ * P μ = P μ) (hPP : ∀ μ ν, μ ≠ ν → P μ * P ν = 0)
    (hPfin : (Function.support P).Finite) (hPsum : ∑ᶠ μ, P μ = 1)
    (hP' : ∀ μ, P' μ * P' μ = P' μ) (hPP' : ∀ μ ν, μ ≠ ν → P' μ * P' ν = 0)
    (hPfin' : (Function.support P').Finite) (hPsum' : ∑ᶠ μ, P' μ = 1)
    (he0 : ∀ i, e i 0 = 1) (hf0 : ∀ i, f i 0 = 1) (he0' : ∀ i, e' i 0 = 1)
    (hf0' : ∀ i, f' i 0 = 1)
    (hemul : ∀ i t u, e i t * e i u = qBinomial (v i) (t + u) t • e i (t + u))
    (hemul' : ∀ i t u, e' i t * e' i u = qBinomial (v i) (t + u) t • e' i (t + u))
    (N : ℕ) (he : ∀ i t, N ≤ t → e i t = 0) (hf : ∀ i t, N ≤ t → f i t = 0)
    (he' : ∀ i t, N ≤ t → e' i t = 0) (hf' : ∀ i t, N ≤ t → f' i t = 0)
    (hT : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) *
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) = 1)
    (hT' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
      braidElt (v i) (e i) (f i) (coordProj P i) = 1)
    (hS : ∀ i, braidElt (v i) (e' i) (f' i) (coordProj P' i) *
      braidElt (v i)⁻¹ (f' i) (e' i) (fun n => coordProj P' i (-n)) = 1)
    (hS' : ∀ i, braidElt (v i)⁻¹ (f' i) (e' i) (fun n => coordProj P' i (-n)) *
      braidElt (v i) (e' i) (f' i) (coordProj P' i) = 1)
    (w : List I) : IsUnit (rMatrixFormula χ v e f P e' f' P' w) := by
  -- the data of the product algebra
  let ee : I → ℕ → A × B := fun i t => (e i t, e' i t)
  let ff : I → ℕ → A × B := fun i t => (f i t, f' i t)
  let PP : (I → ℤ) → A × B := fun μ => (P μ, P' μ)
  have hfst : ∀ (c : k) (a : A × B), RingHom.fst A B (c • a) = RingHom.id k c • RingHom.fst A B a :=
    fun _ _ => rfl
  have hsnd : ∀ (c : k) (a : A × B), RingHom.snd A B (c • a) = RingHom.id k c • RingHom.snd A B a :=
    fun _ _ => rfl
  have hv : ∀ u : kˣ, Units.map (RingHom.id k : k →* k) u = u := fun u => Units.ext rfl
  have hee : ∀ i t, N ≤ t → ee i t = 0 := fun i t ht => Prod.ext (he i t ht) (he' i t ht)
  have hff : ∀ i t, N ≤ t → ff i t = 0 := fun i t ht => Prod.ext (hf i t ht) (hf' i t ht)
  have hPPfin : (Function.support PP).Finite := by
    refine (hPfin.union hPfin').subset fun μ hμ => ?_
    by_contra hcon
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at hcon
    exact hμ (Prod.ext hcon.1 hcon.2)
  have hPPsum : ∑ᶠ μ, PP μ = 1 := by
    refine Prod.ext ?_ ?_
    · exact (map_finsum (RingHom.fst A B) hPPfin).trans hPsum
    · exact (map_finsum (RingHom.snd A B) hPPfin).trans hPsum'
  -- the braid elements of the product algebra
  have hfstT : ∀ i, RingHom.fst A B (braidElt (v i) (ee i) (ff i) (coordProj PP i)) =
      braidElt (v i) (e i) (f i) (coordProj P i) := by
    intro i
    rw [ringHom_map_braidElt (RingHom.fst A B) hfst (v i) (ee i) (ff i) _ N (hee i) (hff i), hv]
    simp only [ringHom_map_coordProj (RingHom.fst A B) PP hPPfin]
    rfl
  have hsndT : ∀ i, RingHom.snd A B (braidElt (v i) (ee i) (ff i) (coordProj PP i)) =
      braidElt (v i) (e' i) (f' i) (coordProj P' i) := by
    intro i
    rw [ringHom_map_braidElt (RingHom.snd A B) hsnd (v i) (ee i) (ff i) _ N (hee i) (hff i), hv]
    simp only [ringHom_map_coordProj (RingHom.snd A B) PP hPPfin]
    rfl
  have hfstT' : ∀ i, RingHom.fst A B
      (braidElt (v i)⁻¹ (ff i) (ee i) (fun n => coordProj PP i (-n))) =
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) := by
    intro i
    rw [ringHom_map_braidElt (RingHom.fst A B) hfst (v i)⁻¹ (ff i) (ee i) _ N (hff i) (hee i),
      hv]
    simp only [ringHom_map_coordProj (RingHom.fst A B) PP hPPfin]
    rfl
  have hsndT' : ∀ i, RingHom.snd A B
      (braidElt (v i)⁻¹ (ff i) (ee i) (fun n => coordProj PP i (-n))) =
      braidElt (v i)⁻¹ (f' i) (e' i) (fun n => coordProj P' i (-n)) := by
    intro i
    rw [ringHom_map_braidElt (RingHom.snd A B) hsnd (v i)⁻¹ (ff i) (ee i) _ N (hff i) (hee i),
      hv]
    simp only [ringHom_map_coordProj (RingHom.snd A B) PP hPPfin]
    rfl
  obtain ⟨-, R', -, h1, h2⟩ := rMatrix_mem_and_exists_inverse (k := k) (B := A × B) ⊤ ⊤ ⊤
    (fun _ _ _ _ => Subring.mem_top _) (fun _ _ _ _ => Subring.mem_top _)
    (fun _ _ _ _ => Subring.mem_top _) χ χ' v ee ff PP (fun _ _ => Subring.mem_top _)
    (fun _ _ => Subring.mem_top _) hχ (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun μ => Prod.ext (hP μ) (hP' μ)) (fun μ ν h => Prod.ext (hPP μ ν h) (hPP' μ ν h))
    hPPfin hPPsum (fun i => Prod.ext (he0 i) (he0' i)) (fun i => Prod.ext (hf0 i) (hf0' i))
    (fun i t u => Prod.ext (hemul i t u) (hemul' i t u)) ⟨N, hee⟩
    (fun i => Prod.ext (by rw [Prod.fst_mul, ← RingHom.coe_fst, hfstT, hfstT', hT]; rfl)
      (by rw [Prod.snd_mul, ← RingHom.coe_snd, hsndT, hsndT', hS]; rfl))
    (fun i => Prod.ext (by rw [Prod.fst_mul, ← RingHom.coe_fst, hfstT, hfstT', hT']; rfl)
      (by rw [Prod.snd_mul, ← RingHom.coe_snd, hsndT, hsndT', hS']; rfl)) w
  have key := ringHom_map_rMatrix (φ := RingHom.id k) (RingHom.fst A B) hfst (RingHom.snd A B)
    hsnd (Algebra.TensorProduct.map (AlgHom.fst k A B) (AlgHom.snd k A B)).toRingHom
    (fun a d => Algebra.TensorProduct.map_tmul _ _ a d) χ v ee ff PP ee ff PP N hee hff hee hff
    hPPfin hPPfin w
  simp only [hv] at key
  have hkey : (Algebra.TensorProduct.map (AlgHom.fst k A B) (AlgHom.snd k A B)).toRingHom
      (rMatrixFormula χ v ee ff PP ee ff PP w) = rMatrixFormula χ v e f P e' f' P' w := key
  rw [← hkey]
  exact IsUnit.map _ ⟨⟨_, R', h1, h2⟩, rfl⟩

end TwoAlgebras

namespace RestrictedUq

open TensorProduct Module

section WeightProj

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- The weight projections of a representation of type 1 over a commutative ring are
idempotent. -/
theorem IsTypeOne.weightProj_mul_self (h : IsTypeOne ρ) (x : I → ℤ) :
    weightProj ρ x * weightProj ρ x = weightProj ρ x := by
  classical
  refine LinearMap.ext fun v => ?_
  refine h.induction (p := fun v => (weightProj ρ x * weightProj ρ x) v = weightProj ρ x v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun y v hv => ?_) v
  rw [Module.End.mul_apply, h.weightProj_apply_eq_ite hv x]
  split_ifs with hyx
  · rw [h.weightProj_apply_eq_ite hv x, if_pos hyx]
  · rw [map_zero]

/-- The weight projections of two different weights of a representation of type 1 over a
commutative ring are orthogonal. -/
theorem IsTypeOne.weightProj_mul_of_ne (h : IsTypeOne ρ) {x y : I → ℤ} (hxy : x ≠ y) :
    weightProj ρ x * weightProj ρ y = 0 := by
  classical
  refine LinearMap.ext fun v => ?_
  refine h.induction (p := fun v => (weightProj ρ x * weightProj ρ y) v = (0 : Module.End B V) v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun z v hv => ?_) v
  rw [Module.End.mul_apply, LinearMap.zero_apply, h.weightProj_apply_eq_ite hv y]
  split_ifs with hzy
  · rw [h.weightProj_apply_eq_ite hv x, if_neg fun hzx => hxy (hzx.symm.trans hzy)]
  · rw [map_zero]

/-- The weight projections of a representation of type 1 over a commutative ring with finitely
many weights add up to the identity. -/
theorem IsTypeOne.finsum_weightProj (h : IsTypeOne ρ)
    (hfin : (Function.support (weightProj ρ)).Finite) : ∑ᶠ x, weightProj ρ x = 1 := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  refine LinearMap.ext fun v => ?_
  refine h.induction (p := fun v => (∑ x ∈ hfin.toFinset, weightProj ρ x) v =
      (1 : Module.End B V) v)
    (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun y v hv => ?_) v
  rw [LinearMap.sum_apply, Module.End.one_apply]
  simp only [h.weightProj_apply_eq_ite hv]
  rw [Finset.sum_ite_eq]
  split_ifs with hy
  · rfl
  · have h0 : weightProj ρ y = 0 := by
      by_contra hne
      exact hy (hfin.mem_toFinset.2 hne)
    rw [← h.weightProj_apply_of_mem hv, h0, LinearMap.zero_apply]

end WeightProj

section Domain

variable {B₀ : Type*} [CommRing B₀] [IsDomain B₀] {I : Type*} [Fintype I] [DecidableEq I]
  {C : CartanDatum I} {s₀ : B₀ˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ : Type*} [AddCommGroup V₀] [Module B₀ V₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}

/-- **Lusztig's braid elements of a lattice module are invertible.**  Let `B₀` be a domain, `s₀`
a unit of `B₀` such that `q = s₀ ^ D` is not a root of unity, and `ρ₀` a module of type 1 of the
restricted quantum group at `q` on a free `B₀`-module with a finite basis.  For every index `i`
the braid element of `ρ₀`, written with the divided powers `E_i^(n)`, `F_i^(n)` and the weight
projections, and the braid element of the exchanged data are inverse to each other: this holds
over the algebraic closure of the field of fractions, where the matrices of the module embed. -/
theorem braidElt_mul_braidElt_inv_of_isDomain (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀) (i : I) :
    braidElt (qRoot C s₀ i) (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (coordProj (weightProj ρ₀) i) *
      braidElt (qRoot C s₀ i)⁻¹
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => coordProj (weightProj ρ₀) i (-n)) = 1 ∧
    braidElt (qRoot C s₀ i)⁻¹
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => coordProj (weightProj ρ₀) i (-n)) *
      braidElt (qRoot C s₀ i) (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
        (coordProj (weightProj ρ₀) i) = 1 := by
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hqL := map_toAlgClosure_pow_ne_one (C := C) hq
  have hρL := isTypeOne_of_baseChange hζ hb hρ₀
  have hζL := val_qRoot_sub_val_inv_ne_zero (C := C) hqL
  have hW := iSup_weightVectors_uqMatrix (hζ := hζL)
    (b := Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι) hρL
  obtain ⟨N, hN⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  have hfin := finite_support_weightProj_of_isDomain hρ₀ b₀
  -- the matrices of the module, over the algebraic closure of the field of fractions
  let Φ : Module.End B₀ V₀ →+* Matrix ι ι (AlgebraicClosure (FractionRing B₀)) :=
    (toAlgClosure B₀).mapMatrix.comp
      (LinearMap.toMatrixAlgEquiv b₀ : Module.End B₀ V₀ →+* Matrix ι ι B₀)
  have hΦ : ∀ (c : B₀) (a : Module.End B₀ V₀), Φ (c • a) = toAlgClosure B₀ c • Φ a := by
    intro c a
    change (LinearMap.toMatrixAlgEquiv b₀ (c • a)).map (toAlgClosure B₀) =
      toAlgClosure B₀ c • (LinearMap.toMatrixAlgEquiv b₀ a).map (toAlgClosure B₀)
    rw [map_smul]
    ext j j'
    simp
  have hΦinj : Function.Injective Φ := fun x y hxy =>
    (LinearMap.toMatrixAlgEquiv b₀).injective
      (Matrix.map_injective (toAlgClosure_injective B₀) hxy)
  have hE : ∀ n, Φ (ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n)) =
      eDiv C (Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀)
        (uqMatrix hζL (baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀)
          (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)) i n := fun n =>
    ((uqMatrix_dividedPower_E hqL i n).trans
      (hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩)).symm
  have hF : ∀ n, Φ (ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n)) =
      fDiv C (Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀)
        (uqMatrix hζL (baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀)
          (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)) i n := fun n =>
    ((uqMatrix_dividedPower_F hqL i n).trans
      (hb ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩)).symm
  have hP : ∀ μ, Φ (weightProj ρ₀ μ) =
      QuantumGroup.weightProj C
        (Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀)
        (uqMatrix hζL (baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀)
          (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)) μ := fun μ =>
    ((toMatrixAlgEquiv_weightProj hqL hρL μ).symm.trans
      (toMatrixAlgEquiv_weightProj_of_baseChange hζ hb hρ₀ μ)).symm
  have hv : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (qRoot C s₀ i) =
      (Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index) ^
        C.d i := by
    rw [qRoot, map_pow, hζ]
  have h1 : Φ (braidElt (qRoot C s₀ i)
      (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
      (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
      (coordProj (weightProj ρ₀) i)) = _ :=
    ringHom_map_braidElt Φ hΦ (qRoot C s₀ i) _ _ _ N (fun n hn => (hN i n hn).1)
      (fun n hn => (hN i n hn).2)
  have h2 : Φ (braidElt (qRoot C s₀ i)⁻¹
      (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
      (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) i n))
      (fun n => coordProj (weightProj ρ₀) i (-n))) = _ :=
    ringHom_map_braidElt Φ hΦ (qRoot C s₀ i)⁻¹ _ _ _ N (fun n hn => (hN i n hn).2)
      (fun n hn => (hN i n hn).1)
  simp only [hE, hF, ringHom_map_coordProj Φ _ hfin, hP, map_inv, hv] at h1 h2
  have key := braidElt_mul_braidElt_inv_matrix hqL hW i
  refine ⟨hΦinj ?_, hΦinj ?_⟩
  · rw [map_mul, h1, h2, map_one]
    exact key.1
  · rw [map_mul, h1, h2, map_one]
    exact key.2
variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {W₀ : Type*} [AddCommGroup W₀]
  [Module B₀ W₀]
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}

/-- **The product formula for the R-matrix of two lattice modules is a unit.**  Let `B₀` be a
domain, `s₀` a unit of `B₀` such that `q = s₀ ^ D` is not a root of unity, and `ρ₀`, `σ₀`
modules of type 1 of the restricted quantum group at `q` on free `B₀`-modules with finite
bases.  The product formula along every word is a unit of `End V₀ ⊗ End W₀`: the inverse has
coefficients in `B₀`. -/
theorem isUnit_rMatrixAlong_of_isDomain (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀)
    (w : List I) : IsUnit (rMatrixAlong C s₀ ρ₀ σ₀ w) := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  obtain ⟨N₂, hN₂⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hσ₀ c₀
  have hfρ := finite_support_weightProj_of_isDomain hρ₀ b₀
  have hfσ := finite_support_weightProj_of_isDomain hσ₀ c₀
  rw [rMatrixAlong_eq_rMatrix]
  exact isUnit_rMatrixFormula _ (fun x y => ((s₀ ^ (-C.scaledWeightForm x y) : B₀ˣ) : B₀))
    (fun i => (s₀ ^ C.index) ^ C.d i) _ _ _ _ _ _
    (fun x y => by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one])
    hρ₀.weightProj_mul_self (fun _ _ h => hρ₀.weightProj_mul_of_ne h) hfρ
    (hρ₀.finsum_weightProj hfρ)
    hσ₀.weightProj_mul_self (fun _ _ h => hσ₀.weightProj_mul_of_ne h) hfσ
    (hσ₀.finsum_weightProj hfσ)
    (fun i => by rw [E_zero, map_one]) (fun i => by rw [F_zero, map_one])
    (fun i => by rw [E_zero, map_one]) (fun i => by rw [F_zero, map_one])
    (fun i t u => by rw [← map_mul, E_mul_E, map_smul])
    (fun i t u => by rw [← map_mul, E_mul_E, map_smul])
    (max N₁ N₂) (fun i t ht => (hN₁ i t ((le_max_left _ _).trans ht)).1)
    (fun i t ht => (hN₁ i t ((le_max_left _ _).trans ht)).2)
    (fun i t ht => (hN₂ i t ((le_max_right _ _).trans ht)).1)
    (fun i t ht => (hN₂ i t ((le_max_right _ _).trans ht)).2)
    (fun i => (braidElt_mul_braidElt_inv_of_isDomain hq hρ₀ b₀ i).1)
    (fun i => (braidElt_mul_braidElt_inv_of_isDomain hq hρ₀ b₀ i).2)
    (fun i => (braidElt_mul_braidElt_inv_of_isDomain hq hσ₀ c₀ i).1)
    (fun i => (braidElt_mul_braidElt_inv_of_isDomain hq hσ₀ c₀ i).2) w

/-- **The product formula for the R-matrix is a unit on base changes of lattice modules.**  Let
`B₀` be a domain, `s₀` a unit of `B₀` such that `q₀ = s₀ ^ D` is not a root of unity, and `ρ₀`,
`σ₀` modules of type 1 of the restricted quantum group at `q₀` on free `B₀`-modules with finite
bases `b₀`, `c₀`.  Let `φ : B₀ →+* B` be a homomorphism to a commutative ring, `s` the image of
`s₀`, and let `ρ` and `σ` be modules of the restricted quantum group at `q = s ^ D` over `B`,
with bases `b` and `c`, that are base changes of `ρ₀` and `σ₀`.  Then the product formula of
`ρ` and `σ` along every word is a unit of `End V ⊗ End W`.  Here `q` may be a root of unity. -/
theorem isUnit_rMatrixAlong_of_baseChange (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (b₀ : Basis ι B₀ V₀) (c₀ : Basis ι' B₀ W₀)
    {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ} (hs : Units.map (φ : B₀ →* B) s₀ = s)
    {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Basis ι B V) (c : Basis ι' B W)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) : IsUnit (rMatrixAlong C s ρ σ w) := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  obtain ⟨N₂, hN₂⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hσ₀ c₀
  have key := mapMatrixTensor_rMatrixAlong hs hρ hσ hρ₀ hσ₀ (max N₁ N₂)
    (fun i t ht => hN₁ i t ((le_max_left _ _).trans ht))
    (fun i t ht => hN₂ i t ((le_max_right _ _).trans ht))
    (finite_support_weightProj_of_isDomain hρ₀ b₀)
    (finite_support_weightProj_of_isDomain hσ₀ c₀) w
  have h1 : IsUnit (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b)
      (LinearMap.toMatrixAlgEquiv c) (rMatrixAlong C s ρ σ w)) := by
    rw [← key]
    exact ((isUnit_rMatrixAlong_of_isDomain hq hρ₀ hσ₀ b₀ c₀ w).map _).map _
  exact (MulEquiv.isUnit_map _).1 h1

end Domain

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {B : Type*} [CommRing B]
  {s : Bˣ} {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}

/-- If the product formula for the R-matrix of two modules along a reduced word of the longest
element of the Weyl group is a unit of `End V ⊗ End W`, then the braiding `V ⊗ W → W ⊗ V` along
that word is bijective: it is the action of the unit followed by the exchange of the factors. -/
theorem bijective_braiding_of_isUnit_rMatrixAlong {w : List I} (hw : C.IsLongestWord w)
    (hu : IsUnit (rMatrixAlong C s ρ σ w)) : Function.Bijective (braiding C s ρ σ w) := by
  rw [← rMatrix_eq_rMatrixAlong s ρ σ hw] at hu
  exact (TensorProduct.comm B V W).bijective.comp ((Module.End.isUnit_iff _).1
    (hu.map (Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (M := V) (N := W))))

end Braiding

end RestrictedUq

end QuantumGroup
