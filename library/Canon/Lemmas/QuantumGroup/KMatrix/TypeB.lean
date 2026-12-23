/-
The action of the braid group of type B on tensor powers given by a universal K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Reflection
import Canon.RingTheory.Bialgebra.RightCoideal
import Canon.Lemmas.Coxeter.HeckeBraid

/-!
# Braid group actions of type B on tensor powers

For a universal K-matrix `K` (so `φ = 1`) of a right coideal subalgebra `B` and the universal
R-matrix `R`, whose braiding satisfies the hexagon identities, the operators
`OIntRep.cylinderGenerator` define an action of the braid group of type `B_n` on `M^{⊗ n}`
that commutes with `B` (`OIntRep.IsUniversalKMatrix.exists_typeB_hom`).

* The relation of length four is the reflection equation: with `c = flip ∘ R` and `a = K ⊗ 1`,
  `K_{M ⊗ M} = a c a c`, and `c` commutes with it by naturality.
* The relation of length three follows from one hexagon identity and the naturality of `c`.
* The operators of `σ_i`, `i ≥ 1`, are homomorphisms of representations, and `σ_0` commutes with
  `B` as `Δ B ⊆ B ⊗ U`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ}

omit [DecidableEq I] in
/-- Twisting by the identity does not change an element of `𝒰⁽²⁾`. -/
theorem twistTwo_refl [CharZero k] [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
    (X : completionTwo C q) (M N : OIntRep C q) :
    twistTwo (BialgEquiv.refl k _) X.1 M N = X.1 M N := by
  have hid : Hopf.IsRepHom (M.twist (BialgEquiv.refl k _)).ρ M.ρ
      (LinearMap.id : M.V →ₗ[k] M.V) := fun u => by
    change LinearMap.id ∘ₗ M.ρ u = M.ρ u ∘ₗ LinearMap.id
    rfl
  have := X.2 (M.twist (BialgEquiv.refl k _)) N M N LinearMap.id LinearMap.id hid (Hopf.IsRepHom.id
      N.ρ)
  have e : TensorProduct.map (LinearMap.id : M.V →ₗ[k] M.V) (LinearMap.id : N.V →ₗ[k] N.V) =
      LinearMap.id := TensorProduct.map_id
  exact LinearMap.ext fun t => ((LinearMap.congr_fun e _).symm.trans
    (LinearMap.congr_fun this t)).trans (congrArg _ (LinearMap.congr_fun e t))

section Relations

variable [CharZero k] [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {K : completion C (s ^ C.index)}
  {B : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C))}

/-- **The relation of length four** on two tensor factors. -/
theorem IsUniversalKMatrix.four_term (hK : IsUniversalKMatrix (BialgEquiv.refl k _) B K) (M :
    OIntRep C (s ^ C.index)) :
    let a : Module.End k (M.V ⊗[k] M.V) := (K.1 M).rTensor M.V
    let c : Module.End k (M.V ⊗[k] M.V) := exchange (kasselRMatrix C s) M M
    a * c * a * c = c * a * c * a := by
  intro a c
  have hΔ := hK.comul_eq
  have hKc : K.1 (M.tensor M) = (a * c * a * c : Module.End k (M.V ⊗[k] M.V)) := by
    refine (hΔ M M).trans (LinearMap.ext fun t => ?_)
    simp only [a, c, flipTwo, twistTwo_refl, exchange, Module.End.mul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ← comm_comp_rTensor, TensorProduct.comm_comm]
  have hnat : c * (a * c * a * c) = (a * c * a * c) * c := by
    have := K.2 (M.tensor M) (M.tensor M) _ ((isKasselRMatrix_kasselRMatrix C
        s).isBasicRMatrix.isRepHom_braiding M M)
    rw [hKc] at this
    exact this
  have hc : Function.Surjective c := fun t => by
    obtain ⟨t', ht'⟩ := ((isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix.bijective M M).2
        (TensorProduct.comm k M.V M.V t)
    exact ⟨t', by simp [c, exchange, ht', TensorProduct.comm_comm]⟩
  refine LinearMap.ext fun t => ?_
  obtain ⟨t', rfl⟩ := hc t
  simpa only [Module.End.mul_apply] using (LinearMap.congr_fun hnat t').symm

/-- **The braid relation** on three tensor factors. -/
theorem three_term (M : OIntRep C (s ^ C.index)) :
    let a : Module.End k (M.V ⊗[k] (M.V ⊗[k] M.V)) :=
      (TensorProduct.assoc k M.V M.V M.V).conjAlgEquiv k ((exchange (kasselRMatrix C s) M
          M).rTensor M.V)
    let b : Module.End k (M.V ⊗[k] (M.V ⊗[k] M.V)) := (exchange (kasselRMatrix C s) M M).lTensor
        M.V
    a * b * a = b * a * b := by
  intro a b
  set f : M.V ⊗[k] M.V →ₗ[k] M.V ⊗[k] M.V := exchange (kasselRMatrix C s) M M
  set α := TensorProduct.assoc k M.V M.V M.V
  have hhex : ∀ t, exchange (kasselRMatrix C s) (M.tensor M) M t = a (b (α t)) := fun t =>
    LinearMap.congr_fun ((isKasselRMatrix_kasselRMatrix C s).2.2.1.1 M M M) t
  have hnat : ∀ t : (M.V ⊗[k] M.V) ⊗[k] M.V,
      f.lTensor M.V (exchange (kasselRMatrix C s) (M.tensor M) M t) =
        exchange (kasselRMatrix C s) (M.tensor M) M (f.rTensor M.V t) := fun t => by
    have h := LinearMap.congr_fun ((kasselRMatrix C s).2 (M.tensor M) M (M.tensor M) M f
        LinearMap.id
      ((isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix.isRepHom_braiding M M)
          (Hopf.IsRepHom.id M.ρ)) t
    change f.lTensor M.V (TensorProduct.comm k _ M.V ((kasselRMatrix C s).1 (M.tensor M) M t)) =
      TensorProduct.comm k (M.tensor M).V M.V ((kasselRMatrix C s).1 (M.tensor M) M (f.rTensor
          M.V t))
    refine Eq.trans ?_ (congrArg (TensorProduct.comm k (M.tensor M).V M.V) h)
    exact LinearMap.congr_fun (TensorProduct.map_comp_comm_eq (LinearMap.id : M.V →ₗ[k] M.V) f) _
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := α.surjective t
  have ha : a (α t) = α (f.rTensor M.V t) := by
    simp [a, α, LinearEquiv.conjAlgEquiv_apply, f]
  have h := hnat t
  refine Eq.trans ?_ (((congrArg (f.lTensor M.V) (hhex t)).symm.trans h).trans (hhex _)).symm
      |>.trans ?_
  · rw [← ha]
    rfl
  · rfl

variable (K) in
/-- The first generator acts on the first factor. -/
theorem cylinderGenerator_zero (M : OIntRep C (s ^ C.index)) (n : ℕ) (h : 0 < n + 1) :
    cylinderGenerator K M (n + 1) ⟨0, h⟩ =
      ((K.1 M).rTensor (M.tensorPower n).V : Module.End k (M.V ⊗[k] (M.tensorPower n).V)) :=
  rfl

variable (K) in
/-- The second generator is the braiding of the first two factors. -/
theorem cylinderGenerator_one (M : OIntRep C (s ^ C.index)) (n : ℕ) (h : 1 < n + 2) :
    cylinderGenerator K M (n + 2) ⟨1, h⟩ =
      ((TensorProduct.assoc k M.V M.V (M.tensorPower n).V).conjAlgEquiv k
        ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower n).V) :
          Module.End k (M.V ⊗[k] (M.V ⊗[k] (M.tensorPower n).V))) := by
  rw [← braiding_eq_exchange]
  rfl

variable (K) in
/-- The other generators act on the later factors. -/
theorem cylinderGenerator_add_two (M : OIntRep C (s ^ C.index)) (n i : ℕ)
    (h : i + 2 < n + 1) :
    cylinderGenerator K M (n + 1) ⟨i + 2, h⟩ =
      ((cylinderGenerator K M n ⟨i + 1, by omega⟩).lTensor M.V :
        Module.End k (M.V ⊗[k] (M.tensorPower n).V)) :=
  rfl

/-- The generators are invertible. -/
theorem isUnit_cylinderGenerator (hK : IsUnit K)
    (M : OIntRep C (s ^ C.index)) :
    ∀ (n : ℕ) (i : Fin n), IsUnit (cylinderGenerator K M n i)
  | n + 1, ⟨0, _⟩ => by
    rw [cylinderGenerator_zero]
    exact ((hK.map (completion C (s ^ C.index)).val).map (Pi.evalMonoidHom _ M)).map
      (Module.End.rTensorAlgHom k M.V (M.tensorPower n).V)
  | n + 2, ⟨1, _⟩ => by
    rw [cylinderGenerator_one]
    have h : IsUnit (exchange (kasselRMatrix C s) M M : Module.End k (M.V ⊗[k] M.V)) :=
      (Module.End.isUnit_iff _).2
        ((TensorProduct.comm k M.V M.V).bijective.comp ((isKasselRMatrix_kasselRMatrix C
            s).isBasicRMatrix.bijective M M))
    exact (h.map (Module.End.rTensorAlgHom k _ (M.tensorPower n).V)).map
      ((TensorProduct.assoc k M.V M.V (M.tensorPower n).V).conjAlgEquiv k)
  | n + 1, ⟨i + 2, h⟩ => by
    rw [cylinderGenerator_add_two]
    exact (isUnit_cylinderGenerator hK M n _).map (Module.End.lTensorAlgHom k _ M.V)

/-- Generators that are not neighbours commute. -/
theorem cylinderGenerator_comm (M : OIntRep C (s ^ C.index)) :
    ∀ (n i j : ℕ) (hi : i < n) (hj : j < n), i + 1 < j →
      Commute (cylinderGenerator K M n ⟨i, hi⟩) (cylinderGenerator K M n ⟨j, hj⟩)
  | n + 1, 0, j + 2, _, _, _ => by
    rw [cylinderGenerator_zero, cylinderGenerator_add_two]
    exact (LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm
  | n + 2, 1, j + 3, _, hj, _ => by
    rw [cylinderGenerator_one, cylinderGenerator_add_two]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [cylinderGenerator_add_two]
    set g := (cylinderGenerator K M (n' + 1) ⟨j + 1, _⟩)
    have h : (g.lTensor M.V).lTensor M.V =
        (TensorProduct.assoc k M.V M.V (M.tensorPower (n' + 1)).V).conjAlgEquiv k
          (g.lTensor (M.V ⊗[k] M.V)) := by
      refine TensorProduct.ext' fun v t => ?_
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul w t => simp [LinearEquiv.conjAlgEquiv_apply]
    change Commute _ ((g.lTensor M.V).lTensor M.V)
    rw [h]
    have hc : Commute ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower (n' + 1)).V :
        Module.End k ((M.V ⊗[k] M.V) ⊗[k] (M.tensorPower (n' + 1)).V))
        (g.lTensor (M.V ⊗[k] M.V)) :=
      (LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm
    exact hc.map _
  | n + 1, i + 2, j + 2, _, _, _ => by
    rw [cylinderGenerator_add_two, cylinderGenerator_add_two]
    exact (cylinderGenerator_comm M n _ _ _ _ (by omega)).map
      (Module.End.lTensorAlgHom k _ M.V)
  | n + 1, 1, 0, _, _, h => absurd h (by omega)
  | n + 1, i, 1, _, _, h => absurd h (by omega)
  | n + 1, i + 1, 0, _, _, h => absurd h (by omega)
  | n + 1, 1, 2, _, _, h => absurd h (by omega)

/-- Neighbouring generators other than the first satisfy the relation of length three. -/
theorem cylinderGenerator_braid (M : OIntRep C (s ^ C.index)) :
    ∀ (n i : ℕ) (hi : i + 2 < n),
      let a := cylinderGenerator K M n ⟨i + 1, by omega⟩
      let b := cylinderGenerator K M n ⟨i + 2, hi⟩
      a * b * a = b * a * b
  | n + 1, i + 1, hi => by
    intro a b
    simp only [a, b, cylinderGenerator_add_two]
    have h := congrArg (Module.End.lTensorAlgHom k (M.tensorPower n).V M.V)
      (cylinderGenerator_braid M n i (by omega))
    simp only [map_mul] at h
    exact h
  | n + 3, 0, _ => by
    intro a b
    simp only [a, b]
    rw [cylinderGenerator_add_two, cylinderGenerator_one, cylinderGenerator_one]
    set T := (M.tensorPower n).V
    set f : M.V ⊗[k] M.V →ₗ[k] M.V ⊗[k] M.V := exchange (kasselRMatrix C s) M M
    set Φ : (M.V ⊗[k] (M.V ⊗[k] M.V)) ⊗[k] T ≃ₗ[k] M.V ⊗[k] (M.V ⊗[k] (M.V ⊗[k] T)) :=
      (TensorProduct.assoc k M.V (M.V ⊗[k] M.V) T).trans
        (LinearEquiv.lTensor M.V (TensorProduct.assoc k M.V M.V T))
    have h1 : (TensorProduct.assoc k M.V M.V (M.V ⊗[k] T)).conjAlgEquiv k
        (f.rTensor (M.V ⊗[k] T)) = Φ.conjAlgEquiv k
          (((TensorProduct.assoc k M.V M.V M.V).conjAlgEquiv k (f.rTensor M.V)).rTensor T) := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Φ.surjective x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y t =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
        | tmul v z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ha, hb]
          | tmul w w' =>
            simp only [Φ, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
            simp only [LinearEquiv.trans_apply, TensorProduct.assoc_tmul,
              LinearEquiv.lTensor_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
              LinearMap.comp_apply, LinearEquiv.coe_coe]
            induction f (v ⊗ₜ[k] w) using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
            | tmul p r => simp
    have h2 : ((TensorProduct.assoc k M.V M.V T).conjAlgEquiv k (f.rTensor T)).lTensor M.V =
        Φ.conjAlgEquiv k ((f.lTensor M.V).rTensor T) := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Φ.surjective x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y t =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
        | tmul v z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, ha, hb]
          | tmul w w' => simp [Φ, LinearEquiv.conjAlgEquiv_apply]
    set L := (Φ.conjAlgEquiv k).toAlgHom.comp (Module.End.rTensorAlgHom k _ T)
    have h3 := congrArg L (three_term M)
    simp only [map_mul] at h3
    change (TensorProduct.assoc k M.V M.V (M.V ⊗[k] T)).conjAlgEquiv k (f.rTensor (M.V ⊗[k] T)) *
        ((TensorProduct.assoc k M.V M.V T).conjAlgEquiv k (f.rTensor T)).lTensor M.V *
        (TensorProduct.assoc k M.V M.V (M.V ⊗[k] T)).conjAlgEquiv k (f.rTensor (M.V ⊗[k] T)) =
      ((TensorProduct.assoc k M.V M.V T).conjAlgEquiv k (f.rTensor T)).lTensor M.V *
        (TensorProduct.assoc k M.V M.V (M.V ⊗[k] T)).conjAlgEquiv k (f.rTensor (M.V ⊗[k] T)) *
        ((TensorProduct.assoc k M.V M.V T).conjAlgEquiv k (f.rTensor T)).lTensor M.V
    rw [h1, h2]
    exact h3

/-- The first two generators satisfy the relation of length four. -/
theorem IsUniversalKMatrix.cylinderGenerator_four (hK : IsUniversalKMatrix (BialgEquiv.refl k _) B
    K) (M : OIntRep C (s ^ C.index)) (n : ℕ) :
    let a := cylinderGenerator K M (n + 2) ⟨0, by omega⟩
    let b := cylinderGenerator K M (n + 2) ⟨1, by omega⟩
    a * b * a * b = b * a * b * a := by
  intro a b
  simp only [a, b]
  rw [cylinderGenerator_zero, cylinderGenerator_one]
  set Φ := TensorProduct.assoc k M.V M.V (M.tensorPower n).V
  have h : (K.1 M).rTensor (M.V ⊗[k] (M.tensorPower n).V) =
      Φ.conjAlgEquiv k (((K.1 M).rTensor M.V).rTensor (M.tensorPower n).V) := by
    refine TensorProduct.ext' fun v t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul w t => simp [Φ, LinearEquiv.conjAlgEquiv_apply]
  have h' := congrArg ((Φ.conjAlgEquiv k).toAlgHom.comp (Module.End.rTensorAlgHom k _ _))
    (hK.four_term M)
  simp only [map_mul] at h'
  change (K.1 M).rTensor (M.V ⊗[k] (M.tensorPower n).V) *
      Φ.conjAlgEquiv k ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower n).V) *
      (K.1 M).rTensor (M.V ⊗[k] (M.tensorPower n).V) *
      Φ.conjAlgEquiv k ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower n).V) =
    Φ.conjAlgEquiv k ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower n).V) *
      (K.1 M).rTensor (M.V ⊗[k] (M.tensorPower n).V) *
      Φ.conjAlgEquiv k ((exchange (kasselRMatrix C s) M M).rTensor (M.tensorPower n).V) *
      (K.1 M).rTensor (M.V ⊗[k] (M.tensorPower n).V)
  rw [h]
  exact h'

/-- The generators other than the first are homomorphisms of representations. -/
theorem isRepHom_cylinderGenerator (M : OIntRep C (s ^ C.index)) :
    ∀ (n i : ℕ) (hi : i + 1 < n), Hopf.IsRepHom (M.tensorPower n).ρ (M.tensorPower n).ρ
      (cylinderGenerator K M n ⟨i + 1, hi⟩)
  | n + 1, i + 1, _ => by
    rw [cylinderGenerator_add_two]
    exact isRepHom_map C _ (Hopf.IsRepHom.id M.ρ) (isRepHom_cylinderGenerator M n i _)
  | n + 2, 0, _ => by
    rw [cylinderGenerator_one]
    let _ := Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)
    have h := Hopf.isRepHom_assoc M.ρ M.ρ (M.tensorPower n).ρ
    exact h.comp ((isRepHom_map C _ ((isKasselRMatrix_kasselRMatrix C
        s).isBasicRMatrix.isRepHom_braiding M M)
      (Hopf.IsRepHom.id (M.tensorPower n).ρ)).comp h.symm)

/-- The generators commute with the action of a right coideal subalgebra for which `K` is a
universal K-matrix. -/
theorem IsUniversalKMatrix.cylinderGenerator_comm_rho (hK : IsUniversalKMatrix (BialgEquiv.refl k
    _) B K)
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B)
    (M : OIntRep C (s ^ C.index)) :
    ∀ (n : ℕ) (i : Fin n), ∀ b ∈ B, Commute (cylinderGenerator K M n i) ((M.tensorPower n).ρ b)
  | n + 1, ⟨i + 1, hi⟩, b, _ => isRepHom_cylinderGenerator M (n + 1) i hi b
  | n + 1, ⟨0, _⟩, b, hb => by
    obtain ⟨-, hKb, -⟩ := hK
    obtain ⟨z, hz⟩ := hB b hb
    rw [cylinderGenerator_zero]
    change Commute ((K.1 M).rTensor (M.tensorPower n).V) (tensorRho M.ρ (M.tensorPower n).ρ b)
    rw [tensorRho_apply,
      show Uq.comulOp k _ (RootDatum.rootLattice C) b =
        Algebra.TensorProduct.map B.val (AlgHom.id k _) z from hz.symm]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using hx.add_right hy
    | tmul x y =>
      have h : K.1 M * M.ρ x = M.ρ x * K.1 M := by
        have := congrFun (congrArg Subtype.val (hKb _ x.2)) M
        exact this
      refine TensorProduct.ext' fun v w => ?_
      change K.1 M (M.ρ x v) ⊗ₜ[k] (M.tensorPower n).ρ y w =
        M.ρ x (K.1 M v) ⊗ₜ[k] (M.tensorPower n).ρ y w
      rw [show K.1 M (M.ρ x v) = M.ρ x (K.1 M v) from LinearMap.congr_fun h v]

/-- **The action of the braid group of type B** on a tensor power, given by a universal
K-matrix of a right coideal subalgebra, commuting with it. -/
theorem IsUniversalKMatrix.exists_typeB_hom (hK : IsUniversalKMatrix (BialgEquiv.refl k _) B K)
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B)
    (M : OIntRep C (s ^ C.index)) (n : ℕ) :
    ∃ f : (CoxeterMatrix.B n).BraidGroup →* (Module.End k (M.tensorPower n).V)ˣ,
      (∀ i : Fin n, (f ((CoxeterMatrix.B n).braidGenerator i.rev) :
          Module.End k (M.tensorPower n).V) = cylinderGenerator K M n i) ∧
      ∀ g, ∀ b ∈ B, (f g : Module.End k (M.tensorPower n).V) * (M.tensorPower n).ρ b =
        (M.tensorPower n).ρ b * (f g : Module.End k (M.tensorPower n).V) := by
  set G : Fin n → (Module.End k (M.tensorPower n).V)ˣ := fun i =>
    (isUnit_cylinderGenerator hK.1 M n i.rev).unit
  have hG : ∀ i, (G i : Module.End k (M.tensorPower n).V) =
      cylinderGenerator K M n i.rev := fun i => IsUnit.unit_spec _
  have hrel : ∀ i i' : Fin n, (i' : ℕ) < i →
      ((CoxeterSystem.braidWord (CoxeterMatrix.B n) i i').map G).prod =
        ((CoxeterSystem.braidWord (CoxeterMatrix.B n) i' i).map G).prod := by
    intro i i' hlt
    have hne : i ≠ i' := fun h => by subst h; omega
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.B n).symmetric i' i]
    obtain ⟨a, ha⟩ : ∃ a, (i.rev : ℕ) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, (i'.rev : ℕ) = b := ⟨_, rfl⟩
    have ea : i.rev = ⟨a, ha ▸ i.rev.2⟩ := Fin.ext ha
    have eb : i'.rev = ⟨b, hb ▸ i'.rev.2⟩ := Fin.ext hb
    rw [Fin.val_rev] at ha hb
    have hM : CoxeterMatrix.B n i i' =
        if a = 0 ∧ b = 1 then 4 else if a + 1 = b then 3 else 2 := by
      change (if i = i' then 1 else _) = _
      rw [if_neg hne]
      split_ifs <;> omega
    refine Units.ext ?_
    by_cases h4 : a = 0 ∧ b = 1
    · rw [hM, if_pos h4]
      obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simpa [CoxeterSystem.alternatingWord, hG, ea, eb, mul_assoc]
        using hK.cylinderGenerator_four M m
    by_cases h3 : a + 1 = b
    · rw [hM, if_neg h4, if_pos h3]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      subst h3
      simpa [CoxeterSystem.alternatingWord, hG, ea, eb, mul_assoc]
        using (cylinderGenerator_braid (K := K) M n a' (by omega)).symm
    · rw [hM, if_neg h4, if_neg h3]
      simpa [CoxeterSystem.alternatingWord, hG, ea, eb, Commute, SemiconjBy]
        using cylinderGenerator_comm (K := K) M n a b (by omega) (by omega) (by omega)
  have hrels : (CoxeterMatrix.B n).BraidRelationsHold G := fun i i' => by
    rcases lt_trichotomy (i : ℕ) i' with h | h | h
    · exact (hrel i' i h).symm
    · rw [Fin.ext h]
    · exact hrel i i' h
  set φ := PresentedGroup.toGroup fun r hr => hrels.freeGroupLift_eq_one _ hr with hφ
  have hof : ∀ i, (φ (PresentedGroup.of i) : Module.End k (M.tensorPower n).V) =
      cylinderGenerator K M n i.rev := fun i => by
    rw [hφ, PresentedGroup.toGroup.of, hG]
  refine ⟨φ, fun i => ?_, fun g b hb => ?_⟩
  · have := hof i.rev
    rwa [Fin.rev_rev] at this
  · have key : ∀ x : PresentedGroup (CoxeterMatrix.B n).braidRelationsSet,
        Commute (φ x : Module.End k (M.tensorPower n).V) ((M.tensorPower n).ρ b) := fun x => by
      induction (PresentedGroup.closure_range_of (CoxeterMatrix.B n).braidRelationsSet ▸
        Subgroup.mem_top x : x ∈ Subgroup.closure (Set.range PresentedGroup.of))
        using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [hof]
        exact hK.cylinderGenerator_comm_rho hB M n i.rev b hb
      | one => rw [map_one, Units.val_one]; exact Commute.one_left _
      | mul x y _ _ hx hy => rw [map_mul, Units.val_mul]; exact hx.mul_left hy
      | inv x _ hx => rw [map_inv]; exact hx.units_inv_left
    exact key g

end Relations

end QuantumGroup.OIntRep
