/-
A torus on which class functions are detected is a maximal torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Canon.Lemmas.SatakeCategory.DualGroup.TorusCoordinates
import Canon.RingTheory.HopfAlgebra.OppositeBorel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Maximal tori of the Tannakian group

Let `φ : H → k[X]` be a torus `T` in `G = Spec H`. The coefficients of the characteristic
polynomial of a representation are class functions, so every character of a larger torus `T'` is
integral over the restrictions of class functions to `T'`. If these stay injective on `T`, the
prime of `T` in the domain `k[T']` meets them in zero, hence is zero and `T' = T`. With the
injectivity from top weights this is Zhu's Lemma 5.3.17.

## Main results

* `SatakeCategory.surjective_of_weights`: a torus whose weights generate the lattice is closed.
* `SatakeCategory.isTorus_ker`: its ideal cuts out a torus.
* `SatakeCategory.charpoly_coeff_mem_classFunctions`: characteristic polynomials of comodules.
* `SatakeCategory.minimal_isTorus_ker`: maximality.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory HopfAlgebra WithConv Matrix

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

section Closed

variable {X : Type w} [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The character of a weight is the restriction of a matrix coefficient. -/
theorem single_mem_range_of_weight {M : FDComod k H} {χ : X}
    (h : FDComod.weightSpace φ M χ ≠ ⊥) : AddMonoidAlgebra.single χ (1 : k) ∈ Set.range φ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hv0
  refine ⟨FDComod.coeffMap M ((ξ v)⁻¹ • ξ) v, ?_⟩
  have hk : ∀ t : M ⊗[k] H, φ (TensorProduct.lid k H (((ξ v)⁻¹ • ξ).rTensor H t)) =
      TensorProduct.lid k (AddMonoidAlgebra k X) (((ξ v)⁻¹ • ξ).rTensor _
        (φ.toCoalgHom.toLinearMap.lTensor M t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp; rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [FDComod.coeffMap_apply, hk, FDComod.mem_weightSpace.1 hv, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hξ, one_smul]

/-- A torus is closed as soon as the weights of the representations generate its characters. -/
theorem surjective_of_weights
    (h : AddSubgroup.closure {χ : X | ∃ M : FDComod k H, FDComod.weightSpace φ M χ ≠ ⊥} = ⊤) :
    Function.Surjective φ := by
  have hall : ∀ χ : X, AddMonoidAlgebra.single χ (1 : k) ∈
      (φ : H →ₐ[k] AddMonoidAlgebra k X).range := by
    intro χ
    have hχ : χ ∈ AddSubgroup.closure {χ : X | ∃ M : FDComod k H,
        FDComod.weightSpace φ M χ ≠ ⊥} := h ▸ AddSubgroup.mem_top χ
    induction hχ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨M, hM⟩ := hx
      exact single_mem_range_of_weight φ hM
    | zero => exact ⟨1, by simp [AddMonoidAlgebra.one_def]⟩
    | add x y _ _ hx hy => simpa [AddMonoidAlgebra.single_mul_single] using mul_mem hx hy
    | neg x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨antipode k a, ?_⟩
      change φ (antipode k a) = _
      rw [Hopf.bialgHom_antipode, show φ a = _ from ha, AddMonoidAlgebra.antipode_single]
      simp
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero φ⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add φ a b⟩
  | single χ c =>
    obtain ⟨a, ha⟩ := hall χ
    refine ⟨c • a, ?_⟩
    rw [map_smul, show φ a = _ from ha, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The kernel of a map of Hopf algebras is a Hopf ideal. -/
theorem isHopfIdeal_ker :
    (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)).IsHopfIdeal k where
  counit_eq_zero a ha := by
    rw [← CoalgHomClass.counit_comp_apply φ a, show φ a = 0 from ha, map_zero]
  map_mkQ_comul_eq_zero a ha := by
    set J := (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)).restrictScalars k with hJ
    let ψ : H ⧸ J →ₗ[k] AddMonoidAlgebra k X := J.liftQ φ.toCoalgHom.toLinearMap fun x hx => hx
    have hψ : Function.Injective ψ := LinearMap.ker_eq_bot.1
      (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => hx)
    refine TensorProduct.map_injective_of_flat_flat ψ ψ hψ hψ ?_
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      show ψ ∘ₗ J.mkQ = φ.toCoalgHom.toLinearMap from J.liftQ_mkQ _ _]
    exact (CoalgHomClass.map_comp_comul_apply φ a).trans (by
      rw [show φ a = 0 from ha, map_zero])
  antipode_mem a ha := by
    rw [RingHom.mem_ker] at ha ⊢
    change φ (antipode k a) = 0
    rw [Hopf.bialgHom_antipode, show φ a = 0 from ha, map_zero]

/-- A surjection onto the group algebra of a lattice cuts out a torus. -/
theorem isTorus_ker [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [IsDomain (AddMonoidAlgebra k X)] (hsurj : Function.Surjective φ) :
    IsOppositeBorelPair.IsTorus k (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  set I := RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) with hI
  have hHopf : I.IsHopfIdeal k := isHopfIdeal_ker φ
  let e : (H ⧸ I) ≃ₐ[k] AddMonoidAlgebra k X :=
    Ideal.quotientKerAlgEquivOfSurjective (f := (φ : H →ₐ[k] AddMonoidAlgebra k X)) hsurj
  have he : ∀ a, e (Ideal.Quotient.mk I a) = φ a := fun a => rfl
  have : Algebra.FiniteType k (H ⧸ I) := inferInstance
  have : IsDomain (H ⧸ I) := e.toMulEquiv.isDomain
  refine ⟨⟨hHopf, smooth_of_charZero, inferInstance⟩, hHopf, eq_top_iff.2 fun x _ => ?_⟩
  have hgl : ∀ χ : X, IsGroupLikeElem k (e.symm (AddMonoidAlgebra.single χ 1)) := by
    intro χ
    obtain ⟨a, ha⟩ := hsurj (AddMonoidAlgebra.single χ 1)
    have hea : e.symm (AddMonoidAlgebra.single χ 1) = Ideal.Quotient.mk I a := by
      rw [AlgEquiv.symm_apply_eq, he, ha]
    have hinj : Function.Injective (TensorProduct.map e.toLinearMap e.toLinearMap) :=
      TensorProduct.map_injective_of_flat_flat _ _ e.injective e.injective
    rw [hea]
    refine ⟨?_, hinj ?_⟩
    · change counit (R := k) a = 1
      rw [← CoalgHomClass.counit_comp_apply φ a, ha, AddMonoidAlgebra.counit_single]
      simp
    · rw [TensorProduct.map_tmul]
      change TensorProduct.map e.toLinearMap e.toLinearMap
        (TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ
          (comul (R := k) a)) = φ a ⊗ₜ[k] φ a
      have h2 : ∀ t : H ⊗[k] H, TensorProduct.map e.toLinearMap e.toLinearMap
          (TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ t) =
          TensorProduct.map φ.toCoalgHom.toLinearMap φ.toCoalgHom.toLinearMap t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans (map_zero _).symm
        | tmul p r => rfl
        | add p r hp hr =>
          exact ((congrArg _ (map_add _ p r)).trans (map_add _ _ _)).trans
            ((congrArg₂ (· + ·) hp hr).trans (map_add _ p r).symm)
      refine (h2 _).trans ((CoalgHomClass.map_comp_comul_apply φ a).trans ?_)
      rw [ha, AddMonoidAlgebra.comul_single]
      simp
  rw [← e.symm_apply_apply x]
  induction e x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single χ c =>
    rw [← mul_one c, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hgl χ))

end Closed

/-- The matrix of coefficients of a comodule in its chosen basis. -/
def coeffMatrix (M : FDComod k H) :
    Matrix (Fin (Module.finrank k M)) (Fin (Module.finrank k M)) H :=
  Matrix.of fun i j => FDComod.coeffMap M ((Module.finBasis k M).coord i)
    (Module.finBasis k M j)

/-- The characteristic polynomial of a comodule has class functions as coefficients. -/
theorem charpoly_coeff_mem_classFunctions [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    (M : FDComod k H) (n : ℕ) : (coeffMatrix M).charpoly.coeff n ∈ classFunctions k H := by
  classical
  refine mem_classFunctions.2 fun g => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun h => ?_)
  rw [map_sub, sub_eq_zero, ← AlgHom.comp_apply]
  let b := Module.finBasis k M
  have key : ∀ f : H →ₐ[k] k, f ((coeffMatrix M).charpoly.coeff n) =
      (LinearMap.toMatrix b b (FDComod.act f.toLinearMap M)).charpoly.coeff n := fun f => by
    have hm : (coeffMatrix M).map (f : H →+* k) =
        LinearMap.toMatrix b b (FDComod.act f.toLinearMap M) := by
      ext i j
      rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
        FDComod.apply_act]
      rfl
    rw [← hm, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hpt : toConv (h.comp (pointConjugation g)) =
      toConv g * toConv h * toConv (pointInv g) := ofConv_injective <| AlgHom.ext fun f => by
    rw [ofConv_toConv, AlgHom.comp_apply, pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact apply_rightShift (pointInv g) (toConv g * toConv h).ofConv _
  have hinv : FDComod.act (pointInv g).toLinearMap M ∘ₗ FDComod.act g.toLinearMap M =
      LinearMap.id := (LinearMap.comp_eq_id_comm k M).1 (act_comp_act_pointInv M g)
  let G : (Matrix (Fin (Module.finrank k M)) (Fin (Module.finrank k M)) k)ˣ :=
    ⟨LinearMap.toMatrix b b (FDComod.act g.toLinearMap M),
      LinearMap.toMatrix b b (FDComod.act (pointInv g).toLinearMap M),
      by rw [← LinearMap.toMatrix_comp, act_comp_act_pointInv, LinearMap.toMatrix_id],
      by rw [← LinearMap.toMatrix_comp, hinv, LinearMap.toMatrix_id]⟩
  have hmul : ∀ f f' : M →ₗ[k] M, LinearMap.toMatrix b b (f ∘ₗ f') =
      LinearMap.toMatrix b b f * LinearMap.toMatrix b b f' :=
    fun f f' => LinearMap.toMatrix_comp b b b f f'
  rw [key, key, show (h.comp (pointConjugation g)).toLinearMap =
      (toConv (h.comp (pointConjugation g))).ofConv.toLinearMap from rfl, hpt,
    act_toLinearMap_mul, act_toLinearMap_mul, hmul, hmul]
  rw [Matrix.charpoly_mul_comm, ← mul_assoc]
  exact congrArg (fun N : Matrix (Fin (Module.finrank k M)) (Fin (Module.finrank k M)) k =>
    (N * LinearMap.toMatrix b b (FDComod.act h.toLinearMap M)).charpoly.coeff n) G.inv_val
    |>.trans (by rw [one_mul])

/-- A character of a diagonalisable subgroup is a root of the characteristic polynomial of some
comodule. -/
theorem exists_isRoot_charpoly {A : Type*} [CommRing A] [Bialgebra k A] [IsDomain A]
    (q : H →ₐc[k] A) (hq : Function.Surjective q)
    (hspan : Submodule.span k {g : A | IsGroupLikeElem k g} = ⊤) {γ : A}
    (hγ : IsGroupLikeElem k γ) :
    ∃ M : FDComod k H, ((coeffMatrix M).map (q : H →ₐ[k] A)).charpoly.IsRoot γ := by
  classical
  obtain ⟨a, ha⟩ := hq γ
  obtain ⟨M, haM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  refine ⟨M, ?_⟩
  let B : Module.Basis (GroupLike k A) k A := Module.Basis.mk linearIndep_groupLikeVal (by
    rw [← hspan]
    exact Submodule.span_mono fun g hg => ⟨⟨g, hg⟩, rfl⟩)
  have hB : ∀ δ, B δ = δ.val := fun δ => Module.Basis.mk_apply _ _ δ
  let c : A →ₗ[k] k := B.coord ⟨γ, hγ⟩
  let ql : H →ₗ[k] A := q.toCoalgHom.toLinearMap
  obtain ⟨u, hu⟩ : ∃ u, FDComod.act (c ∘ₗ ql) M u ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine one_ne_zero (α := k) ?_
    have hca : (c ∘ₗ ql) a = 0 := by
      refine Submodule.iSup_induction _ (motive := fun b => (c ∘ₗ ql) b = 0) haM ?_ (map_zero _)
        fun p r hp hr => by rw [map_add, hp, hr, add_zero]
      rintro ξ _ ⟨v, rfl⟩
      rw [← FDComod.apply_act, hall, map_zero]
    rw [← hca, LinearMap.comp_apply, show ql a = γ from ha,
      show γ = B ⟨γ, hγ⟩ from (hB ⟨γ, hγ⟩).symm]
    simp [c]
  set v := FDComod.act (c ∘ₗ ql) M u with hv
  have heig : ∀ ψ : A →ₗ[k] k, FDComod.act (ψ ∘ₗ ql) M v = ψ γ • v := by
    intro ψ
    have hconv : LinearMap.mul' k k ∘ₗ TensorProduct.map (ψ ∘ₗ ql) (c ∘ₗ ql) ∘ₗ comul =
        ψ γ • (c ∘ₗ ql) := by
      refine LinearMap.ext fun x => ?_
      have hmap : TensorProduct.map (ψ ∘ₗ ql) (c ∘ₗ ql) (comul (R := k) x) =
          TensorProduct.map ψ c (comul (R := k) (q x)) := by
        rw [← CoalgHomClass.map_comp_comul_apply q x, ← LinearMap.comp_apply (TensorProduct.map ψ c),
          ← TensorProduct.map_comp]
        rfl
      simp only [LinearMap.comp_apply, hmap, LinearMap.smul_apply, smul_eq_mul]
      have hA : LinearMap.mul' k k ∘ₗ TensorProduct.map ψ c ∘ₗ comul = ψ γ • c := B.ext fun δ => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, hB,
          δ.2.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul, ← hB]
        by_cases hδ : δ = ⟨γ, hγ⟩
        · subst hδ
          rw [hB ⟨γ, hγ⟩]
        · simp [c, hδ]
      exact LinearMap.congr_fun hA (q x)
    rw [hv, ← LinearMap.comp_apply, FDComod.act_comp_act, hconv, FDComod.act, FDComod.act,
      LinearMap.lTensor_smul]
    simp
  let b := Module.finBasis k M
  let w : Fin (Module.finrank k M) → A := fun i => algebraMap k A (b.repr v i)
  have hw : w ≠ 0 := fun h => hu <| b.repr.injective <| Finsupp.ext fun i => by
    have h' : algebraMap k A (b.repr v i) = 0 := congrFun h i
    rw [map_zero, Finsupp.zero_apply]
    exact (map_eq_zero_iff (algebraMap k A) (algebraMap k A).injective).1 h'
  have hcw : (coeffMatrix M).map (q : H →ₐ[k] A) *ᵥ w = γ • w := by
    funext i
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    have hrow : (coeffMatrix M).map (q : H →ₐ[k] A) i ⬝ᵥ w =
        ql (FDComod.coeffMap M (b.coord i) v) := by
      conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, Algebra.smul_def, mul_comm]
      rfl
    rw [map_sub, Matrix.mulVec, hrow, ← LinearMap.comp_apply, ← FDComod.apply_act, heig,
      map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm γ]
    change ψ γ * b.repr v i - ψ (algebraMap k A (b.repr v i) * γ) = 0
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, sub_self]
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, hcw, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]

/-- A torus in a larger one is equal to it if class functions restrict injectively to it. -/
theorem ker_le_of_isTorus [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] {X : Type w}
    [AddCommGroup X] [IsDomain (AddMonoidAlgebra k X)] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (hinj : ∀ f ∈ classFunctions k H, φ f = 0 → f = 0) {J : Ideal H}
    (hJ : IsOppositeBorelPair.IsTorus k J)
    (hle : J ≤ RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) :
    RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤ J := by
  classical
  obtain ⟨⟨_, hsm, hconn⟩, hHopf, hspan⟩ := hJ
  have : IsReduced H := isReduced_of_charZero (k := k)
  have : IsDomain (H ⧸ J) := isDomain_of_span_groupLike hspan
  let q : H →ₐc[k] (H ⧸ J) := Bialgebra.Quotient.mkBialgHom J
  have hq : ∀ a, q a = Ideal.Quotient.mk J a := fun a => rfl
  let p : (H ⧸ J) →ₐ[k] AddMonoidAlgebra k X :=
    Ideal.Quotient.liftₐ J (φ : H →ₐ[k] AddMonoidAlgebra k X) fun a ha => hle ha
  have hp : ∀ a, p (q a) = φ a := fun a => rfl
  let R : Subalgebra k (H ⧸ J) := (classFunctions k H).map (q : H →ₐ[k] H ⧸ J)
  have hint : Algebra.IsIntegral R (H ⧸ J) := ⟨fun x => by
    have hx : x ∈ Submodule.span k {g : H ⧸ J | IsGroupLikeElem k g} :=
      hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem γ hγ =>
      obtain ⟨M, hM⟩ := exists_isRoot_charpoly q
        (fun y => (Ideal.Quotient.mk_surjective y).imp fun a ha => ha) hspan hγ
      have hcoef : ∀ n, ((coeffMatrix M).map (q : H →ₐ[k] H ⧸ J)).charpoly.coeff n ∈
          Set.range (algebraMap R (H ⧸ J)) := fun n => by
        refine ⟨⟨q ((coeffMatrix M).charpoly.coeff n),
          (coeffMatrix M).charpoly.coeff n, charpoly_coeff_mem_classFunctions M n, rfl⟩, ?_⟩
        rw [show (coeffMatrix M).map (q : H →ₐ[k] H ⧸ J) =
          (coeffMatrix M).map ((q : H →ₐ[k] H ⧸ J) : H →+* H ⧸ J) from rfl,
          Matrix.charpoly_map, Polynomial.coeff_map]
        rfl
      obtain ⟨P, hPmap, -, hPmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic
        (f := algebraMap R (H ⧸ J)) (p := ((coeffMatrix M).map (q : H →ₐ[k] H ⧸ J)).charpoly)
        ((Polynomial.lifts_iff_coeff_lifts _).2 hcoef) (Matrix.charpoly_monic _)
      refine ⟨P, hPmonic, ?_⟩
      rw [← Polynomial.eval_map, hPmap]
      exact hM
    | zero => exact isIntegral_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c⟩
  intro a ha
  by_contra haJ
  have hqa : q a ≠ 0 := fun h => haJ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨P, hP0, hPa⟩ := (hint.isIntegral (q a)).isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hqa)
  refine hP0 ?_
  obtain ⟨f, hf, hfq⟩ := (P.coeff 0).2
  have hzero : p ((P.coeff 0 : R) : H ⧸ J) = 0 := by
    have h := congrArg p hPa
    rw [map_zero, ← Polynomial.divX_mul_X_add P, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, map_add, map_mul, hp a, show φ a = 0 from ha, mul_zero, zero_add] at h
    exact h
  have hf0 : f = 0 := hinj f hf (by
    have h := hzero
    rw [← hfq] at h
    exact h)
  refine Subtype.ext ?_
  rw [← hfq, hf0, map_zero]
  rfl

/-- A torus of top weights is maximal: Zhu's Lemma 5.3.17. -/
theorem minimal_isTorus_ker [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] {X : Type w}
    [AddCommGroup X] [IsDomain (AddMonoidAlgebra k X)] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (hsurj : Function.Surjective φ) (hinj : ∀ f ∈ classFunctions k H, φ f = 0 → f = 0) :
    Minimal (IsOppositeBorelPair.IsTorus k)
      (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) :=
  ⟨isTorus_ker φ hsurj, fun _ hJ hle => ker_le_of_isTorus φ hinj hJ hle⟩

end SatakeCategory
