/-
A group all whose representations are semisimple is reductive.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.UnipotentRadical
import Canon.Lemmas.LinearAlgebra.UnipotentMonoid
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# Linearly reductive groups are reductive

Suppose every finite-dimensional comodule over the Hopf algebra `H` is semisimple, where the ground
field has characteristic zero and is algebraically closed, and put `G = Spec H`. A normal subgroup
whose points are unipotent fixes, by Kolchin's theorem, a vector in every non-zero
subrepresentation; its fixed vectors form a subrepresentation, so it acts trivially everywhere,
and is trivial. This is the
criterion that Zhu cites for the reductivity of the Tannakian group in Lemma 5.3.1.

## Main results

* `SatakeCategory.isReductive_of_isActSemisimple`: linearly reductive implies reductive.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra WithConv CategoryTheory HopfAlgebra

universe u v

namespace SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- A unipotent point acts unipotently on every comodule. -/
theorem isNilpotent_act_sub_one_of_isUnipotentPoint (g : H →ₐ[k] k) (hg : IsUnipotentPoint k g)
    (M : FDComod k H) : IsNilpotent (FDComod.act g.toLinearMap M - 1) := by
  classical
  have hreg : (rightTranslation k g).toLinearMap = FDComod.regAct g.toLinearMap :=
    LinearMap.ext fun _ => rfl
  let b := Module.finBasis k M
  choose n hn using fun p : Fin (Module.finrank k M) × Fin (Module.finrank k M) =>
    hg (FDComod.coeffMap M (b.coord p.1) (b p.2))
  rw [hreg] at hn
  obtain ⟨N, hN⟩ : ∃ N, ∀ p, n p ≤ N :=
    ⟨Finset.univ.sup n, fun p => Finset.le_sup (Finset.mem_univ p)⟩
  have hint : ∀ (ξ : M →ₗ[k] k) (j : ℕ) v,
      ((FDComod.regAct g.toLinearMap - 1) ^ j) (FDComod.coeffMap M ξ v) =
        FDComod.coeffMap M ξ (((FDComod.act g.toLinearMap M - 1) ^ j) v) := fun ξ j => by
    induction j with
    | zero => intro v; simp
    | succ j ihj =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ihj]
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, FDComod.coeffMap_act]
  refine ⟨N, b.ext fun j => ?_⟩
  rw [LinearMap.zero_apply, ← b.forall_coord_eq_zero_iff]
  intro i
  have h := hn (i, j)
  have h' : ((FDComod.regAct g.toLinearMap - 1) ^ N) (FDComod.coeffMap M (b.coord i) (b j)) =
      0 := by
    rw [← Nat.sub_add_cancel (hN (i, j)), pow_add, Module.End.mul_apply, h, map_zero]
  rw [← FDComod.counit_coeffMap M (b.coord i), ← hint, h', map_zero]

/-- The action of the points on a comodule, as a monoid homomorphism. -/
def pointAct (M : FDComod k H) : WithConv (H →ₐ[k] k) →* Module.End k M where
  toFun g := FDComod.act g.ofConv.toLinearMap M
  map_one' := by
    change M.toRightComodule.convAction (toConv (1 : WithConv (H →ₐ[k] k)).ofConv.toLinearMap) = 1
    rw [← map_one (M.toRightComodule.convAction)]
    rfl
  map_mul' g h := by
    change M.toRightComodule.convAction (toConv (g * h).ofConv.toLinearMap) =
      M.toRightComodule.convAction (toConv g.ofConv.toLinearMap) *
        M.toRightComodule.convAction (toConv h.ofConv.toLinearMap)
    rw [← map_mul, AlgHom.toLinearMap_convMul]

/-- Base change of points, as a monoid homomorphism. -/
def baseChangePoints (K : Type*) [Field K] [Algebra k K] :
    WithConv (H →ₐ[k] k) →* WithConv (K ⊗[k] H →ₐ[K] K) where
  toFun g := toConv (HopfPoint.baseChangePoint k K ((Algebra.ofId k K).comp g.ofConv))
  map_one' := ofConv_injective <| HopfPoint.baseChange_algHom_ext fun a => by
    rw [ofConv_toConv, HopfPoint.baseChangePoint_one_tmul]
    exact (HopfPoint.counit_one_tmul a).symm
  map_mul' g h := ofConv_injective <| HopfPoint.baseChange_algHom_ext fun a => by
    rw [ofConv_toConv, HopfPoint.baseChangePoint_one_tmul, AlgHom.comp_apply,
      AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [HopfPoint.baseChangePoint_one_tmul]
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]

/-- Points that vanish on a Hopf ideal are closed under products. -/
theorem mul_apply_eq_zero {K : Type*} [Field K] {B : Type*} [CommRing B] [HopfAlgebra K B]
    {J : Ideal B} (hJ : J.IsHopfIdeal K) {x y : WithConv (B →ₐ[K] K)}
    (hx : ∀ b ∈ J, x.ofConv b = 0) (hy : ∀ b ∈ J, y.ofConv b = 0) {b : B} (hb : b ∈ J) :
    (x * y).ofConv b = 0 := by
  let J' : Submodule K B := J.restrictScalars K
  let x' := J'.liftQ x.ofConv.toLinearMap hx
  let y' := J'.liftQ y.ofConv.toLinearMap hy
  have h : ∀ t : B ⊗[K] B, LinearMap.mul' K K
      (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap t) =
      LinearMap.mul' K K (TensorProduct.map x' y' (TensorProduct.map J'.mkQ J'.mkQ t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp [x', y']
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have hm : (x * y).ofConv b = LinearMap.mul' K K
      (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap (comul (R := K) b)) := by
    rw [AlgHom.convMul_apply]
    induction comul (R := K) b using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [hm, h, hJ.map_mkQ_comul_eq_zero hb, map_zero, map_zero]

/-- A linearly reductive affine algebraic group in characteristic zero is reductive. -/
theorem isReductive_of_isActSemisimple [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M) : IsReductive k H := by
  let K := AlgebraicClosure k
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hred : IsReduced H := isReduced_of_charZero (k := k)
  refine ⟨smooth_of_charZero, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit K _
        smooth := HopfPoint.smooth_quotient_ker_counit K _
        connected := HopfPoint.connectedSpace_quotient_ker_counit K _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · intro h hh b
    refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J ⟨hJ, hu⟩
  have := hJ.smooth
  have : Algebra.FiniteType K (K ⊗[k] H) := Algebra.FiniteType.baseChange _
  let bc := baseChangePoints (k := k) (H := H) K
  let S : Submonoid (WithConv (H →ₐ[k] k)) :=
    { carrier := {g | ∀ b ∈ J, (bc g).ofConv b = 0}
      one_mem' := fun b hb => by
        rw [map_one]
        exact hJ.isHopfIdeal.counit_eq_zero hb
      mul_mem' := fun hg hh b hb => by
        rw [map_mul]
        exact mul_apply_eq_zero hJ.isHopfIdeal hg hh hb }
  have hunip : ∀ g ∈ S, IsUnipotentPoint k g.ofConv := by
    intro g hg h
    obtain ⟨n, hn⟩ := hu _ hg (1 ⊗ₜ[k] h)
    refine ⟨n, ?_⟩
    have htr : ∀ x : H, rightTranslation K (bc g).ofConv (1 ⊗ₜ[k] x) =
        1 ⊗ₜ[k] rightTranslation k g.ofConv x := by
      intro x
      simp only [rightTranslation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def]
      induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp [bc, baseChangePoints, HopfPoint.baseChangePoint_one_tmul, TensorProduct.smul_tmul']
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    have hpow : ∀ (n : ℕ) (x : H),
        (((rightTranslation K (bc g).ofConv).toLinearMap - 1) ^ n) (1 ⊗ₜ[k] x) =
          1 ⊗ₜ[k] (((rightTranslation k g.ofConv).toLinearMap - 1) ^ n) x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        simp [LinearMap.sub_apply, htr, TensorProduct.tmul_sub]
    rw [hpow] at hn
    exact Algebra.TensorProduct.includeRight_injective (A := K) (algebraMap k K).injective
      (hn.trans (map_zero _).symm)
  have hconj : ∀ (g : (WithConv (H →ₐ[k] k))ˣ), ∀ s ∈ S,
      (g⁻¹ : (WithConv (H →ₐ[k] k))ˣ).val * s * g.val ∈ S := by
    intro g s hs b hb
    let s' : (WithConv (H →ₐ[k] k))ˣ :=
      ⟨s, s⁻¹, mul_inv_cancel _, inv_mul_cancel _⟩
    let up : WithConv (K ⊗[k] H →ₐ[K] K) →* WithConv (K ⊗[k] H →ₐ[K] ULift.{max u v} K) :=
      { toFun := fun f => toConv (ULift.algEquiv.symm.toAlgHom.comp f.ofConv)
        map_one' := ofConv_injective (AlgHom.ext fun a => rfl)
        map_mul' := fun f f' => by
          simp only [AlgHom.comp_convMul_distrib] }
    have h := hJ.normal (ULift.{max u v} K) (Units.map (up.comp bc) g⁻¹)
      (Units.map (up.comp bc) s') (fun c hc => congrArg ULift.up (hs c hc)) b hb
    rw [← map_inv, inv_inv, ← map_mul, ← map_mul] at h
    exact congrArg ULift.down h
  have htriv : ∀ (M : FDComod k H), ∀ s ∈ S, pointAct M s = 1 := by
    intro M
    let W : Submodule k M :=
      ⨅ s ∈ S, LinearMap.ker (pointAct M s - 1)
    have hW : ∀ v, v ∈ W ↔ ∀ s ∈ S, pointAct M s v = v := fun v => by
      simp [W, sub_eq_zero]
    have hWst : ∀ ψ : H →ₗ[k] k, ∀ w ∈ W, FDComod.act ψ M w ∈ W := by
      intro ψ w hw
      refine (hW _).2 fun s hs => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
        fun ξ => ?_)
      let η : M →ₗ[k] k := ξ ∘ₗ (pointAct M s - 1)
      change η (FDComod.act ψ M w) = 0
      rw [FDComod.apply_act]
      suffices h0 : FDComod.coeffMap M η w = 0 by rw [h0, map_zero]
      refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_
      rw [← AlgHom.toLinearMap_apply g, ← FDComod.apply_act]
      let g' : (WithConv (H →ₐ[k] k))ˣ :=
        ⟨toConv g, (toConv g)⁻¹, mul_inv_cancel _, inv_mul_cancel _⟩
      have hfix := (hW w).1 hw _ (hconj g' s hs)
      have heq : pointAct M s (pointAct M g'.val w) = pointAct M g'.val w := by
        conv_rhs => rw [← hfix]
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
          ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
      change ξ (pointAct M s (pointAct M g'.val w) - pointAct M g'.val w) = 0
      rw [heq, sub_self, map_zero]
    obtain ⟨W', hW', hW'st⟩ := hss M W hWst
    by_cases hbot : W' = ⊥
    · intro s hs
      refine LinearMap.ext fun v => (hW v).1 ?_ s hs
      have h := hW'.sup_eq_top
      rw [hbot, sup_bot_eq] at h
      rw [h]
      exact Submodule.mem_top
    · obtain ⟨v, hv, hv0, hfix⟩ :=
        Module.End.exists_ne_zero_forall_eq_self_of_isNilpotent (S.map (pointAct M))
          (by
            rintro _ ⟨s, hs, rfl⟩
            exact isNilpotent_act_sub_one_of_isUnipotentPoint _ (hunip s hs) M)
          W' hbot (by
            rintro _ ⟨s, hs, rfl⟩ w hw
            exact hW'st _ w hw)
      exact absurd (Submodule.disjoint_def.1 hW'.disjoint v
        ((hW v).2 fun s hs => hfix _ ⟨s, hs, rfl⟩) hv) hv0
  refine HopfPoint.ker_counit_le_of_forall_eq_counit hJ.isHopfIdeal fun x hx => ?_
  let g : WithConv (H →ₐ[k] k) :=
    toConv ((e.symm.toAlgHom.comp (x.restrictScalars k)).comp Algebra.TensorProduct.includeRight)
  have hgx : (bc g).ofConv = x := HopfPoint.baseChange_algHom_ext fun a => by
    change HopfPoint.baseChangePoint k K _ (1 ⊗ₜ[k] a) = _
    rw [HopfPoint.baseChangePoint_one_tmul]
    exact e.apply_symm_apply _
  have hgS : g ∈ S := fun b hb => by rw [hgx]; exact hx b hb
  have hg1 : g = 1 := ofConv_injective <| AlgHom.ext fun a => by
    obtain ⟨M, ha⟩ := FDComod.exists_mem_coeffSpan (k := k) a
    refine Submodule.iSup_induction _ (motive := fun b => g.ofConv b = (1 : WithConv (H →ₐ[k] k)).ofConv b)
      ha ?_ (by simp) fun p q hp hq => by rw [map_add, map_add, hp, hq]
    rintro ξ _ ⟨v, rfl⟩
    refine Eq.trans ?_ (FDComod.counit_coeffMap M ξ v).symm
    rw [← AlgHom.toLinearMap_apply, ← FDComod.apply_act]
    exact congrArg ξ (LinearMap.congr_fun (htriv M g hgS) v)
  rw [← hgx, hg1, map_one]
  rfl

end SatakeCategory
