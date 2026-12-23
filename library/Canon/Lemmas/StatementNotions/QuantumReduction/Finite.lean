/-
The quantised character variety is finite over the functions on the character variety.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Descent
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Generation
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType
import Canon.Lemmas.StatementNotions.QuantumReduction.Conjugation
import Canon.Lemmas.StatementNotions.QuantumReduction.InvariantClass
import Canon.Lemmas.StatementNotions.SmallHopf.FrobeniusCentral

/-!
# The quantised character variety is a finite module

The quotient `A / I` of the moduli algebra is a finite module over the functions on the
representations of the closed surface, which are noetherian.  So the invariants are contained in a
submodule that finitely many of them generate, and averaging the coefficients over the group
expresses an invariant by these with invariant coefficients.

* `StatementNotions.QuantumReduction.moduleFinite_quantumCharacterVariety`.
-/

noncomputable section

open Coalgebra TensorProduct QuantumGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety ShortProofs.GoodLocus

namespace StatementNotions.QuantumReduction

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- A function moved by an element of the quantum group, on representations. -/
theorem mk_adjointFunction (f : FramedRing (ClassicalFunctions G) g)
    (u : RestrictedUq G.latticeDatum ℂ q) :
    RepRing.mk (ClassicalFunctions G) g ((adjointFunction G q g f).ofConv u) =
      (repComodule _ g).reynolds (evalAt G (G.quantumFrobenius q u)) (RepRing.mk _ g f) := by
  have h (t : FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G) :
      RepRing.mk (ClassicalFunctions G) g ((evaluateConjugator G q g t).ofConv u) =
        TensorProduct.rid ℂ _ ((evalAt G (G.quantumFrobenius q u)).lTensor _
          (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing (ClassicalFunctions G) g))
            (HopfAlgebra.antipodeAlgHom ℂ (ClassicalFunctions G))
            (Algebra.TensorProduct.map (RepRing.mk (ClassicalFunctions G) g)
              (AlgHom.id ℂ (ClassicalFunctions G)) t))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hs, ht]
    | tmul x y =>
      rw [evaluateConjugator_tmul, map_smul]
      rfl
  exact (h _).trans (congrArg (fun t => TensorProduct.rid ℂ _
    ((evalAt G (G.quantumFrobenius q u)).lTensor _ (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (HopfAlgebra.antipodeAlgHom ℂ (ClassicalFunctions G)) t))) (map_mk_framedConjugation f))

/-- Modulo a left ideal a factor with invariant class may be left alone. -/
theorem act_mul_sub_mul_mem {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A]
    [Algebra k A] {act : Bialgebra.ModuleAlgebra k H A} {J : Ideal A} {b : A}
    (hb : ∀ h, act.act h b - counit (R := k) h • b ∈ J) (a : A) (h : H) :
    act.act h (a * b) - act.act h a * b ∈ J := by
  let r := ℛ k h
  have hmul : act.act h (a * b) =
      ∑ i ∈ r.index, act.act (r.left i) a * act.act (r.right i) b := by
    rw [act.act_mul, ← r.eq]
    simp [TensorProduct.sum_tmul]
  have hε : act.act h a * b = ∑ i ∈ r.index,
      act.act (r.left i) a * counit (R := k) (r.right i) • b := by
    have hr : ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = h := by
      have h := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) r))
      simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using h
    conv_lhs => rw [← hr]
    simp [Finset.sum_mul]
  rw [hmul, hε, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [← mul_sub]
  exact Ideal.mul_mem_left _ _ (hb _)

variable (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
  (hZ : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g))

/-- The functions on representations act on `A / I` through the quantum Frobenius. -/
def repAction : RepRing (ClassicalFunctions G) g →ₐ[ℂ]
    Module.End ℂ (moduliAlgebra D g ⧸ momentIdeal D g) :=
  Ideal.Quotient.liftₐ (relationIdeal (ClassicalFunctions G) g)
    ((Algebra.lsmul ℂ ℂ (moduliAlgebra D g ⧸ momentIdeal D g)).comp Fr) fun f hf =>
      LinearMap.ext fun m => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        have h : a * Fr f = Fr f * a := Subalgebra.mem_center_iff.1 (hZ ⟨f, rfl⟩) a
        change Submodule.Quotient.mk (Fr f * a) = 0
        rw [Submodule.Quotient.mk_eq_zero, ← h]
        exact Ideal.mul_mem_left _ a (IsFrobeniusMap.map_relationIdeal_le_of_bicharacter hFr hD hf)

/-- `A / I` is finite over the functions on representations. -/
theorem moduleFinite_quotient (hq : G.IsFrobeniusOrder q) :
    letI := Module.compHom (moduliAlgebra D g ⧸ momentIdeal D g) (repAction hD hFr hZ).toRingHom
    Module.Finite (RepRing (ClassicalFunctions G) g) (moduliAlgebra D g ⧸ momentIdeal D g) := by
  classical
  let _ := Module.compHom (moduliAlgebra D g ⧸ momentIdeal D g) (repAction hD hFr hZ).toRingHom
  obtain ⟨s, hs⟩ := (moduleFinite_frobeniusRange hq hD hFr).fg_top
  refine ⟨⟨s.image (momentIdeal D g).mkQ, Submodule.eq_top_iff'.2 fun m => ?_⟩⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [Finset.coe_image]
  induction (hs ▸ Submodule.mem_top : a ∈ Submodule.span Fr.range (s : Set _)) using
    Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha =>
    obtain ⟨_, f, rfl⟩ := r
    exact Submodule.smul_mem _ (RepRing.mk _ g f) ha

/-- **An invariant combination of invariants** does not change when its coefficients are averaged
over the group. -/
theorem sum_repAction_reynolds (hq : G.IsFrobeniusOrder q) {μ : ClassicalFunctions G →ₗ[ℂ] ℂ}
    (hμ : μ 1 = 1) {ι' : Type*} {t : Finset ι'} {m : ι' → moduliAlgebra D g ⧸ momentIdeal D g}
    (ht : ∀ i ∈ t, m i ∈ invariantsModulo D g)
    {c : ι' → RepRing (ClassicalFunctions G) g}
    (hc : ∑ i ∈ t, repAction hD hFr hZ (c i) (m i) ∈
      invariantsModulo D g) :
    ∑ i ∈ t, repAction hD hFr hZ ((repComodule _ g).reynolds μ (c i)) (m i) =
      ∑ i ∈ t, repAction hD hFr hZ (c i) (m i) := by
  choose a ham using fun i => Submodule.Quotient.mk_surjective _ (m i)
  have ha (i) (hi : i ∈ t) := mk_mem_invariantsModulo_iff.1 ((ham i).symm ▸ ht i hi)
  obtain ⟨a₀, hx⟩ := Submodule.Quotient.mk_surjective _ (∑ i ∈ t, repAction hD hFr hZ (c i) (m i))
  have ha₀ := mk_mem_invariantsModulo_iff.1 (hx.symm ▸ hc)
  have hmk : Function.Surjective (RepRing.mk (ClassicalFunctions G) g) :=
    Ideal.Quotient.mk_surjective
  choose f hf using fun i => hmk (c i)
  have hs (r : FramedRing (ClassicalFunctions G) g) {i} (hi : i ∈ t) :
      repAction hD hFr hZ (RepRing.mk _ g r) (m i) = Submodule.Quotient.mk (Fr r * a i) :=
    congrArg (Fr r • ·) (ham i).symm
  have hu (u : RestrictedUq G.latticeDatum ℂ q) :
      ∑ i ∈ t, repAction hD hFr hZ
          ((repComodule _ g).reynolds (evalAt G (G.quantumFrobenius q u)) (c i)) (m i) =
        counit (R := ℂ) u • ∑ i ∈ t, repAction hD hFr hZ (c i) (m i) := by
    have h₁ : a₀ - ∑ i ∈ t, Fr (f i) * a i ∈ momentIdeal D g := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hx, sub_eq_zero,
        ← Submodule.mkQ_apply, map_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [← hf i, hs _ hi, Submodule.mkQ_apply]
    have h₂ := act_mem_momentIdeal u h₁
    rw [map_sub, map_sum, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      sub_eq_zero, (Submodule.Quotient.eq _).2 (ha₀ u), Submodule.Quotient.mk_smul, hx] at h₂
    rw [h₂, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hf i, ← mk_adjointFunction, hs _ hi, ← act_map_eq hFr]
    exact ((Submodule.Quotient.eq _).2 (act_mul_sub_mul_mem (ha i hi) (Fr (f i)) u)).symm
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  rw [map_sub, sub_eq_zero, map_sum]
  refine sum_reynolds_eq hq hμ t
    (fun i => l ∘ₗ LinearMap.applyₗ (m i) ∘ₗ (repAction hD hFr hZ).toLinearMap) c _ fun u => ?_
  rw [← smul_eq_mul, ← map_smul, ← hu, map_sum]
  rfl

/-- **The quantised character variety is a finite module** over the functions on the character
variety. -/
theorem moduleFinite_quantumCharacterVariety (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}
    (hc : ∀ z a, FrS.toRingHom z * a = a * FrS.toRingHom z)
    (hFrS : IsReducedFrobeniusMap D g FrS) :
    letI := FrS.toRingHom.toAlgebra' hc
    Module.Finite (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g) := by
  obtain ⟨Fr, hFr, hS⟩ := hFrS
  have hZ := SmallHopf.range_le_center hD hFr
  let _ := Module.compHom (moduliAlgebra D g ⧸ momentIdeal D g) (repAction hD hFr hZ).toRingHom
  have := moduleFinite_quotient hD hFr hZ hq
  have := finiteType_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) g) := finiteType_repRing
  have := Algebra.FiniteType.isNoetherianRing ℂ (RepRing (ClassicalFunctions G) g)
  let N : Set (moduliAlgebra D g ⧸ momentIdeal D g) :=
    invariantsModulo D g
  obtain ⟨t, htN, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := RepRing (ClassicalFunctions G) g) N).1 (IsNoetherian.noetherian _)
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  have hmul (z : CoordinateRing (ClassicalFunctions G) g) (y : quantumCharacterVariety D g) :
      repAction hD hFr hZ z.1 y.1 = (FrS z * y).1 := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk _ g f = z := Ideal.Quotient.mk_surjective z
    exact (congrArg (quantumCharacterVariety.mulRight y) (hS f hz)).symm
  let _ := FrS.toRingHom.toAlgebra' hc
  let y (m : t) : quantumCharacterVariety D g := ⟨m, htN m.2⟩
  refine ⟨Submodule.fg_def.2
    ⟨Set.range y, Set.finite_range y, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  obtain ⟨c, -, hcx⟩ := Submodule.mem_span_finset.1 (ht ▸ Submodule.subset_span x.2 :
    x.1 ∈ Submodule.span (RepRing (ClassicalFunctions G) g) (t : Set _))
  let z (m : t) : CoordinateRing (ClassicalFunctions G) g := ⟨(repComodule _ g).reynolds μ (c m),
    mem_invariants_iff.1 ((repComodule _ g).reynolds_mem_invariants hμ _)⟩
  have hx : ∑ m ∈ t.attach, FrS (z m) * y m = x := by
    let val : quantumCharacterVariety D g →+ moduliAlgebra D g ⧸ momentIdeal D g :=
      { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine Subtype.ext ((map_sum val _ _).trans (Eq.trans ?_ ((sum_repAction_reynolds hD hFr hZ hq
      hμ.map_one (fun m hm => htN hm) (c := c) (hcx ▸ x.2)).trans hcx)))
    exact (Finset.sum_congr rfl fun m _ => (hmul (z m) (y m)).symm).trans (Finset.sum_attach t
      fun m => repAction hD hFr hZ ((repComodule _ g).reynolds μ (c m)) m)
  rw [← hx]
  exact sum_mem fun m _ => Submodule.smul_mem _ (z m) (Submodule.subset_span ⟨m, rfl⟩)

end StatementNotions.QuantumReduction

end
