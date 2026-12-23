import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
import Canon.Other.Proofs.Lemmas.Category.HomTrace
import Canon.Other.Proofs.Lemmas.Category.Strand
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Mathlib.LinearAlgebra.Projection

/-!
# Formal codegrees divide the dimension

For a character `χ` of the Grothendieck ring of a ribbon fusion category whose formal codegree
`∑ χ(s) χ(s*)` is nonzero, the quotient of the dimension of the category by the formal codegree is
an algebraic integer.

The Grothendieck ring acts on the families `s i ⊗ t ⟶ s i` by closing strands. The idempotent of
`χ` in this action has, weighted by the dimensions of the `t`, the trace `dim C / f`, and the
traces of idempotents are natural numbers.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

section Loop

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C]

/-- A loop of `W` through a morphism `Y ⊗ t ⟶ Y`, attached to `Y` by `u` and `v`. -/
noncomputable def loopMap {W Y Y' : C} (u : W ⊗ Y ⟶ Y') (v : Y' ⟶ W ⊗ Y) (t : C) :
    (Y' ⊗ t ⟶ Y') →ₗ[k] (Y ⊗ t ⟶ Y) where
  toFun h := leftPartialTrace W ((α_ W Y t).inv ≫ u ▷ t ≫ h ≫ v)
  map_add' f g := by simp [leftPartialTrace_add]
  map_smul' c f := by simp [leftPartialTrace_smul]

/-- The value of `loopMap` at a morphism. -/
lemma loopMap_apply {W Y Y' : C} (u : W ⊗ Y ⟶ Y') (v : Y' ⟶ W ⊗ Y) (t : C) (h : Y' ⊗ t ⟶ Y') :
    loopMap (k := k) u v t h = leftPartialTrace W ((α_ W Y t).inv ≫ u ▷ t ≫ h ≫ v) := rfl

/-- Loop maps commute with precomposition in the second tensor factor. -/
lemma loopMap_naturality {W Y Y' : C} (u : W ⊗ Y ⟶ Y') (v : Y' ⟶ W ⊗ Y) {t t' : C} (m : t' ⟶ t)
    (h : Y' ⊗ t ⟶ Y') :
    loopMap (k := k) u v t' (Y' ◁ m ≫ h) = Y ◁ m ≫ loopMap (k := k) u v t h := by
  rw [loopMap_apply, loopMap_apply]
  have h1 := leftPartialTrace_naturality (W := W) (Y ◁ m)
    ((α_ W Y t).inv ≫ u ▷ t ≫ h ≫ v) (𝟙 Y)
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
  rw [← h1]
  congr 1
  rw [Category.assoc, ← whisker_exchange_assoc]
  simp

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)] [HasScalarEnd_o k (𝟙_ C)] {ι : Type*} [Fintype ι]
  {s : ι → C}

/-- If no nonzero morphism leads from the dual of `W` to the unit, the traces of the loops of `W`,
weighted by the dimensions, add up to zero. -/
theorem sum_qdim_mul_trace_loopMap (h : IsSplittingFamily k s) {W Y : C}
    (hW : ∀ f : (Wᘁ : C) ⟶ 𝟙_ C, f = 0) (u : W ⊗ Y ⟶ Y) (v : Y ⟶ W ⊗ Y) :
    ∑ i, qdim k (s i) * LinearMap.trace k (Y ⊗ s i ⟶ Y) (loopMap u v (s i)) = 0 := by
  let P : ExactPairing (Yᘁ : C) Y := exactPairingDualSelf Y
  let e : ∀ t : C, (Y ⊗ t ⟶ Y) ≃ₗ[k] (t ⟶ Yᘁ ⊗ Y) := fun t =>
    @HomFinrank.tensorLeftLinearEquiv k _ C _ _ _ _ _ _ t (Yᘁ : C) Y Y P
  let h₀ : Y ⊗ ((Yᘁ : C) ⊗ Y) ⟶ Y := (e _).symm (𝟙 _)
  let g : (Yᘁ : C) ⊗ Y ⟶ (Yᘁ : C) ⊗ Y := e _ (loopMap (k := k) u v _ h₀)
  have hnat : ∀ (t U : C) (m : t ⟶ U) (f : U ⟶ Yᘁ ⊗ Y),
      (e t).symm (m ≫ f) = Y ◁ m ≫ (e U).symm f := fun t U m f =>
    @tensorLeftHomEquiv_symm_naturality C _ _ t U (Yᘁ : C) Y Y P m f
  have hconj : ∀ t : C, (e t).conj (loopMap u v t) = Linear.rightComp k t g := fun t =>
    LinearMap.ext fun f => by
      rw [LinearEquiv.conj_apply_apply]
      apply (e t).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      calc loopMap u v t ((e t).symm f) = loopMap u v t (Y ◁ f ≫ h₀) := by
            conv_lhs => rw [← Category.comp_id f, hnat]
        _ = Y ◁ f ≫ loopMap u v _ h₀ := loopMap_naturality u v f h₀
        _ = (e t).symm (f ≫ g) := by rw [hnat, LinearEquiv.symm_apply_apply]
  have hsum : ∑ i, qdim k (s i) * LinearMap.trace k (Y ⊗ s i ⟶ Y) (loopMap u v (s i)) =
      endScalar k (catTrace g) := by
    rw [← h.sum_qdim_mul_trace_rightComp g]
    exact Finset.sum_congr rfl fun i _ => by rw [← hconj, LinearMap.trace_conj']
  have hptr : rightPartialTrace Y g = 0 := by
    let c : (Wᘁ : C) ⊗ Y ⟶ 𝟙_ C ⊗ Y :=
      Wᘁ ◁ v ≫ (α_ _ _ _).inv ≫ ε_ W Wᘁ ▷ Y
    obtain ⟨M, hM⟩ : ∃ M : (Yᘁ : C) ⟶ (Yᘁ : C) ⊗ (Wᘁ : C),
        g = M ▷ Y ≫ ((α_ (Yᘁ : C) Wᘁ Y).hom ≫ (Yᘁ : C) ◁ c ≫ (α_ (Yᘁ : C) (𝟙_ C) Y).inv) ≫
          (ρ_ (Yᘁ : C)).hom ▷ Y := by
      refine ⟨𝟙 _ ⊗≫ η_ (Yᘁ : C) Y ▷ (Yᘁ : C) ⊗≫
        (Yᘁ : C) ◁ (pivotalCoevaluation W ▷ (Y ⊗ (Yᘁ : C)) ⊗≫
          (Wᘁ : C) ◁ (u ▷ (Yᘁ : C) ⊗≫ ε_ (Yᘁ : C) Y)) ⊗≫ 𝟙 _, ?_⟩
      simp only [g, h₀, e, c, loopMap_apply, leftPartialTrace_eq, HomFinrank.tensorLeftLinearEquiv,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk,
        tensorLeftHomEquiv, Equiv.toFun_as_coe, Equiv.coe_fn_mk, Equiv.invFun_as_coe,
        Equiv.coe_fn_symm_mk]
      monoidal
    have hc : rightPartialTrace Y c = 0 := hW _
    rw [hM, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft, hc]
    simp
  rw [hsum, catTrace_tensor_eq, hptr, catTrace_zero, endScalar_eq_iff]
  simp

end Loop

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

variable (k C) in
omit [BraidedCategory C] [RibbonCategory C] [Fintype (SimpleClass C)] in
/-- The chosen representatives of the simple classes form a splitting family. -/
private theorem simpleSplitting : IsSplittingFamily k (SimpleClass.rep : SimpleClass C → C) :=
  isSplittingFamily_simpleRep k

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- A strand decomposes along the multiplicities of the simple classes. -/
theorem strand_eq_sum_multiplicity (t W : C) :
    (simpleSplitting k C).strand t W =
      ∑ w : SimpleClass C, multiplicity k W w • (simpleSplitting k C).strand t w.rep := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct W
  rw [(simpleSplitting k C).strand_eq_sum t W f (fun i => e.hom ≫ Limits.biproduct.π f i)
    (fun i => Limits.biproduct.ι f i ≫ e.inv) (fun i => by simp) (by
      calc ∑ i, (e.hom ≫ Limits.biproduct.π f i) ≫ Limits.biproduct.ι f i ≫ e.inv
          = e.hom ≫ (∑ i, Limits.biproduct.π f i ≫ Limits.biproduct.ι f i) ≫ e.inv := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = 𝟙 W := by rw [Limits.biproduct.total, Category.id_comp, e.hom_inv_id]),
    ← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [multiplicity_eq_card k e, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2]
  exact (simpleSplitting k C).strand_congr t (SimpleClass.rep_mk (f i)).some.symm

/-- The traces of the strand of a simple class other than the unit, weighted by the dimensions, add
up to zero. -/
theorem sum_qdim_mul_trace_strand_of_ne {w : SimpleClass C} (hw : w ≠ unitClass k C) :
    ∑ t : SimpleClass C, qdim k t.rep *
      LinearMap.trace k _ ((simpleSplitting k C).strand t.rep w.rep) = 0 := by
  classical
  have hW : ∀ f : (w.repᘁ : C) ⟶ 𝟙_ C, f = 0 := by
    have := simple_unit k (C := C)
    have h0 : Module.finrank k (w.repᘁ ⟶ 𝟙_ C) = 0 := by
      rw [HomFinrank.finrank_hom_congr (ρ_ _).symm (Iso.refl _),
        (HomFinrank.tensorLeftLinearEquiv k (𝟙_ C) w.rep (w.repᘁ) (𝟙_ C)).finrank_eq,
        HomFinrank.finrank_hom_congr (Iso.refl _) (ρ_ _), finrank_hom_simple_simple,
        if_neg]
      rintro ⟨a⟩
      exact hw (by rw [← SimpleClass.mk_rep w]; exact SimpleClass.mk_eq_mk_iff.2 ⟨a.symm⟩)
    have := Module.finrank_zero_iff.1 h0
    exact fun f => Subsingleton.elim f 0
  have hdiag : ∀ i : SimpleClass C, ∑ t : SimpleClass C, qdim k t.rep * LinearMap.trace k _
      (LinearMap.proj i ∘ₗ (simpleSplitting k C).strand t.rep w.rep ∘ₗ
        LinearMap.single k (fun j : SimpleClass C => j.rep ⊗ t.rep ⟶ j.rep) i) = 0 := by
    intro i
    obtain ⟨n, idx, u, v, -, hex⟩ := (simpleSplitting k C).exists_extend_eq (w.rep ⊗ i.rep)
    have hblock : ∀ t : C, LinearMap.proj i ∘ₗ (simpleSplitting k C).strand t w.rep ∘ₗ
          LinearMap.single k (fun j : SimpleClass C => j.rep ⊗ t ⟶ j.rep) i =
        ∑ a, loopMap (k := k) (u a) (v a) t ∘ₗ LinearMap.proj (idx a) ∘ₗ
          LinearMap.single k (fun j : SimpleClass C => j.rep ⊗ t ⟶ j.rep) i := fun t =>
      LinearMap.ext fun h => by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply,
          IsSplittingFamily.strand_apply, hex, Preadditive.comp_sum, leftPartialTrace_sum,
          loopMap_apply]
    simp only [hblock, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    generalize u a = p, v a = q
    revert p q
    generalize idx a = j
    intro p q
    by_cases hij : j = i
    · subst hij
      simpa [LinearMap.proj_comp_single_same] using
        sum_qdim_mul_trace_loopMap (simpleSplitting k C) hW p q
    · simp [LinearMap.proj_comp_single_ne _ _ _ _ hij]
  simp only [trace_pi_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => hdiag i

/-- The traces of the unit strand, weighted by the dimensions, add up to the dimension. -/
theorem sum_qdim_mul_trace_strand_unitClass :
    ∑ t : SimpleClass C, qdim k t.rep *
      LinearMap.trace k _ ((simpleSplitting k C).strand t.rep (unitClass k C).rep) =
      sphericalDim k C := by
  have hid : ∀ t : C, (simpleSplitting k C).strand t (unitClass k C).rep =
      LinearMap.id := fun t => by
    rw [(simpleSplitting k C).strand_congr t (nonempty_unitClass_iso (k := k)).some,
      (simpleSplitting k C).strand_unit]
  have hfin : ∀ t i : SimpleClass C, Module.finrank k (i.rep ⊗ t.rep ⟶ i.rep) =
      multiplicity k ((i.repᘁ : C) ⊗ i.rep) t := fun t i =>
    (@HomFinrank.tensorLeftLinearEquiv k _ C _ _ _ _ _ _ t.rep (i.repᘁ : C) i.rep i.rep
      (exactPairingDualSelf i.rep)).finrank_eq.trans (multiplicity_eq_finrank_hom k _ _).symm
  simp only [hid, LinearMap.trace_id, Module.finrank_pi_fintype, hfin, Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm, sphericalDim]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [sq]
  calc ∑ t : SimpleClass C, qdim k t.rep * (multiplicity k ((i.repᘁ : C) ⊗ i.rep) t : k)
      = qdim k ((i.repᘁ : C) ⊗ i.rep) := by
        rw [qdim_eq_sum_multiplicity]
        exact Finset.sum_congr (by ext; simp) fun t _ => mul_comm _ _
    _ = qdim k i.rep * qdim k i.rep := by rw [qdim_tensor, qdim_rightDual]

open GrothendieckRing in
/-- The dimension of a ribbon fusion category divided by a formal codegree of its Grothendieck
ring is an algebraic integer. -/
theorem isIntegral_sphericalDim_div_formalCodegree [CharZero k]
    (χ : GrothendieckRing k C →+* k)
    (hf : ∑ s : SimpleClass C, χ (basis k C s) * χ (basis k C (dualClass k s)) ≠ 0) :
    IsIntegral ℤ (sphericalDim k C /
      ∑ s : SimpleClass C, χ (basis k C s) * χ (basis k C (dualClass k s))) := by
  classical
  set f := ∑ s : SimpleClass C, χ (basis k C s) * χ (basis k C (dualClass k s)) with hfdef
  have hσ := isBasedInvolution_dualClass k (C := C)
  set c : SimpleClass C → k := fun s => χ (basis k C (dualClass k s))
  have hstar : ∀ x : GrothendieckRing k C,
      ∑ s, ((basis k C).repr x s : k) * c s =
        χ (IsBasedInvolution.starMap (basis k C) (dualClass k) x) := fun x => by
    rw [Module.Basis.constr_apply_fintype, map_sum]
    simp [c, Module.Basis.equivFun_apply, zsmul_eq_mul]
  have hkey : ∀ w, ∑ s, ∑ r, c s * c r * (multiplicity k (r.rep ⊗ s.rep) w : k) = f * c w := by
    intro w
    rw [Finset.sum_comm, hfdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ s, c s * c r * (multiplicity k (r.rep ⊗ s.rep) w : k)
        = c r * ∑ s, ((basis k C).repr (basis k C (dualClass k r) * basis k C w) s : k) * c s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hσ.repr_dual_mul, basis_mul_basis, repr_classOf]
          push_cast
          ring
      _ = χ (basis k C r) * c r * c w := by
          rw [hstar, hσ.constr_mul_rev, map_mul]
          simp only [Module.Basis.constr_basis, dualClass_dualClass, c]
          ring
  let E : ∀ t : C, Module.End k (∀ i : SimpleClass C, i.rep ⊗ t ⟶ i.rep) := fun t =>
    f⁻¹ • ∑ s, c s • (simpleSplitting k C).strand t s.rep
  have hidem : ∀ t, IsIdempotentElem (E t) := by
    intro t
    have hprod : (∑ s, c s • (simpleSplitting k C).strand t s.rep) *
        (∑ r, c r • (simpleSplitting k C).strand t r.rep) =
        f • ∑ w, c w • (simpleSplitting k C).strand t w.rep := by
      calc (∑ s, c s • (simpleSplitting k C).strand t s.rep) *
          (∑ r, c r • (simpleSplitting k C).strand t r.rep)
          = ∑ s, ∑ r, ∑ w, (c s * c r * (multiplicity k (r.rep ⊗ s.rep) w : k)) •
              (simpleSplitting k C).strand t w.rep := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [smul_mul_smul_comm, (simpleSplitting k C).strand_mul,
              strand_eq_sum_multiplicity t (r.rep ⊗ s.rep),
              Finset.smul_sum]
            exact Finset.sum_congr rfl fun w _ => by
              rw [← Nat.cast_smul_eq_nsmul k, smul_smul]
        _ = ∑ w, (∑ s, ∑ r, c s * c r * (multiplicity k (r.rep ⊗ s.rep) w : k)) •
              (simpleSplitting k C).strand t w.rep := by
            simp only [Finset.sum_smul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = _ := by simp [hkey, Finset.smul_sum, smul_smul]
    change (f⁻¹ • _) * (f⁻¹ • _) = f⁻¹ • _
    rw [smul_mul_smul_comm, hprod, smul_smul, mul_assoc, inv_mul_cancel₀ hf, mul_one]
  have hunit : c (unitClass k C) = 1 := by
    have h1 : basis k C (unitClass k C) = 1 := by
      rw [← classOf_rep k (unitClass k C), one_eq_classOf]
      exact classOf_congr k (nonempty_unitClass_iso (k := k)).some
    have h2 := hσ.constr_one
    rw [← h1, Module.Basis.constr_basis] at h2
    simp only [c, h2, h1, map_one]
  have htr : ∑ t : SimpleClass C, qdim k t.rep * LinearMap.trace k _ (E t.rep) =
      sphericalDim k C / f := by
    simp only [E, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single (unitClass k C)]
    · rw [← sum_qdim_mul_trace_strand_unitClass, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by rw [hunit]; ring
    · intro w _ hw
      rw [← mul_zero (f⁻¹ * c w), ← sum_qdim_mul_trace_strand_of_ne hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← htr]
  refine IsIntegral.sum _ fun t _ => (isIntegral_qdim t).mul ?_
  rw [((LinearMap.isProj_range_iff_isIdempotentElem _).2 (hidem t.rep)).trace]
  rw [← map_natCast (algebraMap ℤ k)]
  exact isIntegral_algebraMap

end Canon
