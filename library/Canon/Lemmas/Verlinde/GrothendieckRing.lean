/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Grothendieck.ModularComplexification
import Canon.Lemmas.FurtherNotions.FusionRing.Isomorphism
import Canon.Lemmas.FurtherProofs.PushPull.Normalised
import Canon.Lemmas.Verlinde.ModularData

/-!
# The Verlinde ring is a Grothendieck ring

The Verlinde ring of a simple Lie algebra at a level `k` is given by its characters, as a ring of
functions.  It is the Grothendieck ring of the representations of level `k`, with the fusion
product, and of the fusion category of the quantum group at this level.

## Main results

* `Verlinde.exists_basis_ring`: the classes of the representations of level `k` are a basis.
* `Verlinde.exists_basis_ring_conformalBlocks`: their products are those of the fusion product, the
  vacuum is the identity and the trace is the multiplicity of the vacuum.
* `Verlinde.exists_ringEquiv_grothendieckRing_fusion`: the Grothendieck ring of the fusion category.
-/

noncomputable section

open CFT CategoryTheory FarTopology.ConformalBlocks LieAlgebra Module MonoidalCategory
  FurtherNotions.FusionRing QuantumGroup
open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Verlinde

section Basis

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The classes of the representations of level `k` are a basis of the Verlinde ring.** -/
theorem exists_basis_ring (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (k : ℕ) :
    ∃ b : Basis {x // x ∈ levelWeights C k} ℤ (ring C k), ∀ x, (b x).1 = simpleClass C k x.1 := by
  obtain ⟨b, hb⟩ := exists_basis_levelClass (J := Unit) (fun _ => hC) (fun _ => hI) fun _ => k
  let f := (familyFunction C k).restrict (ring C k) (productRing (fun _ : Unit => C) fun _ => k)
    fun g hg => (mem_ring_iff_mem_productRing g).1 hg
  have hf : Function.Bijective f := by
    refine ⟨fun g g' h => Subtype.ext (funext fun σ => ?_), fun g => ?_⟩
    · exact congrFun (congrArg Subtype.val h) fun _ => σ
    · exact ⟨⟨fun σ => g.1 fun _ => σ, (mem_ring_iff_mem_productRing _).2 g.2⟩, rfl⟩
  let e := RingEquiv.ofBijective f hf
  refine ⟨(b.map e.symm.toAddEquiv.toIntLinearEquiv).reindex (Equiv.funUnique Unit _), fun x => ?_⟩
  rw [Basis.reindex_apply, Basis.map_apply, hb]
  have h : e ⟨simpleClass C k x.1, Subring.subset_closure ⟨x.1, x.2, rfl⟩⟩ =
      levelClass (fun _ : Unit => C) (fun _ => k) ((Equiv.funUnique Unit _).symm x) :=
    Subtype.ext (funext fun σ => (Fintype.prod_unique fun _ : Unit =>
      simpleClass C k x.1 (σ ())).symm)
  exact congrArg Subtype.val (e.symm_apply_eq.2 h.symm)

/-- The class of the vacuum is the identity of the Verlinde ring. -/
theorem simpleClass_zero_eq_one (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (k : ℕ) :
    simpleClass C k 0 = 1 := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  funext σ
  have h := congrFun (conjClass_zero (k := k) hs) ⟨σ.1, by rw [hm.levelWeights_eq]; exact σ.2⟩
  exact (hm.simpleClass_eq k 0 σ _ rfl).symm.trans ((starRingEnd ℂ).injective
    (h.trans (map_one _).symm))

/-- **The trace of the Verlinde ring is the multiplicity of the vacuum.** -/
theorem counit_simpleClass (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {k : ℕ}
    {x : I → ℤ} (hx : x ∈ levelWeights C k) :
    Coalgebra.counit (R := ℂ) (simpleClass C k x) = if x = 0 then 1 else 0 := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  have hx' : x ∈ levelWeights C' k := by rwa [hm.levelWeights_eq]
  have h := counit_simpleClass_mul_conjClass hs ⟨x, hx'⟩ ⟨0, zero_mem_levelWeights hs⟩
  rw [conjClass_zero hs, mul_one] at h
  simp only [Subtype.mk.injEq] at h
  rw [← h, LevelWeights.counit_eq_sum, LevelWeights.counit_eq_sum]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun σ => by rw [hm.levelWeights_eq]) _ _
    fun σ => ?_
  rw [← hm.projectorTrace_eq]
  exact congrArg _ (hm.simpleClass_eq k x σ _ rfl).symm

end Basis

section Fusion

variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsSimple ℂ g] {A : AffineDatum I g} {C : CartanDatum I}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **The Verlinde ring is the Grothendieck ring of the representations of level `k`**, with the
fusion product.  Let `C` be the Cartan datum of the simple Lie algebra `g`.  The irreducible
representations `V_x` of level `k` of its affine algebra, those of positive energy of the loop
group, belong to the weights `x` of level at most `k`.  Their classes are a basis of the Verlinde
ring over `ℤ`, and the class of the vacuum `V_0` is its identity.  The coefficient at `V_z` of the
product of the classes of `V_x` and `V_y` is the multiplicity of `V_z` in their fusion product, the
dimension of the space of conformal blocks of `V_x`, `V_y` and the dual of `V_z` at three points of
the sphere.  The Frobenius trace of the class of `V_x` is the multiplicity of the vacuum in it. -/
theorem exists_basis_ring_conformalBlocks (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, A.gen.A i j = C.cartan j i) (hcm : A.comark = C.comark) (k : ℕ)
    (hX : Surface.IsOfType X 0 0 0) (P : InsertionData X (Fin 3)) :
    ∃ b : Basis (A.Label k) ℤ (ring C k),
      (∀ x, (b x).1 = simpleClass C k fun i => (x.1 i : ℤ)) ∧
      (∀ x, x.1 = 0 → b x = 1) ∧
      (∀ x y, b x * b y = ∑ᶠ z, finrank ℂ (conformalBlocks P fun i =>
        A.integrableRep k (![x, y, A.dualLabel k z] i)) • b z) ∧
      ∀ x, (Coalgebra.counit (b x).1 : ℂ) = if x.1 = 0 then 1 else 0 := by
  have hpos : ∀ i, 0 < A.comark i := fun i => by
    rw [hcm]
    exact C.comark_pos (hC.exists_isGreatest_roots hI) i
  let D : LevelVacua.LevelData := A.levelData k hpos
  obtain ⟨ε, hε⟩ : ∃ ε : A.Label k ≃ {x // x ∈ levelWeights C k}, ∀ x i, (ε x).1 i = x.1 i :=
    exists_labelEquiv (D := D) hC hI hcm
  obtain ⟨b, hb⟩ := exists_basis_ring hC hI k
  have hE : ∀ x : A.Label k, (b (ε x)).1 = simpleClass C k fun i => (x.1 i : ℤ) := fun x => by
    rw [hb]
    exact congrArg (simpleClass C k) (funext (hε x))
  have : Finite (A.Label k) := D.finiteLabel
  have := Fintype.ofFinite (A.Label k)
  have hmul (x y : A.Label k) (σ : {σ // σ ∈ levelWeights C k}) :
      ∑ z : A.Label k, (finrank ℂ (conformalBlocks P fun i =>
        A.integrableRep k (![x, y, A.dualLabel k z] i)) : ℂ) *
          simpleClass C k (fun i => (z.1 i : ℤ)) σ =
        simpleClass C k (fun i => (x.1 i : ℤ)) σ * simpleClass C k (fun i => (y.1 i : ℤ)) σ := by
    let : Fintype D.Label := this
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_)
      (isCharacterProduct_iff.1 (isCharacterProduct (D := D) hC hI hcm hA x y) σ)
    exact congrArg (fun n : ℕ => (n : ℂ) * simpleClass C k (fun i => (z.1 i : ℤ)) σ)
      (finrank_conformalBlocks_fin_three D hX P x y z)
  have h0 : ∀ x : A.Label k, (fun i => (x.1 i : ℤ)) = 0 ↔ x.1 = 0 := fun x =>
    ⟨fun h => funext fun i => Int.natCast_eq_zero.1 (congrFun h i), fun h => by rw [h]; rfl⟩
  refine ⟨b.reindex ε.symm, fun x => ?_, fun x hx => ?_, fun x y => ?_, fun x => ?_⟩
  all_goals rw [Basis.reindex_apply, Equiv.symm_symm]
  · exact hE x
  · exact Subtype.ext ((hE x).trans (by rw [(h0 x).2 hx, simpleClass_zero_eq_one hC hI]; rfl))
  · rw [finsum_eq_sum_of_fintype]
    refine Subtype.ext (funext fun σ => ?_)
    simp only [Basis.reindex_apply, Equiv.symm_symm, Subring.coe_mul,
      AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, hE]
    refine Eq.symm ((Finset.sum_apply σ _ _).trans (Eq.trans ?_ (hmul x y σ)))
    exact Finset.sum_congr rfl fun z _ => nsmul_eq_mul _ _
  · rw [hE, counit_simpleClass hC hI (k := k) (x := fun i => (x.1 i : ℤ))
      (by rw [← funext (hε x)]; exact (ε x).2)]
    simp only [h0]

end Fusion

section Category

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The Verlinde ring is the Grothendieck ring of the fusion category of level `k`**, the category
of the tilting modules of the quantum group at `q = exp (π i / (m (k + h^∨)))` modulo the negligible
morphisms.  The simple object of highest weight `x` has the class `V_x`, and the Frobenius trace of
the class of an object is the multiplicity of the unit object in it. -/
theorem exists_ringEquiv_grothendieckRing_fusion (hC : C.IsSimple) (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index))) :
    ∃ e : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)) ≃+* ring C k,
      (∀ x ∈ levelWeights C k,
        ∀ T : (Tilting.quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
          Tilting.IsIndecomposableTilting C (s ^ C.index) x T.obj →
            (e (.mk ((Tilting.quantumGroupCategory.functor C (s ^ C.index)).obj T))).1 =
              simpleClass C k x) ∧
      ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
        (Coalgebra.counit (e (.mk X)).1 : ℂ) =
          finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) := by
  classical
  obtain ⟨_, _, θ, hθ, hrib⟩ :=
    Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 s
  have hmod : TensorCat.IsModular ℂ θ := by
    obtain ⟨-, ⟨hpre, _, hu⟩, -⟩ := exists_equiv_alternant hC k hs hθ hrib
    exact ⟨hpre, inferInstance,
      Matrix.nondegenerate_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero⟩
  have hfus := hmod.1.1
  have : Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index))) :=
    hmod.2.1
  let _ := Fintype.ofFinite
    (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))
  obtain ⟨φ, hiso, hd, -, hS⟩ := exists_equiv_simpleClass C hC k hs hθ
  obtain ⟨Ψ, h1, hmul, htr, hval⟩ := hmod.exists_linearEquiv_grothendieckRing
  obtain ⟨b, hb⟩ := TensorCat.GrothendieckRing.exists_basis_simpleClass ℂ
    (C := Tilting.quantumGroupCategory C (s ^ C.index))
  obtain ⟨c, hc⟩ := exists_basis_ring hC.1 hC.2.1 k
  let ψ : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)) →+*
      CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ) :=
    { toFun := fun a σ => Ψ (1 ⊗ₜ a) (φ σ)
      map_one' := by rw [h1]; rfl
      map_mul' := fun a b => funext fun σ => congrFun (hmul a b) (φ σ)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]; rfl
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]; rfl }
  have hψ : ∀ x, ψ (.mk (φ x).out) = simpleClass C k x.1 := fun x => funext fun σ => by
    refine (hval (φ x) (φ σ)).trans ?_
    rw [TensorCat.sMatrix_symm, hS, hd]
    exact mul_div_cancel_left₀ _ (hd σ ▸ TensorCat.ribbonScalarDim_ne_zero ℂ θ (φ σ).out)
  let E := b.equiv c φ.symm
  have hE : ∀ a, (E a).1 = ψ a := fun a => by
    have h : (ring C k).subtype.toAddMonoidHom.toIntLinearMap ∘ₗ E.toLinearMap =
        ψ.toAddMonoidHom.toIntLinearMap := b.ext fun a => by
      obtain ⟨x, rfl⟩ := φ.surjective a
      refine (congrArg Subtype.val (b.equiv_apply (φ x) c φ.symm)).trans ?_
      rw [φ.symm_apply_apply, hc, ← hψ, ← hb]
      rfl
    exact LinearMap.congr_fun h a
  refine ⟨{ E.toAddEquiv with
    map_mul' := fun a b => Subtype.ext ?_ }, fun x hx T hT => ?_, fun X => ?_⟩
  · exact (hE (a * b)).trans ((map_mul ψ a b).trans (by rw [← hE, ← hE]; rfl))
  · obtain ⟨i⟩ := hiso ⟨x, hx⟩ T hT
    rw [← TensorCat.GrothendieckRing.mk_eq_of_iso i]
    exact (hE _).trans (hψ ⟨x, hx⟩)
  · refine (congrArg _ (hE (.mk X))).trans ?_
    rw [LevelWeights.counit_eq_sum, ← htr X, ← φ.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [projectorTrace_eq_sinWeylDim_sq_div hC, Complex.ofReal_div, Complex.ofReal_pow, hd,
      hmod.1.premodularDim_eq_sum, ← φ.sum_comp, ← Finset.sum_coe_sort]
    simp only [hd, Complex.ofReal_sum, Complex.ofReal_pow]
    rfl

end Category

end Verlinde
