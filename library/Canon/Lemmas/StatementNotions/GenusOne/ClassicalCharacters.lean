/-
The characters of a reductive group in its quantum group at a root of unity.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.Lemmas.StatementNotions.GenusOne.AdditiveFunctions
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.QuantumGroup.FrobeniusAdjunction

/-!
# Class functions in the quantum group

At a root of unity of order `l` the quantum group `U` of a reductive group `G` contains the class
functions of `G`, in two ways: among the functions of `G`, and in its Harish-Chandra centre as the
invariant functions on the torus at the `l`-th powers.  The two agree.

* `StatementNotions.GenusOne.IsWeightTorus.mem_span_characterFunction`: the characters of the
  representations of `G` span the invariant functions on the torus.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_classFunction`,
  `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_classFunctionHom`: the class functions
  in `U`.
-/

open TensorProduct QuantumGroup ChainFactorization
open ReductiveDatum envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)
open StatementNotions.SmallHopf (exists_irreducible weight_le_weightSpace)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **Representations of `G`** with a given dominant highest weight. -/
theorem exists_classical_lt (hq : G.IsFrobeniusOrder q) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V), V.weight x ≠ ⊥ ∧
      ∀ y, V.weight y ≠ ⊥ → y = x ∨ G.twoRhoCoweight y < G.twoRhoCoweight x := by
  classical
  have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
  have hl : 0 < orderOf q := zero_lt_one.trans hq.one_lt
  have hx' (μ : Λ →+ ℤ) (x : Λ) : μ (orderOf q • x) = orderOf q * μ x := by
    rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨L, v, hv0, hv, hE, hirr⟩ := exists_irreducible (G := G) q (x := orderOf q • x)
    fun i => by
      rw [hx']
      exact mul_nonneg (Nat.cast_nonneg _) (hx i)
  have := L.property.1
  have hxy : ((orderOf q : ℤ) • fun i => G.coroot i x) =
      fun i => G.coroot i (orderOf q • x) := funext fun i => (hx' (G.coroot i) x).symm
  have hk := RestrictedUq.killsSmall_of_irreducible (x := fun i => G.coroot i x) G.isFiniteType
    hq.one_lt hq.odd hq.isPrimitiveRoot_pow_d (pow_orderOf_eq_one q) (fun i j h => hq.serreExp_le h)
    hirr (hxy ▸ weight_le_weightSpace L.obj _ hv) hv0 fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, hE i r hr]
  have hL := FurtherNotions.ModuliAlgebra.isLocallyFiniteDim_free L
  have hvS : v ∈ L.obj.smallInvariants := by
    refine L.obj.mem_smallInvariants.2 ⟨fun i => hE i 1 one_ne_zero, fun i => ?_, fun μ => ?_⟩
    · rw [← RestrictedUq.ofRootLattice_F]
      exact LinearMap.congr_fun (hk.map_F_one i) v
    · rw [L.obj.K_apply μ _ v hv, hx', zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        Units.val_one, one_smul]
  refine ⟨frobeniusPushforwardRep hq ⟨L.obj, hL⟩,
    .of_injective L.obj.smallInvariants.subtype Subtype.val_injective,
    (Submodule.ne_bot_iff _).2 ⟨⟨v, hvS⟩, LusztigRep.mem_weightSpace_of_mem_weight hq hL hv,
      fun h => hv0 (congrArg Subtype.val h)⟩, fun y hy => ?_⟩
  obtain ⟨(u : L.obj.smallInvariants), hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hy
  have h1 := eq_or_lt_of_isIrreducibleRep hv0 hv hE hirr ((Submodule.ne_bot_iff _).2
    ⟨u.1, LusztigRep.mem_weight_of_mem_weightSpace hq hL hu, fun h => hu0 (Subtype.ext h)⟩)
  refine h1.imp (fun h => ?_) fun h => ?_
  · exact nsmul_right_injective hl.ne' h
  · rw [hx', hx'] at h
    exact lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)

/-- The trace as a sum of coefficients. -/
private theorem trace_eq_sum {V κ : Type*} [AddCommGroup V] [Module ℂ V] [Fintype κ]
    (b : Module.Basis κ ℂ V) :
    LinearMap.trace ℂ V = ∑ k, b.coord k ∘ₗ LinearMap.applyₗ (R := ℂ) (b k) := by
  classical
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => LinearMap.toMatrix_apply b b f k k

set_option backward.isDefEq.respectTransparency false in
/-- The character of a representation as a sum of coefficients. -/
theorem characterFunction_eq_sum (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    characterFunction V = ∑ k, ClassicalFunctions.coeff V (Module.finBasis ℂ V.V k)
      ((Module.finBasis ℂ V.V).coord k) := by
  rw [characterFunction, trace_eq_sum (Module.finBasis ℂ V.V), map_sum]
  exact Finset.sum_congr rfl fun k _ => entriesOf_coeffMatrix_applyₗ V _ _

/-- The values of the characters in the quantum group. -/
theorem HalfRMatrix.IsClassicalMap.map_characterFunction {P : HalfRMatrix G q}
    {hq : G.IsFrobeniusOrder q}
    {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq j) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (μ : Λ →+ ℤ) :
    j (characterFunction V) =
      entriesOf (P.matrix (pullFree hq V)) (SmallHopf.quantumTrace μ (pullFree hq V)) := by
  have h1 : SmallHopf.quantumTrace μ (pullFree hq V) = LinearMap.trace ℂ V.V := by
    refine LinearMap.ext fun f => congrArg (LinearMap.trace ℂ V.V) (LinearMap.ext fun v => ?_)
    have hv : f v ∈ (pullFree hq V).obj.smallInvariants := by
      rw [IsFrobeniusMap.smallInvariants_pullFree]
      trivial
    exact ((pullFree hq V).obj.mem_smallInvariants.1 hv).2.2 (-μ)
  rw [characterFunction_eq_sum, map_sum]
  refine (Finset.sum_congr rfl fun k _ => hj V _ _).trans ?_
  refine (map_sum (entriesOf (P.matrix (pullFree hq V))) _ _).symm.trans (congrArg _ ?_)
  exact (trace_eq_sum (Module.finBasis ℂ V.V)).symm.trans h1.symm

/-- The character of a representation on the torus is that of its pull-back. -/
theorem IsWeightTorus.coeff_characterFunction
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (hq : G.IsFrobeniusOrder q) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (x : Λ) :
    (φ₀ (characterFunction V)).coeff x =
      (repCharacter (pullFree hq V)).coeff (orderOf q • x) := by
  have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
  have hl : 0 < orderOf q := zero_lt_one.trans hq.one_lt
  let W := (pullFree hq V).obj
  have hM := isGroupRep_of_classicalRep G V
  have h (v : V.V) (ψ : Module.Dual ℂ V.V) : (φ₀ (ClassicalFunctions.coeff V v ψ)).coeff x =
      ψ (W.proj (orderOf q • x) v) := by
    let F : V.V →ₗ[ℂ] ℂ := Finsupp.lapply x ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ
        (φ₀ : ClassicalFunctions G →ₐ[ℂ] AddMonoidAlgebra ℂ Λ).toLinearMap ∘ₗ
          ShortProofs.GoodLocus.coeffAt hM ψ
    refine DFunLike.congr_fun (f := F) (g := ψ ∘ₗ W.proj (orderOf q • x))
      (W.linearMap_ext fun z v hv => ?_) v
    change (φ₀ (ShortProofs.GoodLocus.coeffAt hM ψ v)).coeff x = ψ (W.proj (orderOf q • x) v)
    by_cases hz : ∃ y, orderOf q • y = z
    · obtain ⟨y, rfl⟩ := hz
      rw [hφ₀ _ hM ψ y v ((IsQuantumFrobenius.pullbackWeight_nsmul hq V.ρ y).le hv)]
      obtain rfl | h := eq_or_ne y x
      · rw [W.proj_of_mem hv, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · have h1 := W.proj_of_mem_of_ne hv fun h' => h (nsmul_right_injective hl.ne' h')
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h.symm]
        exact ((congrArg ψ h1).trans (map_zero ψ)).symm
    · have h0 := (IsQuantumFrobenius.pullbackWeight_eq_bot V.ρ (not_exists.1 hz)).le hv
      rw [(Submodule.mem_bot ℂ).1 h0]
      simp only [map_zero]
      exact ((congrArg ψ (map_zero _)).trans (map_zero ψ)).symm
  rw [coeff_repCharacter_eq_trace, characterFunction_eq_sum, map_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun k _ => h _ _).trans ?_
  exact ((LinearMap.congr_fun (trace_eq_sum (Module.finBasis ℂ V.V))
    (W.proj (orderOf q • x))).trans (LinearMap.sum_apply _ _ _)).symm

/-- The power map takes the character of a representation to that of its pull-back. -/
theorem IsWeightTorus.torusPower_characterFunction
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (hq : G.IsFrobeniusOrder q) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    torusPower ℂ Λ (orderOf q) (φ₀ (characterFunction V)) = repCharacter (pullFree hq V) := by
  have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
  have hl : 0 < orderOf q := zero_lt_one.trans hq.one_lt
  refine AddMonoidAlgebra.ext (Finsupp.ext fun z => ?_)
  change Finsupp.mapDomain (orderOf q • ·) (φ₀ (characterFunction V)).coeff z = _
  by_cases hz : ∃ x, orderOf q • x = z
  · obtain ⟨x, rfl⟩ := hz
    rw [Finsupp.mapDomain_apply (nsmul_right_injective hl.ne'), hφ₀.coeff_characterFunction hq]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hz]
    refine (not_not.1 fun h => coeff_repCharacter_ne_zero.1 h ?_).symm
    exact IsQuantumFrobenius.pullbackWeight_eq_bot V.ρ (not_exists.1 hz)

/-- Characters are class functions. -/
theorem characterFunction_mem_classFunctions (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    characterFunction V ∈ SatakeCategory.classFunctions ℂ (ClassicalFunctions G) := by
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  refine SatakeCategory.mem_classFunctions.2 fun g => sub_eq_zero.1
    (StatementNotions.eq_zero_of_forall_point (k := ℂ) fun h => ?_)
  let x : AffineGroup.Points ℂ (ClassicalFunctions G) ℂ := .of h
  let y : AffineGroup.Points ℂ (ClassicalFunctions G) ℂ := .of g
  have h1 (f) : h (HopfAlgebra.pointConjugation g f) = (y * x * y⁻¹).hom f := by
    rw [HopfAlgebra.pointConjugation, AlgHom.comp_apply, HopfAlgebra.apply_leftShift]
    exact HopfAlgebra.apply_rightShift (HopfAlgebra.pointInv g) (y * x).hom f
  rw [map_sub, h1, characterFunction_conj, sub_eq_zero]
  rfl

/-- The characters of the representations of `G` span the invariant functions on the torus. -/
theorem IsWeightTorus.mem_span_characterFunction
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (hq : G.IsFrobeniusOrder q) {f : AddMonoidAlgebra ℂ Λ}
    (hf : ∀ i x, f.coeff (x - G.coroot i x • G.root i) = f.coeff x) :
    f ∈ Submodule.span ℂ (Set.range fun V : {V : ClassicalRep G ℂ // Module.Finite ℂ V.V} =>
      have := V.2
      φ₀ (characterFunction V.1)) := by
  have h0 (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (x : Λ) :
      (φ₀ (characterFunction V)).coeff x ≠ 0 ↔ V.weight x ≠ ⊥ := by
    rw [hφ₀.coeff_characterFunction hq, coeff_repCharacter_ne_zero]
    exact (IsQuantumFrobenius.pullbackWeight_nsmul hq V.ρ x).congr_left.not
  refine mem_span_of_dominant ?_ (fun x hx => ?_) hf
  · rintro _ ⟨⟨V, _⟩, rfl⟩ i x
    have h := finrank_weight_reflection (pullFree hq V) i (orderOf q • x)
    simp only [hφ₀.coeff_characterFunction hq, coeff_repCharacter]
    rw [← h, map_nsmul, smul_sub, smul_assoc, smul_comm]
  · obtain ⟨V, _, hx, h⟩ := exists_classical_lt hq hx
    exact ⟨_, ⟨⟨V, ‹_›⟩, rfl⟩, (h0 V x).2 hx, fun y hy => h y ((h0 V y).1 hy)⟩

namespace HalfRMatrix.IsClassicalMap

variable [DecidableEq I] {P : HalfRMatrix G q} {hq : G.IsFrobeniusOrder q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
  (hj : P.IsClassicalMap hq j)
  {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
  {h : torusInvariants ℂ (Subgroup.closure (Set.range
    (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection)) →ₐ[ℂ]
      Uq.latticeSpecialization ℂ G.weightDatum q}
  {μ : Λ →+ ℤ} (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
    entriesOf (P.matrix V) (SmallHopf.quantumTrace μ V))

include hj hφ₀ hh

/-- **The class functions of `G` in the quantum group**: an invariant function `f` on the torus is
the restriction of a class function, and this has the value `h (f (l ·))` in the quantum group. -/
theorem exists_classFunction (f : torusInvariants ℂ (Subgroup.closure (Set.range
      (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection))) :
    ∃ δ ∈ SatakeCategory.classFunctions ℂ (ClassicalFunctions G),
      φ₀ δ = f ∧ j δ = h (powerInvariants _ (orderOf q) f) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hφ₀.mem_span_characterFunction hq (mem_torusInvariants_iff.1 f.2))
  let ch (V : {V : ClassicalRep G ℂ // Module.Finite ℂ V.V}) : ClassicalFunctions G :=
    have := V.2
    characterFunction V.1
  let pb (V : {V : ClassicalRep G ℂ // Module.Finite ℂ V.V}) : FreeLusztigRep G ℂ q :=
    have := V.2
    pullFree hq V.1
  have h1 : powerInvariants _ (orderOf q) f = c.sum fun V a =>
      a • ⟨repCharacter (pb V), repCharacter_mem_torusInvariants _⟩ := by
    refine Subtype.ext ?_
    change torusPower ℂ Λ (orderOf q) f.1 = _
    rw [← hc, Finsupp.sum, Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun V _ => ?_
    have := V.2
    rw [map_smul, hφ₀.torusPower_characterFunction hq]
    rfl
  refine ⟨c.sum fun V a => a • ch V, ?_, ?_, ?_⟩
  · exact sum_mem fun V _ => Subalgebra.smul_mem _
      (have := V.2; characterFunction_mem_classFunctions V.1) _
  · rw [← hc, map_finsuppSum]
    simp only [map_smul]
    rfl
  · rw [h1, map_finsuppSum, map_finsuppSum]
    simp only [map_smul, hh]
    refine Finset.sum_congr rfl fun V _ => ?_
    have := V.2
    exact congrArg _ (hj.map_characterFunction V.1 μ)

/-- **The class functions of `G` in the quantum group**, as an algebra map. -/
theorem exists_classFunctionHom (hinj : Function.Injective j) :
    ∃ χ : torusInvariants ℂ (Subgroup.closure (Set.range
        (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G).reflection)) →ₐ[ℂ]
        ClassicalFunctions G,
      ∀ f, χ f ∈ SatakeCategory.classFunctions ℂ (ClassicalFunctions G) ∧ φ₀ (χ f) = f ∧
        j (χ f) = h (powerInvariants _ (orderOf q) f) := by
  let ψ := h.comp (powerInvariants _ (orderOf q))
  have hψ (f) : ψ f ∈ j.range := by
    obtain ⟨δ, -, -, hδ⟩ := exists_classFunction hj hφ₀ hh f
    exact ⟨δ, hδ⟩
  let e := AlgEquiv.ofInjective j hinj
  refine ⟨e.symm.toAlgHom.comp (ψ.codRestrict _ hψ), fun f => ?_⟩
  obtain ⟨δ, h1, h2, h3⟩ := exists_classFunction hj hφ₀ hh f
  have h4 : e.symm (ψ.codRestrict _ hψ f) = δ := e.symm_apply_eq.2 (Subtype.ext h3.symm)
  change e.symm (ψ.codRestrict _ hψ f) ∈ _ ∧ φ₀ (e.symm (ψ.codRestrict _ hψ f)) = _ ∧
    j (e.symm (ψ.codRestrict _ hψ f)) = _
  rw [h4]
  exact ⟨h1, h2, h3⟩

end HalfRMatrix.IsClassicalMap

end StatementNotions.GenusOne

end
