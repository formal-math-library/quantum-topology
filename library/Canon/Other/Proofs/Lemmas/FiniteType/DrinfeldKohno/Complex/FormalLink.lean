import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.ClassicalTensor
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalTrace
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.RValue

/-!
# The tensor power of a module and of its formal deformation

The nested exchanged twist followed by the identification of spaces is an isomorphism of
`ℂ⟦ℏ⟧ ⊗ V^{⊗n}` with the tensor power of the formal deformation of `V`. It carries the exchanges
after the bracketed exchanges to the braiding at neighbouring factors, equivariant operators at
one place to their extensions at that factor and the series with singular coefficients onto the
singular vectors. So on singular vectors the trace of a word at the deformed side is the series of
the traces of the coefficients of the classical series of the word.

## Main definitions

* `Canon.WeightRepresentation.twistedPowerEquiv`: the isomorphism.
* `Canon.WeightRepresentation.classicalSingular`: the singular vectors of `V^{⊗n}`.
* `Canon.WeightRepresentation.formalDeformationHom`: the extension of an equivariant operator.

## Main results

* `Canon.WeightRepresentation.twistedPowerEquiv_exchange`
* `Canon.WeightRepresentation.twistedPowerEquiv_place`
* `Canon.WeightRepresentation.twistedPowerEquiv_mem_singular_iff`
* `Canon.WeightRepresentation.trace_singularMap_eq_mk_trace`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory
open TensorProduct.AlgebraTensorModule (distribBaseChange)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon

/-- The trace of the action of a series is the series of the traces. -/
theorem trace_seriesEnd {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [Module.Free k M]
    [Module.Finite k M] (u : PowerSeries (Module.End k M)) :
    LinearMap.trace (PowerSeries k) _ (seriesEnd k M u) =
      PowerSeries.mk fun m => LinearMap.trace k M (PowerSeries.coeff m u) := by
  let e := Module.Free.chooseBasis k (Module.End k M)
  refine PowerSeries.ext fun m => ?_
  rw [seriesEnd_eq_sum e, map_sum, map_sum, PowerSeries.coeff_mk]
  conv_rhs => rw [← e.sum_repr (PowerSeries.coeff m u), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.trace_baseChange, smul_eq_mul, PowerSeries.algebraMap_eq,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, map_smul, smul_eq_mul]

namespace WeightRepresentation

open FormalQuantumGroup QuantumGroup FiniteType EnvelopingPower
open Canon.FormalQuantumGroup.Classical (serreGen)
open CartanMatrix (Generators)

variable {I : Type} [DecidableEq I] {D : CartanDatum I}

omit [DecidableEq I] in
/-- In the weight lattice over a domain of characteristic zero the weight is given by the values
of the coroots. -/
theorem mem_weightSpace_iff_coroot {S : Type*} [CommRing S] [IsDomain S] [CharZero S] {q : Sˣ}
    (W : WeightRepresentation D.weightLattice q) {μ : I → ℤ} {x : W.space} :
    x ∈ W.weightSpace μ ↔ ∀ i, W.weightScalar (fun ν => (D.weightLattice.coroot i ν : S)) x =
      (D.weightLattice.coroot i μ : S) • x := by
  classical
  refine ⟨fun hx i => W.weightScalar_apply _ hx, fun h => ?_⟩
  obtain ⟨s, hs⟩ := W.exists_weights
  have hx := LinearMap.congr_fun (W.sum_weightProj hs) x
  rw [LinearMap.sum_apply, Module.End.one_apply] at hx
  rw [← hx]
  refine Submodule.sum_mem _ fun ν _ => ?_
  rcases eq_or_ne ν μ with rfl | hne
  · exact W.weightProj_mem _ x
  · obtain ⟨i, hi⟩ : ∃ i, D.weightLattice.coroot i ν ≠ D.weightLattice.coroot i μ :=
      Function.ne_iff.1 hne
    have hc : W.weightProj ν ∘ₗ W.weightScalar (fun l => (D.weightLattice.coroot i l : S)) =
        (D.weightLattice.coroot i ν : S) • W.weightProj ν := W.ext_weight fun ρ z hz => by
      rcases eq_or_ne ρ ν with rfl | h'
      · simp [W.weightScalar_apply _ hz, W.weightProj_self hz]
      · simp [W.weightScalar_apply _ hz, W.weightProj_ne h' hz]
    have e := LinearMap.congr_fun hc x
    rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at e
    rw [e.resolve_left fun e' => hi (Int.cast_injective (sub_eq_zero.1 e')).symm]
    exact zero_mem _

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]

/-- What commutes with the action of the Lie algebra at a place commutes with every element in
legs. -/
theorem commute_placeEnd_placeAction {n : ℕ} (j : Fin n) {f : Module.End ℂ V}
    (hf : ∀ x, Commute f (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (u : EnvelopingPower ℂ (D.lieAlgebra ℂ) n) :
    Commute (KZ.placeEnd V j f) (KZ.placeAction (D.lieAlgebra ℂ) V u) := by
  have hu : u ∈ Algebra.adjoin ℂ
      (Set.range fun p : Fin n × D.lieAlgebra ℂ => leg (k := ℂ) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨a, x⟩, rfl⟩ := hp
    rw [KZ.placeAction, lift_leg, KZ.placeLie_apply]
    rcases eq_or_ne j a with rfl | h
    · exact (KZ.placeEnd_mul j f _).symm.trans
        ((congrArg _ (hf x).eq).trans (KZ.placeEnd_mul j _ f))
    · exact KZ.commute_placeEnd h _ _
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul_right hb

variable (D V) in
/-- The element of the enveloping algebra acting on all factors. -/
def diagonalAction (n : ℕ) : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ) →ₐ[ℂ]
    Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  UniversalEnvelopingAlgebra.lift ℂ (KZ.blockLie D V Finset.univ)

/-- The sum of the legs acts by the diagonal action. -/
theorem placeAction_diagonal {n : ℕ}
    (u : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :
    KZ.placeAction (D.lieAlgebra ℂ) V (legMap (fun _ : Fin n => some (0 : Fin 1))
        (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin 1 =>
          UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) 0 u)) =
      diagonalAction D V n u := by
  refine AlgHom.congr_fun (φ₁ := ((KZ.placeAction (D.lieAlgebra ℂ) V).comp
    (legMap fun _ : Fin n => some (0 : Fin 1))).comp (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) 0))
    (UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)) u
  change KZ.placeAction _ V (legMap (fun _ : Fin n => some (0 : Fin 1)) (leg (0 : Fin 1) x)) =
    diagonalAction D V n (UniversalEnvelopingAlgebra.ι ℂ x)
  rw [legMap_apply_leg, map_sum, diagonalAction, UniversalEnvelopingAlgebra.lift_ι_apply,
    KZ.blockLie_apply]
  refine Finset.sum_congr (by simp) fun a _ => ?_
  rw [KZ.placeAction, lift_leg]

variable [FiniteDimensional ℂ V] {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d)
  (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
  (G : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ)

variable (V) in
/-- The nested twist followed by the identification with the power of the deformation. -/
def twistedPowerEquiv (n : ℕ) : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V) ≃ₗ[PowerSeries ℂ]
    ((formalDeformation V τ hD hq).tensorPower n).space :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _
    (Units.map ((seriesEnd ℂ (⨂[ℂ] _ : Fin n, V)).toRingHom.comp (seriesAction V n)).toMonoidHom
      (nestedTwist G n))).trans (formalPowerEquiv V τ hD hq n)

/-- The value of the isomorphism. -/
theorem twistedPowerEquiv_apply (n : ℕ) (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq G n y =
      formalPowerEquiv V τ hD hq n (seriesEnd ℂ _ (seriesAction V n (nestedTwist G n).val) y) :=
  rfl

variable {G}

/-- The exchange after the bracketed exchange becomes the endomorphism `c` of the two factors, if
`c` is the exchange after `S`. -/
theorem twistedPowerEquiv_exchange {n : ℕ}
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    {S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val)
    (c : tensor (formalDeformation V τ hD hq) (formalDeformation V τ hD hq) ⟶
      tensor (formalDeformation V τ hD hq) (formalDeformation V τ hD hq))
    (hc : c.toLinearMap = (distribBaseChange ℂ (PowerSeries ℂ) V V).conj
      (seriesEnd ℂ _ (KZ.squareSeries V S.val)))
    (i : Fin (n - 1)) (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq G n (seriesEnd ℂ _ (PowerSeries.C (KZ.exchange V i) *
        seriesAction V n (bracketedExchange Φ E n i).val) y) =
      (powerPair c n i (by omega)).toLinearMap (twistedPowerEquiv V τ hD hq G n y) := by
  have hp : BraidGroup.left i ≠ BraidGroup.right i := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  rw [twistedPowerEquiv_apply, ← Module.End.mul_apply, ← map_mul,
    ← KZ.exchange_pairLeg_mul_nestedTwist hG hS hE hΦ i, map_mul, Module.End.mul_apply,
    coe_legUnit, KZ.C_exchange_mul_seriesAction_pairLeg, twistedPowerEquiv_apply]
  generalize seriesEnd ℂ _ (seriesAction V n (nestedTwist G n).val) y = z
  refine ((formalDeformation V τ hD hq).tensorPowerEquiv n).injective ?_
  refine (LinearEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ (LinearMap.congr_fun
    (tensorPowerEquiv_powerPair c n i (by omega) _ _ hp rfl rfl) _).symm)
  refine (LinearMap.congr_fun (KZ.baseChangeTensorPower_seriesEnd_pairMap
    (KZ.squareSeries V S.val) hp) z).trans ?_
  exact congrArg₂ (fun A t => pairMap A hp t) hc.symm
    (((formalDeformation V τ hD hq).tensorPowerEquiv n).apply_symm_apply _).symm

/-- An equivariant operator at a place becomes its extension at that factor. -/
theorem twistedPowerEquiv_place {n : ℕ} {f : Module.End ℂ V}
    (hf : ∀ x, Commute f (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (φ : formalDeformation V τ hD hq ⟶ formalDeformation V τ hD hq)
    (hφ : φ.toLinearMap = f.baseChange (PowerSeries ℂ)) (j : Fin n)
    (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq G n ((PiTensorProduct.map
        (Pi.mulSingle j f : Fin n → Module.End ℂ V)).baseChange (PowerSeries ℂ) y) =
      (powerSingle φ n j j.isLt).toLinearMap (twistedPowerEquiv V τ hD hq G n y) := by
  have hc : Commute (seriesAction V n (nestedTwist G n).val)
      (PowerSeries.C (KZ.placeEnd V j f)) := PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, coeff_seriesAction]
    exact (commute_placeEnd_placeAction j hf _).symm.eq
  rw [← seriesEnd_C, ← KZ.placeEnd_eq_map, twistedPowerEquiv_apply, ← Module.End.mul_apply,
    ← map_mul, hc.eq, map_mul, Module.End.mul_apply, seriesEnd_C, twistedPowerEquiv_apply]
  generalize seriesEnd ℂ _ (seriesAction V n (nestedTwist G n).val) y = z
  refine ((formalDeformation V τ hD hq).tensorPowerEquiv n).injective ?_
  refine (LinearEquiv.apply_symm_apply _ _).trans (Eq.trans ?_
    (LinearMap.congr_fun (tensorPowerEquiv_powerSingle φ n j j.isLt) _).symm)
  refine Eq.trans ?_ (congrArg₂ (fun A t => PiTensorProduct.map
    (Pi.mulSingle j A : Fin n → Module.End (PowerSeries ℂ) (formalDeformation V τ hD hq).space) t)
    hφ.symm (((formalDeformation V τ hD hq).tensorPowerEquiv n).apply_symm_apply _).symm)
  refine LinearMap.congr_fun (f := (baseChangeTensorPower (PowerSeries ℂ) V n).toLinearMap ∘ₗ
      (KZ.placeEnd V j f).baseChange (PowerSeries ℂ))
    (g := PiTensorProduct.map (Pi.mulSingle j (f.baseChange (PowerSeries ℂ)) :
        Fin n → Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)) ∘ₗ
      (baseChangeTensorPower (PowerSeries ℂ) V n).toLinearMap) ?_ z
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)))
  simp only [KZ.placeEnd_eq_map, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
    PiTensorProduct.map_tprod, baseChangeTensorPower_tprod]
  refine congrArg _ (funext fun a => ?_)
  rcases eq_or_ne a j with rfl | h
  · simp
  · simp [h]

variable (V) in
/-- The extension of an equivariant operator to the deformation. -/
def formalDeformationHom (f : Module.End ℂ V)
    (hf : ∀ x, Commute f (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x)) :
    formalDeformation V τ hD hq ⟶ formalDeformation V τ hD hq :=
  have h : ∀ x, f.baseChange (PowerSeries ℂ) *
      (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x).baseChange (PowerSeries ℂ) =
      (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x).baseChange (PowerSeries ℂ) *
        f.baseChange (PowerSeries ℂ) := fun x => by
    rw [← LinearMap.baseChange_mul, (hf x).eq, LinearMap.baseChange_mul]
  have hmem : ∀ (μ : I → ℤ), ∀ v ∈ lieWeightSpace (D := D) V μ,
      f v ∈ lieWeightSpace (D := D) V μ := fun μ v hv => mem_lieWeightSpace.2 fun i => by
    rw [← Module.End.mul_apply, ← (hf _).eq, Module.End.mul_apply, mem_lieWeightSpace.1 hv i,
      map_smul]
  (τ.deformFunctor hD hq).map
    { toLinearMap := f.baseChange (PowerSeries ℂ)
      map_mem := fun μ y hy => by
        obtain ⟨z, rfl⟩ := hy
        refine ⟨(f.restrict (hmem μ)).baseChange (PowerSeries ℂ) z, ?_⟩
        exact LinearMap.congr_fun (show
          (lieWeightSpace (D := D) V μ).subtype.baseChange (PowerSeries ℂ) ∘ₗ
              (f.restrict (hmem μ)).baseChange (PowerSeries ℂ) =
            f.baseChange (PowerSeries ℂ) ∘ₗ
              (lieWeightSpace (D := D) V μ).subtype.baseChange (PowerSeries ℂ) from
          TensorProduct.AlgebraTensorModule.ext fun a v => rfl) z
      comm_E := fun i (y : PowerSeries ℂ ⊗[ℂ] V) =>
        LinearMap.congr_fun (h (serreGen D ℂ (.E i))) y
      comm_F := fun i (y : PowerSeries ℂ ⊗[ℂ] V) =>
        LinearMap.congr_fun (h (serreGen D ℂ (.F i))) y }

section Singular

variable (D V) in
/-- The vectors of `V^{⊗n}` killed by every `e i` on which the `h i` act by `μ i`. -/
def classicalSingular (n : ℕ) (μ : I → ℤ) : Submodule ℂ (⨂[ℂ] _ : Fin n, V) :=
  ⨅ i, Module.End.eigenspace
      (KZ.blockLie D V Finset.univ (serreGen D ℂ (.H i)))
      (D.weightLattice.coroot i μ : ℂ) ⊓
    LinearMap.ker (KZ.blockLie D V Finset.univ (serreGen D ℂ (.E i)) :
      Module.End ℂ (⨂[ℂ] _ : Fin n, V))

omit [FiniteDimensional ℂ V] in
/-- Membership in the singular vectors of the power. -/
theorem mem_classicalSingular {n : ℕ} {μ : I → ℤ} {x : ⨂[ℂ] _ : Fin n, V} :
    x ∈ classicalSingular D V n μ ↔
      (∀ i, KZ.blockLie D V Finset.univ (serreGen D ℂ (.H i)) x =
        (D.weightLattice.coroot i μ : ℂ) • x) ∧
      ∀ i, KZ.blockLie D V Finset.univ (serreGen D ℂ (.E i)) x = 0 := by
  simp [classicalSingular, forall_and]

omit [FiniteDimensional ℂ V] in
/-- The coefficient of a relation of weights. -/
theorem lie_coeff_series_E (i j : I) (m : ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i)) *
        PowerSeries.coeff m (τ.series (freeE j)) -
      PowerSeries.coeff m (τ.series (freeE j)) *
        UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i)) =
      (D.a i j : ℂ) • PowerSeries.coeff m (τ.series (freeE j)) := by
  have h : HAdic.extend τ.series (PowerSeries.C (freeH i * freeE j - freeE j * freeH i -
      (D.a i j : ℂ) • freeE j)) = 0 := by
    rw [← τ.equiv_mk, (mk_eq_mk_iff.2 (by
      rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_E (d := d) (a := D.a) i j)) :
        FormalQuantumGroup.mk D.a d _ = FormalQuantumGroup.mk D.a d 0), map_zero, map_zero]
  rw [HAdic.extend_apply_C, map_sub, map_sub, map_mul, map_mul, map_smul, τ.series_H] at h
  have hm := congrArg (PowerSeries.coeff m) h
  rw [map_sub, map_sub, map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_smul, sub_eq_zero] at hm
  exact hm

include hD in
omit [FiniteDimensional ℂ V] in
/-- The coefficients of the image of `E j` kill the singular vectors. -/
theorem diagonalAction_coeff_series_E {n : ℕ} {μ : I → ℤ} {v : ⨂[ℂ] _ : Fin n, V}
    (hv : v ∈ classicalSingular D V n μ) (j : I) (m : ℕ) :
    diagonalAction D V n (PowerSeries.coeff m (τ.series (freeE j))) v = 0 := by
  let := LieRingModule.compLieHom (⨂[ℂ] _ : Fin n, V)
    (KZ.blockLie D V (Finset.univ : Finset (Fin n)))
  let := LieModule.compLieHom (⨂[ℂ] _ : Fin n, V)
    (KZ.blockLie D V (Finset.univ : Finset (Fin n)))
  have hπ : LieModule.toEnd ℂ (D.lieAlgebra ℂ) (⨂[ℂ] _ : Fin n, V) =
      KZ.blockLie D V Finset.univ := LieHom.ext fun x => LinearMap.ext fun w => rfl
  obtain ⟨hH, hE⟩ := mem_classicalSingular.1 hv
  rw [diagonalAction, ← hπ]
  refine FormalQuantumGroup.lift_apply_eq_zero_of_pos hD
    (lam := fun i => (D.weightLattice.coroot i μ : ℂ)) hE hH (β := Finsupp.single j 1)
    ⟨j, by simp⟩ fun i => ?_
  rw [CartanDatum.rootLattice_coroot_single, one_mul]
  exact lie_coeff_series_E τ i j m

variable {F : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}

/-- If the twist commutes with the `h i`, the isomorphism carries their diagonal action to the
coroots of the weights. -/
theorem twistedPowerEquiv_weightScalar
    (hF : ∀ (i : I) m, Commute
      (leg (0 : Fin 2) (serreGen D ℂ (.H i)) + leg 1 (serreGen D ℂ (.H i)))
      (PowerSeries.coeff m F.val)) (i : I) {n : ℕ}
    (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n
        ((KZ.blockLie D V Finset.univ (serreGen D ℂ (.H i))).baseChange (PowerSeries ℂ) y) =
      ((formalDeformation V τ hD hq).tensorPower n).weightScalar
        (fun μ => (D.weightLattice.coroot i μ : PowerSeries ℂ))
        (twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y) := by
  set x := legSeries (k := ℂ) (0 : Fin 1)
    (PowerSeries.C (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i)))) with hx
  have e : ∀ N : ℕ, seriesAction V N (legMapSeries (fun _ => some 0) x) =
      PowerSeries.C (KZ.blockLie D V Finset.univ (serreGen D ℂ (.H i))) := fun N =>
    PowerSeries.ext fun m => by
      rw [coeff_seriesAction, coeff_legMapSeries, hx, legSeries, PowerSeries.mapAlgHom_apply,
        PowerSeries.coeff_map, RingHom.coe_coe, placeAction_diagonal, PowerSeries.coeff_C,
        PowerSeries.coeff_C, apply_ite (diagonalAction D V N), map_zero, diagonalAction,
        UniversalEnvelopingAlgebra.lift_ι_apply]
  have h₀ : legMapSeries (fun _ : Fin 0 => some (0 : Fin 1)) x = 0 :=
    PowerSeries.ext fun m => by
      rw [coeff_legMapSeries, hx, legSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
        RingHom.coe_coe, PowerSeries.coeff_C, map_zero]
      split_ifs
      · exact (legMap_apply_leg _ _ _).trans (by simp)
      · rw [map_zero, map_zero]
  rw [twistedPowerEquiv_apply, twistedPowerEquiv_apply, ← seriesEnd_C, ← e n,
    ← Module.End.mul_apply, ← map_mul, ← map_mul,
    nestedTwist_mul_diagonal h₀ (swap_mul_diagonal_H (x := serreGen D ℂ (.H i)) (hF i)) n,
    map_mul, map_mul, Module.End.mul_apply, ← map_one (legSeries (k := ℂ) (0 : Fin 1))]
  exact formalPowerEquiv_nestedSum_H τ hD hq i n _

/-- If the twist preserves the coproduct, the isomorphism carries the diagonal action of the image
of `E i` to `E i`. -/
theorem twistedPowerEquiv_E
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
      (D.lieAlgebra ℂ)) F)) (i : I) {n : ℕ}
    (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n
        (seriesEnd ℂ _ (PowerSeries.map (diagonalAction D V n).toRingHom
          (τ.series (freeE i))) y) =
      ((formalDeformation V τ hD hq).tensorPower n).E i
        (twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y) := by
  set x := legSeries (k := ℂ) (0 : Fin 1) (τ.series (freeE i)) with hx
  have e : seriesAction V n (legMapSeries (fun _ => some 0) x) =
      PowerSeries.map (diagonalAction D V n).toRingHom (τ.series (freeE i)) :=
    PowerSeries.ext fun m => by
      rw [coeff_seriesAction, coeff_legMapSeries, hx, legSeries, PowerSeries.mapAlgHom_apply,
        PowerSeries.coeff_map, RingHom.coe_coe, placeAction_diagonal, PowerSeries.coeff_map]
      rfl
  have h₀ : legMapSeries (fun _ : Fin 0 => some (0 : Fin 1)) x = 0 :=
    PowerSeries.ext fun m => by
      rw [coeff_legMapSeries, hx, legSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
        RingHom.coe_coe, map_zero]
      set ε := (legMap (fun _ : Fin 0 => some (0 : Fin 1))).comp (PiTensorProduct.singleAlgHom
        (R := ℂ) (A := fun _ : Fin 1 =>
          UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) 0)
      change ε (PowerSeries.coeff m (τ.series (freeE i))) = 0
      have hh : ε (UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.H i))) = 0 :=
        (legMap_apply_leg _ _ _).trans (by simp)
      have h2 := congrArg ε (lie_coeff_series_E τ i i m)
      rw [map_sub, map_mul, map_mul, hh, zero_mul, mul_zero, sub_zero, map_smul] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left (by simp [D.a_self])
  rw [twistedPowerEquiv_apply, twistedPowerEquiv_apply, ← e, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, nestedTwist_mul_diagonal h₀ (swap_mul_diagonal_series hs τ.series_H i) n, map_mul,
    map_mul, Module.End.mul_apply]
  exact formalPowerEquiv_nestedSum_E τ hD hq i n _

/-- The series with singular coefficients become the singular vectors. -/
theorem twistedPowerEquiv_mem_singular_iff
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
      (D.lieAlgebra ℂ)) F))
    (hF : ∀ (i : I) m, Commute
      (leg (0 : Fin 2) (serreGen D ℂ (.H i)) + leg 1 (serreGen D ℂ (.H i)))
      (PowerSeries.coeff m F.val))
    (hτ : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
      UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.E i)))
    {n : ℕ} {μ : I → ℤ} (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y ∈
        singular ((formalDeformation V τ hD hq).tensorPower n) μ ↔
      ∀ m, tensorCoeff ℂ _ m y ∈ classicalSingular D V n μ := by
  have : CharZero (PowerSeries ℂ) :=
    charZero_of_injective_ringHom PowerSeries.C_injective
  have hw : twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y ∈
      ((formalDeformation V τ hD hq).tensorPower n).weightSpace μ ↔
      ∀ i m, KZ.blockLie D V Finset.univ (serreGen D ℂ (.H i)) (tensorCoeff ℂ _ m y) =
        (D.weightLattice.coroot i μ : ℂ) • tensorCoeff ℂ _ m y := by
    refine (mem_weightSpace_iff_coroot _).trans (forall_congr' fun i => ?_)
    rw [← twistedPowerEquiv_weightScalar τ hD hq hF i y, ← map_smul,
      (twistedPowerEquiv V τ hD hq _ n).injective.eq_iff]
    have hz : ∀ (z : ℤ) m, tensorCoeff ℂ (⨂[ℂ] _ : Fin n, V) m ((z : PowerSeries ℂ) • y) =
        (z : ℂ) • tensorCoeff ℂ _ m y := fun z m => by
      rw [← map_intCast (PowerSeries.C (R := ℂ)), tensorCoeff_smul,
        Finset.sum_eq_single (0, m) (fun p hp hne => by
          have : p.1 ≠ 0 := fun e => hne (Prod.ext e (by simpa [e] using hp))
          rw [PowerSeries.coeff_C, if_neg this, zero_smul]) (by simp), PowerSeries.coeff_zero_C]
    refine ⟨fun h m => ?_, fun h => tensorCoeff_ext fun m => ?_⟩
    · have := congrArg (tensorCoeff ℂ _ m) h
      rwa [KZ.tensorCoeff_baseChange, hz] at this
    · rw [KZ.tensorCoeff_baseChange, hz, h m]
  have hcoeff : ∀ (i : I) m,
      tensorCoeff ℂ _ m (seriesEnd ℂ _ (PowerSeries.map (diagonalAction D V n).toRingHom
        (τ.series (freeE i))) y) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          diagonalAction D V n (PowerSeries.coeff p.1 (τ.series (freeE i)))
            (tensorCoeff ℂ _ p.2 y) := fun i m => by
    rw [tensorCoeff_seriesEnd]
    exact Finset.sum_congr rfl fun p _ => by rw [PowerSeries.coeff_map]; rfl
  have hdE : ∀ i, ((formalDeformation V τ hD hq).tensorPower n).E i
      (twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y) = 0 ↔
      seriesEnd ℂ _ (PowerSeries.map (diagonalAction D V n).toRingHom
        (τ.series (freeE i))) y = 0 := fun i => by
    rw [← twistedPowerEquiv_E τ hD hq hs i y, LinearEquiv.map_eq_zero_iff]
  rw [mem_singular, hw, forall_congr' hdE]
  refine ⟨fun ⟨hH, hE⟩ m => ?_, fun h => ⟨fun i m => (mem_classicalSingular.1 (h m)).1 i,
    fun i => tensorCoeff_ext fun m => ?_⟩⟩
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      refine mem_classicalSingular.2 ⟨fun i => hH i m, fun i => ?_⟩
      have h := congrArg (tensorCoeff ℂ _ m) (hE i)
      rw [map_zero, hcoeff, Finset.sum_eq_single (0, m) (fun p hp hne => by
        refine diagonalAction_coeff_series_E τ hD (ih p.2 ?_) i p.1
        have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))) (by simp)] at h
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ, diagonalAction,
        UniversalEnvelopingAlgebra.lift_ι_apply] at h
      exact h
  · rw [map_zero, hcoeff]
    exact Finset.sum_eq_zero fun p _ => diagonalAction_coeff_series_E τ hD (h p.2) i p.1

/-- The coefficients of a series that becomes a morphism preserve the singular vectors. -/
theorem coeff_mem_classicalSingular_of_intertwine
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
      (D.lieAlgebra ℂ)) F))
    (hF : ∀ (i : I) m, Commute
      (leg (0 : Fin 2) (serreGen D ℂ (.H i)) + leg 1 (serreGen D ℂ (.H i)))
      (PowerSeries.coeff m F.val))
    (hτ : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
      UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.E i)))
    {n : ℕ} {μ : I → ℤ} {U : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    (f : (formalDeformation V τ hD hq).tensorPower n ⟶ (formalDeformation V τ hD hq).tensorPower n)
    (hU : ∀ y, twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n (seriesEnd ℂ _ U y) =
      f.toLinearMap (twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y))
    (m : ℕ) : ∀ v ∈ classicalSingular D V n μ,
      PowerSeries.coeff m U v ∈ classicalSingular D V n μ := fun v hv => by
  have h1 : ∀ k, tensorCoeff ℂ _ k ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] v) ∈
      classicalSingular D V n μ := fun k => by
    rw [tensorCoeff_tmul]
    exact Submodule.smul_mem _ _ hv
  have h2 := (twistedPowerEquiv_mem_singular_iff τ hD hq hs hF hτ _).2 h1
  have h3 := (singularMap f μ ⟨_, h2⟩).2
  rw [singularMap_apply, ← hU, twistedPowerEquiv_mem_singular_iff τ hD hq hs hF hτ] at h3
  have := h3 m
  rwa [tensorCoeff_seriesEnd, Finset.sum_eq_single (m, 0) (fun p hp hne => by
    have : p.2 ≠ 0 := fun e => hne (Prod.ext (by simpa [e] using hp) e)
    simp [PowerSeries.coeff_one, this]) (by simp), tensorCoeff_tmul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, one_smul] at this

/-- The trace of such a morphism on the singular vectors is the series of the traces. -/
theorem trace_singularMap_eq_mk_trace
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
      (D.lieAlgebra ℂ)) F))
    (hF : ∀ (i : I) m, Commute
      (leg (0 : Fin 2) (serreGen D ℂ (.H i)) + leg 1 (serreGen D ℂ (.H i)))
      (PowerSeries.coeff m F.val))
    (hτ : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
      UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.E i)))
    {n : ℕ} {μ : I → ℤ} {U : PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    (f : (formalDeformation V τ hD hq).tensorPower n ⟶ (formalDeformation V τ hD hq).tensorPower n)
    (hU : ∀ y, twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n (seriesEnd ℂ _ U y) =
      f.toLinearMap (twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n y)) :
    LinearMap.trace (PowerSeries ℂ) _ (singularMap f μ) =
      PowerSeries.mk fun m => LinearMap.trace ℂ (classicalSingular D V n μ)
        ((PowerSeries.coeff m U).restrict
          (coeff_mem_classicalSingular_of_intertwine τ hD hq hs hF hτ f hU m)) := by
  set S := classicalSingular D V n μ
  set e := twistedPowerEquiv V τ hD hq (legUnit ![some 1, some 0] F) n
  let R : PowerSeries (Module.End ℂ S) := PowerSeries.mk fun m => (PowerSeries.coeff m U).restrict
    (coeff_mem_classicalSingular_of_intertwine τ hD hq hs hF hτ f hU m)
  have hcoeff : ∀ (z : PowerSeries ℂ ⊗[ℂ] S) m,
      tensorCoeff ℂ _ m (S.subtype.baseChange (PowerSeries ℂ) z) = (tensorCoeff ℂ S m z : _) :=
    fun z m => KZ.tensorCoeff_baseChange S.subtype z m
  let ε : PowerSeries ℂ ⊗[ℂ] S →ₗ[PowerSeries ℂ]
      singular ((formalDeformation V τ hD hq).tensorPower n) μ :=
    (e.toLinearMap ∘ₗ S.subtype.baseChange (PowerSeries ℂ)).codRestrict _ fun z =>
      (twistedPowerEquiv_mem_singular_iff τ hD hq hs hF hτ _).2 fun m => by
        rw [hcoeff]; exact (tensorCoeff ℂ S m z).2
  have hε : Function.Bijective ε := by
    refine ⟨fun z z' h => tensorCoeff_ext fun m => Subtype.ext ?_, fun x => ?_⟩
    · rw [← hcoeff, ← hcoeff]
      exact congrArg _ (e.injective (congrArg Subtype.val h))
    · obtain ⟨y, hy⟩ := e.surjective x.1
      have hm := (twistedPowerEquiv_mem_singular_iff τ hD hq hs hF hτ y).1 (hy ▸ x.2)
      refine ⟨ofTensorCoeff ℂ S fun m => ⟨_, hm m⟩, Subtype.ext (Eq.trans ?_ hy)⟩
      refine congrArg e (tensorCoeff_ext fun m => ?_)
      rw [hcoeff, tensorCoeff_ofTensorCoeff]
  let ε' := LinearEquiv.ofBijective ε hε
  have hconj : singularMap f μ = ε'.conj (seriesEnd ℂ S R) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := ε'.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    refine Subtype.ext ((singularMap_apply f μ _).trans ?_)
    change f.toLinearMap (e (S.subtype.baseChange (PowerSeries ℂ) z)) =
      e (S.subtype.baseChange (PowerSeries ℂ) (seriesEnd ℂ S R z))
    rw [← hU]
    refine congrArg e (tensorCoeff_ext fun m => ?_)
    rw [hcoeff, tensorCoeff_seriesEnd, tensorCoeff_seriesEnd, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [hcoeff, PowerSeries.coeff_mk]
      rfl
  rw [hconj, LinearMap.trace_conj', trace_seriesEnd]
  exact PowerSeries.ext fun m => by simp [R]; rfl

end Singular

end WeightRepresentation

end Canon

end
