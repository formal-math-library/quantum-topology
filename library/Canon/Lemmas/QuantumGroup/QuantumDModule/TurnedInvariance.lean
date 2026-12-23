/-
The invariance equation at the auxiliary module `V*`, turned on the factor `V`.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentOperator
import Canon.Lemmas.QuantumGroup.QuantumDModule.PairContraction

/-!
# The commutator of the loops of the last factor on invariants

On invariant vectors of `(Z ⊗ V) ⊗ M` the commutator `∂_a⁻¹ ∂_b ∂_a ∂_b⁻¹` of the two operators
of the last factor is the monodromy `R₂₁ R` of `Z` and `V` (`commutator_eq_monodromy`): the
invariance at the auxiliary module `V*` turned on the factor `V`. This is the relation of the
closed torus.
-/

universe u v w x

open TensorProduct QuantumDModule

set_option maxSynthPendingDepth 4

noncomputable section

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {M : Type x} [AddCommGroup M] [Module k M]

section Entries

variable {X : Type w} [Ring X] [Algebra k X] (α : X →ₐ[k] Module.End k M) (Z V : FDRep k U)

/-- The endomorphisms of `Z`, as entries on `Z` and `M`. -/
abbrev moduleEntries (M : Type x) [AddCommGroup M] [Module k M] (Z : FDRep k U) :
    Module.End k Z.V →ₐ[k] Module.End k Z.V ⊗[k] Module.End k M :=
  Algebra.TensorProduct.includeLeft

/-- The action of `X` on `M`, as entries on `Z` and `M`. -/
abbrev spaceEntries : X →ₐ[k] Module.End k Z.V ⊗[k] Module.End k M :=
  Algebra.TensorProduct.includeRight.comp α

/-- A leg between the auxiliary strand and `Z` is an inner site. -/
theorem pairSite_auxLeg_module (L : Module.End k (Module.Dual k V.V) ⊗[k] Module.End k Z.V) :
    pairSite k (Module.Dual k V.V) V.V Z.V M
        (auxLeg k (Module.Dual k V.V) V.V (moduleEntries M Z) L) =
      innerSite V.dual Z V M (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := Module.Dual k V.V) (N := Z.V) L) := by
  induction L using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f u =>
    refine TensorProduct.ext' fun (e : Module.Dual k V.V) w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul zv m =>
      induction zv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
      | tmul z v =>
        simp [pairSite, pairEquiv, auxLeg, innerSite, innerEquiv,
          EllipticTower.rTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
          Module.endTensorEndAlgHom_apply]

/-- A leg between the auxiliary strand and `M` is an outer site. -/
theorem pairSite_auxLeg_space (L : Module.End k (Module.Dual k V.V) ⊗[k] X) :
    pairSite k (Module.Dual k V.V) V.V Z.V M
        (auxLeg k (Module.Dual k V.V) V.V (spaceEntries α Z) L) =
      outerSite V.dual Z V α (firstLeg k (Module.Dual k V.V) V.V X L) := by
  induction L using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f u =>
    refine TensorProduct.ext' fun (e : Module.Dual k V.V) w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul zv m =>
      induction zv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
      | tmul z v =>
        simp [pairSite, pairEquiv, auxLeg, outerSite, outerEquiv, actOn, firstLeg_tmul,
          EllipticTower.lTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
          Module.endTensorEndAlgHom_apply]

/-- A leg between the auxiliary strand and the strand `V` is an outer site. -/
theorem pairSite_pairLeg
    (t : Module.End k (Module.Dual k V.V) ⊗[k] Module.End k V.V) :
    pairSite k (Module.Dual k V.V) V.V Z.V M
        (pairLeg k (Module.Dual k V.V) V.V (Module.End k Z.V ⊗[k] Module.End k M) t) =
      outerSite V.dual Z V α ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (M := Module.Dual k V.V) (N := V.V) t) ⊗ₜ[k] 1) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  | tmul f g =>
    refine TensorProduct.ext' fun (e : Module.Dual k V.V) w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul zv m =>
      induction zv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_tmul, tmul_add, map_add, hp, hq]
      | tmul z v =>
        simp [pairSite, pairEquiv, pairLeg, outerSite, outerEquiv, actOn,
          EllipticTower.lTensorAlgHom_eq, LinearEquiv.conjAlgEquiv_apply_apply,
          Module.endTensorEndAlgHom_apply, Algebra.TensorProduct.one_def]

/-- An element of `End V ⊗ X` on the last factor of `(Z ⊗ V) ⊗ M` and `M`. -/
def lastSite : Module.End k V.V ⊗[k] X →ₐ[k] Module.End k ((Z.V ⊗[k] V.V) ⊗[k] M) :=
  ((TensorProduct.assoc k Z.V V.V M).symm.conjAlgEquiv k).toAlgHom.comp
    ((Module.End.lTensorAlgHom k (V.V ⊗[k] M) Z.V).comp (actOn k V.V X α))

/-- An idle leg with entries on `M` acts as the last-factor operator. -/
theorem vectorSite_space (L : Module.End k V.V ⊗[k] X) :
    vectorSite k V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k _) (spaceEntries α Z) L) =
      lastSite α Z V L := by
  induction L using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul g x =>
    refine TensorProduct.ext' fun zv m => ?_
    induction zv using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
    | tmul z v =>
      simp [vectorSite, lastSite, actOn, EllipticTower.lTensorAlgHom_eq,
        LinearEquiv.conjAlgEquiv_apply_apply, Module.endTensorEndAlgHom_apply]

/-- An idle leg with entries on `Z` acts as an exchanged two-factor operator. -/
theorem vectorSite_module (L : Module.End k V.V ⊗[k] Module.End k Z.V) :
    vectorSite k V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k _) (moduleEntries M Z) L) =
      LinearMap.rTensor M ((TensorProduct.comm k V.V Z.V).conj
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) L)) := by
  induction L using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]
  | tmul g u =>
    refine TensorProduct.ext' fun zv m => ?_
    induction zv using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
    | tmul z v =>
      simp [vectorSite, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply,
        Module.endTensorEndAlgHom_apply]

/-- A constant idle leg acts on the factor `V`. -/
theorem vectorSite_tmul_one (g : Module.End k V.V) :
    vectorSite k V.V Z.V M (g ⊗ₜ[k] (1 : Module.End k Z.V ⊗[k] Module.End k M)) =
      LinearMap.rTensor M (LinearMap.lTensor Z.V g) := by
  refine TensorProduct.ext' fun zv m => ?_
  induction zv using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
  | tmul z v =>
    simp [vectorSite, LinearEquiv.conjAlgEquiv_apply_apply, Module.endTensorEndAlgHom_apply,
      Algebra.TensorProduct.one_def]

/-- An idle site of a matrix with entries through a homomorphism is an idle leg. -/
theorem idleSite_map {Y : Type*} [Ring Y] [Algebra k Y]
    (φ : Y →ₐ[k] Module.End k Z.V ⊗[k] Module.End k M) (L : Module.End k V.V ⊗[k] Y) :
    idleSite k (Module.Dual k V.V) V.V Z.V M (Algebra.TensorProduct.map (AlgHom.id k _) φ L) =
      idleLeg k (Module.Dual k V.V) V.V φ L := by
  induction L using TensorProduct.induction_on with
  | zero => simp
  | tmul g y => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The entries on `Z` commute with those on `M`. -/
theorem commute_entries (x : X) (u : Module.End k Z.V) :
    Commute (spaceEntries α Z x) (moduleEntries M Z u) := by
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, commute_iff_eq,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Entries

variable (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M) (Z V : FDRep k U)

set_option maxHeartbeats 1000000 in
/-- The moment map at `V*` on `(Z ⊗ V) ⊗ M` as a word in the legs. -/
theorem momentOperator_dual_eq_word (hZ : 𝓡.category Z) (hV : 𝓡.category V) :
    𝓡.momentOperator α V.dual (Z.tensor V) (𝓡.dual_mem V hV) (𝓡.tensor_mem Z V hZ hV) =
      pairSite k (Module.Dual k V.V) V.V Z.V M
        (auxLeg k (Module.Dual k V.V) V.V (moduleEntries M Z)
            (𝓡.pairS V.dual Z (𝓡.dual_mem V hV) hZ).val *
          pairLeg k (Module.Dual k V.V) V.V (Module.End k Z.V ⊗[k] Module.End k M)
            (dualPairS 𝓡 V hV).val *
          auxLeg k (Module.Dual k V.V) V.V (spaceEntries α Z)
            (𝓡.momentMatrix V.dual (𝓡.dual_mem V hV)
              (EllipticDouble.matA 𝓡 V.dual (𝓡.dual_mem V hV))
              (EllipticDouble.matB 𝓡 V.dual (𝓡.dual_mem V hV))) *
          pairLeg k (Module.Dual k V.V) V.V (Module.End k Z.V ⊗[k] Module.End k M)
            (dualPairR 𝓡 V hV).val *
          auxLeg k (Module.Dual k V.V) V.V (moduleEntries M Z)
            (𝓡.pairR V.dual Z (𝓡.dual_mem V hV) hZ).val) := by
  have hd := 𝓡.dual_mem V hV
  rw [momentOperator, map_mul (auxSite V.dual α (Z.tensor V)),
    map_mul (auxSite V.dual α (Z.tensor V)), auxSite_rMatrix_tensor V.dual Z V α hd hZ hV,
    auxSite_rMatrixSwap_tensor V.dual Z V α hd hZ hV,
    show auxSite V.dual α (Z.tensor V)
        (firstLeg k V.dual.V (Z.tensor V).V 𝓡.EllipticDouble _) = _ from
      auxSite_firstLeg V.dual Z V α (𝓡.momentMatrix V.dual hd
        (EllipticDouble.matA 𝓡 V.dual hd) (EllipticDouble.matB 𝓡 V.dual hd)),
    ← map_pairS 𝓡 V.dual Z hd hZ, ← map_pairS 𝓡 V.dual V hd hV, ← map_pairR, ← map_pairR,
    map_mul, map_mul, map_mul, map_mul, pairSite_auxLeg_module, pairSite_auxLeg_module,
    pairSite_auxLeg_space, pairSite_pairLeg α, pairSite_pairLeg α]
  simp only [mul_assoc]
  rfl

set_option maxHeartbeats 1000000 in
/-- The invariance at `V*`, turned on the factor `V`. -/
theorem turned_invariance (hZ : 𝓡.category Z) (hV : 𝓡.category V)
    (μ : (Module.End k V.V ⊗[k] 𝓡.EllipticDouble)ˣ)
    (hμ : μ.val = 𝓡.momentMatrix V hV (EllipticDouble.matA 𝓡 V hV) (EllipticDouble.matB 𝓡 V hV))
    {z : (Z.V ⊗[k] V.V) ⊗[k] M}
    (hz : ∀ e : V.dual.V, 𝓡.momentOperator α V.dual (Z.tensor V) (𝓡.dual_mem V hV)
      (𝓡.tensor_mem Z V hZ hV) (e ⊗ₜ[k] z) = e ⊗ₜ[k] z) :
    vectorSite k V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (moduleEntries M Z)
            ((𝓡.pairR V Z hV hZ)⁻¹).val *
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (spaceEntries α Z)
            (μ⁻¹).val) z =
      vectorSite k V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (moduleEntries M Z)
            (𝓡.pairS V Z hV hZ).val *
          ((𝓡.ribbon V hV * 𝓡.ribbon V hV)⁻¹).val ⊗ₜ[k]
            (1 : Module.End k Z.V ⊗[k] Module.End k M)) z := by
  have ha := EllipticDouble.isFusionFamily_matA 𝓡
  have hb := EllipticDouble.isFusionFamily_matB 𝓡
  have hd := 𝓡.dual_mem V hV
  let P := Module.Dual k V.V
  let φU := moduleEntries M Z
  let φX := spaceEntries α Z
  obtain ⟨μd, hμd⟩ := momentMatrix_isUnit ha hb V.dual hd
  let sZ := Units.map (auxLeg k P V.V φU).toMonoidHom (𝓡.pairS V.dual Z hd hZ)
  let rZ := Units.map (auxLeg k P V.V φU).toMonoidHom (𝓡.pairR V.dual Z hd hZ)
  let sV := Units.map (pairLeg k P V.V (Module.End k Z.V ⊗[k] Module.End k M)).toMonoidHom
    (dualPairS 𝓡 V hV)
  let rV := Units.map (pairLeg k P V.V (Module.End k Z.V ⊗[k] Module.End k M)).toMonoidHom
    (dualPairR 𝓡 V hV)
  let m := Units.map (auxLeg k P V.V φX).toMonoidHom μd
  let mv := Units.map
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) φX).toMonoidHom μ
  have hinv : ∀ e : Module.Dual k V.V, pairSite k P V.V Z.V M
      (sZ * sV * m * rV * rZ).val (e ⊗ₜ[k] z) = e ⊗ₜ[k] z := by
    intro e
    refine Eq.trans ?_ (hz e)
    rw [momentOperator_dual_eq_word α Z V hZ hV, ← hμd]
    rfl
  have hfus : contractPair (contractLeft k V.V) _
      ((rV⁻¹ * m * rV).val * idleSite k P V.V Z.V M mv.val) =
        contractPair (contractLeft k V.V) _ 1 := by
    have h := 𝓡.contractPair_moment V hV ha hb (EllipticDouble.cross_matB_matA 𝓡) φX
    rw [← hμd, ← hμ, ← idleSite_map Z V φX μ.val] at h
    simp only [Units.val_mul]
    exact h
  have hmono : contractPair (contractLeft k V.V) _ ((sV * rV)⁻¹).val =
      contractPair (contractLeft k V.V) _ (idleSite k P V.V Z.V M
        (((𝓡.ribbon V hV * 𝓡.ribbon V hV)⁻¹).val ⊗ₜ[k] 1)) := by
    rw [show (sV * rV)⁻¹ = Units.map (pairLeg k P V.V _).toMonoidHom
      (dualPairS 𝓡 V hV * dualPairR 𝓡 V hV)⁻¹ by rw [map_inv, map_mul]]
    exact 𝓡.contractPair_monodromy V hV
  have hrZ : contractPair (contractLeft k V.V) _ rZ.val =
      contractPair (contractLeft k V.V) _ (idleSite k P V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) φU
          ((𝓡.pairR V Z hV hZ)⁻¹).val)) := by
    rw [idleSite_map Z V φU ((𝓡.pairR V Z hV hZ)⁻¹).val]
    exact 𝓡.contractPair_pairR V Z hV hZ φU
  have hsZ : contractPair (contractLeft k V.V) _ (sZ⁻¹).val =
      contractPair (contractLeft k V.V) _ (idleSite k P V.V Z.V M
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) φU
          (𝓡.pairS V Z hV hZ).val)) := by
    rw [idleSite_map Z V φU (𝓡.pairS V Z hV hZ).val,
      show sZ⁻¹ = Units.map (auxLeg k P V.V φU).toMonoidHom (𝓡.pairS V.dual Z hd hZ)⁻¹ from
        (map_inv _ _).symm]
    exact 𝓡.contractPair_pairS V Z hV hZ φU
  have hmrZ : Commute (idleSite k P V.V Z.V M mv.val) rZ.val := by
    change Commute (idleSite k P V.V Z.V M
      (Algebra.TensorProduct.map (AlgHom.id k _) φX μ.val)) _
    rw [idleSite_map Z V φX μ.val]
    exact commute_idleLeg_auxLeg φX φU (commute_entries α Z) _ _
  have hnsZ : Commute (idleSite k P V.V Z.V M
      (((𝓡.ribbon V hV * 𝓡.ribbon V hV)⁻¹).val ⊗ₜ[k] 1)) sZ.val := by
    rw [← map_one φX, ← AlgHom.id_apply (R := k) ((𝓡.ribbon V hV * 𝓡.ribbon V hV)⁻¹).val,
      ← Algebra.TensorProduct.map_tmul, idleSite_map]
    exact commute_idleLeg_auxLeg φX φU (commute_entries α Z) _ _
  have hε : Function.Surjective (TensorProduct.curry (contractLeft k V.V)) := fun f => ⟨f, rfl⟩
  exact turn_invariant (contractLeft k V.V) hε sZ sV m rV rZ mv _ _ _ hinv hfus hmono
    hrZ hsZ hmrZ hnsZ

set_option maxHeartbeats 1000000 in
/-- **The commutator of the operators of the last factor is the monodromy on invariants**. -/
theorem commutator_eq_monodromy (hZ : 𝓡.category Z) (hV : 𝓡.category V)
    (A B : (Module.End k ((Z.V ⊗[k] V.V) ⊗[k] M))ˣ)
    (hA : A.val = (TensorProduct.assoc k Z.V V.V M).symm.conj
      ((actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matA 𝓡 V hV)).lTensor Z.V))
    (hB : B.val = (TensorProduct.assoc k Z.V V.V M).symm.conj
      ((actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 V hV)).lTensor Z.V))
    {z : (Z.V ⊗[k] V.V) ⊗[k] M}
    (hz : ∀ e : V.dual.V, 𝓡.momentOperator α V.dual (Z.tensor V) (𝓡.dual_mem V hV)
      (𝓡.tensor_mem Z V hZ hV) (e ⊗ₜ[k] z) = e ⊗ₜ[k] z) :
    (A⁻¹ * B * A * B⁻¹).val z =
      LinearMap.rTensor M ((𝓡.rMatrixSwap Z V hZ hV * 𝓡.rMatrix Z V hZ hV).val) z := by
  have ha := EllipticDouble.isFusionFamily_matA 𝓡
  have hb := EllipticDouble.isFusionFamily_matB 𝓡
  obtain ⟨a', ha'⟩ := ha.isUnit V hV
  obtain ⟨b', hb'⟩ := hb.isUnit V hV
  let ν2 : (Module.End k V.V)ˣ := 𝓡.ribbon V hV * 𝓡.ribbon V hV
  let c : (Module.End k V.V ⊗[k] 𝓡.EllipticDouble)ˣ :=
    Units.map (Algebra.TensorProduct.includeLeft :
      Module.End k V.V →ₐ[k] Module.End k V.V ⊗[k] 𝓡.EllipticDouble).toMonoidHom ν2
  have hμ : (c * (b' * a'⁻¹ * b'⁻¹ * a')).val =
      𝓡.momentMatrix V hV (EllipticDouble.matA 𝓡 V hV) (EllipticDouble.matB 𝓡 V hV) := by
    rw [momentMatrix, ← ha', ← hb', Ring.inverse_unit, Ring.inverse_unit]
    rfl
  have key := turned_invariance α Z V hZ hV _ hμ hz
  let G := Units.map (lastSite (M := M) α Z V).toMonoidHom
  let ρ₂ := Units.map
    (Module.End.rTensorAlgHom k (Z.V ⊗[k] V.V) M).toMonoidHom
  let S := ρ₂ (𝓡.rMatrixSwap Z V hZ hV)
  let R := ρ₂ (𝓡.rMatrix Z V hZ hV)
  let L := Units.map (Module.End.lTensorAlgHom k V.V Z.V).toMonoidHom
  have hA' : A = G a' := Units.ext (hA.trans (by rw [← ha']; rfl))
  have hB' : B = G b' := Units.ext (hB.trans (by rw [← hb']; rfl))
  have hν : IsRepHom V.ρ V.ρ ν2.val :=
    (𝓡.ribbon_isRepHom V hV).comp (𝓡.ribbon_isRepHom V hV)
  have hGc : G c⁻¹ = ρ₂ (L ν2⁻¹) := by
    refine Units.ext ?_
    change lastSite α Z V ((ν2⁻¹).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble)) = _
    rw [← vectorSite_space, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      vectorSite_tmul_one]
    rfl
  have hNS : Commute (ρ₂ (L ν2⁻¹)) S := by
    refine Commute.map (f := ρ₂) ?_
    rw [map_inv]
    exact (show Commute (L ν2) (𝓡.rMatrixSwap Z V hZ hV) from
      Units.ext (𝓡.rMatrixSwap_natural_right Z V hZ hV hV hν)).inv_left
  have hNR : Commute (ρ₂ (L ν2⁻¹)) R := by
    refine Commute.map (f := ρ₂) ?_
    rw [map_inv]
    exact (show Commute (L ν2) (𝓡.rMatrix Z V hZ hV) from
      Units.ext (𝓡.rMatrix_natural_right Z V hZ hV hV hν)).inv_left
  have hcomm : ∀ (u : (Module.End k V.V ⊗[k] 𝓡.EllipticDouble)ˣ),
      (LinearMap.llcomp k V.V V.V V.V ν2.val).rTensor 𝓡.EllipticDouble u.val =
        (LinearMap.lcomp k V.V ν2.val).rTensor 𝓡.EllipticDouble u.val →
          Commute (G c⁻¹) (G u) := fun u h => by
    rw [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h
    exact ((show Commute c u from Units.ext h).inv_left).map G
  have hNA : Commute (G c⁻¹) (G a') :=
    hcomm a' (by rw [ha']; exact ha.natural V V hV hV _ hν)
  have hNB : Commute (G c⁻¹) (G b') :=
    hcomm b' (by rw [hb']; exact hb.natural V V hV hV _ hν)
  have e0 : vectorSite k V.V Z.V M
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (spaceEntries α Z)
        ((c * (b' * a'⁻¹ * b'⁻¹ * a'))⁻¹).val) = (A⁻¹ * B * A * B⁻¹ * G c⁻¹).val := by
    rw [vectorSite_space, hA', hB']
    refine (show _ = (G (c * (b' * a'⁻¹ * b'⁻¹ * a'))⁻¹).val from rfl).trans (congrArg Units.val ?_)
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  have eS : (TensorProduct.comm k V.V Z.V).conj (Module.endTensorEndAlgHom (R := k) (S := k)
      (A := k) ((𝓡.pairR V Z hV hZ)⁻¹).val) = ((𝓡.rMatrixSwap Z V hZ hV)⁻¹).val := by
    rw [rMatrixSwap, ← map_pairR, ← map_inv, ← map_inv]
    rfl
  have eR : (TensorProduct.comm k V.V Z.V).conj (Module.endTensorEndAlgHom (R := k) (S := k)
      (A := k) (𝓡.pairS V Z hV hZ).val) = (𝓡.rMatrix Z V hZ hV).val := by
    refine (congrArg (fun u => (TensorProduct.comm k V.V Z.V).conj (Units.val u))
      (𝓡.map_pairS V Z hV hZ)).trans (TensorProduct.ext' fun x y => ?_)
    simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
  rw [map_mul, map_mul, e0, vectorSite_module, vectorSite_module, vectorSite_tmul_one,
    eR, eS] at key
  have key₁ : (S⁻¹ * (A⁻¹ * B * A * B⁻¹ * G c⁻¹)).val z = (R * G c⁻¹).val z := by
    rw [hGc]; rw [hGc] at key; exact key
  have hC : Commute (G c⁻¹) (A⁻¹ * B * A * B⁻¹) := by
    rw [hA', hB']
    exact ((hNA.inv_right.mul_right hNB).mul_right hNA).mul_right hNB.inv_right
  rw [← hGc] at hNS hNR
  rw [← hC.eq, ← mul_assoc S⁻¹, ← hNS.inv_right.eq, mul_assoc (G c⁻¹), ← hNR.eq] at key₁
  have key' := congrArg (S * (G c⁻¹)⁻¹).val key₁
  simp only [← Module.End.mul_apply, ← Units.val_mul] at key'
  rw [show S * (G c⁻¹)⁻¹ * (G c⁻¹ * (S⁻¹ * (A⁻¹ * B * A * B⁻¹))) = A⁻¹ * B * A * B⁻¹ by group,
    show S * (G c⁻¹)⁻¹ * (G c⁻¹ * R) = S * R by group] at key'
  refine key'.trans ?_
  rw [← map_mul]
  rfl

end Hopf.RibbonCompletion

end
