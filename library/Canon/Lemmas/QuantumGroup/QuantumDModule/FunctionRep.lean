/-
The functions on a group as a module over Jordan's algebra of differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The functions on a group as a module over `D_U`

For a group algebra with a ribbon completion whose R-matrix commutes with the group elements in
each leg, for instance any completion of an abelian group algebra, the functions on the group
are a module over `D_U`: a matrix coefficient multiplies and a group element translates
(`exists_functionRep_of_commute`, `exists_functionRep_commGroup`). For a finite abelian group every
endomorphism of the functions comes from `D_U` (`functionRep_surjective`).
-/

noncomputable section

namespace Hopf.RibbonCompletion.FunctionRep

universe u v

open TensorProduct

/-- The map on matrices of a homomorphism of the coefficients. -/
abbrev onEntries {k : Type*} [Field k] {X Y : Type*} [Ring X] [Algebra k X] [Ring Y]
    [Algebra k Y] (φ : X →ₐ[k] Y) (W : Type*) [AddCommGroup W] [Module k W] :
    Module.End k W ⊗[k] X →ₐ[k] Module.End k W ⊗[k] Y :=
  Algebra.TensorProduct.map (AlgHom.id k _) φ

section Entries

variable {k : Type u} [Field k] {U : Type v} [Ring U] [HopfAlgebra k U]

/-- The entries of a matrix after a map of the coefficients. -/
theorem entry_lTensor {W : Type*} [AddCommGroup W] [Module k W] {X Y : Type*} [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y)
    (ω : Module.Dual k (Module.End k W)) (t : Module.End k W ⊗[k] X) :
    entry Y ω (f.lTensor _ t) = f (entry X ω t) :=
  lid_rTensor_lTensor ω f t

/-- The value of an entry of the canonical element at `x` is the entry of `ρ x`. -/
theorem entry_canonicalElement_apply (𝓡 : RibbonCompletion k U) (W : FDRep k U)
    (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)) (x : U) :
    (entry 𝓡.coefficientSpace ω (𝓡.canonicalElement W hW) : Module.Dual k U) x = ω (W.ρ x) := by
  have h := lid_rTensor_canonicalElement 𝓡 (Y := 𝓡.coefficientSpace) LinearMap.id W hW ω
  rw [LinearMap.lTensor_id] at h
  exact congrArg (fun f : 𝓡.coefficientSpace => (f : Module.Dual k U) x) h

end Entries

section Group

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The translation of functions on `G` by the group elements. -/
def translation : MonoidAlgebra k G →ₐ[k] Module.End k (G → k) :=
  MonoidAlgebra.lift k (Module.End k (G → k)) G
    { toFun := fun g => LinearMap.funLeft k k fun p => g⁻¹ * p
      map_one' := LinearMap.ext fun ψ => funext fun p => by simp
      map_mul' := fun a b => LinearMap.ext fun ψ => funext fun p => by
        simp [mul_assoc] }

/-- A matrix coefficient as a function on `G`. -/
def coefficientFun (𝓡 : RibbonCompletion k (MonoidAlgebra k G)) :
    𝓡.coefficientSpace →ₗ[k] G → k :=
  LinearMap.pi fun p =>
    LinearMap.applyₗ (MonoidAlgebra.of k G p) ∘ₗ Submodule.subtype _

variable {k G}

omit [Group G] in
/-- A matrix of functions is determined by its values at the points. -/
theorem eq_of_pushMatrix_eval {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {s t : Module.End k W ⊗[k] (G → k)}
    (h : ∀ p, onEntries (Pi.evalAlgHom k (fun _ : G => k) p) W s =
      onEntries (Pi.evalAlgHom k (fun _ : G => k) p) W t) : s = t := by
  refine lid_rTensor_ext fun ω => funext fun p => ?_
  have := congrArg (entry k ω) (h p)
  rw [map_id_eq_lTensor, map_id_eq_lTensor] at this
  exact (entry_lTensor _ _ _).symm.trans
    (this.trans (entry_lTensor _ _ _))

/-- Sandwiching a matrix between scalar and operator factors multiplies its entries
correspondingly. -/
theorem entry_sandwich {W : Type*} [AddCommGroup W] [Module k W] {X : Type*} [Ring X]
    [Algebra k X] (ω : Module.Dual k (Module.End k W)) (f : Module.End k W) (y : X)
    (t : Module.End k W ⊗[k] X) :
    entry X ω ((f ⊗ₜ[k] (1 : X)) * t * ((1 : Module.End k W) ⊗ₜ[k] y)) =
        entry X (ω ∘ₗ LinearMap.mulLeft k f) t * y ∧
      entry X ω (((1 : Module.End k W) ⊗ₜ[k] y) * t) = y * entry X ω t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, add_mul, map_add, ha.1, hb.1, ha.2, hb.2, and_self]
  | tmul g x =>
    simp [entry, Algebra.TensorProduct.tmul_mul_tmul]

variable (𝓡 : RibbonCompletion k (MonoidAlgebra k G)) (hall : ∀ W, 𝓡.category W)

/-- The matrix of functions `p ↦ ρ p`. -/
def coefficientMatrix (W : FDRep k (MonoidAlgebra k G)) : Module.End k W.V ⊗[k] (G → k) :=
  (coefficientFun k G 𝓡).lTensor _
    (𝓡.canonicalElement W (hall W))

/-- An entry of the coefficient matrix is the matrix coefficient of the representation. -/
theorem entry_coefficientMatrix (W : FDRep k (MonoidAlgebra k G))
    (ω : Module.Dual k (Module.End k W.V)) (p : G) :
    entry (G → k) ω (coefficientMatrix 𝓡 hall W) p = ω (W.ρ (MonoidAlgebra.of k G p)) := by
  have h : entry (G → k) ω (coefficientMatrix 𝓡 hall W) =
      coefficientFun k G 𝓡 (entry _ ω
        (𝓡.canonicalElement W (hall W))) := by
    rw [coefficientMatrix]
    generalize 𝓡.canonicalElement W (hall W) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul f x => simp [entry]
  rw [h]
  exact entry_canonicalElement_apply 𝓡 W (hall W) ω _

/-- At a point the coefficient matrix is the operator of that group element. -/
theorem pushMatrix_eval_coefficientMatrix (W : FDRep k (MonoidAlgebra k G)) (p : G) :
    onEntries (Pi.evalAlgHom k (fun _ : G => k) p) W.V (coefficientMatrix 𝓡 hall W) =
      W.ρ (MonoidAlgebra.of k G p) ⊗ₜ[k] 1 := by
  refine lid_rTensor_ext fun ω => ?_
  rw [map_id_eq_lTensor]
  refine (entry_lTensor _ _ _).trans ?_
  refine (entry_coefficientMatrix 𝓡 hall W ω p).trans ?_
  simp

/-- The coefficient matrix of the trivial representation is one. -/
theorem coefficientMatrix_trivial :
    coefficientMatrix 𝓡 hall (FDRep.trivial k (MonoidAlgebra k G)) = 1 := by
  refine eq_of_pushMatrix_eval fun p => ?_
  refine (pushMatrix_eval_coefficientMatrix 𝓡 hall _ p).trans (Eq.trans ?_ (map_one _).symm)
  rw [Algebra.TensorProduct.one_def]
  congr 1
  exact LinearMap.ext fun c => by simp [trivialRep]

/-- Coefficient matrices multiply to that of the tensor product. -/
theorem coefficientMatrix_tensor (V W : FDRep k (MonoidAlgebra k G)) :
    firstLeg k V.V W.V _ (coefficientMatrix 𝓡 hall V) *
      secondLeg k V.V W.V _ (coefficientMatrix 𝓡 hall W) =
      coefficientMatrix 𝓡 hall (V.tensor W) := by
  refine eq_of_pushMatrix_eval fun p => ?_
  rw [map_mul, map_id_firstLeg, map_id_secondLeg, pushMatrix_eval_coefficientMatrix,
    pushMatrix_eval_coefficientMatrix]
  refine Eq.trans ?_ (pushMatrix_eval_coefficientMatrix 𝓡 hall (V.tensor W) p).symm
  simp [firstLeg, secondLeg, tensorRep, ← map_mul]

/-- The action of the generators of `D_U` on functions. -/
def functionHom :
    TensorAlgebra k
        (𝓡.coefficientSpace × MonoidAlgebra k G) →ₐ[k]
      Module.End k (G → k) :=
  TensorAlgebra.lift k (LinearMap.coprod
    ((Algebra.lmul k (G → k)).toLinearMap ∘ₗ coefficientFun k G 𝓡) (translation k G).toLinearMap)

/-- A generator from the group algebra acts by translation. -/
theorem functionHom_generatorU (x : MonoidAlgebra k G) :
    functionHom 𝓡 (DiffOp.generatorU _ x) = translation k G x := by
  simp [functionHom, DiffOp.generatorU]

/-- The generator matrix acts by multiplication with the coefficient matrix. -/
theorem pushMatrix_functionHom (W : FDRep k (MonoidAlgebra k G)) :
    onEntries (functionHom 𝓡) W.V (DiffOp.generatorMatrix 𝓡 W (hall W)) =
      onEntries (Algebra.lmul k (G → k)) W.V (coefficientMatrix 𝓡 hall W) := by
  simp only [coefficientMatrix, DiffOp.generatorMatrix, map_id_eq_lTensor]
  generalize 𝓡.canonicalElement W (hall W) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f x => simp [functionHom]

/-- Entries commute with the action on functions. -/
theorem functionHom_entry {W : Type u} [AddCommGroup W] [Module k W]
    (ω : Module.Dual k (Module.End k W))
    (t : Module.End k W ⊗[k] TensorAlgebra k
      (𝓡.coefficientSpace × MonoidAlgebra k G)) :
    functionHom 𝓡 (entry _ ω t) = entry _ ω (onEntries (functionHom 𝓡) W t) := by
  rw [map_id_eq_lTensor]
  exact (entry_lTensor (functionHom 𝓡).toLinearMap ω t).symm

/-- An entry of the generator matrix multiplies a function by a matrix coefficient. -/
theorem functionHom_entry_generatorMatrix (W : FDRep k (MonoidAlgebra k G))
    (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k) (p : G) :
    functionHom 𝓡 (entry _ ω (DiffOp.generatorMatrix 𝓡 W (hall W))) ψ p =
      ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p := by
  rw [functionHom_entry, pushMatrix_functionHom, map_id_eq_lTensor]
  refine (congrArg (fun T : Module.End k (G → k) => T ψ p)
    (entry_lTensor (Algebra.lmul k (G → k)).toLinearMap ω
      (coefficientMatrix 𝓡 hall W))).trans ?_
  show entry (G → k) ω (coefficientMatrix 𝓡 hall W) p * ψ p = _
  rw [entry_coefficientMatrix]

include hall in
/-- The generator matrix of the trivial representation acts as one. -/
theorem functionHom_unit (ω : Module.Dual k (Module.End k k)) :
    functionHom 𝓡 (entry _ ω (DiffOp.generatorMatrix 𝓡
        (FDRep.trivial k (MonoidAlgebra k G)) 𝓡.trivial_mem)) =
      functionHom 𝓡 (entry _ ω 1) := by
  rw [functionHom_entry, functionHom_entry]
  refine congrArg _ ((pushMatrix_functionHom 𝓡 hall _).trans ?_)
  rw [coefficientMatrix_trivial, map_one]
  exact (map_one (onEntries (functionHom 𝓡) k)).symm

/-- Moving a translation past a coefficient shifts the coefficient by the group element. -/
theorem functionHom_move_single (W : FDRep k (MonoidAlgebra k G)) (g : G)
    (ω : Module.Dual k (Module.End k W.V)) :
    functionHom 𝓡 (entry _ ω ((W.ρ (MonoidAlgebra.of k G g⁻¹) ⊗ₜ[k] 1) *
        DiffOp.generatorMatrix 𝓡 W (hall W) *
        ((1 : Module.End k W.V) ⊗ₜ[k] DiffOp.generatorU _ (MonoidAlgebra.of k G g)))) =
      translation k G (MonoidAlgebra.of k G g) *
        functionHom 𝓡 (entry _ ω (DiffOp.generatorMatrix 𝓡 W (hall W))) := by
  rw [(entry_sandwich ω _ _ _).1, map_mul, functionHom_generatorU]
  refine LinearMap.ext fun ψ => funext fun p => ?_
  rw [Module.End.mul_apply, functionHom_entry_generatorMatrix]
  rw [show translation k G (MonoidAlgebra.of k G g) = LinearMap.funLeft k k fun p => g⁻¹ * p by
    simp [translation]]
  simp only [Module.End.mul_apply, LinearMap.funLeft_apply, functionHom_entry_generatorMatrix,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [← map_mul, ← map_mul]

/-- The relation moving the group algebra past the generators holds on functions. -/
theorem functionHom_move [𝓡.LOperators]
    (hL : ∀ W hW (y : MonoidAlgebra k G),
      Commute (𝓡.lPlus W hW : Module.End k W.V ⊗[k] MonoidAlgebra k G) (1 ⊗ₜ[k] y))
    (W : FDRep k (MonoidAlgebra k G)) (y : MonoidAlgebra k G)
    (ω : Module.Dual k (Module.End k W.V)) :
    functionHom 𝓡 (entry _ ω (DiffOp.moveRight 𝓡 W
        (hall W) (Coalgebra.comul y))) =
      functionHom 𝓡 (entry _ ω (((1 : Module.End k W.V) ⊗ₜ[k] DiffOp.generatorU _ y) *
        DiffOp.generatorMatrix 𝓡 W (hall W))) := by
  rw [(entry_sandwich ω (1 : Module.End k W.V) _ _).2, map_mul, functionHom_generatorU]
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    refine Eq.trans ?_ (functionHom_move_single 𝓡 hall W g ω)
    congr 2
    have hg : (↑(𝓡.lPlus W (hall W))⁻¹ : Module.End k W.V ⊗[k] MonoidAlgebra k G) *
        (((1 : Module.End k W.V) ⊗ₜ[k] MonoidAlgebra.of k G g) *
          (𝓡.lPlus W (hall W) : Module.End k W.V ⊗[k] MonoidAlgebra k G)) =
        (1 : Module.End k W.V) ⊗ₜ[k] MonoidAlgebra.of k G g := by
      rw [← (hL W (hall W) _).eq, Units.inv_mul_cancel_left]
    simp only [MonoidAlgebra.of_apply] at hg
    simp [DiffOp.moveRight, hg]
  | add a b ha hb => simp only [map_add, ha, hb, add_mul]
  | smul r a ha => simp only [map_smul, ha, smul_mul_assoc]

include hall in
/-- The product of the matrices of functions has the R-matrix of the fusion relation. -/
theorem coefficientMatrix_rMatrix
    (hR : ∀ V W hV hW p, Commute ((V.ρ (MonoidAlgebra.of k G p)).rTensor W.V)
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)))
    (V W : FDRep k (MonoidAlgebra k G)) :
    firstLeg k V.V W.V _ (coefficientMatrix 𝓡 hall V) *
        ((𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        secondLeg k V.V W.V _ (coefficientMatrix 𝓡 hall W) =
      ((𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        coefficientMatrix 𝓡 hall (V.tensor W) := by
  have hs : Commute (firstLeg k V.V W.V _ (coefficientMatrix 𝓡 hall V))
      ((𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] (1 : G → k)) := by
    refine eq_of_pushMatrix_eval fun p => ?_
    rw [map_mul, map_mul, map_id_firstLeg, pushMatrix_eval_coefficientMatrix,
      map_id_tmul_one, firstLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, (hR V W (hall V) (hall W) p).eq]
  rw [hs.eq, mul_assoc]
  exact congrArg _ (coefficientMatrix_tensor 𝓡 hall V W)

/-- The fusion relation holds on functions. -/
theorem functionHom_fusion
    (hR : ∀ V W hV hW p, Commute ((V.ρ (MonoidAlgebra.of k G p)).rTensor W.V)
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)))
    (V W : FDRep k (MonoidAlgebra k G))
    (ω : Module.Dual k (Module.End k (V.V ⊗[k] W.V))) :
    functionHom 𝓡 (entry _ ω
        (firstLeg k V.V W.V _
            (DiffOp.generatorMatrix 𝓡 V (hall V)) *
          ((𝓡.rMatrix V W (hall V) (hall W) :
            Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          secondLeg k V.V W.V _ (DiffOp.generatorMatrix 𝓡 W (hall W)))) =
      functionHom 𝓡 (entry _ ω
        (((𝓡.rMatrix V W (hall V) (hall W) :
            Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          DiffOp.generatorMatrix 𝓡 (V.tensor W) (𝓡.tensor_mem V W (hall V) (hall W)))) := by
  rw [functionHom_entry, functionHom_entry]
  refine congrArg _ ?_
  have h := congrArg (onEntries (Algebra.lmul k (G → k)) (V.V ⊗[k] W.V))
    (coefficientMatrix_rMatrix 𝓡 hall hR V W)
  rw [map_mul, map_mul, map_id_tmul_one, map_id_firstLeg, map_id_secondLeg,
    map_mul, map_id_tmul_one] at h
  refine (map_mul _ _ _).trans ?_
  refine (congrArg (· * _) ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (map_id_firstLeg _ _) (map_id_tmul_one _ _)))).trans ?_
  refine (congrArg (_ * ·) (map_id_secondLeg _ _)).trans ?_
  refine Eq.trans ?_ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (map_id_tmul_one _ _) rfl)).symm
  rw [pushMatrix_functionHom 𝓡 hall V, pushMatrix_functionHom 𝓡 hall W]
  refine h.trans ?_
  congr 1
  exact (pushMatrix_functionHom 𝓡 hall (V.tensor W)).symm

variable [𝓡.LOperators]

include hall in
/-- The action on functions respects every defining relation of `D_U`. -/
theorem functionHom_rel
    (hR : ∀ V W hV hW p, Commute ((V.ρ (MonoidAlgebra.of k G p)).rTensor W.V)
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)))
    (hL : ∀ W hW (y : MonoidAlgebra k G),
      Commute (𝓡.lPlus W hW : Module.End k W.V ⊗[k] MonoidAlgebra k G) (1 ⊗ₜ[k] y)) ⦃a c⦄
        (h : DiffOp.Rel 𝓡 a c) :
    functionHom 𝓡 a = functionHom 𝓡 c := by
  rcases h with ⟨ω, rfl, rfl⟩ | ⟨V, W, hV, hW, ω, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨x, y, rfl, rfl⟩ | ⟨W, hW, x, ω, rfl, rfl⟩
  · exact functionHom_unit 𝓡 hall ω
  · exact functionHom_fusion 𝓡 hall hR V W ω
  · rw [functionHom_generatorU, map_one, map_one]
  · rw [map_mul, functionHom_generatorU, functionHom_generatorU, functionHom_generatorU, map_mul]
  · exact (functionHom_move 𝓡 hall hL W x ω).symm

/-- The functions on a group form a module over `D_U`: a matrix coefficient multiplies and a
group element translates. -/
theorem exists_functionRep_of_commute
    (hR : ∀ V W hV hW p, Commute ((V.ρ (MonoidAlgebra.of k G p)).rTensor W.V)
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)))
    (hL : ∀ W hW (y : MonoidAlgebra k G),
      Commute (𝓡.lPlus W hW : Module.End k W.V ⊗[k] MonoidAlgebra k G) (1 ⊗ₜ[k] y)) :
    ∃ α : 𝓡.DiffOp →ₐ[k] Module.End k (G → k),
      (∀ (g : G) (ψ : G → k) (p : G),
        α (DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 (MonoidAlgebra.of k G g))) ψ p = ψ (g⁻¹ * p)) ∧
      ∀ (W : FDRep k (MonoidAlgebra k G)) (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k)
        (p : G), α (entry _ ω (DiffOp.matA 𝓡 W (hall W))) ψ p =
          ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p := by
  let α : 𝓡.DiffOp →ₐ[k] Module.End k (G → k) :=
    RingQuot.liftAlgHom k ⟨functionHom 𝓡, functionHom_rel 𝓡 hall hR hL⟩
  have hα : ∀ x, α (DiffOp.proj 𝓡 x) = functionHom 𝓡 x := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply k (functionHom 𝓡) (functionHom_rel 𝓡 hall hR hL) x
  refine ⟨α, fun g ψ p => ?_, fun W ω ψ p => ?_⟩
  · rw [hα, functionHom_generatorU]
    simp [translation]
  · refine (congrArg (fun T : Module.End k (G → k) => T ψ p)
      ((congrArg α (entry_lTensor (DiffOp.proj 𝓡).toLinearMap ω _)).trans
        (hα _))).trans ?_
    exact functionHom_entry_generatorMatrix 𝓡 hall W ω ψ p

end Group

section Abelian

variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

/-- For an abelian group the functions form a module over `D_U` for every ribbon completion on
all modules: `B_W` acts as the translations by `(ρ_W ⊗ id) (R₂₁ R)`. -/
theorem exists_functionRep_commGroup (𝓡 : RibbonCompletion k (MonoidAlgebra k G))
    [𝓡.LOperators] (hall : ∀ W, 𝓡.category W) :
    ∃ α : 𝓡.DiffOp →ₐ[k] Module.End k (G → k),
      (∀ (g : G) (ψ : G → k) (p : G),
        α (DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 (MonoidAlgebra.of k G g))) ψ p = ψ (g⁻¹ * p)) ∧
      (∀ (W : FDRep k (MonoidAlgebra k G)) (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k)
        (p : G), α (entry _ ω (DiffOp.matA 𝓡 W (hall W))) ψ p =
          ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p) ∧
      ∀ W, Algebra.TensorProduct.map (AlgHom.id k _) α (DiffOp.matB 𝓡 W (hall W)) =
        Algebra.TensorProduct.map (AlgHom.id k _) (translation k G) (𝓡.monodromy W (hall W)) := by
  have hR : ∀ V W hV hW p, Commute ((V.ρ (MonoidAlgebra.of k G p)).rTensor W.V)
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) := by
    intro V W hV hW p
    have hf : IsRepHom V.ρ V.ρ (V.ρ (MonoidAlgebra.of k G p)) := fun x => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm]
    exact 𝓡.rMatrix_natural_left V W hV hW hV hf
  have hL : ∀ W hW (y : MonoidAlgebra k G),
      Commute (𝓡.lPlus W hW : Module.End k W.V ⊗[k] MonoidAlgebra k G) (1 ⊗ₜ[k] y) := by
    intro W hW y
    generalize (𝓡.lPlus W hW : Module.End k W.V ⊗[k] MonoidAlgebra k G) = t
    induction t using TensorProduct.induction_on with
    | zero => exact Commute.zero_left _
    | add a b ha hb => exact ha.add_left hb
    | tmul f x =>
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
  obtain ⟨α, h₁, h₂⟩ := exists_functionRep_of_commute 𝓡 hall hR hL
  have hι : α.comp (DiffOp.ofU 𝓡) = translation k G := by
    refine AlgHom.ext fun x => ?_
    induction x using MonoidAlgebra.induction_on with
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
    | of g =>
    refine LinearMap.ext fun ψ => funext fun p => ?_
    refine (h₁ g ψ p).trans ?_
    simp [translation]
  refine ⟨α, h₁, h₂, fun W => ?_⟩
  rw [show DiffOp.matB 𝓡 W (hall W) = Algebra.TensorProduct.map (AlgHom.id k _) (DiffOp.ofU 𝓡)
    (𝓡.monodromy W (hall W)) from rfl, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    AlgHom.id_comp, hι]

/-- In that module the coefficients and the group elements generate every endomorphism: `D_U`
is at least as large as `A ⊗ U`. -/
theorem functionRep_surjective [Fintype G] (𝓡 : RibbonCompletion k (MonoidAlgebra k G))
    [𝓡.LOperators] (hall : ∀ W, 𝓡.category W) (α : 𝓡.DiffOp →ₐ[k] Module.End k (G → k))
    (h₁ : ∀ (g : G) (ψ : G → k) (p : G),
      α (DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 (MonoidAlgebra.of k G g))) ψ p = ψ (g⁻¹ * p))
    (h₂ : ∀ (W : FDRep k (MonoidAlgebra k G)) (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k)
      (p : G), α (entry _ ω (DiffOp.matA 𝓡 W (hall W))) ψ p =
        ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p) :
    Function.Surjective α := by
  classical
  intro T
  let W : FDRep k (MonoidAlgebra k G) := ⟨MonoidAlgebra k G, Algebra.lmul k _⟩
  let ω : G → Module.Dual k (Module.End k W.V) := fun a =>
    (MonoidAlgebra.basis G k).coord a ∘ₗ LinearMap.applyₗ (1 : MonoidAlgebra k G)
  have hω : ∀ a p, ω a (W.ρ (MonoidAlgebra.of k G p)) = if p = a then 1 else 0 := fun a p => by
    show (MonoidAlgebra.basis G k).coord a (MonoidAlgebra.single p 1 * 1) = _
    rw [mul_one, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  refine ⟨∑ a, ∑ g, T (Pi.single (g⁻¹ * a) 1) a • (entry _ (ω a) (DiffOp.matA 𝓡 W (hall W)) *
    DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 (MonoidAlgebra.of k G g))),
    LinearMap.ext fun ψ => funext fun p => ?_⟩
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, h₁, h₂, hω, smul_eq_mul]
  rw [Finset.sum_eq_single p (fun a _ ha => by simp [Ne.symm ha])
    (fun h => absurd (Finset.mem_univ p) h)]
  simp only [if_pos, one_mul]
  conv_rhs => rw [pi_eq_sum_univ' ψ]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv (Equiv.inv G |>.trans (Equiv.mulRight p)) _ _ fun g => ?_
  simp [mul_comm]

end Abelian

end Hopf.RibbonCompletion.FunctionRep

end
