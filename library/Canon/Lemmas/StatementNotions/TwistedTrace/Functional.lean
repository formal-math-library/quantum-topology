/-
The invariant functional of the algebra of a loop over a point.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# The invariant functional of the algebra of a loop over a point

An integral of the small quantum group takes an object to a pull-back, on which the loop has the
values of the point.  So the loop times the integral is a matrix of numbers, and the algebra of the
loop over the point has a functional with these values.

* `StatementNotions.TwistedTrace.IsFibre.exists_functional`: the functional.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Matrices

variable {k : Type*} [Field k] {U U' B B' : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U'] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

/-- The matrix `f m r` on `U'`, for a matrix `m` on `U`. -/
def sandwich (B : Type*) [Ring B] [Algebra k B] (f : U →ₗ[k] U') (r : U' →ₗ[k] U) :
    Module.End k U ⊗[k] B →ₗ[k] Module.End k U' ⊗[k] B :=
  (LinearMap.lcomp k U' r).rTensor B ∘ₗ afterMap B f

@[simp]
theorem sandwich_tmul (f : U →ₗ[k] U') (r : U' →ₗ[k] U) (e : Module.End k U) (b : B) :
    sandwich B f r (e ⊗ₜ[k] b) = (f ∘ₗ e ∘ₗ r) ⊗ₜ[k] b :=
  rfl

theorem map_sandwich (F : B →ₐ[k] B') (f : U →ₗ[k] U') (r : U' →ₗ[k] U)
    (m : Module.End k U ⊗[k] B) :
    Algebra.TensorProduct.map (AlgHom.id k _) F (sandwich B f r m) =
      sandwich B' f r (Algebra.TensorProduct.map (AlgHom.id k _) F m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An intertwined matrix times a map through `f`. -/
theorem mul_comp_tmul_eq {f : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B} (h : EndIntertwines f m m') (r : U' →ₗ[k] U) :
    m' * ((f ∘ₗ r) ⊗ₜ[k] 1) = sandwich B f r m := by
  have h2 : ∀ x : Module.End k U' ⊗[k] B, (LinearMap.lcomp k U' r).rTensor B (beforeMap B f x) =
      x * ((f ∘ₗ r) ⊗ₜ[k] 1) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  exact (h2 _).symm.trans (congrArg _ h.symm)

/-- Matrices are determined by their action on the first factor of the product with the field. -/
theorem leftFactor_injective : Function.Injective (leftFactor k : Module.End k U ⊗[k] B → _) := by
  let e := TensorProduct.rid k U
  refine Function.LeftInverse.injective
    (g := sandwich B e.toLinearMap e.symm.toLinearMap) fun m => ?_
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b =>
    refine congrArg (· ⊗ₜ[k] b) (LinearMap.ext fun u => ?_)
    change e (f.rTensor k (e.symm u)) = f u
    simp [e]
  | add x y hx hy => simp only [map_add, hx, hy]

end Matrices

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]

/-- A left integral of the small quantum group takes an object to a pull-back. -/
theorem exists_pullFree_comp_eq {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t)
    (V : FreeLusztigRep G ℂ q) :
    ∃ (F : ClassicalRep G ℂ) (_ : Module.Finite ℂ F.V) (i : pullFree hq.1 F ⟶ V)
      (r : V.obj.V →ₗ[ℂ] (pullFree hq.1 F).obj.V), Function.Injective i.hom.1 ∧
        i.hom.1 ∘ₗ r = rep V t := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let V' : LocallyFiniteLusztigRep G ℂ q := ⟨V.obj, SmallImage.isLocallyFiniteDim_free V⟩
  let F : ClassicalRep G ℂ := ReductiveDatum.frobeniusPushforwardRep hq.1 V'
  have hF : Module.Finite ℂ F.V :=
    Module.Finite.of_injective V.obj.smallInvariants.subtype Subtype.val_injective
  have hmem : ∀ w, rep V t w ∈ V.obj.smallInvariants := fun w a ha => by
    have h := LinearMap.congr_fun (congrArg (rep V) (ht (Ideal.Quotient.mk _ ⟨a, ha⟩))) w
    rw [map_mul, map_smul] at h
    exact h.trans (congrArg (· • rep V t w) (counit_coe G q ⟨a, ha⟩).symm)
  exact ⟨F, hF, ObjectProperty.homMk ⟨_, ReductiveDatum.subtype_mem_hom hq.1 V'⟩,
    (rep V t).codRestrict V.obj.smallInvariants hmem, Subtype.val_injective, rfl⟩

variable {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- On a pull-back the loop has the values of the point. -/
theorem IsFibre.apply_pullFree (hX : IsFibre D π X) (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] :
    X (pullFree hq.1 F) = loopPoint hq.1 ((Algebra.ofId ℂ C).comp π) 1 F := by
  let z : NaturalFamily G ℂ q C := ⟨X, fun _ _ f => hX.isLoopFamily.natural f⟩
  have h1 := productValue_unit z (pullFree hq.1 F)
  have h2 := hX.isPointLinear.tensor F (𝟙_ _)
  have h3 : rightFactor (pullFree hq.1 F).obj.V (X (𝟙_ (FreeLusztigRep G ℂ q))) = 1 :=
    (congrArg _ hX.isLoopFamily.unit).trans (rightFactor (pullFree hq.1 F).obj.V).map_one'
  rw [h3, mul_one] at h2
  have h4 : leftFactor ℂ (X (pullFree hq.1 F)) =
      leftFactor ℂ (loopPoint hq.1 ((Algebra.ofId ℂ C).comp π) 1 F) := h1.symm.trans h2
  exact leftFactor_injective h4

/-- The matrix of the point of a loop is invertible. -/
theorem exists_mul_eq_one_of_loopPoint {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    {F : ClassicalRep G ℂ} [Module.Finite ℂ F.V] {y : Module.End ℂ (pullFree hq.1 F).obj.V}
    (hy : loopPoint hq.1 π 1 F = y ⊗ₜ[ℂ] (1 : ℂ)) : ∃ z, z * y = 1 := by
  let P := invertedPoint G 1 (placeEquiv (1 : Fin (2 * 1)))
  let z : Module.End ℂ (pullFree hq.1 F).obj.V ⊗[ℂ] ℂ :=
    Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ F.V)) π (pointMatrix F P⁻¹)
  have h : z * loopPoint hq.1 π 1 F = 1 := by
    have h1 : pointMatrix F P⁻¹ * pointMatrix F P = 1 := by
      rw [← pointMatrix_mul, inv_mul_cancel, pointMatrix_one]
    have h2 := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ F.V)) π) h1
    rw [map_mul, map_one] at h2
    exact h2
  refine ⟨Algebra.TensorProduct.rid ℂ ℂ _ z, ?_⟩
  have h3 := congrArg (Algebra.TensorProduct.rid ℂ ℂ (Module.End ℂ (pullFree hq.1 F).obj.V)) h
  rw [hy, map_mul, map_one, Algebra.TensorProduct.rid_tmul, one_smul] at h3
  exact h3

variable {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}

/-- **The invariant functional** of the algebra of a loop over a point. -/
theorem IsFibre.exists_functional (hX : IsFibre D π X)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D 1 Fr)
    {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t) (ht' : Hopf.IsRightIntegral ℂ t) :
    ∃ (w : Module.Dual ℂ C) (ω : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V),
      (∀ V, X V * (rep V t ⊗ₜ[ℂ] 1) = ω V ⊗ₜ[ℂ] 1) ∧
      (∀ V, w.lTensor _ (X V) = ω V ⊗ₜ[ℂ] 1) ∧
      (∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
        rep V h * ω V = Coalgebra.counit (R := ℂ) h • ω V ∧
          ω V * rep V h = Coalgebra.counit (R := ℂ) h • ω V) ∧ (t ≠ 0 → w ≠ 0) := by
  choose F hF i r hi hr using exists_pullFree_comp_eq ht
  have hy : ∀ V, ∃ y : Module.End ℂ (pullFree hq.1 (F V)).obj.V,
      loopPoint hq.1 π 1 (F V) = y ⊗ₜ[ℂ] (1 : ℂ) := fun V =>
    ⟨TensorProduct.rid ℂ (Module.End ℂ (pullFree hq.1 (F V)).obj.V) (loopPoint hq.1 π 1 (F V)),
      ((TensorProduct.rid ℂ _).symm_apply_apply _).symm⟩
  choose y hy using hy
  let ω : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V := fun V => (i V).hom.1 ∘ₗ y V ∘ₗ r V
  -- the averaged loop
  obtain ⟨Z, hZ, hZt⟩ := exists_average hD hFr ht 1
  have hZω : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) π (Z V) = ω V ⊗ₜ[ℂ] 1 := fun V => by
    let u := loopPoint hq.1 (AlgHom.id ℂ (FramedRing (ClassicalFunctions G) 1)) 1 (F V)
    have h1 : Z V = sandwich _ (i V).hom.1 (r V) u := by
      refine Module.Flat.lTensor_preserves_injective_linearMap (M := Module.End ℂ V.obj.V)
        Fr.toLinearMap (injective_of_isFrobeniusMap hFr) ?_
      refine (hZt V).trans (Eq.trans ?_ (map_sandwich Fr _ _ u).symm)
      rw [← hr, ← loopPoint_comp, AlgHom.comp_id, loopPoint_eq_loopMatrix hq.1 hFr]
      exact mul_comp_tmul_eq (intertwines_loopMatrix (orderedLoop 1) (i V)) (r V)
    rw [h1, map_sandwich, ← loopPoint_comp, AlgHom.comp_id, hy]
    rfl
  obtain ⟨w, hw⟩ := hX.exists_dual _ (hZ.map π)
  have hw' : ∀ V, w.lTensor _ (X V) = ω V ⊗ₜ[ℂ] 1 := fun V => by
    have : Module.Finite ℂ V.obj.V := V.property.1
    have h1 : ∀ (m : Module.End ℂ V.obj.V ⊗[ℂ] C) ξ,
        entriesOf (w.lTensor _ m) ξ = w (entriesOf m ξ) := fun m ξ => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => rw [LinearMap.lTensor_tmul, entriesOf_tmul, entriesOf_tmul, map_smul]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    refine eq_of_entriesOf fun ξ => ?_
    rw [h1, hw, hZω]
  refine ⟨w, ω, fun V => ?_, hw', fun V h => ⟨?_, ?_⟩, fun ht0 hw0 => ?_⟩
  · rw [← hr, mul_comp_tmul_eq (hX.isLoopFamily.natural (i V)) (r V), hX.apply_pullFree,
      loopPoint_comp, hy, Algebra.TensorProduct.map_tmul, map_one, sandwich_tmul]
    rfl
  · have h1 := comp_rep (i V) h
    have h2 : rep (pullFree hq.1 (F V)) h = Coalgebra.counit (R := ℂ) h • LinearMap.id :=
      LinearMap.ext fun v => rep_apply_of_mem_smallInvariants
        ((IsFrobeniusMap.smallInvariants_pullFree hq.1 (F V)).ge Submodule.mem_top) h
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← h1, h2, LinearMap.comp_smul,
      LinearMap.comp_id, LinearMap.smul_comp]
  · have h1 : r V ∘ₗ rep V h = Coalgebra.counit (R := ℂ) h • r V := by
      refine LinearMap.ext fun v => hi V ?_
      have h2 := LinearMap.congr_fun (congrArg (rep V) (ht' h)) v
      rw [map_mul, map_smul, ← hr] at h2
      exact h2.trans (map_smul (i V).hom.1 _ _).symm
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, h1, LinearMap.comp_smul,
      LinearMap.comp_smul]
  · obtain ⟨P, hP⟩ := exists_injective_rep hq.1
    have h1 : ω P = 0 := by
      have h := hw' P
      rw [hw0, LinearMap.lTensor_zero, LinearMap.zero_apply] at h
      simpa using congrArg (TensorProduct.rid ℂ (Module.End ℂ P.obj.V)) h.symm
    obtain ⟨z, hz⟩ := exists_mul_eq_one_of_loopPoint (hy P)
    have h2 : ∀ v, r P v = 0 := fun v => by
      have h : y P (r P v) = 0 := hi P ((LinearMap.congr_fun h1 v).trans (map_zero _).symm)
      exact (LinearMap.congr_fun hz (r P v)).symm.trans ((congrArg z h).trans (map_zero z))
    refine ht0 (hP ?_)
    rw [map_zero, ← hr]
    exact LinearMap.ext fun v => (congrArg (i P).hom.1 (h2 v)).trans (map_zero (i P).hom.1)

end StatementNotions.TwistedTrace

end
