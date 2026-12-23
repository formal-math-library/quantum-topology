/-
The quantum Frobenius map is equivariant for the quantum group.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.AdjointFunction

/-!
# Equivariance of the quantum Frobenius map

The quantum group moves the image of a function `f` on `G ^ (2 g)` to the image of `f` moved by
the derivative of the conjugation action at the image of the element under Lusztig's homomorphism.

* `ShortProofs.CharacterVariety.adjointFunction`: a function moved by every element.
* `ShortProofs.CharacterVariety.act_map_eq`: the equivariance.
* `ShortProofs.CharacterVariety.act_map_sub_mem`: the image of a function whose restriction to
  the representations of the closed surface is invariant has an invariant class.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra AffineGroup WithConv
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.ClassicalPoint

noncomputable section

namespace ShortProofs.CharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

variable (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]

variable {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The equivariance on the entries of the matrix of a tautological point. -/
theorem act_map_entry (hq : G.IsFrobeniusOrder q) (hFr : IsFrobeniusMap D g Fr) (i : Loops g)
    (ξ : Module.Dual ℂ (Module.End ℂ V.V)) (a : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act a
        (Fr (entriesOf (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) ξ)) =
      Fr ((adjointFunction G q g
        (entriesOf (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) ξ)).ofConv a) := by
  have hinv : IsInvariantMatrix (pullRep V) (moduliAlgebra.action D g)
      (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V)) Fr
        (pointMatrix V (universalPoint (ClassicalFunctions G) g i))) :=
    IsFrobeniusMap.isInvariantMatrix_map_pointMatrix hq V hFr
      (Subgroup.subset_closure (Set.mem_range_self i))
  have e : ∀ t : Module.End ℂ V.V ⊗[ℂ] FramedRing (ClassicalFunctions G) g,
      entriesOf t (ξ ∘ₗ conjMap (pullRep (q := q) V) a) =
      entriesOf ((conjMap (pullRep (q := q) V) a).rTensor (FramedRing (ClassicalFunctions G) g) t)
        ξ :=
    fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m x => simp [entriesOf_tmul]
    | add s t hs ht => simp [hs, ht]
  refine (congrArg ((moduliAlgebra.action D g).act a) (entriesOf_map Fr _ ξ).symm).trans ?_
  refine (hinv.act_entriesOf_eq ξ a).trans ?_
  refine (entriesOf_map Fr _ _).trans (congrArg Fr ?_)
  refine (e _).trans ?_
  refine (congrArg (fun t => entriesOf t ξ) (evalAt_map_adjointFunction V i a)).symm.trans ?_
  refine (entriesOf_evalAt a _ ξ).trans ?_
  exact congrArg
    (fun u : WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ]
      FramedRing (ClassicalFunctions G) g) => u.ofConv a)
    (entriesOf_map _ _ ξ)

/-- A submodule of a subalgebra that contains a spanning set is everything. -/
theorem eq_top_of_span {W : Type*} [Semiring W] [Algebra ℂ W] {A : Subalgebra ℂ W} {s : Set W}
    (hA : Subalgebra.toSubmodule A ≤ Submodule.span ℂ s) {S : Submodule ℂ A}
    (hS : ∀ u ∈ s, ∀ hu : u ∈ A, (⟨u, hu⟩ : A) ∈ S) (hs : s ⊆ A) : S = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hle : Submodule.span ℂ s ≤ S.map A.val.toLinearMap :=
    Submodule.span_le.2 fun u hu => Submodule.mem_map.2 ⟨⟨u, hs hu⟩, hS u hu _, rfl⟩
  obtain ⟨y, hy, e⟩ := hle (hA x.2)
  rwa [← Subtype.ext e]

/-- The entries of the representations span the functions on the group. -/
theorem eq_top_of_coeff_mem {S : Submodule ℂ (ClassicalFunctions G)}
    (h : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      ClassicalFunctions.coeff V v φ ∈ S) : S = ⊤ :=
  eq_top_of_span (A := Hopf.FDRep.coeffSubalgebra (isGroupRep G))
    (s := {f | ∃ M, isGroupRep G M ∧ ∃ (v : M.V) (φ : Module.Dual ℂ M.V), f = toConv (M.coeff v φ)})
    le_rfl
    (fun u ⟨M, hM, v, φ, hu⟩ _ => by
      subst hu
      exact @h (toClassicalRep G M hM) (inferInstanceAs (Module.Finite ℂ M.V)) v φ)
    (fun u ⟨M, hM, v, φ, hu⟩ => hu ▸ Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ)

/-- Two algebra maps out of `O(G ^ (2 g))` that agree on the entries of the tautological matrices
are equal. -/
theorem algHom_ext_entries {C : Type*} [Ring C] [Algebra ℂ C]
    {f f' : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] C}
    (h : ∀ (i : Loops g) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
      (φ : Module.Dual ℂ V.V),
      f ((universalPoint (ClassicalFunctions G) g i).hom (ClassicalFunctions.coeff V v φ)) =
        f' ((universalPoint (ClassicalFunctions G) g i).hom (ClassicalFunctions.coeff V v φ))) :
    f = f' := by
  classical
  refine PiTensorProduct.algHom_ext fun i => AlgHom.toLinearMap_injective ?_
  refine LinearMap.eqLocus_eq_top.1 (eq_top_of_coeff_mem fun V _ v φ => ?_)
  exact h i V v φ

/-- **Equivariance**: the quantum group moves the image of a function to the image of the
function moved by conjugation. -/
theorem act_map_eq (hFr : IsFrobeniusMap D g Fr) (f : FramedRing (ClassicalFunctions G) g)
    (h : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act h (Fr f) = Fr ((adjointFunction G q g f).ofConv h) := by
  suffices e : actValues (moduliAlgebra.action D g) Fr =
      (postcompose Fr).comp (adjointFunction G q g) from
    congrArg (fun F => (F f).ofConv h) e
  obtain ⟨hq, -⟩ := id hFr
  refine algHom_ext_entries fun i V _ v φ => ?_
  let ξ : Module.Dual ℂ (Module.End ℂ V.V) := φ ∘ₗ LinearMap.applyₗ (R := ℂ) v
  have hX : entriesOf (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) ξ =
      (universalPoint (ClassicalFunctions G) g i).hom (ClassicalFunctions.coeff V v φ) :=
    (entriesOf_map _ _ _).trans (congrArg _ (entriesOf_coeffMatrix_applyₗ V v φ))
  rw [← hX]
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  rw [actValues_apply, AlgHom.comp_apply, postcompose_apply]
  exact act_map_entry V hq hFr i ξ a

/-- The conjugation action on the representations of the closed surface is induced. -/
theorem map_mk_framedConjugation (f : FramedRing (ClassicalFunctions G) g) :
    Algebra.TensorProduct.map (RepRing.mk (ClassicalFunctions G) g)
        (AlgHom.id ℂ (ClassicalFunctions G))
        (framedConjugation G g f) =
      conjAction (ClassicalFunctions G) g (RepRing.mk (ClassicalFunctions G) g f) := by
  classical
  refine DFunLike.congr_fun (?_ : (Algebra.TensorProduct.map (RepRing.mk (ClassicalFunctions G) g)
    (AlgHom.id ℂ (ClassicalFunctions G))).comp (framedConjugation G g) =
      framedLift (conjugatePoint (ClassicalFunctions G) g)) f
  refine PiTensorProduct.algHom_ext fun i => ?_
  let P := Algebra.TensorProduct.map (RepRing.mk (ClassicalFunctions G) g)
    (AlgHom.id ℂ (ClassicalFunctions G))
  have h₁ := congrArg (Points.map P) (map_framedLift_universalPoint
    (fun i => MulAut.conj (Points.of Algebra.TensorProduct.includeRight :
      Points ℂ (ClassicalFunctions G)
        (FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G))
      (Points.map Algebra.TensorProduct.includeLeft (universalPoint (ClassicalFunctions G) g i))) i)
  have h₂ := map_framedLift_universalPoint (conjugatePoint (ClassicalFunctions G) g) i
  have h₃ : Points.map P (MulAut.conj (Points.of Algebra.TensorProduct.includeRight)
      (Points.map Algebra.TensorProduct.includeLeft (universalPoint (ClassicalFunctions G) g i))) =
      conjugatePoint (ClassicalFunctions G) g i := by
    rw [conjugatePoint, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
    have hr : Points.map P (Points.of Algebra.TensorProduct.includeRight) =
        conjugator (ClassicalFunctions G) g := Points.ext fun y => by simp [P, conjugator]
    have hl : Points.map P (Points.map Algebra.TensorProduct.includeLeft
        (universalPoint (ClassicalFunctions G) g i)) =
        Points.map Algebra.TensorProduct.includeLeft (repPoint (ClassicalFunctions G) g i) :=
      Points.ext fun y => by simp [P, repPoint]
    rw [hr, hl]
  exact congrArg Points.hom ((h₁.trans h₃).trans h₂.symm)

/-- **Invariant functions have invariant images**: if the restriction of `f` to the
representations of the closed surface is invariant, so is the class of `Fr f`. -/
theorem act_map_sub_mem (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {f : FramedRing (ClassicalFunctions G) g}
    (hf : RepRing.mk (ClassicalFunctions G) g f ∈ CoordinateRing (ClassicalFunctions G) g)
    (h : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act h (Fr f) - Coalgebra.counit (R := ℂ) h • Fr f ∈
      momentIdeal D g := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    sub_eq_zero, act_map_eq hFr]
  let cls : FramedRing (ClassicalFunctions G) g →ₗ[ℂ] moduliAlgebra D g ⧸ momentIdeal D g :=
    ((momentIdeal D g).mkQ.restrictScalars ℂ) ∘ₗ Fr.toLinearMap
  let bar : RepRing (ClassicalFunctions G) g →ₗ[ℂ] moduliAlgebra D g ⧸ momentIdeal D g :=
    Submodule.liftQ ((relationIdeal (ClassicalFunctions G) g).restrictScalars ℂ) cls fun x hx => by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (IsFrobeniusMap.map_relationIdeal_le_of_bicharacter hFr hD hx)
  let ev : RepRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G →ₗ[ℂ]
      moduliAlgebra D g ⧸ momentIdeal D g :=
    TensorProduct.lift
      (((LinearMap.lsmul ℂ (moduliAlgebra D g ⧸ momentIdeal D g)).flip ∘ₗ bar).compl₂
        (LinearMap.applyₗ (R := ℂ) h ∘ₗ inversePairing G q))
  have key : ∀ t : FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G,
      cls ((evaluateConjugator G q g t).ofConv h) =
      ev (Algebra.TensorProduct.map (RepRing.mk (ClassicalFunctions G) g)
        (AlgHom.id ℂ (ClassicalFunctions G)) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [evaluateConjugator_tmul, map_smul]
      rfl
    | add s t hs ht => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hs, ht]
  change cls ((evaluateConjugator G q g (framedConjugation G g f)).ofConv h) = _
  rw [key, map_mk_framedConjugation,
    show conjAction (ClassicalFunctions G) g (RepRing.mk (ClassicalFunctions G) g f) =
      RepRing.mk (ClassicalFunctions G) g f ⊗ₜ[ℂ] 1 from hf]
  change inversePairing G q 1 h • cls f = _
  rw [show inversePairing G q 1 h = Coalgebra.counit (R := ℂ) h from
    congrArg (fun u : WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] ℂ) => u.ofConv h)
      (map_one (inversePairingHom G q))]
  rfl

end ShortProofs.CharacterVariety

end
