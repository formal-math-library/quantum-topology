/-
Linear maps out of the moduli algebra that are products of maps of the loops.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional

/-!
# A linear map from point functionals

One point functional for each loop of a surface gives a linear map out of the moduli algebra that is
linear over the functions of the points.  On an ordered product of entries of the loops it is the
product of the point functionals.

* `StatementNotions.SmallHopf.exists_linearMap_of_isPointFunctional`: the linear map.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries entrySpan_le_loopEntries)

noncomputable section

namespace StatementNotions.SmallHopf

section Matrices

variable {k U U' V W A B C : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup U']
  [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Ring C] [Algebra k C] (L : A →ₗ[k] B)

/-- Intertwined matrices can be mapped by a linear map. -/
theorem endIntertwines_lTensor {f : U →ₗ[k] U'} {m : Module.End k U ⊗[k] A}
    {m' : Module.End k U' ⊗[k] A} (h : EndIntertwines f m m') :
    EndIntertwines f (L.lTensor _ m) (L.lTensor _ m') := by
  have h1 (x : Module.End k U ⊗[k] A) : L.lTensor _ (afterMap A f x) =
      afterMap B f (L.lTensor _ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [afterMap]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 (x : Module.End k U' ⊗[k] A) : L.lTensor _ (beforeMap A f x) =
      beforeMap B f (L.lTensor _ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [beforeMap]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (h1 m).symm.trans ((congrArg _ h).trans (h2 m'))

/-- The entries of a matrix that is mapped by a linear map. -/
theorem entriesOf_lTensor_apply {E : Type*} [AddCommGroup E] [Module k E] (t : E ⊗[k] A)
    (ξ : Module.Dual k E) : entriesOf (L.lTensor E t) ξ = L (entriesOf t ξ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- A matrix is made of its entries. -/
private theorem sum_tmul_entriesOf {E ι : Type*} [AddCommGroup E] [Module k E] [Fintype ι]
    (b : Module.Basis ι k E) (t : E ⊗[k] A) : ∑ i, b i ⊗ₜ[k] entriesOf t (b.coord i) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp only [entriesOf_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    exact b.sum_repr e
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add,
      Finset.sum_add_distrib, hx, hy]

/-- A linear map that is linear over `C`, on the product of two matrices. -/
theorem lTensor_leftFactor_mul_rightFactor [FiniteDimensional k W] {F : C →ₐ[k] A} {P : C →ₐ[k] B}
    (X : Module.End k V ⊗[k] C) {Y : Module.End k W ⊗[k] A}
    (h : ∀ c η, L (F c * entriesOf Y η) = P c * L (entriesOf Y η)) :
    L.lTensor _ (leftFactor W (Algebra.TensorProduct.map (AlgHom.id k _) F X) * rightFactor V Y) =
      leftFactor W (Algebra.TensorProduct.map (AlgHom.id k _) P X) *
        rightFactor V (L.lTensor _ Y) := by
  let b := Module.finBasis k (Module.End k W)
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e c =>
    rw [← sum_tmul_entriesOf b Y]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [leftFactor, rightFactor, h]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

end Matrices

/-- The ordered product over the loops is the product over the handles. -/
theorem prod_ofFn_elim {M : Type*} [Monoid M] {g : ℕ} (x y : Fin g → M) :
    (List.ofFn fun p => Sum.elim x y (placeEquiv p)).prod =
      (List.ofFn fun i => x i * y i).prod := by
  rw [List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  have h0 : placeEquiv ⟨2 * i.val, by omega⟩ = .inl i := placeEquiv.apply_symm_apply (.inl i)
  have h1 : placeEquiv ⟨2 * i.val + 1, by omega⟩ = .inr i := placeEquiv.apply_symm_apply (.inr i)
  simp [List.ofFn_succ, h0, h1]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

theorem loopPoint_eq_map (hq : G.IsFrobeniusOrder q) {B : Type*} [Ring B] [Algebra ℂ B]
    (π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B) (p : Fin (2 * g)) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] : loopPoint hq π p V =
      Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ (pullFree hq V).obj.V))
        (π.comp (invertedPoint G g (placeEquiv p)).hom) (coeffMatrix V) :=
  (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp π _) _).symm

/-- The values of a point functional, as functions on the points of the surface, form a family that
is linear over the points. -/
theorem IsPointFunctional.isPointLinear (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {p : Fin (2 * g)} {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G}
    (hψ : IsPointFunctional Fr (placeEquiv p) ψ) :
    IsPointLinear hq (AlgHom.id ℂ _) p fun W =>
      ((invertedPoint G g (placeEquiv p)).hom.toLinearMap ∘ₗ ψ).lTensor _
        (loopMatrix D g (orderedLoop p) W) where
  natural f := endIntertwines_lTensor _ (intertwines_loopMatrix (orderedLoop p) f)
  tensor V _ W := by
    have : Module.Finite ℂ W.obj.V := W.property.1
    refine (congrArg (LinearMap.lTensor _ _)
      ((isPointLinear_loopMatrix hq hD hFr p).tensor V W)).trans ?_
    rw [loopPoint_eq_map, loopPoint_eq_map]
    refine lTensor_leftFactor_mul_rightFactor _ _ fun c η => ?_
    refine (congrArg (invertedPoint G g (placeEquiv p)).hom (hψ c _ ?_)).trans (map_mul _ _ _)
    rw [placeLoop, ← orderedLoop_eq_elim]
    exact entrySpan_le_loopEntries _ W ⟨η, rfl⟩

/-- **A linear map from point functionals**, one for each loop. -/
theorem exists_linearMap_of_isPointFunctional (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {ψ : Loops g → moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G}
    (hψ : ∀ s, IsPointFunctional Fr s (ψ s)) :
    ∃ T : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g,
      (∀ f a, T (Fr f * a) = f * T a) ∧
        ∀ x y : Fin g → moduliAlgebra D g, (∀ i, x i ∈ loopEntries D g (.b i)) →
          (∀ i, y i ∈ loopEntries D g (.a i)) →
            T (List.ofFn fun i => x i * y i).prod =
              ∏ i, (invertedPoint G g (.inl i)).hom (ψ (.inl i) (x i)) *
                (invertedPoint G g (.inr i)).hom (ψ (.inr i) (y i)) := by
  let L (s : Loops g) : moduliAlgebra D g →ₗ[ℂ] FramedRing (ClassicalFunctions G) g :=
    (invertedPoint G g s).hom.toLinearMap ∘ₗ ψ s
  obtain ⟨T, hT, hT'⟩ := exists_linearMap_of_isPointLinear hq hD hFr
    (fun x _ => Subalgebra.mem_center_iff.2 fun y => mul_comm y x)
    fun p => (hψ (placeEquiv p)).isPointLinear hq hD hFr
  refine ⟨T, hT, fun x y hx hy => ?_⟩
  choose κ b V ξ hb using fun p : Fin (2 * g) => exists_basis_loopEntries (D := D) (orderedLoop p)
  have h1 : T.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℂ (2 * g)
        (moduliAlgebra D g)).compLinearMap fun p => (loopEntries D g (orderedLoop p)).subtype) =
      (MultilinearMap.mkPiAlgebraFin ℂ (2 * g) _).compLinearMap
        fun p => L (placeEquiv p) ∘ₗ (loopEntries D g (orderedLoop p)).subtype := by
    refine Module.Basis.ext_multilinear b fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      Submodule.subtype_apply, MultilinearMap.mkPiAlgebraFin_apply, LinearMap.comp_apply, hb, hT',
      entriesOf_lTensor_apply]
    rfl
  have h2 (p : Fin (2 * g)) : Sum.elim x y (placeEquiv p) ∈ loopEntries D g (orderedLoop p) := by
    rw [orderedLoop_eq_elim]
    rcases placeEquiv p with n | n
    exacts [hx n, hy n]
  have h3 := DFunLike.congr_fun h1 fun p => ⟨_, h2 p⟩
  have h4 (p : Fin (2 * g)) : L (placeEquiv p) (Sum.elim x y (placeEquiv p)) =
      Sum.elim (fun i => L (.inl i) (x i)) (fun i => L (.inr i) (y i)) (placeEquiv p) := by
    rcases placeEquiv p with n | n <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    Submodule.subtype_apply, MultilinearMap.mkPiAlgebraFin_apply, LinearMap.comp_apply, h4] at h3
  rwa [prod_ofFn_elim, prod_ofFn_elim, List.prod_ofFn] at h3

end StatementNotions.SmallHopf
