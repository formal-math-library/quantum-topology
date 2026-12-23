/-
Linear maps out of the moduli algebra that are linear over the Frobenius.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Generation
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Lemmas.StatementNotions.SmallHopf.Basic

/-!
# Linear maps out of the moduli algebra that are linear over the Frobenius

As a vector space the moduli algebra is the ordered product of the algebras of its loops, so one
natural family of matrices for each loop gives a linear map out of it.  When each family is linear
over the points of its loop, this map is linear over `O(G ^ (2 g))`, which acts through the quantum
Frobenius.  The matrices of the loops are such families, and so are their products with elements of
the small quantum group; the product with an integral has its entries in the image of the
Frobenius.

* `StatementNotions.SmallHopf.exists_linearMap_of_isPointLinear`: the linear map.
* `StatementNotions.SmallHopf.isPointLinear_loopMatrix`: the matrices of the loops.
* `StatementNotions.SmallHopf.exists_average`: the averaged loops.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries entrySpan_le_loopEntries)

noncomputable section

namespace StatementNotions.SmallHopf

section Matrices

variable {k : Type*} [CommRing k] {U U' W B B' : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup U'] [Module k U'] [AddCommGroup W] [Module k W] [Ring B] [Algebra k B] [Ring B']
  [Algebra k B']

theorem lTensor_afterMap (F : B →ₐ[k] B') (f : U →ₗ[k] U') (m : Module.End k U ⊗[k] B) :
    F.toLinearMap.lTensor _ (afterMap B f m) =
      afterMap B' f (Algebra.TensorProduct.map (AlgHom.id k _) F m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lTensor_beforeMap (F : B →ₐ[k] B') (f : U →ₗ[k] U') (m : Module.End k U' ⊗[k] B) :
    F.toLinearMap.lTensor _ (beforeMap B f m) =
      beforeMap B' f (Algebra.TensorProduct.map (AlgHom.id k _) F m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Intertwined matrices can be mapped by an algebra map. -/
theorem endIntertwines_map (F : B →ₐ[k] B') {f : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B} (h : EndIntertwines f m m') :
    EndIntertwines f (Algebra.TensorProduct.map (AlgHom.id k _) F m)
      (Algebra.TensorProduct.map (AlgHom.id k _) F m') :=
  (lTensor_afterMap F f m).symm.trans ((congrArg _ h).trans (lTensor_beforeMap F f m'))

/-- A matrix that agrees with `m` on the image of `f`, times a map into that image. -/
theorem exists_map_eq_mul (F : B →ₐ[k] B') {f : U →ₗ[k] U'} {m : Module.End k U ⊗[k] B}
    {m' : Module.End k U' ⊗[k] B'}
    (h : EndIntertwines f (Algebra.TensorProduct.map (AlgHom.id k _) F m) m') (r : U' →ₗ[k] U) :
    ∃ z : Module.End k U' ⊗[k] B, Algebra.TensorProduct.map (AlgHom.id k _) F z =
      m' * ((f ∘ₗ r) ⊗ₜ[k] 1) := by
  refine ⟨(LinearMap.lcomp k U' r).rTensor B (afterMap B f m), ?_⟩
  have h1 : ∀ x : (U →ₗ[k] U') ⊗[k] B, Algebra.TensorProduct.map (AlgHom.id k (Module.End k U')) F
      ((LinearMap.lcomp k U' r).rTensor B x) =
        (LinearMap.lcomp k U' r).rTensor B' (F.toLinearMap.lTensor _ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ x : Module.End k U' ⊗[k] B', (LinearMap.lcomp k U' r).rTensor B' (beforeMap B' f x) =
      x * ((f ∘ₗ r) ⊗ₜ[k] 1) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  rw [h1, lTensor_afterMap, ← h2]
  exact congrArg _ h

/-- A constant matrix of the second factor commutes with the matrices of the first one. -/
theorem commute_const_leftFactor (e : Module.End k W) (m : Module.End k U ⊗[k] B) :
    Commute (rightFactor U (e ⊗ₜ[k] (1 : B))) (leftFactor W m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b =>
    change rightFactor U (e ⊗ₜ[k] (1 : B)) * leftFactor W (f ⊗ₜ[k] b) =
      leftFactor W (f ⊗ₜ[k] b) * rightFactor U (e ⊗ₜ[k] (1 : B))
    simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] b) ((LinearMap.lTensor_comp_rTensor U f e).trans
      (LinearMap.rTensor_comp_lTensor U f e).symm)
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- The product of two functionals, on the endomorphisms of a tensor product. -/
theorem exists_functional_map {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ξ : Module.Dual K (Module.End K V)) (η : Module.Dual K (Module.End K W)) :
    ∃ ζ : Module.Dual K (Module.End K (V ⊗[K] W)), ∀ e f, ζ (TensorProduct.map e f) = ξ e * η f :=
  ⟨LinearMap.mul' K K ∘ₗ TensorProduct.map ξ η ∘ₗ (endTensor K V W).symm.toLinearMap, fun e f => by
    have h : (endTensor K V W).symm (TensorProduct.map e f) = e ⊗ₜ[K] f :=
      (LinearEquiv.symm_apply_eq _).2 (by simp)
    simp [h]⟩

theorem entriesOf_factors {K V W A : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Ring A] [Algebra K A] {ξ : Module.Dual K (Module.End K V)}
    {η : Module.Dual K (Module.End K W)} {ζ : Module.Dual K (Module.End K (V ⊗[K] W))}
    (h : ∀ e f, ζ (TensorProduct.map e f) = ξ e * η f) (X : Module.End K V ⊗[K] A)
    (Y : Module.End K W ⊗[K] A) :
    entriesOf (leftFactor W X * rightFactor V Y) ζ = entriesOf X ξ * entriesOf Y η := by
  simpa using entriesOf_leftFactor_mul_rightFactor (ι := Unit) X Y ζ (fun _ => ξ) (fun _ => η)
    (by simpa using h)

/-- A central factor of an ordered product can be put in any place. -/
theorem mul_prod_ofFn {M : Type*} [Monoid M] {n : ℕ} {c : M} (hc : ∀ y, c * y = y * c)
    (x : Fin n → M) (p : Fin n) :
    c * (List.ofFn x).prod = (List.ofFn (Function.update x p (c * x p))).prod := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    induction p using Fin.cases with
    | zero =>
      rw [Function.update_self, mul_assoc]
      rfl
    | succ p =>
      rw [Function.update_of_ne (Fin.succ_ne_zero p).symm, ← mul_assoc, hc, mul_assoc,
        ih (fun i => x i.succ) p]
      congr 3
      exact (Function.update_comp_eq_of_injective x (Fin.succ_injective n) p _).symm

end Matrices

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The matrix on `Fr^* V` of the point of the `p`-th loop, `x_n` for `b n` and the inverse of `y_n`
for `a n`, with its entries mapped by `π`. -/
def loopPoint (hq : G.IsFrobeniusOrder q) {B : Type*} [Ring B] [Algebra ℂ B]
    (π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B) (p : Fin (2 * g)) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] : Module.End ℂ (pullFree hq V).obj.V ⊗[ℂ] B :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) π
    (pointMatrix V (invertedPoint G g (placeEquiv p)))

theorem loopPoint_comp (hq : G.IsFrobeniusOrder q) {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B']
    [Algebra ℂ B'] (π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B) (F : B →ₐ[ℂ] B')
    (p : Fin (2 * g)) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    loopPoint hq (F.comp π) p V =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) F (loopPoint hq π p V) :=
  AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp F π) _

theorem loopPoint_eq_loopMatrix (hq : G.IsFrobeniusOrder q) (hFr : IsFrobeniusMap D g Fr)
    (p : Fin (2 * g)) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    loopPoint hq Fr p V = loopMatrix D g (orderedLoop p) (pullFree hq V) := by
  rw [orderedLoop_eq_elim, loopPoint]
  rcases placeEquiv p with n | n
  · exact IsFrobeniusMap.map_pointMatrix_universalPoint hq V hFr (.inl n)
  · exact IsFrobeniusMap.map_pointMatrix_universalPoint_inv hq V hFr (.inr n)

/-- The coefficients of the matrix of the point of a loop. -/
theorem entriesOf_loopPoint (hq : G.IsFrobeniusOrder q) {B : Type*} [Ring B] [Algebra ℂ B]
    (π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B) (p : Fin (2 * g)) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V) :
    entriesOf (loopPoint hq π p V) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      π (invertSecond G g (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Loops g => ClassicalFunctions G) (placeEquiv p)
          (ClassicalFunctions.coeff V v φ))) := by
  have h : invertSecond G g (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Loops g => ClassicalFunctions G) (placeEquiv p)
        (ClassicalFunctions.coeff V v φ)) =
      entriesOf (pointMatrix V (invertedPoint G g (placeEquiv p)))
        (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) := by
    rw [pointMatrix, entriesOf_map, entriesOf_coeffMatrix_applyₗ, ← map_invertSecond]
    rfl
  rw [h]
  exact entriesOf_map π _ _

/-- A natural family of matrices that is **linear over the points**: on `Fr^* V ⊗ W` it is the
matrix of the point of the `p`-th loop times the family. -/
structure IsPointLinear (hq : G.IsFrobeniusOrder q) {B : Type*} [Ring B] [Algebra ℂ B]
    (π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B) (p : Fin (2 * g))
    (Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B) : Prop where
  natural : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (Z V) (Z W)
  tensor : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (W : FreeLusztigRep G ℂ q),
    tensorValue Z (pullFree hq V) W =
      leftFactor W.obj.V (loopPoint hq π p V) * rightFactor (pullFree hq V).obj.V (Z W)

/-- A linear map that takes the entries of a loop to those of a point-linear family is linear over
the entries of the point of the loop. -/
theorem IsPointLinear.map_point_mul {hq : G.IsFrobeniusOrder q}
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {B : Type*} [Ring B] [Algebra ℂ B] {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B}
    {p : Fin (2 * g)} {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq π p Z) {ψ : moduliAlgebra D g →ₗ[ℂ] B}
    (hψ : ∀ W ξ, ψ (entriesOf (loopMatrix D g (orderedLoop p) W) ξ) = entriesOf (Z W) ξ)
    (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (ξ : Module.Dual ℂ (Module.End ℂ V.V))
    {x : moduliAlgebra D g} (hx : x ∈ loopEntries D g (orderedLoop p)) :
    entriesOf (loopPoint hq Fr p V) ξ * x ∈ loopEntries D g (orderedLoop p) ∧
      ψ (entriesOf (loopPoint hq Fr p V) ξ * x) = entriesOf (loopPoint hq π p V) ξ * ψ x := by
  rw [loopPoint_eq_loopMatrix hq hFr]
  induction hx using Submodule.iSup_induction' with
  | mem W x hx =>
    obtain ⟨η, rfl⟩ := hx
    let U := pullFree hq V
    have : Module.Finite ℂ W.obj.V := W.property.1
    obtain ⟨ζ, hζ⟩ := exists_functional_map ξ η
    have h1 : entriesOf (loopMatrix D g (orderedLoop p) U) ξ *
        entriesOf (loopMatrix D g (orderedLoop p) W) η =
          entriesOf (tensorValue (loopMatrix D g (orderedLoop p)) U W) ζ :=
      (entriesOf_factors hζ _ _).symm.trans (congrArg (fun m => entriesOf m ζ)
        (loopMatrix_tensor hq hD (orderedLoop p) U W
          (IsFrobeniusMap.smallInvariants_pullFree hq V))).symm
    have h2 : entriesOf (tensorValue Z U W) ζ =
        entriesOf (loopPoint hq π p V) ξ * entriesOf (Z W) η := by
      rw [hZ.tensor V W]
      exact entriesOf_factors hζ _ _
    rw [h1, hψ]
    exact ⟨entrySpan_le_loopEntries _ (U ⊗ W) ⟨ζ, rfl⟩, (hψ (U ⊗ W) ζ).trans h2⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, map_add, map_add, hx.2, hy.2, mul_add]
    exact ⟨add_mem hx.1 hy.1, rfl⟩

/-- **Linear maps from families**: one point-linear family for each loop gives a linear map out of
the moduli algebra which is linear over `O(G ^ (2 g))`. -/
theorem exists_linearMap_of_isPointLinear (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    {B : Type*} [Ring B] [Algebra ℂ B] {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B}
    (hπ : π.range ≤ Subalgebra.center ℂ B)
    {Z : Fin (2 * g) → ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B}
    (hZ : ∀ p, IsPointLinear hq π p (Z p)) :
    ∃ T : moduliAlgebra D g →ₗ[ℂ] B, (∀ f a, T (Fr f * a) = π f * T a) ∧
      ∀ (W : Fin (2 * g) → FreeLusztigRep G ℂ q)
        (ξ : ∀ p, Module.Dual ℂ (Module.End ℂ (W p).obj.V)),
        T (List.ofFn fun p => entriesOf (loopMatrix D g (orderedLoop p) (W p)) (ξ p)).prod =
          (List.ofFn fun p => entriesOf (Z p (W p)) (ξ p)).prod := by
  choose ψ hψ using fun p => exists_linearMap_of_natural (D := D)
    (orderedLoop_mem_positiveLoops p) (hZ p).natural
  let L : (⨂[ℂ] p : Fin (2 * g), loopEntries D g (orderedLoop p)) →ₗ[ℂ] B :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin ℂ (2 * g) B).compLinearMap
      fun p => ψ p ∘ₗ (loopEntries D g (orderedLoop p)).subtype)
  let e := LinearEquiv.ofBijective (orderedProduct D g) bijective_orderedProduct
  let T : moduliAlgebra D g →ₗ[ℂ] B := L ∘ₗ e.symm.toLinearMap
  have hT : ∀ x : ∀ p : Fin (2 * g), loopEntries D g (orderedLoop p),
      T (List.ofFn fun p => (x p : moduliAlgebra D g)).prod =
        (List.ofFn fun p => ψ p (x p)).prod := fun x => by
    have h : e.symm (List.ofFn fun p => (x p : moduliAlgebra D g)).prod = ⨂ₜ[ℂ] p, x p :=
      (LinearEquiv.symm_apply_eq _).2 (orderedProduct_tprod x).symm
    change L (e.symm _) = _
    rw [h]
    simp [L]
  let F : Loops g → ClassicalFunctions G →ₐ[ℂ] FramedRing (ClassicalFunctions G) g := fun s =>
    (invertSecond G g).comp (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Loops g => ClassicalFunctions G) s)
  -- a coefficient at one place
  have hc : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V)
      (s : Loops g) (a : moduliAlgebra D g),
      T (Fr (F s (ClassicalFunctions.coeff V v φ)) * a) =
        π (F s (ClassicalFunctions.coeff V v φ)) * T a := by
    intro V _ v φ s a
    obtain ⟨p, rfl⟩ := placeEquiv.surjective s
    let ξ : Module.Dual ℂ (Module.End ℂ V.V) := φ ∘ₗ LinearMap.applyₗ (R := ℂ) v
    have hc : Fr (F (placeEquiv p) (ClassicalFunctions.coeff V v φ)) =
        entriesOf (loopPoint hq Fr p V) ξ := (entriesOf_loopPoint hq Fr p V v φ).symm
    have hd : π (F (placeEquiv p) (ClassicalFunctions.coeff V v φ)) =
        entriesOf (loopPoint hq π p V) ξ := (entriesOf_loopPoint hq π p V v φ).symm
    set c := Fr (F (placeEquiv p) (ClassicalFunctions.coeff V v φ))
    set d := π (F (placeEquiv p) (ClassicalFunctions.coeff V v φ))
    have hcc : ∀ y, c * y = y * c := fun y => by
      rw [hc, loopPoint_eq_loopMatrix hq hFr]
      exact (Subalgebra.mem_center_iff.1 (coef_loopMatrix_mem_center_of_bicharacter hq hD
        (orderedLoop p) (pullFree hq V) (IsFrobeniusMap.smallInvariants_pullFree hq V) v φ) y).symm
    have hdc : ∀ y, d * y = y * d := fun y =>
      (Subalgebra.mem_center_iff.1 (hπ ⟨_, rfl⟩) y).symm
    have hmul : ∀ x ∈ loopEntries D g (orderedLoop p),
        c * x ∈ loopEntries D g (orderedLoop p) ∧ ψ p (c * x) = d * ψ p x := fun x hx => by
      rw [hc, hd]
      exact (hZ p).map_point_mul hD hFr (hψ p) V ξ hx
    have hx : ∀ x : ∀ p : Fin (2 * g), loopEntries D g (orderedLoop p),
        T (c * (List.ofFn fun p => (x p : moduliAlgebra D g)).prod) =
          d * T (List.ofFn fun p => (x p : moduliAlgebra D g)).prod := fun x => by
      let y := Function.update x p ⟨c * x p, (hmul _ (x p).2).1⟩
      have hy : (fun i => (y i : moduliAlgebra D g)) =
          Function.update (fun i => (x i : moduliAlgebra D g)) p (c * x p) := funext fun i => by
        rcases eq_or_ne i p with rfl | hi
        · simp [y]
        · simp [y, hi]
      have hy' : (fun i => ψ i (y i)) = Function.update (fun i => ψ i (x i)) p (d * ψ p (x p)) :=
        funext fun i => by
          rcases eq_or_ne i p with rfl | hi
          · simp [y, (hmul _ (x i).2).2]
          · simp [y, hi]
      rw [mul_prod_ofFn hcc _ p, ← hy, hT, hy', ← mul_prod_ofFn hdc (fun i => ψ i (x i)) p, hT]
    obtain ⟨t, rfl⟩ := bijective_orderedProduct.2 a
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [map_smul, orderedProduct_tprod, mul_smul_comm, map_smul, map_smul, mul_smul_comm, hx]
    | add x y hx hy => rw [map_add, mul_add, map_add, map_add, mul_add, hx, hy]
  have hs : ∀ (s : Loops g) (h : ClassicalFunctions G) (a : moduliAlgebra D g),
      T (Fr (F s h) * a) = π (F s h) * T a := fun s h a => by
    obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
    refine LinearMap.congr_fun (f := T ∘ₗ (LinearMap.mulRight ℂ a) ∘ₗ Fr.toLinearMap ∘ₗ
      (F s).toLinearMap) (g := (LinearMap.mulRight ℂ (T a)) ∘ₗ π.toLinearMap ∘ₗ
      (F s).toLinearMap) (b.ext fun i => ?_) h
    obtain ⟨V, hV, v, φ, h⟩ := hb i
    rw [h]
    exact hc V v φ s a
  refine ⟨T, fun f => ?_, fun W ξ => ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f', invertSecond G g f' = f :=
      ⟨_, DFunLike.congr_fun invertSecond_invertSecond f⟩
    induction f using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      have hx : (⨂ₜ[ℂ] s, x s) = ∏ s, PiTensorProduct.singleAlgHom (R := ℂ)
          (A := fun _ : Loops g => ClassicalFunctions G) s (x s) := by
        change PiTensorProduct.tprodMonoidHom ℂ x =
          ∏ s, PiTensorProduct.tprodMonoidHom ℂ (MonoidHom.mulSingle _ s (x s))
        rw [← map_prod]
        exact congrArg _ (Finset.univ_prod_mulSingle x).symm
      have h : ∀ a, T (Fr (invertSecond G g (⨂ₜ[ℂ] s, x s)) * a) =
          π (invertSecond G g (⨂ₜ[ℂ] s, x s)) * T a := by
        rw [hx, map_prod]
        refine Finset.prod_induction _ (fun f => ∀ a, T (Fr f * a) = π f * T a)
          (fun f f' hf hf' a => ?_) (fun a => ?_) fun s _ => hs s (x s)
        · rw [map_mul Fr, map_mul π, mul_assoc, hf, hf', mul_assoc]
        · rw [map_one, map_one, one_mul, one_mul]
      intro a
      rw [map_smul, map_smul, map_smul, smul_mul_assoc, map_smul, h, smul_mul_assoc]
    | add x y hx hy =>
      intro a
      rw [map_add, map_add, map_add, add_mul, add_mul, map_add, hx, hy]
  · refine (hT fun p => ⟨_, entrySpan_le_loopEntries _ (W p) ⟨ξ p, rfl⟩⟩).trans ?_
    simp only [hψ]

/-- The matrices of the loops themselves are point-linear. -/
theorem isPointLinear_loopMatrix (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) (hFr : IsFrobeniusMap D g Fr)
    (p : Fin (2 * g)) : IsPointLinear hq Fr p (loopMatrix D g (orderedLoop p)) where
  natural f := intertwines_loopMatrix (orderedLoop p) f
  tensor V _ W := by
    rw [loopPoint_eq_loopMatrix hq hFr]
    exact loopMatrix_tensor hq hD (orderedLoop p) (pullFree hq V) W
      (IsFrobeniusMap.smallInvariants_pullFree hq V)

/-- The morphisms commute with the small quantum group. -/
theorem comp_rep {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) (h : SmallHopf G q) :
    f.hom.1 ∘ₗ rep V h = rep W h ∘ₗ f.hom.1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  exact f.hom.2.1 a

/-- On a product with an object on which it acts by the counit, the small quantum group acts on the
second factor. -/
theorem rep_tensorObj_of_smallInvariants (hq : G.IsFrobeniusOrder q) {V : FreeLusztigRep G ℂ q}
    (hV : V.obj.smallInvariants = ⊤) (W : FreeLusztigRep G ℂ q) (h : SmallHopf G q) :
    rep (ModuliGenerators.tensorObj V W) h = (rep W h).lTensor V.obj.V := by
  have := Fact.mk hq
  have hr : ∀ x : SmallHopf G q, rep V x = Coalgebra.counit (R := ℂ) x • LinearMap.id := fun x =>
    LinearMap.ext fun v => rep_apply_of_mem_smallInvariants (hV.ge Submodule.mem_top) x
  have key : ∀ y : SmallHopf G q ⊗[ℂ] SmallHopf G q,
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rep V) (rep W) y) =
      (rep W (TensorProduct.lid ℂ _ (Coalgebra.counit.rTensor _ y))).lTensor V.obj.V := fun y => by
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [LinearMap.map_zero, LinearEquiv.map_zero, map_zero (rep W), LinearMap.lTensor_zero,
        map_zero (Algebra.TensorProduct.map _ _), map_zero]
    | tmul a b =>
      refine TensorProduct.ext' fun v w => ?_
      change rep V a v ⊗ₜ[ℂ] rep W b w = v ⊗ₜ[ℂ] rep W (Coalgebra.counit (R := ℂ) a • b) w
      rw [hr, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, TensorProduct.smul_tmul,
        LinearMap.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.lTensor_add]
  rw [rep_tensorObj]
  refine (key (Coalgebra.comul h)).trans ?_
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- A point-linear family times an element of the small quantum group, on either side, is
point-linear. -/
theorem IsPointLinear.mul_rep (hq : G.IsFrobeniusOrder q) {B : Type*} [Ring B] [Algebra ℂ B]
    {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B} {p : Fin (2 * g)}
    {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B} (hZ : IsPointLinear hq π p Z)
    (h h' : SmallHopf G q) :
    IsPointLinear hq π p fun W => (rep W h ⊗ₜ[ℂ] 1) * Z W * (rep W h' ⊗ₜ[ℂ] 1) where
  natural f := ((intertwines_sc (comp_rep f h)).mul (hZ.natural f)).mul
    (intertwines_sc (comp_rep f h'))
  tensor V _ W := by
    have hr : ∀ h : SmallHopf G q,
        Slot.sc B (rep (ModuliGenerators.tensorObj (pullFree hq V) W) h) =
          rightFactor (pullFree hq V).obj.V (rep W h ⊗ₜ[ℂ] (1 : B)) := fun h =>
      congrArg (· ⊗ₜ[ℂ] (1 : B)) (rep_tensorObj_of_smallInvariants hq
        (IsFrobeniusMap.smallInvariants_pullFree hq V) W h)
    have hc := commute_const_leftFactor (B := B) (rep W h) (loopPoint hq π p V)
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hc.eq, mul_assoc (rightFactor _ _),
      ← hZ.tensor, ← hr, ← hr]
    rfl

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A point-linear family can be mapped by an algebra map. -/
theorem IsPointLinear.map {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B} {p : Fin (2 * g)}
    {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 π p Z) (F : B →ₐ[ℂ] B') :
    IsPointLinear hq.1 (F.comp π) p fun W => Algebra.TensorProduct.map (AlgHom.id ℂ _) F (Z W) where
  natural f := endIntertwines_map F (hZ.natural f)
  tensor V _ W := by
    rw [loopPoint_comp, ← map_leftFactor, ← map_rightFactor, ← map_mul, ← hZ.tensor]
    rfl

/-- A family whose image under an injective algebra map is point-linear is point-linear. -/
theorem IsPointLinear.of_map {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B} {p : Fin (2 * g)}
    {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B} {F : B →ₐ[ℂ] B'}
    (hF : Function.Injective F) (hZ : IsPointLinear hq.1 (F.comp π) p fun W =>
      Algebra.TensorProduct.map (AlgHom.id ℂ _) F (Z W)) : IsPointLinear hq.1 π p Z where
  natural {V W} f := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := V.obj.V →ₗ[ℂ] W.obj.V)
      F.toLinearMap hF ?_
    rw [lTensor_afterMap, lTensor_beforeMap]
    exact hZ.natural f
  tensor V _ W := by
    refine Module.Flat.lTensor_preserves_injective_linearMap
      (M := Module.End ℂ ((pullFree hq.1 V).obj.V ⊗[ℂ] W.obj.V)) F.toLinearMap hF ?_
    have h := hZ.tensor V W
    rw [loopPoint_comp, ← map_leftFactor, ← map_rightFactor, ← map_mul] at h
    exact h

/-- The matrix of a loop times an integral has functions of the point of the loop for entries. -/
theorem exists_map_eq_loopMatrix_mul (hFr : IsFrobeniusMap D g Fr) {t : SmallHopf G q}
    (ht : Hopf.IsLeftIntegral ℂ t) (p : Fin (2 * g)) (W : FreeLusztigRep G ℂ q) :
    ∃ z : Module.End ℂ W.obj.V ⊗[ℂ] ClassicalFunctions G, Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (Fr.comp (invertedPoint G g (placeEquiv p)).hom) z =
        loopMatrix D g (orderedLoop p) W * (rep W t ⊗ₜ[ℂ] 1) := by
  have : Module.Finite ℂ W.obj.V := W.property.1
  let W' : LocallyFiniteLusztigRep G ℂ q := ⟨W.obj, SmallImage.isLocallyFiniteDim_free W⟩
  let C : ClassicalRep G ℂ := ReductiveDatum.frobeniusPushforwardRep hq.1 W'
  have hC : Module.Finite ℂ C.V :=
    Module.Finite.of_injective W.obj.smallInvariants.subtype Subtype.val_injective
  let i : pullFree hq.1 C ⟶ W :=
    ObjectProperty.homMk ⟨_, ReductiveDatum.subtype_mem_hom hq.1 W'⟩
  have hmem : ∀ w, rep W t w ∈ W.obj.smallInvariants := fun w a ha => by
    have h := LinearMap.congr_fun (congrArg (rep W) (ht (Ideal.Quotient.mk _ ⟨a, ha⟩))) w
    rw [map_mul, map_smul] at h
    exact h.trans (congrArg (· • rep W t w) (counit_coe G q ⟨a, ha⟩).symm)
  let r : W.obj.V →ₗ[ℂ] C.V := (rep W t).codRestrict W.obj.smallInvariants hmem
  have h := intertwines_loopMatrix (D := D) (orderedLoop p) i
  rw [← loopPoint_eq_loopMatrix hq.1 hFr] at h
  have h' : Algebra.TensorProduct.map (AlgHom.id ℂ _) (Fr.comp (invertedPoint G g
      (placeEquiv p)).hom) (coeffMatrix C) = loopPoint hq.1 Fr p C :=
    AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp Fr _) _
  exact exists_map_eq_mul _ ((congrArg (afterMap _ i.hom.1) h').trans h) r

/-- **The averaged loop**: the matrix of a loop times an integral has its entries in the image of
the Frobenius, and they form a point-linear family with values in `O(G ^ (2 g))`. -/
theorem exists_average (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t)
    (p : Fin (2 * g)) :
    ∃ Z : ∀ W : FreeLusztigRep G ℂ q,
        Module.End ℂ W.obj.V ⊗[ℂ] FramedRing (ClassicalFunctions G) g,
      IsPointLinear hq.1 (AlgHom.id ℂ _) p Z ∧ ∀ W,
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (Z W) =
          loopMatrix D g (orderedLoop p) W * (rep W t ⊗ₜ[ℂ] 1) := by
  choose z hz using exists_map_eq_loopMatrix_mul hFr ht p
  let Z (W : FreeLusztigRep G ℂ q) :=
    Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ W.obj.V))
      (invertedPoint G g (placeEquiv p)).hom (z W)
  have hZ (W : FreeLusztigRep G ℂ q) : Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (Z W) =
      loopMatrix D g (orderedLoop p) W * (rep W t ⊗ₜ[ℂ] 1) := by
    rw [← hz, Algebra.TensorProduct.map_id_comp]
    rfl
  refine ⟨Z, IsPointLinear.of_map (injective_of_isFrobeniusMap hFr) ?_, hZ⟩
  have h := (isPointLinear_loopMatrix hq.1 hD hFr p).mul_rep hq.1 1 t
  simp only [map_one, ← Algebra.TensorProduct.one_def, one_mul, ← hZ] at h
  exact h

end StatementNotions.SmallHopf
