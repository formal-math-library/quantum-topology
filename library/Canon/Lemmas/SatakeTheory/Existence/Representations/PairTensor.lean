import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.DualPair
import Canon.Lemmas.SatakeTheory.Existence.Representations.VectorTuples

/-!
# Tensor products of two representations

The tensor product of the two vectors of a pair is a universal map of tuples of representations.

## Main definitions and results

* `SatakeTheory.pairTensor`: the tensor product of two inputs, universal by
  `SatakeTheory.isTensorMap_pairTensor`.
* `SatakeTheory.fromVectors`, `SatakeTheory.mapVectors`: maps out of one representation.
* `SatakeTheory.multiply V W`: the map from a pair of representations to their tensor product.
* `SatakeTheory.isStronglyCocartesian_multiply`: it is universal.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul DerivedGeometry.ComoduleTuple
  InfinityCat MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section PairTensor

variable {k : Type u} [Field k] {ι : Type} {x y : ι} (hxy : x ≠ y) (h : ∀ a, a = x ∨ a = y)
  (M : ι → Type u) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]

/-- The tensor product of the two members of a family. -/
def pairTensor : _root_.MultilinearMap k M (M x ⊗[k] M y) where
  toFun v := v x ⊗ₜ v y
  map_update_add' v a u w := by
    obtain rfl | rfl := h a
    · simp [hxy.symm, TensorProduct.add_tmul]
    · simp [hxy, TensorProduct.tmul_add]
  map_update_smul' v a c w := by
    obtain rfl | rfl := h a
    · simp [hxy.symm, TensorProduct.smul_tmul']
    · simp [hxy]

/-- It is universal. -/
theorem isTensorMap_pairTensor : IsTensorMap (pairTensor (k := k) hxy h M) where
  exists_lift {U} _ _ g := by
    classical
    let B : M x →ₗ[k] M y →ₗ[k] U := LinearMap.mk₂ k
      (fun a b => g (Function.update (Function.update 0 x a) y b))
      (fun a a' b => by
        rw [Function.update_comm hxy, Function.update_comm hxy, Function.update_comm hxy]
        exact g.map_update_add _ _ _ _)
      (fun c a b => by
        rw [Function.update_comm hxy, Function.update_comm hxy]
        exact g.map_update_smul _ _ _ _)
      (fun a b b' => g.map_update_add _ _ _ _) (fun c a b => g.map_update_smul _ _ _ _)
    refine ⟨TensorProduct.lift B, fun v => congrArg g (funext fun a => ?_)⟩
    obtain rfl | rfl := h a
    · rw [Function.update_of_ne hxy, Function.update_self]
    · rw [Function.update_self]
  ext {U} _ _ L L' hL := TensorProduct.ext' fun a b => by
    classical
    have := hL (Function.update (Function.update 0 x a) y b)
    simpa [pairTensor, hxy] using this

end PairTensor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A map of a representation to the cycles of degree zero of a complex. -/
def fromVectors {V : FDComod.{u, u} k H} {N : ComoduleComplex k H}
    (L : V.carrier →ₗ[k] N.toComod.carrier) (h₀ : ∀ v, L v ∈ N.deg 0) (hd : ∀ v, N.diff (L v) = 0)
    (hc : ∀ v, N.toComod.coact (L v) = L.rTensor H (V.coact v)) :
    vectorTuple (fun _ : Fin 1 => V) ⟶ single N :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 (FinPtd.of.{u} 1)
     maps := fun j => degreeZeroMap _ (_root_.MultilinearMap.ofSubsingleton k V.carrier
       N.toComod.carrier (⟨j, mem_fibre.2 rfl⟩ : {a // a ∈ fibre (𝟙 (FinPtd.of.{u} 1)) j}) L)
         (fun _ => h₀ _) fun _ => hd _ },
    fun j => isEquivariant_degreeZeroMap (fun _ => h₀ _) (fun _ => hd _)
      (_root_.MultilinearMap.ofSubsingleton k _ _
        (⟨j, mem_fibre.2 rfl⟩ : {a // a ∈ fibre (𝟙 (FinPtd.of.{u} 1)) j}) (L.rTensor H))
      (fun _ r => congrArg (_ ⊗ₜ[k] ·) (Fintype.prod_subsingleton r _).symm) fun _ => hc _⟩

/-- A map of representations as a map of tuples with one member. -/
def mapVectors {V W : FDComod.{u, u} k H} (f : V ⟶ W) :
    vectorTuple (fun _ : Fin 1 => V) ⟶ vectorTuple fun _ : Fin 1 => W :=
  fromVectors (N := degreeZero W) (FDComod.Hom.toLinearMap f) (fun _ => (toZero W _).2)
    (fun _ => rfl) (FDComod.Hom.comm_apply f)

section Multiply

variable (j : Fin 1)

/-- The first of two inputs of a product. -/
def firstInput : {a // a ∈ fibre (FinPtd.fold.{u} 2) j} :=
  ⟨0, mem_fibre.2 (congrArg some (Subsingleton.elim _ _))⟩

/-- The second of two inputs of a product. -/
def secondInput : {a // a ∈ fibre (FinPtd.fold.{u} 2) j} :=
  ⟨1, mem_fibre.2 (congrArg some (Subsingleton.elim _ _))⟩

theorem firstInput_ne : firstInput.{u} j ≠ secondInput j := fun h =>
  absurd (congrArg Subtype.val h) zero_ne_one

theorem eq_firstInput_or (a : {a // a ∈ fibre (FinPtd.fold.{u} 2) j}) :
    a = firstInput j ∨ a = secondInput j :=
  (Fin.exists_fin_two.1 ⟨a.1, rfl⟩).imp (fun h => Subtype.ext h) fun h => Subtype.ext h

variable (V W : FDComod.{u, u} k H)

/-- The tensor product of the two inputs of a product. -/
def pairVectors : _root_.MultilinearMap k
    (fun a : {a // a ∈ fibre (FinPtd.fold.{u} 2) j} => (![V, W] a.1).carrier) (V ⊗ W).carrier :=
  pairTensor (firstInput_ne j) (eq_firstInput_or j) _

/-- The product of the coactions on two inputs. -/
def pairCoactions : _root_.MultilinearMap k
    (fun a : {a // a ∈ fibre (FinPtd.fold.{u} 2) j} => (![V, W] a.1).carrier ⊗[k] H)
    ((V ⊗ W).carrier ⊗[k] H) :=
  (FDComod.mulTensor k V.carrier W.carrier H).compMultilinearMap
    (pairTensor (firstInput_ne j) (eq_firstInput_or j) _)

variable {V W} in
theorem pairCoactions_tmul
    (v : ∀ a : {a // a ∈ fibre (FinPtd.fold.{u} 2) j}, (![V, W] a.1).carrier)
    (r : {a // a ∈ fibre (FinPtd.fold.{u} 2) j} → H) :
    (pairCoactions j V W fun a => v a ⊗ₜ[k] r a) = pairVectors j V W v ⊗ₜ[k] ∏ a, r a :=
  (FDComod.mulTensor_tmul k _ _ _ _ _ _ _).trans (congrArg (_ ⊗ₜ[k] ·)
    (Fintype.prod_eq_mul _ _ (firstInput_ne j) fun a ha =>
      ((eq_firstInput_or j a).elim ha.1 ha.2).elim).symm)

/-- The tensor product of the members of a pair of representations. -/
def multiply : vectorTuple ![V, W] ⟶ vectorTuple fun _ : Fin 1 => V ⊗ W :=
  ⟨{ algHom := 𝟙 _
     indexHom := FinPtd.fold.{u} 2
     maps := fun j => degreeZeroMap (N := degreeZero (V ⊗ W)) _ (pairVectors j V W)
       (fun _ => (toZero (V ⊗ W) _).2) fun _ => rfl },
    fun j => isEquivariant_degreeZeroMap (N := degreeZero (V ⊗ W)) (fun _ => (toZero (V ⊗ W) _).2)
      (fun _ => rfl) (pairCoactions j V W) (pairCoactions_tmul j) fun _ => rfl⟩

variable {V W} {N : ComoduleComplex k H}

/-- Maps out of a tensor product agree if they do after the map from the pair. -/
theorem multiply_hom_ext {F G : vectorTuple (fun _ : Fin 1 => V ⊗ W) ⟶ single N}
    (hF : F.1.indexHom = 𝟙 (FinPtd.of.{u} 1)) (hG : G.1.indexHom = 𝟙 (FinPtd.of.{u} 1))
    (h : multiply V W ≫ F = multiply V W ≫ G) : F = G := by
  have key : ∀ (j : Fin 1) (v : ∀ a, (![V, W] a).carrier),
      (F.1.maps j).toFun (zeroElems (onVectors (multiply V W) v)) =
        (G.1.maps j).toFun (zeroElems (onVectors (multiply V W) v)) := fun j v => by
    rw [← comp_toFun_zeroElems, ← comp_toFun_zeroElems, h]
  obtain ⟨⟨φ, I, f⟩, hf⟩ := F
  obtain ⟨⟨ψ, J, g⟩, hg⟩ := G
  obtain rfl : I = 𝟙 (FinPtd.of.{u} 1) := hF
  obtain rfl : J = 𝟙 (FinPtd.of.{u} 1) := hG
  refine hom_ext rfl fun j => toFun_eq_of_vectors fun t => ?_
  let i : {a // a ∈ fibre (𝟙 (FinPtd.of.{u} 1)) j} := ⟨j, mem_fibre.2 rfl⟩
  have e : ∀ {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
      (f : DerivedGeometry.MultilinearMap φ (fun _ : Fin 1 => (degreeZero (V ⊗ W)).toDGModule)
        (fibre (𝟙 (FinPtd.of.{u} 1)) j) N.toDGModule) (t : Fin 1 → (V ⊗ W).carrier),
      f.toFun (zeroElems t) = (onZero f).toLinearMap 0 i (t j) := fun f t =>
    (toFun_eq_onZero f _ fun _ _ => rfl).trans (congrArg (onZero f) (funext fun a => by
      obtain rfl : a = i := Subsingleton.elim a i
      exact (Function.update_self (β := fun _ => (V ⊗ W).carrier) i (t j) 0).symm))
  have hl : (onZero (f j)).toLinearMap 0 i = (onZero (g j)).toLinearMap 0 i :=
    TensorProduct.ext' fun v w => (e (f j) _).symm.trans
      ((key j (Fin.cons v (Fin.cons w finZeroElim))).trans (e (g j) _))
  exact (e (f j) t).trans ((LinearMap.congr_fun hl (t j)).trans (e (g j) t).symm)

/-- **The tensor product is universal** among maps from the pair. -/
theorem isStronglyCocartesian_multiply (V W : FDComod.{u, u} k H) :
    (toFinPtd k H).IsStronglyCocartesian (FinPtd.fold.{u + 1} 2) (multiply V W) := by
  obtain ⟨N, c, hc⟩ := exists_isStronglyCocartesian_single (vectorTuple ![V, W])
    (FinPtd.fold.{u + 1} 2)
  have hI : c.1.indexHom = FinPtd.fold.{u} 2 :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (vectorTuple ![V, W]) (single N)
      (FinPtd.fold.{u + 1} 2) c hc.toIsHomLift).symm
  replace hc : (toFinPtd k H).IsStronglyCocartesian (FinPtd.fold.{u + 1} 2) c := hc
  obtain ⟨b, hbI, hb⟩ : ∃ b : vectorTuple (fun _ : Fin 1 => V ⊗ W) ⟶ single N,
      b.1.indexHom = 𝟙 (FinPtd.of.{u} 1) ∧ multiply V W ≫ b = c := by
    clear hc
    obtain ⟨⟨φ, I, f⟩, hf⟩ := c
    obtain rfl : I = FinPtd.fold.{u} 2 := hI
    obtain ⟨L, h₀, hd, hcL, hL⟩ := exists_linear_factor (F := pairVectors 0 V W)
      (isTensorMap_pairTensor _ _ _) (pairCoactions_tmul 0) (fun _ => rfl) (f (0 : Fin 1))
      (hf (0 : Fin 1))
    refine ⟨fromVectors L h₀ hd hcL, rfl, hom_ext (Category.comp_id _) fun j => ?_⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine toFun_eq_of_vectors fun v => (comp_toFun_zeroElems _ _ _ _).trans ?_
    exact (hL fun a => v a.1).trans
      (toFun_eq_onZero (f (0 : Fin 1)) (zeroElems v) fun _ _ => rfl).symm
  have : (toFinPtd k H).IsHomLift (FinPtd.fold.{u + 1} 2) (multiply V W) :=
    isHomLift_of_forall _ _ fun _ => rfl
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) b :=
    isHomLift_of_forall _ _ fun a => congrFun hbI a
  let a : single N ⟶ vectorTuple fun _ : Fin 1 => V ⊗ W :=
    Functor.IsStronglyCocartesian.map (toFinPtd k H) (FinPtd.fold.{u + 1} 2) c (g := 𝟙 _)
      (Category.comp_id _).symm (multiply V W)
  have ha : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) a :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) _ c _ (multiply V W)
  have hca : c ≫ a = multiply V W :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) _ c _ (multiply V W)
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (𝟙 (single N)) :=
    isHomLift_of_forall _ _ fun _ => rfl
  have hba : b ≫ a = 𝟙 _ := multiply_hom_ext (N := degreeZero (V ⊗ W))
    (congrArg₂ (fun f g : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 => f ≫ g) hbI
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (single N) (single (degreeZero (V ⊗ W)))
        (𝟙 (FinPtd.of.{u + 1} 1)) a ha).symm)
    rfl (by rw [← Category.assoc, hb, hca, Category.comp_id])
  have hab : a ≫ b = 𝟙 _ := Functor.IsStronglyCocartesian.ext (toFinPtd k H)
    (FinPtd.fold.{u + 1} 2) c (𝟙 (FinPtd.of.{u + 1} 1))
      (by rw [← Category.assoc, hca, hb, Category.comp_id])
  have : IsIso a := ⟨b, hab, hba⟩
  have := Functor.IsStronglyCocartesian.comp (p := toFinPtd k H) (f := FinPtd.fold.{u + 1} 2)
    (g := 𝟙 (FinPtd.of.{u + 1} 1)) (φ := c) (ψ := a)
  rwa [Category.comp_id, hca] at this

end Multiply

end SatakeTheory
