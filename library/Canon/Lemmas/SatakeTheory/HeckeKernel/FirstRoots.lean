import Canon.Lemmas.LanglandsSpectral.HK.RootQuotient

/-!
# Pairs of roots with a given product and first root

Let the tensor product of two lines be the inverse image of a third line.  Changing the places of
the two roots, a map of pairs is the same as a map of the first roots and one of the products over
it, and every root of the third line at the image of a point is the product of a pair with any
given first root there.

## Main definitions

* `SatakeTheory.HeckeKernel.swapPair`, `SatakeTheory.HeckeKernel.swapLine`: changing places.

## Main results

* `SatakeTheory.HeckeKernel.rootPairsHom_ext_fst`, `SatakeTheory.HeckeKernel.exists_rootPairsHom_fst`
* `SatakeTheory.HeckeKernel.exists_rootPairs_fst`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement LanglandsSpectral
open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [CommRing k]

section Tensor

variable {R R' : CommAlgCat.{u} k} (h : R = R') (N : ModuleCat.{u} R) (M : ModuleCat.{u} R')

/-- The action on a module over an equal algebra. -/
theorem transportModule_symm_smul (r : R) (x : N) :
    (show transportModule h.symm N from r • x) =
      (eqToHom h).hom r • (show transportModule h.symm N from x) := by
  subst h
  change r • x = (eqToHom (rfl : R = R)).hom ((eqToHom (rfl : R = R)).hom r) • x
  simp

/-- The factors of a tensor product over equal algebras change places. -/
def swapTensor : N ⊗[R] transportModule h M →+ M ⊗[R'] transportModule h.symm N :=
  (TensorProduct.comm R' (transportModule h.symm N) M).toLinearMap.toAddMonoidHom.comp
    (semilinearTensor (σ := (eqToHom h).hom.toRingHom)
      (M := N) (M' := transportModule h M) (N := transportModule h.symm N) (N' := M)
      (AddMonoidHom.id N : N →+ N) (transportModule_symm_smul h N)
      (AddMonoidHom.id M : M →+ M) (fun _ _ => rfl))

/-- It is semilinear. -/
theorem swapTensor_smul (r : R) (x : N ⊗[R] transportModule h M) :
    swapTensor h N M (r • x) = (eqToHom h).hom r • swapTensor h N M x := by
  refine (congrArg (TensorProduct.comm R' (transportModule h.symm N) M)
    (semilinearTensor_smul (σ := (eqToHom h).hom.toRingHom) _ _ _ _ r x)).trans ?_
  exact map_smul _ _ _

end Tensor

variable {Y W : ClassicalPrestack k} {L M : StackLine Y} {L₀ : StackLine W}

/-- A pair of roots in the other order. -/
def swapPair (P : (rootPairs L M).obj) : (rootPairs M L).obj where
  fst := sndRoot P
  snd := fstRoot P
  iso := (pointIso P).symm
  isHomLift := by
    have h : Y.p.IsHomLift (𝟙 (Y.p.obj (fstRoot P).point)) (pointIso P).hom := P.isHomLift
    have := IsHomLift.lift_id_inv Y.p (Y.p.obj (fstRoot P).point) (pointIso P)
    exact rootPairs.base_eq P ▸ this

/-- The maps of pairs of roots in the other order. -/
def swapHom {P Q : (rootPairs L M).obj} (m : P ⟶ Q) : swapPair P ⟶ swapPair Q where
  fst := homSnd m
  snd := homFst m
  w := ((Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (rootPairs.comp_pointIso m)).trans
    (Category.assoc _ _ _))).symm

/-- An isomorphism of a line with a tensor product in the other order. -/
def swapLine {F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (φ : StackLine.Iso (L.tensor M) (L₀.pullback F)) :
    StackLine.Iso (M.tensor L) (L₀.pullback F) where
  app a := (TensorProduct.comm (Y.p.obj a) (M.module a) (L.module a)).trans (φ.app a)
  naturality {a b} ψ x := by
    refine Eq.trans ?_ (φ.naturality ψ (TensorProduct.comm (Y.p.obj a) (M.module a) (L.module a) x))
    refine congrArg (φ.app b) ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism of a pair lies over the identification of the algebras. -/
theorem map_pointIso (P : (rootPairs L M).obj) :
    Y.p.map (pointIso P).hom = eqToHom (rootPairs.base_eq P) := by
  have h := rootPairs.map_inv P
  rw [← cancel_mono (Y.p.map (pointIso P).inv), ← Y.p.map_comp, Iso.hom_inv_id, h]
  simp

variable (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)
  (φ : StackLine.Iso (L.tensor M) (L₀.pullback F))

/-- The square of the roots in the other order. -/
theorem squareMap_swapPair (P : (rootPairs L M).obj)
    (u v : (fstRoot P).root ⊗[Y.p.obj (fstRoot P).point]
      transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    (swapLine φ).app (sndRoot P).point (rootPairs.squareMap (swapPair P)
      (swapTensor (rootPairs.base_eq P) _ _ u ⊗ₜ swapTensor (rootPairs.base_eq P) _ _ v)) =
    φ.app (sndRoot P).point
      ((L.tensor M).map (pointIso P).hom (rootPairs.squareMap P (u ⊗ₜ v))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul a' b' =>
      let c : (sndRoot P).root := b
      let c' : (sndRoot P).root := b'
      refine congrArg (φ.app (sndRoot P).point) ?_
      change L.map (pointIso P).hom ((fstRoot P).square a a') ⊗ₜ[Y.p.obj (sndRoot P).point]
          (sndRoot P).square c c' =
        L.map (pointIso P).hom ((fstRoot P).square a a') ⊗ₜ[Y.p.obj (sndRoot P).point]
          M.map (pointIso P).hom (M.map (pointIso P).inv ((sndRoot P).square c c'))
      rw [← M.map_comp, Iso.inv_hom_id, M.map_id]

/-- **The product of a pair of roots maps to that in the other order.** -/
theorem exists_swapProduct (P : (rootPairs L M).obj) :
    ∃ κ : productPoint F φ P ⟶ productPoint F (swapLine φ) (swapPair P),
      κ.point = F.map (pointIso P).hom ∧
        κ.root = swapTensor (rootPairs.base_eq P) (fstRoot P).root (sndRoot P).root := by
  refine exists_squareRootPoint_hom (P := productPoint F φ P)
    (Q := productPoint F (swapLine φ) (swapPair P)) (F.map (pointIso P).hom)
    (transportMap (F.w_obj (fstRoot P).point) (F.w_obj (sndRoot P).point)
      (swapTensor (rootPairs.base_eq P) (fstRoot P).root (sndRoot P).root))
    (transportMap_smul (F.w_obj (fstRoot P).point) (F.w_obj (sndRoot P).point) _
      (g' := eqToHom (rootPairs.base_eq P)) ?_ (swapTensor_smul _ _ _)) fun u v => ?_
  · rw [← map_pointIso, map_eq_conj F (pointIso P).hom]
  · refine Eq.trans ?_ (squareMap_swapPair F φ P u v).symm
    exact (φ.naturality (pointIso P).hom _).symm

variable {F φ}

/-- **The maps of products to those in the other order are natural.** -/
theorem swapProduct_naturality {P Q : (rootPairs L M).obj} (ψ : P ⟶ Q)
    {κ : productPoint F φ P ⟶ productPoint F (swapLine φ) (swapPair P)}
    (hκ : κ.point = F.map (pointIso P).hom)
    (hκ' : κ.root = swapTensor (rootPairs.base_eq P) (fstRoot P).root (sndRoot P).root)
    {μ : productPoint F φ Q ⟶ productPoint F (swapLine φ) (swapPair Q)}
    (hμ : μ.point = F.map (pointIso Q).hom)
    (hμ' : μ.root = swapTensor (rootPairs.base_eq Q) (fstRoot Q).root (sndRoot Q).root) :
    (productTo F φ).map ψ ≫ μ = κ ≫ (productTo F (swapLine φ)).map (swapHom ψ) := by
  refine SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun x => ?_)
  · refine (congrArg (_ ≫ ·) hμ).trans (Eq.trans ?_ (congrArg (· ≫ _) hκ).symm)
    exact (F.map_comp _ _).symm.trans
      ((congrArg (fun z => F.map z) (rootPairs.comp_pointIso ψ)).trans (F.map_comp _ _))
  · refine (DFunLike.congr_fun hμ' _).trans (Eq.trans ?_ (congrArg
      (((productTo F (swapLine φ)).map (swapHom ψ) : productPoint F (swapLine φ) (swapPair P) ⟶
        productPoint F (swapLine φ) (swapPair Q)).root) (DFunLike.congr_fun hκ' x).symm))
    have key : ∀ z : (fstRoot P).root ⊗[Y.p.obj (fstRoot P).point]
        transportModule (rootPairs.base_eq P) (sndRoot P).root,
        swapTensor (rootPairs.base_eq Q) (fstRoot Q).root (sndRoot Q).root
          (rootPairs.productRoot ψ z) = rootPairs.productRoot (swapHom ψ)
            (swapTensor (rootPairs.base_eq P) (fstRoot P).root (sndRoot P).root z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    exact key x

/-- A map of square roots over an isomorphism is one. -/
theorem isIso_of_isIso_point {P Q : SquareRootPoint L₀} (m : P ⟶ Q) [IsIso m.point] : IsIso m := by
  have := (squareRootGerbe L₀).isStronglyCocartesian (a := P) (b := Q) m
  have : IsIso ((squareRootGerbe L₀).p.map (show (P : (squareRootGerbe L₀).obj) ⟶ Q from m)) :=
    inferInstanceAs (IsIso (W.p.map m.point))
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (squareRootGerbe L₀).p
    ((squareRootGerbe L₀).p.map (show (P : (squareRootGerbe L₀).obj) ⟶ Q from m)) m

/-- **A map of pairs is determined by its first component and the map of products.** -/
theorem rootPairsHom_ext_fst {P Q : (rootPairs L M).obj} {ψ ψ' : P ⟶ Q} (h : homFst ψ = homFst ψ')
    (hm : (productTo F φ).map ψ = (productTo F φ).map ψ') : ψ = ψ' := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_swapProduct F φ P
  obtain ⟨μ, hμ, hμ'⟩ := exists_swapProduct F φ Q
  have e : swapHom ψ = swapHom ψ' := rootPairsHom_ext (φ := swapLine φ) h κ
    ((swapProduct_naturality ψ hκ hκ' hμ hμ').symm.trans ((congrArg (· ≫ μ) hm).trans
      (swapProduct_naturality ψ' hκ hκ' hμ hμ')))
  exact ClassicalPrestack.FiberProductPoint.Hom.ext h
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e)

/-- **A map of first roots gives a map of pairs over any map of products.** -/
theorem exists_rootPairsHom_fst {P Q : (rootPairs L M).obj} (n : fstRoot P ⟶ fstRoot Q)
    (m : productPoint F φ P ⟶ productPoint F φ Q) (hm : m.point = F.map n.point) :
    ∃ ψ : P ⟶ Q, homFst ψ = n ∧ (productTo F φ).map ψ = m := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_swapProduct F φ P
  obtain ⟨μ, hμ, hμ'⟩ := exists_swapProduct F φ Q
  let χ : (sndRoot P).point ⟶ (sndRoot Q).point :=
    (pointIso P).inv ≫ n.point ≫ (pointIso Q).hom
  obtain ⟨ψ, -, h₂, h⟩ := exists_rootPairsHom (F := F) (φ := swapLine φ) (P := swapPair P)
    (Q := swapPair Q) χ n (by
      change ((pointIso P).inv ≫ n.point ≫ (pointIso Q).hom) ≫ (pointIso Q).inv =
        (pointIso P).inv ≫ n.point
      simp) κ (m ≫ μ) (by
      change κ.point ≫ F.map χ = m.point ≫ μ.point
      rw [hκ, hμ, hm, ← F.map_comp, ← F.map_comp, Iso.hom_inv_id_assoc])
  let ψ' : P ⟶ Q := swapHom ψ
  have : IsIso μ.point := hμ ▸ inferInstance
  have := isIso_of_isIso_point μ
  refine ⟨ψ', h₂, ?_⟩
  rw [← cancel_mono μ, swapProduct_naturality ψ' hκ hκ' hμ hμ']
  exact h

variable (F φ)

/-- **Every root of the third line at the image of a point is the product of a pair** with any
given first root there. -/
theorem exists_rootPairs_fst (Q : SquareRootPoint L) (P' : SquareRootPoint L₀)
    (ν : P'.point ⟶ F.obj Q.point) :
    ∃ (P : (rootPairs L M).obj) (e : fstRoot P = Q) (m : P' ⟶ productPoint F φ P),
      (show P'.point ⟶ F.obj (fstRoot P).point from m.point) ≫
        F.map (eqToHom (congrArg SquareRootPoint.point e)) = ν := by
  obtain ⟨P, rfl, hf, m, hi, hm⟩ := exists_rootPairs F (swapLine φ) Q P' ν
  let P₁ : (rootPairs L M).obj := swapPair P
  obtain ⟨κ, hκ, -⟩ := exists_swapProduct F φ P₁
  have : IsIso κ.point := hκ ▸ inferInstance
  have := isIso_of_isIso_point κ
  let m₁ : P' ⟶ productPoint F (swapLine φ) (swapPair P₁) := m
  refine ⟨P₁, rfl, m₁ ≫ inv κ, ?_⟩
  have h : (inv κ).point = F.map (pointIso P₁).inv := by
    have h₁ : (inv κ).point ≫ κ.point = 𝟙 _ := by
      rw [← SquareRootPoint.comp_point, IsIso.inv_hom_id]
      rfl
    rw [← cancel_mono κ.point, h₁, hκ, ← F.map_comp, Iso.inv_hom_id, F.map_id]
    rfl
  refine Eq.trans ?_ hm
  refine (Category.assoc _ _ _).trans (congrArg (m.point ≫ ·) ?_)
  refine (congrArg (· ≫ _) (h.trans (congrArg (fun z => F.map z) hi))).trans ?_
  exact (F.map_comp _ _).symm.trans (congrArg (fun z => F.map z) (eqToHom_trans _ _))

end SatakeTheory.HeckeKernel

end
