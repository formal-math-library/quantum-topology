/-
Derived pullbacks along composites of equivariant morphisms.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Composite
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackIso
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CompositeTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.Identity

/-!
# Derived pullbacks along composites of equivariant morphisms

For equivariant morphisms `φ : X ⟶ Y` and `ψ : Y ⟶ Z` the sums of weights of a sum of tensor
products with the bimodule of `ψ` are free on every open of `Y`, and pulling such a sum back along
`φ` multiplies the functions, giving the sum for the composite.  So the derived pullback along `ψ`
followed by that along `φ` is the derived pullback along the composite, compatibly with shifts.
The derived pullback along an identity is the identity.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.pullbackSumIso`: pullback of the sums for `ψ`.
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackCompIso`: composites.
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackIdIso`: identities.
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule
  KernelCalculus.CategoryTheory.Linear.RightModule TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S} (φ : Map X Y) (ψ : Map Y Z)

section Multiply

open scoped Classical in
/-- The pullback of the functions on `V` to an open of `X`, zero unless its image lies in `V`. -/
def pullTo (V : Q) (U : P) : Y.ring V →ₗ[ℂ] X.ring U :=
  if h : V ≤ φ.base U then (φ.app U).toLinearMap ∘ₗ (Y.res h).toLinearMap else 0

theorem pullTo_of_le {V : Q} {U : P} (h : V ≤ φ.base U) (f : Y.ring V) :
    pullTo φ V U f = φ.app U (Y.res h f) := by
  rw [pullTo, dif_pos h]
  rfl

theorem mul_pullTo_mem {A : Z.Site} {A' : Y.Site} {B : X.Site} {f : Y.ring A'.pos}
    (hf : f ∈ ψ.homTo A A') {g : X.ring B.pos} (hg : g ∈ φ.homTo A' B) :
    g * pullTo φ A'.pos B.pos f ∈ (φ.comp ψ).homTo A B := by
  by_cases h : A'.pos ≤ φ.base B.pos
  · rw [pullTo_of_le φ h]
    refine ⟨?_, fun hn => ?_⟩
    · rw [show B.wt - A.wt = (B.wt - A'.wt) + (A'.wt - A.wt) by ring]
      exact mul_mem_piece hg.1 (φ.app_mem_piece (res_mem_piece h hf.1))
    · rw [hf.2 fun h' => hn (h'.trans (ψ.base_monotone h)), map_zero, map_zero, mul_zero]
  · rw [hg.2 h, zero_mul]
    exact zero_mem _

/-- A function on `Y` times one on `X`. -/
def mulHom (A : Z.Site) (A' : Y.Site) (B : X.Site) :
    ψ.homTo A A' →ₗ[ℂ] φ.homTo A' B →ₗ[ℂ] (φ.comp ψ).homTo A B :=
  LinearMap.mk₂ ℂ (fun f g => ⟨g.1 * pullTo φ A'.pos B.pos f.1, mul_pullTo_mem φ ψ f.2 g.2⟩)
    (fun f f' g => Subtype.ext (by
      show g.1 * pullTo φ _ _ (f.1 + f'.1) = g.1 * _ + g.1 * _
      rw [map_add, mul_add]))
    (fun c f g => Subtype.ext (by
      show g.1 * pullTo φ _ _ (c • f.1) = c • (g.1 * _)
      rw [map_smul, mul_smul_comm]))
    (fun f g g' => Subtype.ext (add_mul g.1 g'.1 _))
    fun c f g => Subtype.ext (smul_mul_assoc c g.1 _)

theorem mulHom_resMul (A : Z.Site) (A' : Y.Site) {B B' : X.Site} (g : B ⟶ B')
    (f : ψ.homTo A A') (y : φ.homTo A' B) :
    mulHom φ ψ A A' B' f ((φ.bimodule.obj (Opposite.op A')).obj.map g y) =
      ((φ.comp ψ).bimodule.obj (Opposite.op A)).obj.map g (mulHom φ ψ A A' B f y) :=
  Subtype.ext <| by
    show Map.resMul g y.1 * pullTo φ A'.pos B'.pos f.1 =
      Map.resMul g (y.1 * pullTo φ A'.pos B.pos f.1)
    by_cases h : B.pos ≤ B'.pos
    · rw [Map.resMul_apply g h, Map.resMul_apply g h, map_mul]
      by_cases hA : A'.pos ≤ φ.base B.pos
      · rw [pullTo_of_le φ hA, pullTo_of_le φ (hA.trans (φ.base_monotone h)), φ.natural h,
          Y.res_trans]
        ring
      · rw [y.2.2 hA]
        simp
    · simp [Map.resMul, h]

theorem mulHom_balanced (A : Z.Site) {A' A'' : Y.Site} (t : A' ⟶ A'') (B : X.Site)
    (f : ψ.homTo A A') (y : φ.homTo A'' B) :
    mulHom φ ψ A A'' B ((ψ.bimodule.obj (Opposite.op A)).obj.map t f) y =
      mulHom φ ψ A A' B f ((φ.bimodule.map t.op).hom.app B y) :=
  Subtype.ext <| by
    show y.1 * pullTo φ A''.pos B.pos (Map.resMul t f.1) =
      φ.pullFun t B.pos * y.1 * pullTo φ A'.pos B.pos f.1
    by_cases hA : A''.pos ≤ φ.base B.pos
    · by_cases h : A'.pos ≤ A''.pos
      · rw [pullTo_of_le φ hA, pullTo_of_le φ (h.trans hA), φ.pullFun_of_le t hA,
          Map.resMul_apply t h, map_mul, Y.res_trans, map_mul]
        ring
      · simp [Map.resMul, h, φ.pullFun_of_le t hA, t.2.2 h]
    · rw [y.2.2 hA]
      simp

theorem mulHom_assoc {A₂ A : Z.Site} (h : A₂ ⟶ A) (A' : Y.Site) (B : X.Site) (f : ψ.homTo A A')
    (y : φ.homTo A' B) :
    mulHom φ ψ A₂ A' B ((ψ.bimodule.map h.op).hom.app A' f) y =
      ((φ.comp ψ).bimodule.map h.op).hom.app B (mulHom φ ψ A A' B f y) :=
  Subtype.ext <| by
    show y.1 * pullTo φ A'.pos B.pos (ψ.pullFun h A'.pos * f.1) =
      (φ.comp ψ).pullFun h B.pos * (y.1 * pullTo φ A'.pos B.pos f.1)
    by_cases hA' : A'.pos ≤ φ.base B.pos
    · by_cases hA : A.pos ≤ ψ.base A'.pos
      · rw [ψ.pullFun_of_le h hA, pullTo_of_le φ hA', pullTo_of_le φ hA',
          (φ.comp ψ).pullFun_of_le h (hA.trans (ψ.base_monotone hA')), map_mul, map_mul,
          ψ.natural hA', Z.res_trans]
        show y.1 * (φ.app _ (ψ.app _ _) * _) = φ.app _ (ψ.app _ _) * (y.1 * _)
        exact mul_left_comm _ _ _
      · rw [f.2.2 hA, mul_zero, map_zero, mul_zero, mul_zero]
    · rw [y.2.2 hA']
      simp

end Multiply

section Sums

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'} (χ : Map X' Y') (M : Y'.Modules)

/-- An element of a summand of the sum of tensor products with the bimodule of a morphism. -/
def sumTmul (A : Y'.Site) (B : X'.Site) :
    M.obj.obj A →ₗ[ℂ] χ.homTo A B →ₗ[ℂ] ((bimoduleSum χ.bimodule).obj M).obj.obj B :=
  (TensorProduct.mk ℂ (M.obj.obj A) (χ.homTo A B)).compr₂
    (incl (fun A => χ.bimodule.obj (Opposite.op A)) M A B)

open scoped Classical in
/-- Bilinear maps on the summands give a map out of the sum. -/
def sumDesc {W : Type} [AddCommGroup W] [Module ℂ W] (B : X'.Site)
    (L : ∀ A, M.obj.obj A →ₗ[ℂ] χ.homTo A B →ₗ[ℂ] W) :
    ((bimoduleSum χ.bimodule).obj M).obj.obj B →ₗ[ℂ] W :=
  DirectSum.toModule ℂ Y'.Site _ fun A => TensorProduct.lift (L A)

theorem sumDesc_tmul {W : Type} [AddCommGroup W] [Module ℂ W] (B : X'.Site)
    (L : ∀ A, M.obj.obj A →ₗ[ℂ] χ.homTo A B →ₗ[ℂ] W) (A : Y'.Site) (m : M.obj.obj A)
    (f : χ.homTo A B) : sumDesc χ M B L (sumTmul χ M A B m f) = L A m f := by
  classical
  unfold sumDesc sumTmul incl
  erw [DirectSum.toModule_lof]
  rfl

/-- Maps out of the values of the sums agree if they do on the summands. -/
theorem sum_hom_ext {B : X'.Site} {W : Type} [AddCommGroup W] [Module ℂ W]
    {u v : ((bimoduleSum χ.bimodule).obj M).obj.obj B →ₗ[ℂ] W}
    (h : ∀ (A : Y'.Site) (m : M.obj.obj A) (f : χ.homTo A B),
      u (sumTmul χ M A B m f) = v (sumTmul χ M A B m f)) : u = v := by
  classical
  exact DirectSum.linearMap_ext ℂ fun A => TensorProduct.ext' (h A)

theorem sumTmul_map (A : Y'.Site) {B B' : X'.Site} (g : B ⟶ B') (m : M.obj.obj A)
    (f : χ.homTo A B) :
    ((bimoduleSum χ.bimodule).obj M).obj.map g (sumTmul χ M A B m f) =
      sumTmul χ M A B' m ((χ.bimodule.obj (Opposite.op A)).obj.map g f) :=
  familySum_map_incl (fun A => χ.bimodule.obj (Opposite.op A)) M A g m f

theorem sumTmul_app_map {M' : Y'.Modules} (η : M ⟶ M') (A : Y'.Site) (B : X'.Site)
    (m : M.obj.obj A) (f : χ.homTo A B) :
    ((bimoduleSum χ.bimodule).map η).hom.app B (sumTmul χ M A B m f) =
      sumTmul χ M' A B (η.hom.app A m) f :=
  familySum_map_app_incl (fun A => χ.bimodule.obj (Opposite.op A)) η A B m f

/-- An element of a summand of the free cover. -/
def coverTmul (A₂ A : Y'.Site) :
    M.obj.obj A₂ →ₗ[ℂ] (A₂ ⟶ A) →ₗ[ℂ] ((freeCover ℂ Y'.Site).obj M).obj.obj A :=
  (TensorProduct.mk ℂ (M.obj.obj A₂) (A₂ ⟶ A)).compr₂ (incl (corep ℂ) M A₂ A)

/-- Maps out of the values of the free cover agree if they do on the summands. -/
theorem cover_hom_ext {A : Y'.Site} {W : Type} [AddCommGroup W] [Module ℂ W]
    {u v : ((freeCover ℂ Y'.Site).obj M).obj.obj A →ₗ[ℂ] W}
    (h : ∀ (A₂ : Y'.Site) (m : M.obj.obj A₂) (t : A₂ ⟶ A),
      u (coverTmul M A₂ A m t) = v (coverTmul M A₂ A m t)) : u = v := by
  classical
  exact DirectSum.linearMap_ext ℂ fun A₂ => TensorProduct.ext' (h A₂)

theorem actMap_sumTmul (A₂ A : Y'.Site) (B : X'.Site) (m : M.obj.obj A₂) (t : A₂ ⟶ A)
    (f : χ.homTo A B) :
    (actMap χ.bimodule M).hom.app B
        (sumTmul χ ((freeCover ℂ Y'.Site).obj M) A B (coverTmul M A₂ A m t) f) =
      sumTmul χ M A₂ B m ((χ.bimodule.map t.op).hom.app B f) :=
  bimoduleAct_app_incl χ.bimodule M A₂ A B m t f

end Sums

section Pairing

variable (M : Z.Modules)

/-- The pairing of the sums for `ψ` with the bimodule of `φ`. -/
def compPairApp (A' : Y.Site) (B : X.Site) :
    ((bimoduleSum ψ.bimodule).obj M).obj.obj A' →ₗ[ℂ] φ.homTo A' B →ₗ[ℂ]
      ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.obj B :=
  sumDesc ψ M A' fun A =>
    (LinearMap.llcomp ℂ (φ.homTo A' B) ((φ.comp ψ).homTo A B) _).compl₁₂
      (sumTmul (φ.comp ψ) M A B) (mulHom φ ψ A A' B)

theorem compPairApp_tmul (A : Z.Site) (A' : Y.Site) (B : X.Site) (m : M.obj.obj A)
    (f : ψ.homTo A A') (g : φ.homTo A' B) :
    compPairApp φ ψ M A' B (sumTmul ψ M A A' m f) g =
      sumTmul (φ.comp ψ) M A B m (mulHom φ ψ A A' B f g) := by
  rw [compPairApp, sumDesc_tmul]
  rfl

theorem compPairApp_naturality (A' : Y.Site) {B B' : X.Site} (g : B ⟶ B')
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A' B) :
    compPairApp φ ψ M A' B' x ((φ.bimodule.obj (Opposite.op A')).obj.map g y) =
      ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.map g (compPairApp φ ψ M A' B x y) := by
  refine LinearMap.congr_fun (sum_hom_ext ψ M
    (u := (compPairApp φ ψ M A' B').flip ((φ.bimodule.obj (Opposite.op A')).obj.map g y))
    (v := (((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.map g).hom ∘ₗ
      (compPairApp φ ψ M A' B).flip y) fun A m f => ?_) x
  refine (compPairApp_tmul φ ψ M A A' B' m f _).trans (Eq.symm ?_)
  refine (congrArg (((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.map g)
    (compPairApp_tmul φ ψ M A A' B m f y)).trans ?_
  exact (sumTmul_map _ M A g m _).trans
    (congrArg (sumTmul (φ.comp ψ) M A B' m) (mulHom_resMul φ ψ A A' g f y).symm)

theorem compPairApp_balanced {A' A'' : Y.Site} (t : A' ⟶ A'') (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A'' B) :
    compPairApp φ ψ M A'' B (((bimoduleSum ψ.bimodule).obj M).obj.map t x) y =
      compPairApp φ ψ M A' B x ((φ.bimodule.map t.op).hom.app B y) := by
  refine LinearMap.congr_fun (sum_hom_ext ψ M
    (u := (compPairApp φ ψ M A'' B).flip y ∘ₗ (((bimoduleSum ψ.bimodule).obj M).obj.map t).hom)
    (v := (compPairApp φ ψ M A' B).flip ((φ.bimodule.map t.op).hom.app B y)) fun A m f => ?_) x
  refine (congrArg (fun z => compPairApp φ ψ M A'' B z y) (sumTmul_map ψ M A t m f)).trans ?_
  exact (compPairApp_tmul φ ψ M A A'' B m _ y).trans
    ((congrArg (sumTmul (φ.comp ψ) M A B m) (mulHom_balanced φ ψ A t B f y)).trans
      (compPairApp_tmul φ ψ M A A' B m f _).symm)

/-- **The pairing of the sums for `ψ` with the bimodule of `φ`.** -/
def compPairing :
    Pairing φ.bimodule ((bimoduleSum ψ.bimodule).obj M)
      ((bimoduleSum (φ.comp ψ).bimodule).obj M) where
  app := compPairApp φ ψ M
  naturality A' _ _ g x y := compPairApp_naturality φ ψ M A' g x y
  balanced t B x y := compPairApp_balanced φ ψ M t B x y

open scoped Classical in
/-- The unit of a function of `Y` on the image of an open of `X`, if it is defined there. -/
def compOne (A : Z.Site) (B : X.Site) : ψ.homTo A (⟨φ.base B.pos, A.wt⟩ : Y.Site) :=
  if h : A.pos ≤ ψ.base (φ.base B.pos) then
    ⟨1, by rw [show A.wt - A.wt = (0 : ℤ) from sub_self _]; exact one_mem_piece _,
      fun hn => absurd h hn⟩
  else 0

theorem compOne_coe {A : Z.Site} {B : X.Site} (h : A.pos ≤ ψ.base (φ.base B.pos)) :
    (compOne φ ψ A B).1 = 1 := by
  rw [compOne, dif_pos h]

/-- A function for the composite as one for `φ` on the image. -/
def compLift (A : Z.Site) (B : X.Site) :
    (φ.comp ψ).homTo A B →ₗ[ℂ] φ.homTo (⟨φ.base B.pos, A.wt⟩ : Y.Site) B :=
  LinearMap.codRestrict _ (Submodule.subtype _) fun g => ⟨g.2.1, fun hn => absurd le_rfl hn⟩

theorem mulHom_compOne (A : Z.Site) (B : X.Site) (g : (φ.comp ψ).homTo A B) :
    mulHom φ ψ A ⟨φ.base B.pos, A.wt⟩ B (compOne φ ψ A B) (compLift φ ψ A B g) = g :=
  Subtype.ext <| by
    show g.1 * pullTo φ _ _ (compOne φ ψ A B).1 = g.1
    by_cases h : A.pos ≤ ψ.base (φ.base B.pos)
    · rw [compOne_coe φ ψ h, pullTo_of_le φ le_rfl, map_one, map_one, mul_one]
    · rw [g.2.2 h, zero_mul]

/-- The sections of the pairing. -/
def compSection (B : X.Site) :
    ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.obj B →ₗ[ℂ]
      ((bimoduleSum φ.bimodule).obj ((bimoduleSum ψ.bimodule).obj M)).obj.obj B :=
  sumDesc (φ.comp ψ) M B fun A =>
    (sumTmul φ ((bimoduleSum ψ.bimodule).obj M) ⟨φ.base B.pos, A.wt⟩ B).compl₁₂
      ((sumTmul ψ M A ⟨φ.base B.pos, A.wt⟩).flip (compOne φ ψ A B)) (compLift φ ψ A B)

theorem compSection_tmul (A : Z.Site) (B : X.Site) (m : M.obj.obj A)
    (g : (φ.comp ψ).homTo A B) :
    compSection φ ψ M B (sumTmul (φ.comp ψ) M A B m g) =
      sumTmul φ ((bimoduleSum ψ.bimodule).obj M) ⟨φ.base B.pos, A.wt⟩ B
        (sumTmul ψ M A ⟨φ.base B.pos, A.wt⟩ m (compOne φ ψ A B)) (compLift φ ψ A B g) := by
  rw [compSection, sumDesc_tmul]
  rfl

theorem compPairing_desc_tmul (A' : Y.Site) (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A' B) :
    (compPairing φ ψ M).descAt B (sumTmul φ _ A' B x y) = compPairApp φ ψ M A' B x y :=
  (compPairing φ ψ M).descAt_incl A' B x y

theorem compPairing_desc_compSection (B : X.Site)
    (z : ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.obj B) :
    (compPairing φ ψ M).desc.hom.app B (compSection φ ψ M B z) = z := by
  refine LinearMap.congr_fun (sum_hom_ext (φ.comp ψ) M
    (u := (compPairing φ ψ M).descAt B ∘ₗ compSection φ ψ M B) (v := LinearMap.id)
    fun A m g => ?_) z
  refine (congrArg ((compPairing φ ψ M).descAt B) (compSection_tmul φ ψ M A B m g)).trans ?_
  exact (compPairing_desc_tmul φ ψ M _ B _ _).trans ((compPairApp_tmul φ ψ M A _ B m _ _).trans
    (congrArg (sumTmul (φ.comp ψ) M A B m) (mulHom_compOne φ ψ A B g)))

/-- The projection to the tensor product, at an object. -/
def projAt (B : X.Site) :
    ((bimoduleSum φ.bimodule).obj ((bimoduleSum ψ.bimodule).obj M)).obj.obj B →ₗ[ℂ]
      ((tensorWith φ.bimodule).obj ((bimoduleSum ψ.bimodule).obj M)).obj.obj B :=
  (((tensorProj φ.bimodule).app ((bimoduleSum ψ.bimodule).obj M)).hom.app B).hom

theorem projAt_map {A' A'' : Y.Site} (t : A' ⟶ A'') (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A'' B) :
    projAt φ ψ M B (sumTmul φ _ A'' B (((bimoduleSum ψ.bimodule).obj M).obj.map t x) y) =
      projAt φ ψ M B (sumTmul φ _ A' B x ((φ.bimodule.map t.op).hom.app B y)) :=
  tensorProj_incl_map φ.bimodule ((bimoduleSum ψ.bimodule).obj M) t B x y

/-- Every summand is congruent to its section. -/
theorem projAt_compSection (A' : Y.Site) (B : X.Site) (A : Z.Site) (m : M.obj.obj A)
    (f : ψ.homTo A A') (y : φ.homTo A' B) :
    projAt φ ψ M B (sumTmul φ _ A' B (sumTmul ψ M A A' m f) y) =
      projAt φ ψ M B
        (compSection φ ψ M B (sumTmul (φ.comp ψ) M A B m (mulHom φ ψ A A' B f y))) := by
  by_cases hy : A'.pos ≤ φ.base B.pos
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 hy)
    simp only [map_zero]
  by_cases hf : A.pos ≤ ψ.base A'.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 hf)
    simp only [map_zero, LinearMap.zero_apply]
  rw [compSection_tmul]
  let A₀ : Y.Site := ⟨φ.base B.pos, A.wt⟩
  let A₁ : Y.Site := ⟨φ.base B.pos, A'.wt⟩
  let t : A' ⟶ A₁ := toOpen (φ.base B.pos) hy
  let g : A₀ ⟶ A₁ := Site.homMk le_rfl
    (show Y.res hy f.1 ∈ Y.piece (φ.base B.pos) (A'.wt - A.wt) from res_mem_piece hy f.2.1)
  let y₁ : φ.homTo A₁ B := ⟨y.1, y.2.1, fun hn => absurd le_rfl hn⟩
  have hK : (φ.bimodule.map t.op).hom.app B y₁ = y := Subtype.ext <| by
    show φ.pullFun t B.pos * y.1 = y.1
    rw [φ.pullFun_of_le t le_rfl, Y.res_self, show t.1 = 1 from toOpen_coe _ hy, map_one, one_mul]
  have hg : (φ.bimodule.map g.op).hom.app B y₁ = compLift φ ψ A B (mulHom φ ψ A A' B f y) :=
    Subtype.ext <| by
      show φ.pullFun g B.pos * y.1 = y.1 * pullTo φ A'.pos B.pos f.1
      rw [φ.pullFun_of_le g le_rfl, Y.res_self, pullTo_of_le φ hy, mul_comm]
      rfl
  have hres : (ψ.bimodule.obj (Opposite.op A)).obj.map t f =
      (ψ.bimodule.obj (Opposite.op A)).obj.map g (compOne φ ψ A B) := Subtype.ext <| by
    show Map.resMul t f.1 = Map.resMul g (compOne φ ψ A B).1
    rw [Map.resMul_apply t hy, Map.resMul_apply g le_rfl,
      compOne_coe φ ψ (hf.trans (ψ.base_monotone hy)), map_one, one_mul,
      show t.1 = 1 from toOpen_coe _ hy, mul_one]
    rfl
  have hx : ((bimoduleSum ψ.bimodule).obj M).obj.map t (sumTmul ψ M A A' m f) =
      ((bimoduleSum ψ.bimodule).obj M).obj.map g (sumTmul ψ M A A₀ m (compOne φ ψ A B)) :=
    (sumTmul_map ψ M A t m f).trans
      ((congrArg (sumTmul ψ M A A₁ m) hres).trans (sumTmul_map ψ M A g m _).symm)
  have h₁ := projAt_map φ ψ M t B (sumTmul ψ M A A' m f) y₁
  have h₂ := projAt_map φ ψ M g B (sumTmul ψ M A A₀ m (compOne φ ψ A B)) y₁
  rw [hK, hx, h₂, hg] at h₁
  exact h₁.symm

theorem tensorProj_incl_eq_compSection (A' : Y.Site) (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A' B) :
    projAt φ ψ M B (sumTmul φ _ A' B x y) =
      projAt φ ψ M B (compSection φ ψ M B (compPairApp φ ψ M A' B x y)) := by
  refine LinearMap.congr_fun (sum_hom_ext ψ M
    (u := projAt φ ψ M B ∘ₗ (sumTmul φ _ A' B).flip y)
    (v := projAt φ ψ M B ∘ₗ compSection φ ψ M B ∘ₗ (compPairApp φ ψ M A' B).flip y)
    fun A m f => ?_) x
  exact (projAt_compSection φ ψ M A' B A m f y).trans (congrArg
    (fun z => projAt φ ψ M B (compSection φ ψ M B z)) (compPairApp_tmul φ ψ M A A' B m f y).symm)

instance isIso_descTensor_compPairing : IsIso (compPairing φ ψ M).descTensor :=
  (compPairing φ ψ M).isIso_descTensor (compSection φ ψ M) (compPairing_desc_compSection φ ψ M)
    (tensorProj_incl_eq_compSection φ ψ M)

end Pairing

theorem compPairApp_map {M M' : Z.Modules} (η : M ⟶ M') (A' : Y.Site) (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj M).obj.obj A') (y : φ.homTo A' B) :
    compPairApp φ ψ M' A' B (((bimoduleSum ψ.bimodule).map η).hom.app A' x) y =
      ((bimoduleSum (φ.comp ψ).bimodule).map η).hom.app B (compPairApp φ ψ M A' B x y) := by
  refine LinearMap.congr_fun (sum_hom_ext ψ M
    (u := (compPairApp φ ψ M' A' B).flip y ∘ₗ (((bimoduleSum ψ.bimodule).map η).hom.app A').hom)
    (v := (((bimoduleSum (φ.comp ψ).bimodule).map η).hom.app B).hom ∘ₗ
      (compPairApp φ ψ M A' B).flip y) fun A m f => ?_) x
  refine (congrArg (fun z => compPairApp φ ψ M' A' B z y)
    (sumTmul_app_map ψ M η A A' m f)).trans ((compPairApp_tmul φ ψ M' A A' B _ f y).trans
      (Eq.symm ?_))
  exact (congrArg (((bimoduleSum (φ.comp ψ).bimodule).map η).hom.app B)
    (compPairApp_tmul φ ψ M A A' B m f y)).trans (sumTmul_app_map (φ.comp ψ) M η A B m _)

theorem compPairApp_act (M : Z.Modules) (A' : Y.Site) (B : X.Site)
    (x : ((bimoduleSum ψ.bimodule).obj ((freeCover ℂ Z.Site).obj M)).obj.obj A')
    (y : φ.homTo A' B) :
    compPairApp φ ψ M A' B ((actMap ψ.bimodule M).hom.app A' x) y =
      (actMap (φ.comp ψ).bimodule M).hom.app B
        (compPairApp φ ψ ((freeCover ℂ Z.Site).obj M) A' B x y) := by
  let u : ((bimoduleSum ψ.bimodule).obj ((freeCover ℂ Z.Site).obj M)).obj.obj A' →ₗ[ℂ]
      ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.obj B :=
    (compPairApp φ ψ M A' B).flip y ∘ₗ ((actMap ψ.bimodule M).hom.app A').hom
  let v : ((bimoduleSum ψ.bimodule).obj ((freeCover ℂ Z.Site).obj M)).obj.obj A' →ₗ[ℂ]
      ((bimoduleSum (φ.comp ψ).bimodule).obj M).obj.obj B :=
    ((actMap (φ.comp ψ).bimodule M).hom.app B).hom ∘ₗ
      (compPairApp φ ψ ((freeCover ℂ Z.Site).obj M) A' B).flip y
  refine LinearMap.congr_fun (sum_hom_ext ψ _ (u := u) (v := v) fun A z f => ?_) x
  refine LinearMap.congr_fun (cover_hom_ext M (u := u ∘ₗ (sumTmul ψ _ A A').flip f)
    (v := v ∘ₗ (sumTmul ψ _ A A').flip f) fun A₂ m h => ?_) z
  refine (congrArg (fun w => compPairApp φ ψ M A' B w y)
    (actMap_sumTmul ψ M A₂ A A' m h f)).trans ((compPairApp_tmul φ ψ M A₂ A' B m _ y).trans
      (Eq.symm ?_))
  exact (congrArg ((actMap (φ.comp ψ).bimodule M).hom.app B)
    (compPairApp_tmul φ ψ ((freeCover ℂ Z.Site).obj M) A A' B _ f y)).trans
      ((actMap_sumTmul (φ.comp ψ) M A₂ A B m h _).trans
        (congrArg (sumTmul (φ.comp ψ) M A₂ B m) (mulHom_assoc φ ψ h A' B f y).symm))

/-- **The pullback along `φ` of the sums for `ψ` is the sums for the composite.** -/
def pullbackSumIso :
    bimoduleSum ψ.bimodule ⋙ tensorWith φ.bimodule ≅ bimoduleSum (φ.comp ψ).bimodule :=
  NatIso.ofComponents (fun M => asIso (compPairing φ ψ M).descTensor) fun {M M'} η =>
    Pairing.map_comp_descTensor (compPairing φ ψ M) (compPairing φ ψ M') _ _
      (compPairApp_map φ ψ η)

theorem pullbackSumIso_act (M : Z.Modules) :
    (tensorWith φ.bimodule).map (actMap ψ.bimodule M) ≫ (pullbackSumIso φ ψ).hom.app M =
      (pullbackSumIso φ ψ).hom.app ((freeCover ℂ Z.Site).obj M) ≫
        actMap (φ.comp ψ).bimodule M :=
  Pairing.map_comp_descTensor (compPairing φ ψ _) (compPairing φ ψ M) _ _
    (compPairApp_act φ ψ M)

/-- The sums of weights of the sums for `ψ` are free on every open. -/
theorem free_tot_bimoduleSum (M : Z.Modules) (V : Q) :
    Module.Free (Y.ring V) ((totFunctor V).obj ((bimoduleSum ψ.bimodule).obj M)) :=
  let _ := (ψ.app V).toRingHom.toAlgebra
  have := free_tot_freeCover M (ψ.base V)
  have : Module.Free (Y.ring V) ((ModuleCat.extendScalars (ψ.app V).toRingHom).obj
      ((totFunctor (ψ.base V)).obj ((freeCover ℂ Z.Site).obj M))) :=
    inferInstanceAs (Module.Free (Y.ring V) (Y.ring V ⊗[Z.ring (ψ.base V)]
      Tot ((freeCover ℂ Z.Site).obj M) (ψ.base V)))
  Module.Free.of_equiv (asIso (BarOpen.compareHom ψ V M)).toLinearEquiv

/-- The bar complexes of the sums for `ψ` are exact away from degree zero. -/
theorem exactAt_bar_bimoduleSum (M : Z.Modules) (n : ℤ) (hn : n ≠ 0) :
    ((bar φ.bimodule).obj ((bimoduleSum ψ.bimodule).obj M)).ExactAt n :=
  exactAt_bar_of_flat φ (fun U =>
    have := free_tot_bimoduleSum ψ M (φ.base U)
    inferInstance) hn

/-- The bar complex of `φ` on that of `ψ` maps to that of the composite. -/
def compBarMap :
    bar ψ.bimodule ⋙ HomologicalComplex₂.totalisation (bar φ.bimodule) ⟶
      bar (φ.comp ψ).bimodule :=
  compositeAugmentation (pullbackSumIso φ ψ) (pullbackSumIso_act φ ψ)

theorem quasiIso_compBarMap (M : Z.Modules) : QuasiIso ((compBarMap φ ψ).app M) :=
  quasiIso_compositeAugmentation (pullbackSumIso φ ψ) (pullbackSumIso_act φ ψ)
    (exactAt_bar_bimoduleSum φ ψ) M

/-- **The derived pullback along a composite is the composite of the derived pullbacks.** -/
def derivedPullbackCompIso :
    derivedPullback ψ ⋙ derivedPullback φ ≅ derivedPullback (φ.comp ψ) :=
  derivedBarCompIso (compBarMap φ ψ) (quasiIso_compBarMap φ ψ)

section Identity

variable (X)

theorem bijective_id_app (U : P) : Function.Bijective ((Map.id X).app U) :=
  Function.bijective_id

/-- The morphisms of opens and weights of `X` as values of the bimodule of the identity. -/
def idValueEquiv (A B : X.Site) :
    (A ⟶ (𝟭 X.Site).obj B) ≃ₗ[ℂ] ((Map.id X).bimodule.obj (Opposite.op A)).obj.obj B :=
  (Map.id X).bimoduleValueEquiv (bijective_id_app X) A B

theorem idValueEquiv_comp {A' A : X.Site} (h : A' ⟶ A) (B : X.Site) (f : A ⟶ B) :
    idValueEquiv X A' B (h ≫ f) =
      ((Map.id X).bimodule.map h.op).hom.app B (idValueEquiv X A B f) :=
  (Map.id X).bimoduleValueEquiv_comp (bijective_id_app X) h B f

theorem idValueEquiv_map (A : X.Site) {B B' : X.Site} (g : B ⟶ B') (f : A ⟶ B) :
    idValueEquiv X A B' (f ≫ (𝟭 X.Site).map g) =
      ((Map.id X).bimodule.obj (Opposite.op A)).obj.map g (idValueEquiv X A B f) :=
  (congrArg (idValueEquiv X A B') (congrArg (f ≫ ·) (Subtype.ext
    ((Map.id X).siteFunctor_map_app (bijective_id_app X) g).symm :
      g = ((Map.id X).siteFunctor (bijective_id_app X)).map g))).trans
    ((Map.id X).bimoduleValueEquiv_map (bijective_id_app X) A g f)

/-- Pullback along the identity is the identity. -/
def pullbackIdIso : RightModule.tensorWith (Map.id X).bimodule ≅ 𝟭 X.Modules :=
  RightModule.tensorWithIsoRestrict (idValueEquiv X) (idValueEquiv_comp X) (idValueEquiv_map X) ≪≫
    NatIso.ofComponents fun _ =>
      (IsLinearCopresheaf ℂ X.Site).isoMk (Functor.leftUnitor _)

instance : HasFreeValues (Map.id X).bimodule :=
  hasFreeValues_of_representable (idValueEquiv X) (idValueEquiv_comp X)

/-- **The derived pullback along an identity is the identity.** -/
def derivedPullbackIdIso : derivedPullback (Map.id X) ≅ 𝟭 _ :=
  derivedBarIdIso (pullbackIdIso X)

end Identity

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
