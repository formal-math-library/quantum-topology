/-
Pushforward systems and pullback along morphisms of the second factor.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSndRestrict

/-!
# Pushforward systems and pullback along morphisms of the second factor

For an equivariant morphism `φ : Y₁ ⟶ Y` the comparisons of restrictions to the opens over an open
of `X` with pullback commute with restriction to smaller opens of `X`, so they give a natural map
from the pullback along `φ` of the system of restrictions of a module on `X × Y` to the system of
its pullback along `id × φ`.  It is invertible at every set.

## Main definitions and results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.sndPullMap`, with `isIso_sndPullMap_app`
-/

open CategoryTheory CategoryTheory.Linear Limits TensorProduct

noncomputable section

namespace KernelCalculus.CategoryTheory

variable {E E' J A B : Type*} [Category* E] [Category* E'] [Category* J] [Category* A]
  [Category* B] {Φ : E ⥤ J ⥤ A} {T : A ⥤ B} {S : E ⥤ E'} {Φ' : E' ⥤ J ⥤ B}
  (app : ∀ M j, T.obj ((Φ.obj M).obj j) ⟶ (Φ'.obj (S.obj M)).obj j)
  (naturality : ∀ M {i j} (f : i ⟶ j),
    T.map ((Φ.obj M).map f) ≫ app M j = app M i ≫ (Φ'.obj (S.obj M)).map f)
  (naturality' : ∀ {M N} (η : M ⟶ N) j,
    T.map ((Φ.map η).app j) ≫ app N j = app M j ≫ (Φ'.map (S.map η)).app j)

/-- A transformation between functors to diagrams from its maps at all objects and indices. -/
def diagramHom : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ⟶ S ⋙ Φ' where
  app M := { app := app M, naturality := fun _ _ f => naturality M f }
  naturality _ _ η := NatTrans.ext (funext fun j => naturality' η j)

end KernelCalculus.CategoryTheory

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule PullbackExternal

variable {P Q Q₁ : Type} [Preorder P] [Preorder Q] [Preorder Q₁] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Y₁ : GradedRingDiagram Q₁} (φ : Map Y₁ Y)

/-- A function of the bimodule restricted to a smaller open of `X`, from either side. -/
theorem idProdHom_restrict {U U' : P} (h : U ≤ U') (A : Y.Site) (B : Y₁.Site)
    (y : φ.homTo A B) :
    ((Map.idProd X φ).bimodule.map (siteHom h (𝟙 A)).op).hom.app (siteAt X Y₁ U' B)
        (idProdHom X φ U' A B y) =
      ((Map.idProd X φ).bimodule.obj (Opposite.op (siteAt X Y U A))).obj.map (siteHom h (𝟙 B))
        (idProdHom X φ U A B y) :=
  Subtype.ext <| by
    show (Map.idProd X φ).pullFun (A' := siteAt X Y U A) (A := siteAt X Y U' A)
        (siteHom h (𝟙 A)) (U', B.pos) * tmulFn (U := (U', B.pos)) (1 : X.ring U') y.1 =
      Map.resMul (B := siteAt X Y₁ U B) (B' := siteAt X Y₁ U' B) (siteHom h (𝟙 B))
        (tmulFn (U := (U, B.pos)) (1 : X.ring U) y.1)
    rw [Map.resMul_apply (B := siteAt X Y₁ U B) (B' := siteAt X Y₁ U' B) _
      (show ((U, B.pos) : P × Q₁) ≤ (U', B.pos) from ⟨h, le_rfl⟩)]
    refine Eq.trans ?_ ((congrArg (· * tmulFn (U := (U', B.pos)) (1 : X.ring U') (𝟙 B : B ⟶ B).1)
      (res_tmulFn (Y := Y₁) X h (le_refl B.pos) (1 : X.ring U) y.1)).trans
        (tmulFn_mul_tmulFn X (W := (U', B.pos)) _ _ _ _)).symm
    rw [map_one, one_mul, Y₁.res_self, show (𝟙 B : B ⟶ B).1 = 1 from rfl, mul_one]
    by_cases hA : A.pos ≤ φ.base B.pos
    · rw [(Map.idProd X φ).pullFun_of_le (A' := siteAt X Y U A) (A := siteAt X Y U' A)
        (U := (U', B.pos)) _ (show ((U', A.pos) : P × Q) ≤ (U', φ.base B.pos) from ⟨le_rfl, hA⟩)]
      refine (congrArg (fun z => (Map.idProd X φ).app (U', B.pos) z *
        tmulFn (U := (U', B.pos)) (1 : X.ring U') y.1)
          (res_tmulFn X le_rfl hA (1 : X.ring U') (𝟙 A : A ⟶ A).1)).trans ?_
      refine (congrArg (· * tmulFn (U := (U', B.pos)) (1 : X.ring U') y.1)
        (idProd_app_tmulFn X φ U' B.pos _ _)).trans ?_
      refine (tmulFn_mul_tmulFn X (W := (U', B.pos)) _ _ _ _).trans ?_
      rw [map_one, one_mul, show (𝟙 A : A ⟶ A).1 = 1 from rfl, map_one, map_one, one_mul]
    · rw [y.2.2 hA, tmulFn_zero]
      exact mul_zero _

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T) (M : (X.prod Y).Modules)

/-- A section over an open of `X` times a function of the bimodule of `φ`. -/
def sndPullApp (S : Finset ι) (A : Y.Site) (B : Y₁.Site) :
    (sndObj pos M S).obj.obj A →ₗ[ℂ] φ.homTo A B →ₗ[ℂ]
      (sndObj pos (pullModule (Map.idProd X φ) M) S).obj.obj B :=
  LinearMap.mk₂ ℂ
    (fun x y hS => (sndRestrictPairing X φ (pos S) M).app A B (x hS) y)
    (fun x x' y => funext fun hS =>
      ((sndRestrictPairing X φ (pos S) M).app A B).map_add₂ (x hS) (x' hS) y)
    (fun c x y => funext fun hS =>
      ((sndRestrictPairing X φ (pos S) M).app A B).map_smul₂ c (x hS) y)
    (fun _ y y' => funext fun _ => map_add _ y y')
    (fun c _ y => funext fun _ => map_smul _ c y)

theorem sndPullApp_apply (S : Finset ι) (A : Y.Site) (B : Y₁.Site)
    (x : (sndObj pos M S).obj.obj A) (y : φ.homTo A B) (hS : S.Nonempty) :
    sndAt (sndPullApp φ pos M S A B x y) hS =
      tensorMk (Map.idProd X φ).bimodule M (siteAt X Y (pos S) A) (siteAt X Y₁ (pos S) B)
        (sndAt x hS ⊗ₜ idProdHom X φ (pos S) A B y) :=
  rfl

/-- The pairing of a value of the system with the bimodule of `φ`. -/
def sndPullPairing (S : Finset ι) :
    Pairing φ.bimodule (((sndSystem (X := X) (Y := Y) pos hpos).obj M).obj S)
      (((sndSystem (X := X) (Y := Y₁) pos hpos).obj
        ((tensorWith (Map.idProd X φ).bimodule).obj M)).obj S) where
  app := sndPullApp φ pos M S
  naturality A _ _ g x y := sndAt_ext fun hS =>
    (sndRestrictPairing X φ (pos S) M).naturality A g (sndAt x hS) y
  balanced f B x y := sndAt_ext fun hS =>
    (sndRestrictPairing X φ (pos S) M).balanced f B (sndAt x hS) y

/-- The pairings commute with restriction to smaller opens of `X`. -/
theorem sndPullPairing_trans {S T : Finset ι} (h : S ⟶ T) :
    (tensorWith φ.bimodule).map (((sndSystem (X := X) (Y := Y) pos hpos).obj M).map h) ≫
        (sndPullPairing φ pos @hpos M T).descTensor =
      (sndPullPairing φ pos @hpos M S).descTensor ≫
        ((sndSystem (X := X) (Y := Y₁) pos hpos).obj
          ((tensorWith (Map.idProd X φ).bimodule).obj M)).map h := by
  refine (sndPullPairing φ pos @hpos M S).map_comp_descTensor (sndPullPairing φ pos @hpos M T) _ _
    fun A B x y => sndAt_ext fun hT => ?_
  refine (sndPullApp_apply φ pos M T A B _ y hT).trans ?_
  by_cases hS : S.Nonempty
  · refine Eq.trans ?_ (sndTrans_apply pos hpos _ (leOfHom h) hS hT B
      (sndPullApp φ pos M S A B x y)).symm
    refine (congrArg (fun z => tensorMk (Map.idProd X φ).bimodule M (siteAt X Y (pos T) A)
      (siteAt X Y₁ (pos T) B) (z ⊗ₜ idProdHom X φ (pos T) A B y))
        (sndTrans_apply pos hpos M (leOfHom h) hS hT A x)).trans ?_
    refine (tensorMk_balanced (Map.idProd X φ).bimodule M (siteHom (hpos hS (leOfHom h)) (𝟙 A)) _
      (sndAt x hS) _).symm.trans ?_
    refine (congrArg (fun z => tensorMk (Map.idProd X φ).bimodule M (siteAt X Y (pos S) A)
      (siteAt X Y₁ (pos T) B) (sndAt x hS ⊗ₜ z))
        (idProdHom_restrict φ (hpos hS (leOfHom h)) A B y)).trans ?_
    exact (map_tensorMk (Map.idProd X φ) M _ _ (sndAt x hS) _).symm
  · refine Eq.trans ?_ (sndTrans_apply_of_empty pos hpos _ (leOfHom h) hS hT B
      (sndPullApp φ pos M S A B x y)).symm
    refine (congrArg (fun z => tensorMk (Map.idProd X φ).bimodule M (siteAt X Y (pos T) A)
      (siteAt X Y₁ (pos T) B) (z ⊗ₜ idProdHom X φ (pos T) A B y))
        (sndTrans_apply_of_empty pos hpos M (leOfHom h) hS hT A x)).trans ?_
    exact (congrArg _ (zero_tmul _ _)).trans (map_zero _)

/-- The pairings are natural in the module. -/
theorem sndPullPairing_naturality {M N : (X.prod Y).Modules} (η : M ⟶ N) (S : Finset ι) :
    (tensorWith φ.bimodule).map (((sndSystem (X := X) (Y := Y) pos hpos).map η).app S) ≫
        (sndPullPairing φ pos @hpos N S).descTensor =
      (sndPullPairing φ pos @hpos M S).descTensor ≫ ((sndSystem (X := X) (Y := Y₁) pos hpos).map
        ((tensorWith (Map.idProd X φ).bimodule).map η)).app S :=
  (sndPullPairing φ pos @hpos M S).map_comp_descTensor (sndPullPairing φ pos @hpos N S) _ _
    fun A B x y => sndAt_ext fun hS =>
      (tensorMk_map (Map.idProd X φ).bimodule η (siteAt X Y (pos S) A) (siteAt X Y₁ (pos S) B)
        (sndAt x hS) (idProdHom X φ (pos S) A B y)).symm

/-- **The systems of restrictions map to those of the pullback along `id × φ`.** -/
def sndPullMap :
    sndSystem (X := X) (Y := Y) pos hpos ⋙
        (Functor.whiskeringRight _ _ _).obj (tensorWith φ.bimodule) ⟶
      tensorWith (Map.idProd X φ).bimodule ⋙ sndSystem pos hpos :=
  CategoryTheory.diagramHom (fun M S => (sndPullPairing φ pos @hpos M S).descTensor)
    (sndPullPairing_trans φ pos @hpos) (sndPullPairing_naturality φ pos @hpos)

/-- At a non-empty set the pairing is the comparison of restrictions. -/
theorem isIso_sndPullPairing {S : Finset ι} (hS : S.Nonempty) :
    IsIso (sndPullPairing φ pos @hpos M S).descTensor := by
  let e : ((sndSystem (X := X) (Y := Y) pos hpos).obj M).obj S ≅ (resAt X Y (pos S)).obj M :=
    (sndSystemEvalIso X Y pos hpos hS).app M
  let e' : ((sndSystem (X := X) (Y := Y₁) pos hpos).obj
      ((tensorWith (Map.idProd X φ).bimodule).obj M)).obj S ≅
      (resAt X Y₁ (pos S)).obj (pullModule (Map.idProd X φ) M) :=
    (sndSystemEvalIso X Y₁ pos hpos hS).app _
  have h : (tensorWith φ.bimodule).map e.hom ≫ sndRestrictHom X φ (pos S) M =
      (sndPullPairing φ pos @hpos M S).descTensor ≫ e'.hom :=
    (sndPullPairing φ pos @hpos M S).map_comp_descTensor (sndRestrictPairing X φ (pos S) M) e.hom
      e'.hom fun _ _ _ _ => rfl
  have : IsIso ((sndPullPairing φ pos @hpos M S).descTensor ≫ e'.hom) :=
    h ▸ (inferInstance : IsIso ((tensorWith φ.bimodule).map e.hom ≫ sndRestrictHom X φ (pos S) M))
  exact IsIso.of_isIso_comp_right _ e'.hom

/-- **The map is invertible at every set.** -/
theorem isIso_sndPullMap_app (S : Finset ι) :
    IsIso (((sndPullMap φ pos hpos).app M).app S) := by
  by_cases hS : S.Nonempty
  · exact isIso_sndPullPairing φ pos @hpos M hS
  · have h₁ : IsZero (((sndSystem (X := X) (Y := Y₁) pos hpos).obj
        ((tensorWith (Map.idProd X φ).bimodule).obj M)).obj S) :=
      (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
        ModuleCat.hom_ext (LinearMap.ext fun x => sndAt_ext fun h => absurd h hS))))
    have h₀ : IsZero (((sndSystem (X := X) (Y := Y) pos hpos).obj M).obj S) :=
      (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
        ModuleCat.hom_ext (LinearMap.ext fun x => sndAt_ext fun h => absurd h hS))))
    exact ⟨0, ((tensorWith φ.bimodule).map_isZero h₀).eq_of_src _ _, h₁.eq_of_src _ _⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
