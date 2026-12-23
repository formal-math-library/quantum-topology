/-
Functoriality of the coinvariants of `U(g) ⊗ U(g)` in the Lie bialgebra.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Comonoid
import Mathlib.CategoryTheory.CommSq

/-!
# Morphisms of Lie bialgebras and the deformed categories

Linear maps over a morphism of Lie bialgebras intertwine the constraints of the two deformed
categories of dimodules and the functors of coinvariants, so the coinvariants of `U(g) ⊗ U(g)`
with their product, unit, coproduct and counit are functorial in the Lie bialgebra.

## Main definitions

* `LieBialgebra.FormalDimod.Intertwines`: two morphisms commute with constant maps.
* `LieBialgebra.FormalDimod.coinvHom`: the constant map of coinvariants.

## Main results

* `LieBialgebra.FormalDimod.isMonHom_coinvEnvHom`,
  `LieBialgebra.FormalDimod.isComonHom_coinvEnvHom`.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open UniversalEnvelopingAlgebra (ι)
open scoped ComonObj MonObj

universe u v v' w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieBialgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type v'} [LieRing g'] [LieAlgebra k g']
  {L : LieBialgebra k g} {L' : LieBialgebra k g'} {Φ : UnitAssociator k} {φ : g →ₗ[k] g'}

omit [Algebra ℚ k] in
/-- Each coefficient of the constant series of a map of dimodules over `φ` is again such a map. -/
theorem Dimodule.IsHom.const {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {a : Dimodule L V} {b : Dimodule L' W} {h : V →ₗ[k] W}
    (hh : Dimodule.IsHom φ a b h) (n : ℕ) : Dimodule.IsHom φ a b (FormalHom.const h n) := by
  cases n
  · exact hh
  · exact Dimodule.IsHom.zero

omit [Algebra ℚ k] in
/-- Every linear map is a map of the zero structures over any `φ`. -/
theorem Dimodule.isHom_trivial {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : g →ₗ[k] g') (h : V →ₗ[k] W) :
    Dimodule.IsHom φ (Dimodule.trivial L V) (Dimodule.trivial L' W) h :=
  ⟨fun x => by simp, by simp⟩

namespace FormalDimod

variable {X Y Z : FormalDimod.{u, v, w} L Φ} {X' Y' Z' : FormalDimod.{u, v', w} L' Φ}

/-- A map of the modules of two objects, as a series that is constant in `ħ`. -/
def mapConst (h : X.obj.carrier →ₗ[k] X'.obj.carrier) : X.obj ⟶ X'.obj :=
  ⟨const h⟩

/-- The tensor product of constant maps, as a map of the tensor products of objects. -/
def mapTensor (h : X.obj.carrier →ₗ[k] X'.obj.carrier)
    (h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier) :
    (X ⊗ Y).obj.carrier →ₗ[k] (X' ⊗ Y').obj.carrier :=
  TensorProduct.map h h'

/-- The tensor product of two maps of dimodules over `φ` is one. -/
theorem isHom_mapTensor {h : X.obj.carrier →ₗ[k] X'.obj.carrier}
    {h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier} (hX : Dimodule.IsHom φ X.dimod X'.dimod h)
    (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h') :
    Dimodule.IsHom φ (X ⊗ Y).dimod (X' ⊗ Y').dimod (mapTensor h h') :=
  hX.tensor hY

/-- The constant series of a tensor product of maps is the tensor product of their constant series.
-/
theorem mapConst_mapTensor (h : X.obj.carrier →ₗ[k] X'.obj.carrier)
    (h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier) :
    mapConst (X := X ⊗ Y) (X' := X' ⊗ Y') (mapTensor h h') =
      (mapConst h ⊗ₘ mapConst h' : X.obj ⊗ Y.obj ⟶ X'.obj ⊗ Y'.obj) := by
  refine SeriesModule.hom_ext ?_
  change const (TensorProduct.map h h') =
    FormalHom.comp (FormalHom.lTensor X'.obj.carrier (const h'))
      (FormalHom.rTensor Y.obj.carrier (const h))
  rw [lTensor_const, rTensor_const, const_comp_const, LinearMap.lTensor_comp_rTensor]

/-- A morphism over `L` and one over `L'` commute with constant maps of their sources and
targets. -/
def Intertwines (h : X.obj.carrier →ₗ[k] X'.obj.carrier)
    (h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier) (a : X ⟶ Y) (a' : X' ⟶ Y') : Prop :=
  CommSq a.hom (mapConst h) (mapConst h') a'.hom

namespace Intertwines

variable {h : X.obj.carrier →ₗ[k] X'.obj.carrier} {h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier}
  {h'' : Z.obj.carrier →ₗ[k] Z'.obj.carrier}

/-- Composites of intertwined morphisms are intertwined. -/
theorem comp {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'}
    (ha : Intertwines h h' a a') (hb : Intertwines h' h'' b b') :
    Intertwines h h'' (a ≫ b) (a' ≫ b') :=
  CommSq.horiz_comp ha hb

/-- The inverses of intertwined isomorphisms are intertwined. -/
theorem inv {e : X ≅ Y} {e' : X' ≅ Y'} (he : Intertwines h h' e.hom e'.hom) :
    Intertwines h' h e.inv e'.inv := by
  refine ⟨?_⟩
  have h₁ : e'.hom.hom ≫ e'.inv.hom = 𝟙 _ := congrArg Hom.hom e'.hom_inv_id
  have h₂ : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg Hom.hom e.inv_hom_id
  rw [← Category.comp_id (mapConst h), ← h₁, ← reassoc_of% he.w, reassoc_of% h₂]

/-- Left whiskering preserves intertwining. -/
theorem whiskerLeft {a : Y ⟶ Z} {a' : Y' ⟶ Z'} (ha : Intertwines h' h'' a a')
    (h : X.obj.carrier →ₗ[k] X'.obj.carrier) :
    Intertwines (mapTensor h h') (mapTensor h h'') (X ◁ a) (X' ◁ a') := by
  refine ⟨?_⟩
  rw [mapConst_mapTensor, mapConst_mapTensor]
  change X.obj ◁ a.hom ≫ _ = _ ≫ X'.obj ◁ a'.hom
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ha.w,
    Category.id_comp, Category.comp_id]

/-- Right whiskering preserves intertwining. -/
theorem whiskerRight {a : Y ⟶ Z} {a' : Y' ⟶ Z'} (ha : Intertwines h' h'' a a')
    (h : X.obj.carrier →ₗ[k] X'.obj.carrier) :
    Intertwines (mapTensor h' h) (mapTensor h'' h) (a ▷ X) (a' ▷ X') := by
  refine ⟨?_⟩
  rw [mapConst_mapTensor, mapConst_mapTensor]
  change a.hom ▷ X.obj ≫ _ = _ ≫ a'.hom ▷ X'.obj
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ha.w,
    Category.id_comp, Category.comp_id]

/-- Tensor products of intertwined morphisms are intertwined. -/
theorem tensorHom {W : FormalDimod.{u, v, w} L Φ} {W' : FormalDimod.{u, v', w} L' Φ}
    {h₀ : W.obj.carrier →ₗ[k] W'.obj.carrier} {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Z ⟶ W}
    {b' : Z' ⟶ W'} (ha : Intertwines h h' a a') (hb : Intertwines h'' h₀ b b') :
    Intertwines (mapTensor h h'') (mapTensor h' h₀) (a ⊗ₘ b) (a' ⊗ₘ b') := by
  rw [tensorHom_def, tensorHom_def]
  exact (ha.whiskerRight h'').comp (hb.whiskerLeft h')

/-- The associators of the two deformed categories are intertwined by maps of dimodules over `φ`. -/
theorem associator (hX : Dimodule.IsHom φ X.dimod X'.dimod h)
    (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h') (hZ : Dimodule.IsHom φ Z.dimod Z'.dimod h'') :
    Intertwines (mapTensor (mapTensor h h') h'') (mapTensor h (mapTensor h' h''))
      (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp (const (TensorProduct.map h (TensorProduct.map h' h'')))
      (Dimodule.assocSeries Φ.1 X.dimod Y.dimod Z.dimod) =
    FormalHom.comp (Dimodule.assocSeries Φ.1 X'.dimod Y'.dimod Z'.dimod)
      (const (TensorProduct.map (TensorProduct.map h h') h''))
  rw [Dimodule.assocSeries, Dimodule.assocSeries, ← FormalHom.comp_assoc, const_comp_const,
    FormalHom.comp_assoc,
    ← Dimodule.comp_assocEval Φ.1 X.dimod Y.dimod Z.dimod X'.dimod Y'.dimod Z'.dimod (φ := φ)
      (f := const (TensorProduct.map (TensorProduct.map h h') h''))
      (fun n => ((hX.rTensor h').rTensor h'').const n)
      (fun n => ((hY.lTensor h).rTensor h'').const n)
      (fun n => (hZ.lTensor (TensorProduct.map h h')).const n),
    ← FormalHom.comp_assoc, const_comp_const]
  congr 2
  exact TensorProduct.ext_threefold fun x y z => by simp

/-- The left unitors of the two deformed categories are intertwined. -/
theorem leftUnitor (h : X.obj.carrier →ₗ[k] X'.obj.carrier) :
    Intertwines
      (mapTensor (X := 𝟙_ (FormalDimod.{u, v, w} L Φ)) (X' := 𝟙_ (FormalDimod.{u, v', w} L' Φ))
        LinearMap.id h) h (λ_ X).hom (λ_ X').hom := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp (const h) (const (SeriesModule.lidEquiv X.obj.carrier).toLinearMap) =
    FormalHom.comp (const (SeriesModule.lidEquiv X'.obj.carrier).toLinearMap)
      (const (TensorProduct.map LinearMap.id h))
  rw [const_comp_const, const_comp_const]
  congr 1
  exact TensorProduct.ext' fun c v => by simp

/-- The right unitors of the two deformed categories are intertwined. -/
theorem rightUnitor (h : X.obj.carrier →ₗ[k] X'.obj.carrier) :
    Intertwines
      (mapTensor (Y := 𝟙_ (FormalDimod.{u, v, w} L Φ)) (Y' := 𝟙_ (FormalDimod.{u, v', w} L' Φ))
        h LinearMap.id) h (ρ_ X).hom (ρ_ X').hom := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp (const h) (const (SeriesModule.ridEquiv X.obj.carrier).toLinearMap) =
    FormalHom.comp (const (SeriesModule.ridEquiv X'.obj.carrier).toLinearMap)
      (const (TensorProduct.map h LinearMap.id))
  rw [const_comp_const, const_comp_const]
  congr 1
  exact TensorProduct.ext' fun v c => by simp

/-- The braidings of the two deformed categories are intertwined by maps of dimodules over `φ`. -/
theorem braiding (hX : Dimodule.IsHom φ X.dimod X'.dimod h)
    (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h') :
    Intertwines (mapTensor h h') (mapTensor h' h) (β_ X Y).hom (β_ X' Y').hom := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp (const (TensorProduct.map h' h)) (Dimodule.braidSeries X.dimod Y.dimod) =
    FormalHom.comp (Dimodule.braidSeries X'.dimod Y'.dimod) (const (TensorProduct.map h h'))
  rw [Dimodule.braidSeries, Dimodule.braidSeries, ← FormalHom.comp_assoc, const_comp_const,
    FormalHom.comp_assoc,
    ← Dimodule.comp_halfExp X.dimod Y.dimod X'.dimod Y'.dimod (φ := φ)
      (f := const (TensorProduct.map h h')) (fun n => (hX.rTensor h').const n)
      (fun n => (hY.lTensor h).const n),
    ← FormalHom.comp_assoc, const_comp_const]
  congr 2
  exact TensorProduct.ext' fun x y => by simp

/-- The interchanges of the middle factors of four-fold tensor products are intertwined by maps of
dimodules over `φ`. -/
theorem tensorμ {W : FormalDimod.{u, v, w} L Φ} {W' : FormalDimod.{u, v', w} L' Φ}
    {h₀ : W.obj.carrier →ₗ[k] W'.obj.carrier} (hW : Dimodule.IsHom φ W.dimod W'.dimod h₀)
    (hX : Dimodule.IsHom φ X.dimod X'.dimod h) (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h')
    (hZ : Dimodule.IsHom φ Z.dimod Z'.dimod h'') :
    Intertwines (mapTensor (mapTensor h₀ h) (mapTensor h' h''))
      (mapTensor (mapTensor h₀ h') (mapTensor h h''))
      (MonoidalCategory.tensorμ W X Y Z) (MonoidalCategory.tensorμ W' X' Y' Z') := by
  unfold MonoidalCategory.tensorμ
  exact (associator hW hX (isHom_mapTensor hY hZ)).comp
    (((associator hX hY hZ).inv.whiskerLeft h₀).comp
      ((((braiding hX hY).whiskerRight h'').whiskerLeft h₀).comp
        (((associator hY hX hZ).whiskerLeft h₀).comp (associator hW hY (isHom_mapTensor hX
            hZ)).inv)))

end Intertwines

/-- The map of coinvariants of a map over `φ`, constant in `ħ`. -/
def coinvHom {h : X.obj.carrier →ₗ[k] X'.obj.carrier}
    (hh : Dimodule.IsHom φ X.dimod X'.dimod h) :
    (coinvariants L Φ).obj X ⟶ (coinvariants L' Φ).obj X' :=
  ⟨const hh.coinvMap⟩

/-- Coinvariants send intertwined morphisms to a commutative square of the maps of coinvariants. -/
theorem map_comp_coinvHom {h : X.obj.carrier →ₗ[k] X'.obj.carrier}
    {h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier} {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (ha : Intertwines h h' a a') (hX : Dimodule.IsHom φ X.dimod X'.dimod h)
    (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h') :
    (coinvariants L Φ).map a ≫ coinvHom hY = coinvHom hX ≫ (coinvariants L' Φ).map a' := by
  refine SeriesModule.hom_ext ?_
  change FormalHom.comp (const hY.coinvMap) (coinvSeries a) =
    FormalHom.comp (coinvSeries a') (const hX.coinvMap)
  have e := congrArg SeriesModule.Hom.series ha.w
  change FormalHom.comp (const h') a.hom.series = FormalHom.comp a'.hom.series (const h) at e
  rw [const_comp, comp_const] at e ⊢
  refine funext fun n => Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (congrFun e n) x)

/-- The oplax structure maps of coinvariants are natural in maps of dimodules over `φ`. -/
theorem δ_comp_coinvHom {h : X.obj.carrier →ₗ[k] X'.obj.carrier}
    {h' : Y.obj.carrier →ₗ[k] Y'.obj.carrier} (hX : Dimodule.IsHom φ X.dimod X'.dimod h)
    (hY : Dimodule.IsHom φ Y.dimod Y'.dimod h') :
    Functor.OplaxMonoidal.δ (coinvariants L Φ) X Y ≫ (coinvHom hX ⊗ₘ coinvHom hY) =
      coinvHom (isHom_mapTensor hX hY) ≫
        Functor.OplaxMonoidal.δ (coinvariants L' Φ) X' Y' := by
  refine SeriesModule.hom_ext ?_
  change FormalHom.comp
      (FormalHom.comp (FormalHom.lTensor _ (const hY.coinvMap))
        (FormalHom.rTensor _ (const hX.coinvMap)))
      (const (Dimodule.coinvSplit X.dimod Y.dimod)) =
    FormalHom.comp (const (Dimodule.coinvSplit X'.dimod Y'.dimod))
      (const (hX.tensor hY).coinvMap)
  rw [lTensor_const, rTensor_const, const_comp_const, const_comp_const, const_comp_const]
  congr 1
  exact Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

variable (L L' Φ φ) in
/-- The counit map of the oplax functor of coinvariants commutes with the map of coinvariants of the
identity of the unit objects. -/
theorem coinvHom_η :
    coinvHom (X := 𝟙_ (FormalDimod.{u, v, w} L Φ)) (X' := 𝟙_ (FormalDimod.{u, v', w} L' Φ))
        (Dimodule.isHom_trivial φ LinearMap.id) ≫ Functor.OplaxMonoidal.η (coinvariants L' Φ) =
      Functor.OplaxMonoidal.η (coinvariants L Φ) := by
  refine SeriesModule.hom_ext ?_
  change FormalHom.comp (const (unitCoinv L')) (const _) = const (unitCoinv L)
  rw [const_comp_const]
  congr 1
  exact Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

section Env

variable {g' : Type v} [LieRing g'] [LieAlgebra k g'] {L' : LieBialgebra k g'} (f : g →ₗ⁅k⁆ g')
  (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ L.cobracket =
    L'.cobracket ∘ₗ f.toLinearMap)

/-- `U(f)`, as a map of the objects `U(g)`. -/
def envHom : (envObj L Φ).obj.carrier →ₗ[k] (envObj L' Φ).obj.carrier :=
  (envMap f).toLinearMap

/-- The coproduct of `U(g)` commutes with `U(f)`. -/
theorem intertwines_comul :
    Intertwines (envHom (L := L) (L' := L') (Φ := Φ) f) (mapTensor (envHom (L := L) (L' := L') (Φ
        := Φ) f) (envHom (L := L) (L' := L') (Φ := Φ) f)) Δ[envObj L Φ] Δ[envObj L' Φ] := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp
      (const (TensorProduct.map (envMap f).toLinearMap (envMap f).toLinearMap))
      (const (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap) =
    FormalHom.comp (const (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g').toLinearMap)
      (const (envMap f).toLinearMap)
  rw [const_comp_const, const_comp_const]
  congr 1
  refine congrArg AlgHom.toLinearMap (show (Algebra.TensorProduct.map (envMap f) (envMap f)).comp
      (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g) =
    (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g').comp (envMap f) from ?_)
  refine UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => ?_
  simp [-UniversalEnvelopingAlgebra.ι_apply, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι]

/-- The counit of `U(g)` commutes with `U(f)`. -/
theorem intertwines_counit :
    Intertwines (Y := 𝟙_ _) (Y' := 𝟙_ _) (envHom (L := L) (L' := L') (Φ := Φ) f) LinearMap.id
        ε[envObj L Φ] ε[envObj L' Φ] := by
  refine ⟨SeriesModule.hom_ext ?_⟩
  change FormalHom.comp (const LinearMap.id) (ε[envObj L Φ]).hom.series =
    FormalHom.comp (ε[envObj L' Φ]).hom.series (const (envMap f).toLinearMap)
  rw [series_counit, series_counit]
  refine (const_comp_const _ _).trans ((congrArg const ?_).trans (const_comp_const _ _).symm)
  refine (LinearMap.id_comp _).trans (Eq.trans ?_ (LinearMap.comp_assoc _ _ _).symm)
  refine congrArg (LinearMap.comp _) ?_
  refine congrArg AlgHom.toLinearMap (show UniversalEnvelopingAlgebra.hopfAlgebra.counit k g =
    (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g').comp (envMap f) from ?_)
  refine UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => ?_
  simp [-UniversalEnvelopingAlgebra.ι_apply, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι]

include hf

/-- `U(f)` is a map of dimodules over `f` when `f` respects the cobrackets. -/
theorem isHom_envHom :
    Dimodule.IsHom f.toLinearMap (envObj L Φ).dimod (envObj L' Φ).dimod (envHom f) :=
  isHom_envMap f hf

/-- The map of coinvariants of `U(f) ⊗ U(f)`. -/
def coinvEnvHom :
    (coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ) ⟶
      (coinvariants L' Φ).obj (envObj L' Φ ⊗ envObj L' Φ) :=
  coinvHom (isHom_mapTensor (isHom_envHom f hf) (isHom_envHom f hf))

attribute [local instance] Functor.obj.instComonObj

/-- The splitting of the coinvariants of `U(g) ⊗ U(g) ⊗ U(g)` is natural in morphisms of Lie
bialgebras. -/
theorem coinvHom_split :
    coinvHom (isHom_mapTensor (isHom_mapTensor (isHom_envHom f hf) (isHom_envHom f hf))
          (isHom_envHom f hf)) ≫
        Quantization.split (coinvariants L' Φ) (envObj L' Φ) (envObj L' Φ) (envObj L' Φ) =
      Quantization.split (coinvariants L Φ) (envObj L Φ) (envObj L Φ) (envObj L Φ) ≫
        (coinvEnvHom f hf ⊗ₘ coinvEnvHom f hf) := by
  have he := isHom_envHom (L := L) (L' := L') (Φ := Φ) f hf
  have hee := isHom_mapTensor he he
  have ha := (((intertwines_comul (L := L) (L' := L') (Φ := Φ) f).whiskerLeft (envHom (L := L) (L'
      := L') (Φ := Φ) f)).whiskerRight
      (envHom (L := L) (L' := L') (Φ := Φ) f)).comp (((Intertwines.associator he he
          he).inv.whiskerRight (envHom (L := L) (L' := L') (Φ := Φ) f)).comp
        (Intertwines.associator hee he he))
  simp only [Quantization.split, coinvEnvHom, Category.assoc]
  rw [δ_comp_coinvHom]
  rw [reassoc_of% map_comp_coinvHom ha (isHom_mapTensor hee he) (isHom_mapTensor hee hee)]

/-- The map of coinvariants of `U(f) ⊗ U(f)` is multiplicative. -/
theorem mul_coinvEnvHom :
    Quantization.mul (coinvariants L Φ) (envObj L Φ) ≫ coinvEnvHom f hf =
      (coinvEnvHom f hf ⊗ₘ coinvEnvHom f hf) ≫
        Quantization.mul (coinvariants L' Φ) (envObj L' Φ) := by
  have he := isHom_envHom (L := L) (L' := L') (Φ := Φ) f hf
  have ha : Intertwines (mapTensor (mapTensor (envHom (L := L) (L' := L') (Φ := Φ) f) (envHom (L :=
      L) (L' := L') (Φ := Φ) f)) (envHom (L := L) (L' := L') (Φ := Φ) f)) (mapTensor (envHom (L :=
      L) (L' := L') (Φ := Φ) f) (envHom (L := L) (L' := L') (Φ := Φ) f))
      (Quantization.forgetMiddle (envObj L Φ)) (Quantization.forgetMiddle (envObj L' Φ)) :=
    (((intertwines_counit f).whiskerLeft (envHom (L := L) (L' := L') (Φ := Φ) f)).comp
        (Intertwines.rightUnitor (envHom (L := L) (L' := L') (Φ := Φ) f))).whiskerRight (envHom (L
        := L) (L' := L') (Φ := Φ) f)
  rw [← cancel_epi (Quantization.split (coinvariants L Φ) (envObj L Φ) (envObj L Φ)
      (envObj L Φ)), Quantization.split_mul_assoc, ← reassoc_of% (coinvHom_split f hf),
    Quantization.split_mul]
  exact map_comp_coinvHom ha (isHom_mapTensor (isHom_mapTensor he he) he) (isHom_mapTensor he he)

/-- The counit on coinvariants of `U(g)` commutes with `U(f)`. -/
theorem coinvHom_counit :
    coinvHom (isHom_envHom f hf) ≫
        ε[(coinvariants L' Φ).obj (envObj L' Φ)] =
      ε[(coinvariants L Φ).obj (envObj L Φ)] := by
  simp only [Functor.obj.ε_def]
  rw [← reassoc_of% map_comp_coinvHom (intertwines_counit f) (isHom_envHom f hf)
    (Dimodule.isHom_trivial _ _), coinvHom_η]

/-- The map of coinvariants of `U(f) ⊗ U(f)` is unital. -/
theorem one_coinvEnvHom :
    Quantization.one (coinvariants L Φ) (envObj L Φ) ≫ coinvEnvHom f hf =
      Quantization.one (coinvariants L' Φ) (envObj L' Φ) := by
  have he := isHom_envHom (L := L) (L' := L') (Φ := Φ) f hf
  rw [Quantization.one, Quantization.one, Category.assoc, coinvEnvHom,
    map_comp_coinvHom (intertwines_comul f) he (isHom_mapTensor he he), IsIso.inv_comp_eq,
    ← coinvHom_counit f hf, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The map of coinvariants of `U(f) ⊗ U(f)` respects the counits. -/
theorem coinvEnvHom_counit :
    coinvEnvHom f hf ≫ ε[(coinvariants L' Φ).obj (envObj L' Φ ⊗ envObj L' Φ)] =
      ε[(coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)] := by
  have he := isHom_envHom (L := L) (L' := L') (Φ := Φ) f hf
  have ha := ((intertwines_counit (L := L) (L' := L') (Φ := Φ) f).tensorHom
    (intertwines_counit f)).comp (Intertwines.leftUnitor (X := 𝟙_ (FormalDimod.{u, v, v} L Φ))
      (X' := 𝟙_ (FormalDimod.{u, v, v} L' Φ)) LinearMap.id)
  simp only [Functor.obj.ε_def, Comon.tensorObj_counit]
  rw [coinvEnvHom, ← reassoc_of% map_comp_coinvHom ha (isHom_mapTensor he he)
    (Dimodule.isHom_trivial _ _), coinvHom_η]

/-- The map of coinvariants of `U(f) ⊗ U(f)` respects the coproducts. -/
theorem coinvEnvHom_comul :
    coinvEnvHom f hf ≫ Δ[(coinvariants L' Φ).obj (envObj L' Φ ⊗ envObj L' Φ)] =
      Δ[(coinvariants L Φ).obj (envObj L Φ ⊗ envObj L Φ)] ≫
        (coinvEnvHom f hf ⊗ₘ coinvEnvHom f hf) := by
  have he := isHom_envHom (L := L) (L' := L') (Φ := Φ) f hf
  have ha := ((intertwines_comul (L := L) (L' := L') (Φ := Φ) f).tensorHom
    (intertwines_comul f)).comp (Intertwines.tensorμ he he he he)
  simp only [Functor.obj.Δ_def, Comon.tensorObj_comul, coinvEnvHom, Category.assoc]
  rw [δ_comp_coinvHom]
  rw [reassoc_of% map_comp_coinvHom ha (isHom_mapTensor he he)
    (isHom_mapTensor (isHom_mapTensor he he) (isHom_mapTensor he he))]

/-- The map of coinvariants of `U(f) ⊗ U(f)` is a morphism of monoids. -/
theorem isMonHom_coinvEnvHom :
    letI := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
      isBraidedOplax_coinvariants
    letI := Quantization.coinvariantBimon (coinvariants L' Φ) (envObj L' Φ)
      isBraidedOplax_coinvariants
    IsMonHom (coinvEnvHom (Φ := Φ) f hf) := by
  let _ := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
    isBraidedOplax_coinvariants
  let _ := Quantization.coinvariantBimon (coinvariants L' Φ) (envObj L' Φ)
    isBraidedOplax_coinvariants
  exact ⟨one_coinvEnvHom f hf, mul_coinvEnvHom f hf⟩

/-- The map of coinvariants of `U(f) ⊗ U(f)` is a morphism of comonoids. -/
theorem isComonHom_coinvEnvHom :
    letI := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
      isBraidedOplax_coinvariants
    letI := Quantization.coinvariantBimon (coinvariants L' Φ) (envObj L' Φ)
      isBraidedOplax_coinvariants
    IsComonHom (coinvEnvHom (Φ := Φ) f hf) := by
  let _ := Quantization.coinvariantBimon (coinvariants L Φ) (envObj L Φ)
    isBraidedOplax_coinvariants
  let _ := Quantization.coinvariantBimon (coinvariants L' Φ) (envObj L' Φ)
    isBraidedOplax_coinvariants
  exact ⟨coinvEnvHom_counit f hf, coinvEnvHom_comul f hf⟩

end Env

end FormalDimod

end LieBialgebra

end
