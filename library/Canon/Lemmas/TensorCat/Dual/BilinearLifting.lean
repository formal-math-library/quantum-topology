/-
Natural transformations between right exact functors from finite semisimple categories to
vector spaces: epimorphisms have sections.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.DualHomFunctor
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# Lifting natural transformations of functors to vector spaces

Let `Q` be a finite linear abelian category over a field `k`. A right exact linear functor `F`
from `Q` to finite-dimensional vector spaces has a right adjoint `R`, and then `F` is the functor
`x ↦ Hom(x, R k)^*`. So the right exact linear functors from `Q` to vector spaces are the
functors `TensorCat.dualHom k p`, and the natural transformations between them are the morphisms
of `Q`, reversed. When `Q` is semisimple its monomorphisms split; hence a natural transformation
between such functors whose components are epimorphisms has a section.

* `TensorCat.exists_iso_dualHom_of_isLeftAdjoint`: a linear functor to finite-dimensional vector
  spaces with a right adjoint is isomorphic to some `dualHom k p`.
* `TensorCat.IsSemisimple.isSplitMono_of_mono`: monomorphisms of a semisimple abelian category
  split.
* `TensorCat.IsFiniteAbelian.exists_natTrans_lift_of_isSemisimple`: for right exact linear
  functors on a finite semisimple category, every natural transformation factors through every
  natural transformation to the same functor whose components are epimorphisms.
* `TensorCat.exists_natTrans_lift_of_isSemisimple`: the same for functors of two variables, right
  exact and linear in each, on two finite semisimple categories over a perfect field. Over a
  field that is not perfect the Deligne tensor product of the two categories, through which
  these functors factor, need not be semisimple.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w

section Representable

variable (k : Type w) [Field k] {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  [∀ x y : Q, Module.Finite k (x ⟶ y)]

/-- For a linear functor `F` to finite-dimensional vector spaces with a right adjoint `R`, the
linear map from `Hom(x, R k)` to the dual of `F x` that takes `u` to the linear form
`F u ≫ ε`, where `ε : F (R k) ⟶ k` is the counit of the adjunction. -/
def adjunctionDual {F : Q ⥤ FGModuleCat.{w} k} [F.Additive] [F.Linear k]
    {R : FGModuleCat.{w} k ⥤ Q} (adj : F ⊣ R) (x : Q) :
    (x ⟶ R.obj (FGModuleCat.of k k)) →ₗ[k] Module.Dual k (F.obj x) where
  toFun u := (F.map u ≫ adj.counit.app (FGModuleCat.of k k)).hom.hom
  map_add' u u' := by
    rw [Functor.map_add, Preadditive.add_comp]
    rfl
  map_smul' r u := by
    rw [Functor.map_smul, Linear.smul_comp]
    rfl

omit [∀ x y : Q, Module.Finite k (x ⟶ y)] in
/-- The linear map `adjunctionDual k adj x` is bijective: it is the bijection of the
adjunction. -/
theorem adjunctionDual_bijective {F : Q ⥤ FGModuleCat.{w} k} [F.Additive] [F.Linear k]
    {R : FGModuleCat.{w} k ⥤ Q} (adj : F ⊣ R) (x : Q) :
    Function.Bijective (adjunctionDual k adj x) := by
  constructor
  · intro u u' h
    apply (adj.homEquiv x (FGModuleCat.of k k)).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact FGModuleCat.hom_ext h
  · intro ℓ
    let g : F.obj x ⟶ FGModuleCat.of k k := FGModuleCat.ofHom ℓ
    refine ⟨adj.homEquiv x (FGModuleCat.of k k) g, ?_⟩
    have h := (adj.homEquiv x (FGModuleCat.of k k)).symm_apply_apply g
    rw [Adjunction.homEquiv_counit] at h
    exact congrArg (fun m : F.obj x ⟶ FGModuleCat.of k k => m.hom.hom) h

/-- For a linear functor `F` to finite-dimensional vector spaces with a right adjoint `R`, the
natural transformation from `F` to the functor `x ↦ Hom(x, R k)^*`: a vector `v` of `F x` goes
to the linear form `u ↦ ε (F u v)`. -/
def toDualHom {F : Q ⥤ FGModuleCat.{w} k} [F.Additive] [F.Linear k]
    {R : FGModuleCat.{w} k ⥤ Q} (adj : F ⊣ R) : F ⟶ dualHom k (R.obj (FGModuleCat.of k k)) where
  app x := FGModuleCat.ofHom
    ((adjunctionDual k adj x).dualMap ∘ₗ Module.Dual.eval k (F.obj x))
  naturality {x y} f := FGModuleCat.hom_ext (LinearMap.ext fun v => LinearMap.ext
    fun (u : y ⟶ R.obj (FGModuleCat.of k k)) => by
      change (F.map u ≫ adj.counit.app (FGModuleCat.of k k)).hom.hom ((F.map f).hom.hom v) =
        (F.map (f ≫ u) ≫ adj.counit.app (FGModuleCat.of k k)).hom.hom v
      rw [F.map_comp]
      rfl)

/-- The natural transformation from `F` to `x ↦ Hom(x, R k)^*` is an isomorphism: its
components are the double dual maps of finite-dimensional vector spaces followed by the
transposes of the bijections of the adjunction. -/
theorem isIso_toDualHom {F : Q ⥤ FGModuleCat.{w} k} [F.Additive] [F.Linear k]
    {R : FGModuleCat.{w} k ⥤ Q} (adj : F ⊣ R) : IsIso (toDualHom k adj) := by
  have : ∀ x, IsIso ((toDualHom k adj).app x) := fun x => by
    refine FiniteModules.isIso_of_bijective _ ?_
    change Function.Bijective
      ((adjunctionDual k adj x).dualMap ∘ₗ Module.Dual.eval k (F.obj x))
    rw [LinearMap.coe_comp]
    exact (LinearMap.dualMap_bijective_iff.2 (adjunctionDual_bijective k adj x)).comp
      (Module.bijective_dual_eval k (F.obj x))
  exact NatIso.isIso_of_isIso_app _

/-- A linear functor to finite-dimensional vector spaces that has a right adjoint is
isomorphic to the functor `x ↦ Hom(x, p)^*` for some object `p`: the value of the adjoint at
the one-dimensional vector space. -/
theorem exists_iso_dualHom_of_isLeftAdjoint (F : Q ⥤ FGModuleCat.{w} k) [F.Additive]
    [F.Linear k] [F.IsLeftAdjoint] : ∃ p : Q, Nonempty (F ≅ dualHom k p) := by
  have := isIso_toDualHom k (Adjunction.ofIsLeftAdjoint F)
  exact ⟨_, ⟨asIso (toDualHom k (Adjunction.ofIsLeftAdjoint F))⟩⟩

/-- If all components of the natural transformation from `x ↦ Hom(x, p)^*` to
`x ↦ Hom(x, q)^*` given by `f : q ⟶ p` are epimorphisms, then `f` is a monomorphism. -/
theorem mono_of_epi_dualHomMap_app {p q : Q} (f : q ⟶ p)
    (h : ∀ x, Epi ((dualHomMap k f).app x)) : Mono f :=
  ⟨fun {x} u u' huu => by
    have := h x
    have hs := FiniteModules.surjective_of_epi ((dualHomMap k f).app x)
    rw [dualHomMap_app_hom] at hs
    exact LinearMap.dualMap_surjective_iff.1 hs huu⟩

end Representable

section Semisimple

/-- Every monomorphism of a semisimple abelian category splits: its cokernel has a section, and
the complementary idempotent factors through the monomorphism. -/
theorem IsSemisimple.isSplitMono_of_mono {C : Type*} [Category C] [Abelian C] [IsSemisimple C]
    {X Y : C} (i : X ⟶ Y) [Mono i] : IsSplitMono i := by
  have := IsSemisimple.isSplitEpi_of_epi (cokernel.π i)
  let s := section_ (cokernel.π i)
  have hs : s ≫ cokernel.π i = 𝟙 _ := IsSplitEpi.id (cokernel.π i)
  have he : (𝟙 Y - cokernel.π i ≫ s) ≫ cokernel.π i = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.id_comp, Category.comp_id, sub_self]
  let r : Y ⟶ X := Abelian.monoLift i (𝟙 Y - cokernel.π i ≫ s) he
  have hr : r ≫ i = 𝟙 Y - cokernel.π i ≫ s := Abelian.monoLift_comp _ _ _
  refine IsSplitMono.mk' ⟨r, ?_⟩
  rw [← cancel_mono i, Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
    cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]

variable (k : Type w) [Field k] {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]

/-- **Natural epimorphisms of functors on a finite semisimple category split.** Let `Q` be a
finite semisimple linear abelian category and let `θ : F ⟶ G` be a natural transformation
between right exact linear functors from `Q` to finite-dimensional vector spaces, all of whose
components are epimorphisms. Then every natural transformation `H ⟶ G` factors through `θ`.

Both functors are of the form `x ↦ Hom(x, p)^*`, the transformation comes from a monomorphism
between the representing objects, and monomorphisms of `Q` split. -/
theorem IsFiniteAbelian.exists_natTrans_lift_of_isSemisimple [IsFiniteAbelian k Q]
    [IsSemisimple Q] {F G H : Q ⥤ FGModuleCat.{w} k} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) (θ : F ⟶ G) (φ : H ⟶ G) (hθ : ∀ x, Epi (θ.app x)) :
    ∃ ψ : H ⟶ F, ψ ≫ θ = φ := by
  have hfin : ∀ x y : Q, Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom
  have hFadj : F.IsLeftAdjoint := hF.isLeftAdjoint fun X Y => inferInstance
  have hGadj : G.IsLeftAdjoint := hG.isLeftAdjoint fun X Y => inferInstance
  obtain ⟨hF₁, hF₂, -⟩ := hF
  obtain ⟨hG₁, hG₂, -⟩ := hG
  obtain ⟨p, ⟨eF⟩⟩ := exists_iso_dualHom_of_isLeftAdjoint k F
  obtain ⟨q, ⟨eG⟩⟩ := exists_iso_dualHom_of_isLeftAdjoint k G
  obtain ⟨i, hi⟩ := exists_dualHomMap_eq k (eF.inv ≫ θ ≫ eG.hom)
  have hmono : Mono i := mono_of_epi_dualHomMap_app k i fun x => by
    have := hθ x
    rw [hi, NatTrans.comp_app, NatTrans.comp_app]
    infer_instance
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := Q)
  subst ha
  have hsplit := IsSemisimple.isSplitMono_of_mono i
  have h1 : dualHomMap k (retraction i) ≫ dualHomMap k i = 𝟙 _ := by
    rw [← dualHomMap_comp, IsSplitMono.id, dualHomMap_id]
  refine ⟨φ ≫ eG.hom ≫ dualHomMap k (retraction i) ≫ eF.inv, ?_⟩
  have h2 : eF.inv ≫ θ = dualHomMap k i ≫ eG.inv := by
    rw [hi, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, Category.assoc, h2, reassoc_of% h1, Iso.hom_inv_id,
    Category.comp_id]

end Semisimple

section Bilinear

variable (k : Type w) [Field k] [PerfectField k]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]

/-- **Natural epimorphisms of bilinear functors on finite semisimple categories split.** Let
`M` and `N` be finite semisimple linear abelian categories over a perfect field `k`, and let
`θ : F ⟶ G` be a natural transformation between functors `M × N → Vect` that are right exact
and linear in each variable, all of whose components are epimorphisms. Then every natural
transformation `H ⟶ G` from such a functor factors through `θ`.

The functors factor through a Deligne tensor product of `M` and `N`, which is a finite
semisimple category because `k` is perfect. -/
theorem exists_natTrans_lift_of_isSemisimple [IsSemisimple M] [IsSemisimple N]
    {F G H : M ⥤ N ⥤ FGModuleCat.{w} k} (hF : IsRightExactBilinear k F)
    (hG : IsRightExactBilinear k G) (hH : IsRightExactBilinear k H) (θ : F ⟶ G) (φ : H ⟶ G)
    (hθ : ∀ m n, Epi ((θ.app m).app n)) : ∃ ψ : H ⟶ F, ψ ≫ θ = φ := by
  obtain ⟨Q, _, _, _, T, hQ, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct (k := k) M N
  have hss : IsSemisimple Q := hT.isSemisimple
  have hE := hT.isEquivalence (FGModuleCat.{w} k)
  let E := postcompBilinear k (FGModuleCat.{w} k) T hT.isRightExactBilinear
  let F' : (rightExactBilinear k M N (FGModuleCat.{w} k)).FullSubcategory := ⟨F, hF⟩
  let G' : (rightExactBilinear k M N (FGModuleCat.{w} k)).FullSubcategory := ⟨G, hG⟩
  let H' : (rightExactBilinear k M N (FGModuleCat.{w} k)).FullSubcategory := ⟨H, hH⟩
  let aF : E.obj (E.objPreimage F') ≅ F' := E.objObjPreimageIso F'
  let aG : E.obj (E.objPreimage G') ≅ G' := E.objObjPreimageIso G'
  let aH : E.obj (E.objPreimage H') ≅ H' := E.objObjPreimageIso H'
  let θ' : F' ⟶ G' := ObjectProperty.homMk θ
  let φ' : H' ⟶ G' := ObjectProperty.homMk φ
  obtain ⟨θt, hθt⟩ := E.map_surjective (aF.hom ≫ θ' ≫ aG.inv)
  obtain ⟨φt, hφt⟩ := E.map_surjective (aH.hom ≫ φ' ≫ aG.inv)
  have hepi : ∀ q : Q, Epi (θt.hom.app q) := by
    intro q
    obtain ⟨m, n, π, hπ⟩ := hT.exists_epi q
    have h1 : Epi (θt.hom.app ((T.obj m).obj n)) := by
      have h2 : θt.hom.app ((T.obj m).obj n) =
          (aF.hom.hom.app m).app n ≫ (θ.app m).app n ≫ (aG.inv.hom.app m).app n :=
        congrArg (fun τ : E.obj (E.objPreimage F') ⟶ E.obj (E.objPreimage G') =>
          (τ.hom.app m).app n) hθt
      have i₁ : IsIso ((aF.hom.hom.app m).app n) :=
        inferInstanceAs (IsIso ((((rightExactBilinear k M N (FGModuleCat.{w} k)).ι.mapIso
          aF).app m).app n).hom)
      have i₂ : IsIso ((aG.inv.hom.app m).app n) :=
        inferInstanceAs (IsIso ((((rightExactBilinear k M N (FGModuleCat.{w} k)).ι.mapIso
          aG).app m).app n).inv)
      have e₁ : Epi ((aF.hom.hom.app m).app n) := IsIso.epi_of_iso _
      have e₂ : Epi ((aG.inv.hom.app m).app n) := IsIso.epi_of_iso _
      have e₃ := hθ m n
      have e₄ : Epi ((θ.app m).app n ≫ (aG.inv.hom.app m).app n) := epi_comp _ _
      rw [h2]
      exact @epi_comp _ _ _ _ _ _ e₁ _ e₄
    obtain ⟨-, -, hpres⟩ := (E.objPreimage G').property
    have h3 : Epi ((E.objPreimage G').obj.map π) := inferInstance
    have h4 : Epi (θt.hom.app ((T.obj m).obj n) ≫ (E.objPreimage G').obj.map π) := epi_comp _ _
    exact epi_of_epi_fac (θt.hom.naturality π)
  obtain ⟨ψt, hψt⟩ := IsFiniteAbelian.exists_natTrans_lift_of_isSemisimple k
    (E.objPreimage F').property (E.objPreimage G').property θt.hom φt.hom hepi
  let ψt' : E.objPreimage H' ⟶ E.objPreimage F' := ObjectProperty.homMk ψt
  have h1 : ψt' ≫ θt = φt := ObjectProperty.hom_ext _ hψt
  have h2 : aF.hom ≫ θ' = E.map θt ≫ aG.hom := by
    rw [hθt, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h3 : (aH.inv ≫ E.map ψt' ≫ aF.hom) ≫ θ' = φ' := by
    rw [Category.assoc, Category.assoc, h2, ← Functor.map_comp_assoc, h1, hφt, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact ⟨(aH.inv ≫ E.map ψt' ≫ aF.hom).hom, congrArg (fun τ : H' ⟶ G' => τ.hom) h3⟩

end Bilinear

end TensorCat
