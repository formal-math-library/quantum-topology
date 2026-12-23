import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseGenerator
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.Module
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure

/-!
# Linear nerves

A functor `F` from a small category to a linear category gives a nerve, which takes an object `l`
to the presheaf of modules `x ↦ Hom(F x, l)`. Nerves into cocomplete categories are right
adjoints. When the nerve of `y : 𝒦 ⥤ P` is fully faithful, a cocontinuous linear functor out of
`P` is determined by its restriction along `y`, and a functor `F` on `𝒦` extends to one as soon as
all values of the nerve of `F` lie in the image of the nerve of `y`.
-/

open CategoryTheory Limits Opposite

namespace Canon

universe v u u'

variable (k : Type v) [CommRing k] {𝒦 : Type v} [SmallCategory 𝒦]

section

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The presheaves of modules `x ↦ Hom(F x, l)` of a functor `F` on a small category. -/
def linearNerve (F : 𝒦 ⥤ L) : L ⥤ 𝒦ᵒᵖ ⥤ ModuleCat.{v} k :=
  linearYoneda k L ⋙ (Functor.whiskeringLeft _ _ _).obj F.op

instance linearNerve_additive (F : 𝒦 ⥤ L) : (linearNerve k F).Additive where
  map_add := by
    intro l l' f g
    ext x u
    exact Preadditive.comp_add _ _ _ u f g

instance linearNerve_linear (F : 𝒦 ⥤ L) : (linearNerve k F).Linear k where
  map_smul f r := by
    ext x u
    exact Linear.comp_smul _ _ _ u r f

end

/-- The free presheaves of modules on the representable presheaves of sets. -/
noncomputable def linearRepresentable : 𝒦 ⥤ 𝒦ᵒᵖ ⥤ ModuleCat.{v} k :=
  yoneda ⋙ (Functor.whiskeringRight 𝒦ᵒᵖ (Type v) (ModuleCat.{v} k)).obj (ModuleCat.free k)

variable {k}

/-- Maps out of a free representable presheaf are the sections. -/
noncomputable def linearRepresentableHomEquiv {x : 𝒦} {X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k} :
    ((linearRepresentable k).obj x ⟶ X) ≃ X.obj (op x) where
  toFun f := (f.app (op x)) (ModuleCat.freeMk (𝟙 x))
  invFun u :=
    { app := fun z ↦ ModuleCat.freeDesc (↾fun a : z.unop ⟶ x ↦ X.map a.op u)
      naturality := fun z z' b ↦ by
        refine ModuleCat.free_hom_ext fun a ↦ ?_
        simp [linearRepresentable] }
  left_inv f := by
    refine NatTrans.ext (funext fun z ↦ ModuleCat.free_hom_ext fun a ↦ ?_)
    have := f.naturality_apply a.op (ModuleCat.freeMk (𝟙 x))
    simp [linearRepresentable] at this ⊢
    erw [ModuleCat.free_map_apply] at this
    exact this.symm.trans (congrArg (fun b : z.unop ⟶ x ↦ f.app z (ModuleCat.freeMk b))
      (Category.comp_id a))
  right_inv u := by
    simp [linearRepresentable]
    erw [ModuleCat.freeDesc_apply]
    simp

theorem linearRepresentableHomEquiv_comp {x : 𝒦} {X Y : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k}
    (f : (linearRepresentable k).obj x ⟶ X) (g : X ⟶ Y) :
    linearRepresentableHomEquiv (f ≫ g) = g.app (op x) (linearRepresentableHomEquiv f) :=
  rfl

theorem linearRepresentableHomEquiv_map_comp {x x' : 𝒦} {X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k}
    (a : x ⟶ x') (f : (linearRepresentable k).obj x' ⟶ X) :
    linearRepresentableHomEquiv ((linearRepresentable k).map a ≫ f) =
      X.map a.op (linearRepresentableHomEquiv f) := by
  refine Eq.trans ?_ (f.naturality_apply a.op (ModuleCat.freeMk (𝟙 x')))
  refine congrArg (f.app (op x)) ((ModuleCat.free_map_apply _ (𝟙 x)).trans ?_)
  refine Eq.trans ?_ (ModuleCat.free_map_apply _ (𝟙 x')).symm
  exact congrArg (fun b : x ⟶ x' ↦ ModuleCat.freeMk b)
    ((Category.id_comp a).trans (Category.comp_id a).symm)

variable (k 𝒦) in
/-- The free representable presheaves form a strong generator. -/
theorem isStrongGenerator_linearRepresentable :
    (ObjectProperty.ofObj (linearRepresentable k (𝒦 := 𝒦)).obj).IsStrongGenerator := by
  refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h ↦ ?_, fun X Y i _ h ↦ ?_⟩
  · ext ⟨x⟩ u
    obtain ⟨a, rfl⟩ := linearRepresentableHomEquiv.surjective u
    exact congrArg linearRepresentableHomEquiv (h _ ⟨x⟩ a)
  · rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨x⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ModuleCat.mono_iff_injective _).1 inferInstance, fun u ↦ ?_⟩
    obtain ⟨a, rfl⟩ := linearRepresentableHomEquiv.surjective u
    obtain ⟨b, rfl⟩ := h _ ⟨x⟩ a
    exact ⟨linearRepresentableHomEquiv b, rfl⟩

variable (k 𝒦) in
/-- Presheaves of modules on a small category are locally presentable. -/
theorem isLocallyPresentable_moduleCatPresheaf :
    IsLocallyPresentable.{v} (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) := by
  have := isLocallyPresentable_moduleCat k
  infer_instance

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

variable (k) in
/-- Linear nerves into cocomplete categories are right adjoints. -/
theorem isRightAdjoint_linearNerve [HasColimitsOfSize.{v, v} L] (F : 𝒦 ⥤ L) :
    (linearNerve k F).IsRightAdjoint := by
  have := isLocallyPresentable_moduleCatPresheaf k 𝒦
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (𝒦ᵒᵖ ⥤ ModuleCat.{v} k)
  obtain ⟨κ, _, _, hκ⟩ := exists_common_cardinal (linearRepresentable k (𝒦 := 𝒦)).obj κ₀
  let P : ObjectProperty (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) :=
    ObjectProperty.ofObj (linearRepresentable k (𝒦 := 𝒦)).obj
  have hle : P ≤ (linearNerve k F).leftAdjointObjIsDefined := by
    rintro _ ⟨x⟩
    exact Functor.CorepresentableBy.isCorepresentable (X := F.obj x)
      { homEquiv := fun {l} ↦
          (linearRepresentableHomEquiv (X := (linearNerve k F).obj l)).symm
        homEquiv_comp := fun {l l'} g u ↦ linearRepresentableHomEquiv.injective <| by
          change linearRepresentableHomEquiv
              (linearRepresentableHomEquiv.symm ((u ≫ g : F.obj x ⟶ l'))) =
            linearRepresentableHomEquiv
              (linearRepresentableHomEquiv.symm u ≫ (linearNerve k F).map g)
          rw [linearRepresentableHomEquiv_comp]
          exact (Equiv.apply_symm_apply linearRepresentableHomEquiv _).trans
            (congrArg (((linearNerve k F).map g).app (op x) ·)
              (Equiv.apply_symm_apply linearRepresentableHomEquiv u)).symm }
  have : (linearNerve k F).leftAdjointObjIsDefined.IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e ⟨_, ⟨h⟩⟩ ↦
      (h.ofIso (Functor.isoWhiskerLeft _ (coyoneda.mapIso e.symm.op))).isCorepresentable⟩
  have := (isStrongGenerator_linearRepresentable k 𝒦).isDense_colimitsCardinalClosure_ι
    (κ := κ) (by rintro _ ⟨x⟩; exact hκ x)
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top]
  refine top_unique fun X _ ↦ ?_
  have hcl : P.colimitsCardinalClosure κ ≤ (linearNerve k F).leftAdjointObjIsDefined :=
    P.colimitsCardinalClosure_le κ (fun J _ hJ ↦
      ⟨fun Z hZ ↦ by
        obtain ⟨⟨p, hp⟩⟩ := hZ
        exact Functor.leftAdjointObjIsDefined_of_isColimit p.isColimit hp⟩) hle
  have : HasColimitsOfShape (CostructuredArrow (P.colimitsCardinalClosure κ).ι X) L :=
    hasColimitsOfShape_of_equivalence
      (equivSmallModel.{v} (CostructuredArrow (P.colimitsCardinalClosure κ).ι X)).symm
  exact Functor.leftAdjointObjIsDefined_of_isColimit ((P.colimitsCardinalClosure κ).ι.denseAt X)
    fun j ↦ hcl _ j.left.property

variable {P : Type u'} [Category.{v} P] [Preadditive P] [Linear k P] {y : 𝒦 ⥤ P}

/-- An adjunction whose left adjoint is linear is linear on morphisms. -/
theorem adjunction_homEquiv_smul {G : P ⥤ L} {R : L ⥤ P} (adj : G ⊣ R) [G.Additive] [G.Linear k]
    {p : P} {l : L} (r : k) (f : G.obj p ⟶ l) :
    adj.homEquiv p l (r • f) = r • adj.homEquiv p l f :=
  (adj.homEquiv p l).symm.injective (by
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, G.map_smul, Linear.smul_comp,
      ← adj.homEquiv_counit, Equiv.symm_apply_apply])

/-- An adjunction whose left adjoint is additive is additive on morphisms. -/
theorem adjunction_homEquiv_add {G : P ⥤ L} {R : L ⥤ P} (adj : G ⊣ R) [G.Additive]
    {p : P} {l : L} (f g : G.obj p ⟶ l) :
    adj.homEquiv p l (f + g) = adj.homEquiv p l f + adj.homEquiv p l g := by
  have := adj.right_adjoint_additive
  simp [Adjunction.homEquiv_unit]

/-- Values of the nerve of the restriction of a left adjoint are values of the nerve. -/
noncomputable def linearNerveCompIso {G : P ⥤ L} {R : L ⥤ P} (adj : G ⊣ R) [G.Additive]
    [G.Linear k] (l : L) :
    (linearNerve k (y ⋙ G)).obj l ≅ (linearNerve k y).obj (R.obj l) :=
  NatIso.ofComponents (fun x ↦ LinearEquiv.toModuleIso
    { adj.homEquiv (y.obj x.unop) l with
      map_add' := adjunction_homEquiv_add adj
      map_smul' := adjunction_homEquiv_smul adj })
    fun {x x'} a ↦ by
      ext f
      exact adj.homEquiv_naturality_left (y.map a.unop) f

/-- A transformation between the restrictions along `y` of a left adjoint and a linear functor
extends uniquely when the nerve of `y` is fully faithful. -/
theorem whiskerLeft_bijective_of_linearNerve [(linearNerve k y).Full] [(linearNerve k y).Faithful]
    {G : P ⥤ L} [G.IsLeftAdjoint] [G.Additive] [G.Linear k] (G' : P ⥤ L) [G'.Additive]
    [G'.Linear k] : Function.Bijective (fun η : G ⟶ G' ↦ Functor.whiskerLeft y η) := by
  let R := G.rightAdjoint
  let adj : G ⊣ R := Adjunction.ofIsLeftAdjoint G
  refine ⟨fun η θ e ↦ NatTrans.ext (funext fun p ↦ ?_), fun τ ↦ ?_⟩
  · refine (adj.homEquiv p _).injective ((linearNerve k y).map_injective ?_)
    ext ⟨x⟩ (u : y.obj x ⟶ p)
    change u ≫ adj.homEquiv p _ (η.app p) = u ≫ adj.homEquiv p _ (θ.app p)
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, η.naturality,
      θ.naturality, show η.app (y.obj x) = θ.app (y.obj x) from congr($(e).app x)]
  · let t (p : P) : (linearNerve k y).obj p ⟶ (linearNerve k y).obj (R.obj (G'.obj p)) :=
      { app := fun x ↦ ModuleCat.ofHom (X := y.obj x.unop ⟶ p)
          { toFun := fun u ↦ adj.homEquiv _ _ (τ.app x.unop ≫ G'.map u)
            map_add' := fun u u' ↦ by
              rw [G'.map_add, Preadditive.comp_add, adjunction_homEquiv_add]
            map_smul' := fun r u ↦ by
              rw [G'.map_smul, Linear.comp_smul, adjunction_homEquiv_smul]
              rfl }
        naturality := fun x x' a ↦ by
          ext (u : y.obj x.unop ⟶ p)
          change adj.homEquiv _ _ (τ.app x'.unop ≫ G'.map (y.map a.unop ≫ u)) =
            y.map a.unop ≫ adj.homEquiv _ _ (τ.app x.unop ≫ G'.map u)
          rw [← adj.homEquiv_naturality_left, G'.map_comp]
          exact congrArg _ (τ.naturality_assoc a.unop _).symm }
    choose g hg using fun p ↦ (linearNerve k y).map_surjective (t p)
    have hg' (p : P) {x : 𝒦} (u : y.obj x ⟶ p) :
        G.map u ≫ (adj.homEquiv _ _).symm (g p) = τ.app x ≫ G'.map u := by
      rw [← adj.homEquiv_naturality_left_symm, Equiv.symm_apply_eq]
      exact congr(($(hg p)).app (op x) u)
    refine ⟨{ app := fun p ↦ (adj.homEquiv _ _).symm (g p)
              naturality := fun p q f ↦ ?_ }, ?_⟩
    · refine (adj.homEquiv _ _).injective ((linearNerve k y).map_injective ?_)
      ext ⟨x⟩ (u : y.obj x ⟶ p)
      change u ≫ adj.homEquiv p _ (G.map f ≫ _) = u ≫ adj.homEquiv p _ (_ ≫ G'.map f)
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, ← G.map_comp_assoc,
        hg', reassoc_of% (hg' p u), G'.map_comp]
    · ext x
      simpa using hg' (y.obj x) (𝟙 _)

/-- A functor all values of whose nerve are values of the nerve of `y` extends to a cocontinuous
linear functor along `y`. -/
theorem exists_linearExtension [(linearNerve k y).Full] [(linearNerve k y).Faithful]
    [HasColimitsOfSize.{v, v} L] [HasColimitsOfSize.{v, v} P] (F : 𝒦 ⥤ L)
    (hF : ∀ l, (linearNerve k y).essImage ((linearNerve k F).obj l)) :
    ∃ G : P ⥤ L, IsCocontinuousLinear k G ∧ G.IsLeftAdjoint ∧ Nonempty (y ⋙ G ≅ F) := by
  have := isRightAdjoint_linearNerve k F
  have := isRightAdjoint_linearNerve k y
  let N := linearNerve k y
  let Φ := (linearNerve k F).leftAdjoint
  let adjF : Φ ⊣ linearNerve k F := Adjunction.ofIsRightAdjoint _
  let adjY : N.leftAdjoint ⊣ N := Adjunction.ofIsRightAdjoint _
  let R : L ⥤ P := linearNerve k F ⋙ N.leftAdjoint
  have hu (l : L) : IsIso ((Functor.whiskerLeft (linearNerve k F) adjY.unit).app l) := by
    obtain ⟨p, ⟨e⟩⟩ := hF l
    refine isIso_unit_of_surjective adjY _ fun f ↦ ?_
    obtain ⟨g, hg⟩ := (precomp_unit_bijective adjY ((linearNerve k F).obj l) p).2 (f ≫ e.inv)
    refine ⟨g ≫ e.hom, ?_⟩
    change adjY.unit.app _ ≫ g ≫ e.hom = f
    rw [← Category.assoc, show adjY.unit.app _ ≫ g = _ from hg]
    simp
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (linearNerve k F) adjY.unit)
  let G : P ⥤ L := N ⋙ Φ
  let comm : linearNerve k F ≅ R ⋙ N :=
    (linearNerve k F).rightUnitor.symm ≪≫
      asIso (Functor.whiskerLeft (linearNerve k F) adjY.unit) ≪≫ (Functor.associator _ _ _).symm
  let adj : G ⊣ R := adjF.restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful N)
    (Functor.FullyFaithful.id L) G.rightUnitor.symm ((linearNerve k F).leftUnitor ≪≫ comm)
  have : Φ.Additive := adjF.left_adjoint_additive
  have : G.Additive := inferInstanceAs (N ⋙ Φ).Additive
  have : R.Additive := adj.right_adjoint_additive
  have : Φ.Linear k := ⟨fun f r ↦ (adjF.homEquiv _ _).injective (by
    simp [Adjunction.homEquiv_unit])⟩
  have : G.Linear k := inferInstanceAs ((N ⋙ Φ).Linear k)
  have hG : G.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
  refine ⟨G, ⟨inferInstance, inferInstance, adj.leftAdjoint_preservesColimits⟩, hG, ⟨?_⟩⟩
  let Θ (x : 𝒦) (l : L) : (G.obj (y.obj x) ⟶ l) ≃ (F.obj x ⟶ l) :=
    (adj.homEquiv (y.obj x) l).trans (Iso.toEquiv
      ((forget (ModuleCat.{v} k)).mapIso ((comm.app l).app (op x)).symm))
  have hl (x : 𝒦) {l l' : L} (f : G.obj (y.obj x) ⟶ l) (g : l ⟶ l') :
      Θ x l' (f ≫ g) = Θ x l f ≫ g := by
    change (comm.inv.app l').app (op x) (adj.homEquiv _ _ (f ≫ g)) = _
    rw [adj.homEquiv_naturality_right]
    exact congr(($(comm.inv.naturality g)).app (op x) (adj.homEquiv _ _ f))
  have hx {x x' : 𝒦} (a : x ⟶ x') {l : L} (f : G.obj (y.obj x') ⟶ l) :
      Θ x l (G.map (y.map a) ≫ f) = F.map a ≫ Θ x' l f := by
    change (comm.inv.app l).app (op x) (adj.homEquiv _ _ (G.map (y.map a) ≫ f)) = _
    rw [adj.homEquiv_naturality_left]
    exact (comm.inv.app l).naturality_apply a.op (adj.homEquiv _ _ f)
  refine NatIso.ofComponents (fun x ↦
    { hom := (Θ x (F.obj x)).symm (𝟙 _)
      inv := Θ x _ (𝟙 _)
      hom_inv_id := (Θ x _).injective (by simp [hl])
      inv_hom_id := by
        change Θ x _ (𝟙 (G.obj (y.obj x))) ≫ _ = _
        rw [← hl]
        simp }) fun {x x'} a ↦ (Θ x _).injective ?_
  change Θ x _ (G.map (y.map a) ≫ (Θ x' _).symm (𝟙 _)) = Θ x _ ((Θ x _).symm (𝟙 _) ≫ F.map a)
  simp [hx, hl]

end Canon
