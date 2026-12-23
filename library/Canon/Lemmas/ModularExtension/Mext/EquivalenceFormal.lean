import Canon.ModularExtension.EquivalentExtension
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Braided equivalences from a common fully faithful image

Let `H : N ⥤ O` and `H' : N' ⥤ O` be monoidal functors into a monoidal category `O`, with `H'`
full and faithful, and suppose that every object `H x` is isomorphic to an object `H' y`.  A
choice of such objects `y` and isomorphisms defines a monoidal functor `G : N ⥤ N'` with a
monoidal isomorphism `H ≅ G ⋙ H'` (`TensorCat.FormalEquivalence.lift`).  If `H` is full and
faithful too and the two essential images are equal, `G` is an equivalence.

When `N` and `N'` are braided, `G` is braided as soon as the objects `H x` and `H' y` carry
half-braidings in `O` that restrict to the inverse braiding of `N` and to the braiding of `N'`
and centralize each other: the braiding of `G x` and `G x'` is the half-braiding of `H' (G x)`
at `H' (G x')`, which is carried by the chosen isomorphisms to the inverse of the
half-braiding of `H x'` at `H x`.

## Main results

* `TensorCat.FormalEquivalence.lift`, `TensorCat.FormalEquivalence.liftMonoidal`: the functor
  `G` and its monoidal structure.
* `TensorCat.isEquivalentExtension_of_essImage_eq`: two braided functors `ι : B ⥤ N` and
  `ι' : B ⥤ N'` that become isomorphic in `O` are equivalent extensions of `B`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace FormalEquivalence

section Lift

variable {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] (H : N ⥤ O) {H' : N' ⥤ O} (hH' : H'.FullyFaithful) (G₀ : N → N')
  (u : ∀ x : N, H.obj x ≅ H'.obj (G₀ x))

/-- The functor `G : N ⥤ N'` with `H ≅ G ⋙ H'` given by a choice, for every object `x`, of an
object `G₀ x` and an isomorphism `H x ≅ H' (G₀ x)`, for a full and faithful functor `H'`. -/
def lift : N ⥤ N' where
  obj := G₀
  map {x x'} f := hH'.preimage ((u x).inv ≫ H.map f ≫ (u x').hom)
  map_id x := hH'.map_injective (by simp)
  map_comp f g := hH'.map_injective (by simp)

/-- The image under `H'` of the lifted functor on a morphism is the conjugate of its image
under `H` by the chosen isomorphisms. -/
theorem map_lift_map {x x' : N} (f : x ⟶ x') :
    H'.map ((lift H hH' G₀ u).map f) = (u x).inv ≫ H.map f ≫ (u x').hom :=
  hH'.map_preimage _

/-- The isomorphism `H ≅ G ⋙ H'`. -/
def liftIso : H ≅ lift H hH' G₀ u ⋙ H' :=
  NatIso.ofComponents u (fun {x _} f =>
    ((congrArg (fun g => (u x).hom ≫ g) (map_lift_map H hH' G₀ u f)).trans
      ((u x).hom_inv_id_assoc _)).symm)

end Lift

section Descent

variable {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] {H : N ⥤ O} {G : N ⥤ N'} {H' : N' ⥤ O} (hH' : H'.FullyFaithful)
  (i : H ≅ G ⋙ H')

/-- The action of `G` on morphisms, seen in the target of `H'`. -/
theorem map_map_eq {x x' : N} (f : x ⟶ x') :
    H'.map (G.map f) = i.inv.app x ≫ H.map f ≫ i.hom.app x' := by
  have h := i.hom.naturality f
  rw [Functor.comp_map] at h
  rw [h, Iso.inv_hom_id_app_assoc]

include hH' i in
/-- If `H ≅ G ⋙ H'` with `H` additive and `H'` additive, full and faithful, then `G` is
additive. -/
theorem additive_of_iso [Preadditive N] [Preadditive N'] [Preadditive O] [H.Additive]
    [H'.Additive] : G.Additive where
  map_add {x x'} {f g} := hH'.map_injective (by
    rw [H'.map_add, map_map_eq i, map_map_eq i, map_map_eq i, H.map_add,
      Preadditive.add_comp, Preadditive.comp_add])

include hH' i in
/-- If `H ≅ G ⋙ H'` with `H` linear and `H'` linear, full and faithful, then `G` is linear. -/
theorem linear_of_iso (R : Type*) [Semiring R] [Preadditive N] [Preadditive N'] [Preadditive O]
    [Linear R N] [Linear R N'] [Linear R O] [H.Linear R] [H'.Linear R] : G.Linear R where
  map_smul {x x'} f r := hH'.map_injective (by
    rw [H'.map_smul, map_map_eq i, map_map_eq i, H.map_smul, Linear.smul_comp,
      Linear.comp_smul])

include i in
/-- If `H ≅ G ⋙ H'` with `H` faithful, then `G` is faithful. -/
theorem faithful_of_iso [H.Faithful] : G.Faithful where
  map_injective {x x'} f g h := by
    apply H.map_injective
    have h1 := i.hom.naturality f
    have h2 := i.hom.naturality g
    rw [Functor.comp_map] at h1 h2
    rw [← cancel_mono (i.hom.app x'), h1, h2, h]

include hH' i in
/-- If `H ≅ G ⋙ H'` with `H` full and `H'` full and faithful, then `G` is full. -/
theorem full_of_iso [H.Full] : G.Full where
  map_surjective {x x'} g := by
    obtain ⟨f, hf⟩ := H.map_surjective (i.hom.app x ≫ H'.map g ≫ i.inv.app x')
    refine ⟨f, hH'.map_injective ?_⟩
    have h1 := i.hom.naturality f
    rw [Functor.comp_map, hf] at h1
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj] at h1
    rw [← cancel_epi (i.hom.app x), ← h1, Category.comp_id]

include hH' i in
/-- If `H ≅ G ⋙ H'` with `H'` full and faithful and the essential image of `H'` lies in that of
`H`, then `G` is essentially surjective. -/
theorem essSurj_of_iso (h : H'.essImage ≤ H.essImage) : G.EssSurj where
  mem_essImage y := by
    obtain ⟨x, ⟨e⟩⟩ := h _ (H'.obj_mem_essImage y)
    exact ⟨x, ⟨hH'.preimageIso ((i.app x).symm ≪≫ e)⟩⟩

end Descent


section Monoidal

variable {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] [MonoidalCategory N] [MonoidalCategory N'] [MonoidalCategory O]
  {G : N ⥤ N'} {H' : N' ⥤ O} [H'.Monoidal] (hH' : H'.FullyFaithful) [(G ⋙ H').Monoidal]

/-- The unit isomorphism of `G` given by a monoidal structure on `G ⋙ H'`, for a full and
faithful monoidal functor `H'`. -/
def εIsoOfComp : 𝟙_ N' ≅ G.obj (𝟙_ N) :=
  hH'.preimageIso ((Functor.Monoidal.εIso H').symm ≪≫ Functor.Monoidal.εIso (G ⋙ H'))

/-- The tensorator of `G` given by a monoidal structure on `G ⋙ H'`, for a full and faithful
monoidal functor `H'`. -/
def μIsoOfComp (x x' : N) : G.obj x ⊗ G.obj x' ≅ G.obj (x ⊗ x') :=
  hH'.preimageIso ((Functor.Monoidal.μIso H' (G.obj x) (G.obj x')).symm ≪≫
    Functor.Monoidal.μIso (G ⋙ H') x x')

/-- The image under `H'` of the unit isomorphism of `G` given by a monoidal structure on
`G ⋙ H'`. -/
theorem map_εIsoOfComp_hom :
    H'.map (εIsoOfComp (G := G) hH').hom = η H' ≫ ε (G ⋙ H') := by
  simp [εIsoOfComp]

/-- The image under `H'` of the tensorator of `G` given by a monoidal structure on
`G ⋙ H'`. -/
theorem map_μIsoOfComp_hom (x x' : N) :
    H'.map (μIsoOfComp hH' x x').hom = δ H' (G.obj x) (G.obj x') ≫ μ (G ⋙ H') x x' := by
  simp [μIsoOfComp]

/-- A monoidal structure on `G ⋙ H'`, for a full and faithful monoidal functor `H'`, comes
from a monoidal structure on `G`. -/
def coreMonoidalOfComp : G.CoreMonoidal where
  εIso := εIsoOfComp hH'
  μIso := μIsoOfComp hH'
  μIso_hom_natural_left {x y} f x' := hH'.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, map_μIsoOfComp_hom, map_μIsoOfComp_hom,
      Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact congrArg (fun g => δ H' (G.obj x) (G.obj x') ≫ g) (μ_natural_left (G ⋙ H') f x'))
  μIso_hom_natural_right {x y} x' f := hH'.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, map_μIsoOfComp_hom, map_μIsoOfComp_hom,
      Functor.Monoidal.map_whiskerLeft]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact congrArg (fun g => δ H' (G.obj x') (G.obj x) ≫ g) (μ_natural_right (G ⋙ H') x' f))
  associativity x y z := hH'.map_injective (by
    simp only [Functor.map_comp, map_μIsoOfComp_hom, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    have h := Functor.LaxMonoidal.associativity (G ⋙ H') x y z
    simp only [Functor.comp_obj, Functor.comp_map] at h
    rw [h])
  left_unitality x := hH'.map_injective (by
    simp only [Functor.map_comp, map_μIsoOfComp_hom, map_εIsoOfComp_hom,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]
    have h := Functor.LaxMonoidal.left_unitality (G ⋙ H') x
    simp only [Functor.comp_obj, Functor.comp_map] at h
    rw [h])
  right_unitality x := hH'.map_injective (by
    simp only [Functor.map_comp, map_μIsoOfComp_hom, map_εIsoOfComp_hom,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
    have h := Functor.LaxMonoidal.right_unitality (G ⋙ H') x
    simp only [Functor.comp_obj, Functor.comp_map] at h
    rw [h])

end Monoidal

section OfIso

variable {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] [MonoidalCategory N] [MonoidalCategory N'] [MonoidalCategory O]
  {H : N ⥤ O} [H.Monoidal] {G : N ⥤ N'} {H' : N' ⥤ O} [H'.Monoidal] (hH' : H'.FullyFaithful)
  (i : H ≅ G ⋙ H')

/-- The monoidal structure on `G` for which an isomorphism `H ≅ G ⋙ H'` is monoidal, for a
monoidal functor `H` and a full and faithful monoidal functor `H'`. -/
@[instance_reducible]
def monoidalOfIso : G.Monoidal :=
  letI : (G ⋙ H').Monoidal := Functor.Monoidal.transport i
  (coreMonoidalOfComp hH').toMonoidal

/-- The tensorator of `G`, seen in the target of `H'`. -/
theorem map_μ_monoidalOfIso (x x' : N) :
    letI := monoidalOfIso hH' i
    H'.map (μ G x x') = δ H' (G.obj x) (G.obj x') ≫ (i.inv.app x ⊗ₘ i.inv.app x') ≫ μ H x x' ≫
      i.hom.app (x ⊗ x') := by
  let _ : (G ⋙ H').Monoidal := Functor.Monoidal.transport i
  exact map_μIsoOfComp_hom hH' x x'

/-- The unit morphism of `G`, seen in the target of `H'`. -/
theorem map_ε_monoidalOfIso :
    letI := monoidalOfIso hH' i
    H'.map (ε G) = η H' ≫ ε H ≫ i.hom.app (𝟙_ N) := by
  let _ : (G ⋙ H').Monoidal := Functor.Monoidal.transport i
  exact map_εIsoOfComp_hom hH'

end OfIso

section Braided

variable {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] [MonoidalCategory N] [BraidedCategory N] [MonoidalCategory N']
  [BraidedCategory N'] [MonoidalCategory O]
  {H : N ⥤ O} [H.Monoidal] {G : N ⥤ N'} {H' : N' ⥤ O} [H'.Monoidal] (hH' : H'.FullyFaithful)
  (i : H ≅ G ⋙ H') (σ : ∀ x : N, HalfBraiding (H.obj x)) (σ' : ∀ y : N', HalfBraiding (H'.obj y))

include σ σ' in
/-- The functor `G` with the monoidal structure of `TensorCat.FormalEquivalence.monoidalOfIso`
is braided when the objects `H x` and `H' y` carry half-braidings that restrict to the inverse
braiding of `N` and to the braiding of `N'` and centralize each other. -/
theorem braided_monoidalOfIso
    (hσ : ∀ x x' : N, ((σ x).β (H.obj x')).hom = μ H x x' ≫ H.map (β_ x' x).inv ≫ δ H x' x)
    (hσ' : ∀ y y' : N',
      ((σ' y).β (H'.obj y')).hom = μ H' y y' ≫ H'.map (β_ y y').hom ≫ δ H' y' y)
    (hc : ∀ (x : N) (y : N'),
      ((σ x).β (H'.obj y)).hom ≫ ((σ' y).β (H.obj x)).hom = 𝟙 (H.obj x ⊗ H'.obj y))
    (x x' : N) :
    letI := monoidalOfIso hH' i
    μ G x x' ≫ G.map (β_ x x').hom = (β_ (G.obj x) (G.obj x')).hom ≫ μ G x' x := by
  apply hH'.map_injective
  rw [Functor.map_comp, Functor.map_comp, map_μ_monoidalOfIso, map_μ_monoidalOfIso]
  have hnat : H'.map (G.map (β_ x x').hom) =
      i.inv.app (x ⊗ x') ≫ H.map (β_ x x').hom ≫ i.hom.app (x' ⊗ x) := by
    have h := i.hom.naturality (β_ x x').hom
    rw [Functor.comp_map] at h
    rw [h, Iso.inv_hom_id_app_assoc]
  have hβ' : H'.map (β_ (G.obj x) (G.obj x')).hom =
      δ H' (G.obj x) (G.obj x') ≫ ((σ' (G.obj x)).β (H'.obj (G.obj x'))).hom ≫
        μ H' (G.obj x') (G.obj x) := by
    rw [hσ']
    simp
  have n1 := (σ' (G.obj x)).naturality (i.inv.app x')
  have n2 := (σ x').naturality (i.inv.app x)
  dsimp only [Functor.comp_obj] at n1 n2
  have c : ((σ' (G.obj x)).β (H.obj x')).hom = ((σ x').β (H'.obj (G.obj x))).inv := by
    rw [← cancel_epi ((σ x').β (H'.obj (G.obj x))).hom, hc, Iso.hom_inv_id]
  have a : ((σ x').β (H.obj x)).inv = μ H x x' ≫ H.map (β_ x x').hom ≫ δ H x' x := by
    rw [← cancel_epi ((σ x').β (H.obj x)).hom, Iso.hom_inv_id, hσ]
    simp [← Functor.map_comp_assoc]
  have n2' : ((σ x').β (H'.obj (G.obj x))).inv ≫ H.obj x' ◁ i.inv.app x =
      i.inv.app x ▷ H.obj x' ≫ ((σ x').β (H.obj x)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact n2
  have key : (i.inv.app x ⊗ₘ i.inv.app x') ≫ μ H x x' ≫ H.map (β_ x x').hom =
      ((σ' (G.obj x)).β (H'.obj (G.obj x'))).hom ≫ (i.inv.app x' ⊗ₘ i.inv.app x) ≫
        μ H x' x := by
    rw [tensorHom_def (i.inv.app x') (i.inv.app x), tensorHom_def' (i.inv.app x) (i.inv.app x')]
    dsimp only [Functor.comp_obj]
    simp only [Category.assoc]
    rw [← reassoc_of% n1, c, reassoc_of% n2', a]
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [hnat, hβ']
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.Monoidal.μ_δ_assoc]
  rw [reassoc_of% key]

end Braided

section Over

variable {B : Type u₄} [Category.{v₄} B]
  {N : Type u₁} [Category.{v₁} N] {N' : Type u₂} [Category.{v₂} N'] {O : Type u₃}
  [Category.{v₃} O] {H : N ⥤ O} {G : N ⥤ N'} {H' : N' ⥤ O} [H'.Full] [H'.Faithful]
  (i : H ≅ G ⋙ H') {ι : B ⥤ N} {ι' : B ⥤ N'} (κ : ι ⋙ H ≅ ι' ⋙ H')

/-- The isomorphism `ι ⋙ G ≅ ι'` given by isomorphisms `H ≅ G ⋙ H'` and `ι ⋙ H ≅ ι' ⋙ H'`, for
a full and faithful functor `H'`. -/
noncomputable def isoOver : ι ⋙ G ≅ ι' :=
  Functor.fullyFaithfulCancelRight H'
    (Functor.associator ι G H' ≪≫ Functor.isoWhiskerLeft ι i.symm ≪≫ κ)

/-- The image under `H'` of a component of the isomorphism `ι ⋙ G ≅ ι'`. -/
theorem map_isoOver_hom_app (c : B) :
    H'.map ((isoOver i κ).hom.app c) = i.inv.app (ι.obj c) ≫ κ.hom.app c := by
  simp [isoOver]

/-- The isomorphism `ι ⋙ G ≅ ι'` is monoidal, for the monoidal structure of `G` of
`TensorCat.FormalEquivalence.monoidalOfIso`, when `ι ⋙ H ≅ ι' ⋙ H'` is. -/
theorem isMonoidal_isoOver [MonoidalCategory B] [MonoidalCategory N] [MonoidalCategory N']
    [MonoidalCategory O] [H.Monoidal] [H'.Monoidal] [ι.Monoidal] [ι'.Monoidal]
    (hκ : NatTrans.IsMonoidal κ.hom) :
    letI := monoidalOfIso (Functor.FullyFaithful.ofFullyFaithful H') i
    NatTrans.IsMonoidal (isoOver i κ).hom := by
  let _ := monoidalOfIso (Functor.FullyFaithful.ofFullyFaithful H') i
  have hH' := Functor.FullyFaithful.ofFullyFaithful H'
  refine ⟨hH'.map_injective ?_, fun c c' => hH'.map_injective ?_⟩
  · have h := hκ.unit
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc] at h
    rw [Functor.LaxMonoidal.comp_ε, Functor.map_comp, Functor.map_comp, map_isoOver_hom_app,
      map_ε_monoidalOfIso, map_map_eq i]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.comp_obj]
    rw [h]
    simp
  · have h := hκ.tensor c c'
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    rw [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      map_isoOver_hom_app, map_μ_monoidalOfIso, map_map_eq i, Functor.Monoidal.map_tensor,
      map_isoOver_hom_app, map_isoOver_hom_app]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.comp_obj]
    rw [h]
    simp [tensorHom_comp_tensorHom_assoc]

end Over

end FormalEquivalence

section Main

open FormalEquivalence

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {O : Type u₃} [Category.{v₃} O] [Preadditive O] [Linear ℂ O] [MonoidalCategory O]

/-- **Equivalent extensions from a common fully faithful image.**  Let `ι : B ⥤ N` and
`ι' : B ⥤ N'` be braided functors, and let `H : N ⥤ O` and `H' : N' ⥤ O` be full and faithful
linear monoidal functors into a linear monoidal category `O` with the same essential image.
Suppose that the objects `H x` and `H' y` carry half-braidings in `O` such that the
half-braiding of `H x` at `H x'` is the image of the inverse braiding of `N`, the
half-braiding of `H' y` at `H' y'` is the image of the braiding of `N'`, and the half-braidings
of `H x` and `H' y` centralize each other.  If `ι ⋙ H` and `ι' ⋙ H'` are isomorphic as
monoidal functors, then `ι` and `ι'` are equivalent extensions of `B`. -/
theorem isEquivalentExtension_of_essImage_eq (ι : B ⥤ N) [ι.Braided] (ι' : B ⥤ N')
    [ι'.Braided] (H : N ⥤ O) [H.Monoidal] [H.Full] [H.Faithful] [H.Additive] [H.Linear ℂ]
    (H' : N' ⥤ O) [H'.Monoidal] [H'.Full] [H'.Faithful] [H'.Additive] [H'.Linear ℂ]
    (hess : H.essImage = H'.essImage)
    (σ : ∀ x : N, HalfBraiding (H.obj x)) (σ' : ∀ y : N', HalfBraiding (H'.obj y))
    (hσ : ∀ x x' : N, ((σ x).β (H.obj x')).hom = μ H x x' ≫ H.map (β_ x' x).inv ≫ δ H x' x)
    (hσ' : ∀ y y' : N',
      ((σ' y).β (H'.obj y')).hom = μ H' y y' ≫ H'.map (β_ y y').hom ≫ δ H' y' y)
    (hc : ∀ (x : N) (y : N'),
      ((σ x).β (H'.obj y)).hom ≫ ((σ' y).β (H.obj x)).hom = 𝟙 (H.obj x ⊗ H'.obj y))
    (κ : ι ⋙ H ≅ ι' ⋙ H') (hκ : NatTrans.IsMonoidal κ.hom) :
    IsEquivalentExtension ι ι' := by
  let hH' : H'.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful H'
  have hex : ∀ x : N, ∃ y : N', Nonempty (H.obj x ≅ H'.obj y) := fun x => by
    have hx : H'.essImage (H.obj x) := hess ▸ H.obj_mem_essImage x
    obtain ⟨y, ⟨e⟩⟩ := hx
    exact ⟨y, ⟨e.symm⟩⟩
  choose G₀ hu using hex
  let u : ∀ x, H.obj x ≅ H'.obj (G₀ x) := fun x => (hu x).some
  let i : H ≅ lift H hH' G₀ u ⋙ H' := liftIso H hH' G₀ u
  refine ⟨lift H hH' G₀ u,
    { monoidalOfIso hH' i with
      braided := braided_monoidalOfIso hH' i σ σ' hσ hσ' hc },
    { faithful := faithful_of_iso i
      full := full_of_iso hH' i
      essSurj := essSurj_of_iso hH' i hess.ge },
    additive_of_iso hH' i, linear_of_iso hH' i ℂ, isoOver i κ, ?_⟩
  exact isMonoidal_isoOver i κ hκ

end Main

end TensorCat
