/-
The centralizer of the canonical algebra of two minimal extensions, as a minimal extension of
super vector spaces.
-/
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.ModularExtension.Mext.FermionCenter
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.FreeMod.CentralCharge
import Canon.Lemmas.TensorCat.FreeMod.CentralizerMinimal

/-!
# The canonical algebra of two minimal extensions and super vector spaces

Let `B` be a braided fusion category over `ℂ` whose transparent simple objects are the unit
object and a fermion `ψ`, let `ι : B ⥤ N` and `ι' : B ⥤ N'` be minimal extensions, and let
`T : N × N' ⥤ P` exhibit `P` as the Deligne product of `N` with the reverse braiding and `N'`.
Let `L` be the canonical algebra of `B` in `P`, and suppose that it is condensable, that the
free `L`-modules on `T (ι b, 𝟙)` and on `T (𝟙, ι' b)` are isomorphic, and that `b ↦` the free
module on `T (ι b, 𝟙)` is a full functor.  Then the centralizer of the image of `P` in the
Drinfeld centre of the category of `L`-modules is a minimal extension of super vector spaces.
If moreover `P` has a positive ribbon structure that is trivial on `L`, its multiplicative
central charge is a sixteenth root of unity, and if it is `1` that centralizer has a boson
whose double braiding with the fermion is `-𝟙`.

* `TensorCat.canonicalAlgebra.centralize_fstFunctor`: the object `T (ι t, 𝟙)` centralizes the
  canonical algebra when `t` is transparent.
* `TensorCat.canonicalAlgebra.exists_isMinimalExtension`: the minimal extension of super vector
  spaces, with any lift `G` of the free module on `T (ι ψ, 𝟙)` to the centralizer as the image
  of the fermion.
* `TensorCat.canonicalAlgebra.centralCharge_pow_sixteen`,
  `TensorCat.canonicalAlgebra.exists_boson_of_centralCharge_eq_one`,
  `TensorCat.canonicalAlgebra.exists_fermion_boson_of_centralCharge_eq_one`: the central charge
  of `P` and the boson.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

namespace canonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

omit [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ] [ι.Additive] [ι.Linear ℂ] [Linear ℂ N]
  [Linear ℂ N'] [Linear ℂ P] [Preadditive N] [Preadditive N'] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] in
/-- The object `T (ι t, 𝟙)` centralizes the canonical algebra when `t` is a transparent object
of `B`. -/
theorem centralize_fstFunctor (hb : IsProdBraided T) {t : B} (ht : mugerCenter B t) :
    Centralize ((fstFunctor T).obj ((RevBraided.toRev ι).obj t)) (canonicalAlgebra ι ι' T) := by
  refine (Centralize.of_sum_comp_eq_id
    (fun c => CanonicalAlgebra.prj (CanonicalAlgebra.pairFunctor ι ι' T)
      (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ) c)
    (fun c => CanonicalAlgebra.inj (CanonicalAlgebra.pairFunctor ι ι' T)
      (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ) c)
    (CanonicalAlgebra.prj_inj_total _ _ _) fun c => ?_).symm
  exact (hb.centralize_obj_obj
    ((RevBraided.centralize_iff _ _).2 (Centralize.map ι ((mugerCenter_iff B).1 ht _)))
    (centralize_unit_left _)).symm

variable [MonoidalLinear ℂ P] [RigidCategory P] [Fact (IsDeligneProduct ℂ T)]
  [Fact (IsProdBraided T)]

/-- **The centralizer of the canonical algebra is a minimal extension of super vector
spaces.**  Let `ι : B ⥤ N` and `ι' : B ⥤ N'` be minimal extensions of a braided fusion category
`B` whose transparent simple objects are the unit object and `ψ`, with `ψ ⊗ ψ ≅ 𝟙` and the
braiding of `ψ` with itself `-𝟙`, and let `T` exhibit `P` as the Deligne product of `N` with
the reverse braiding and `N'`, with trivial Müger centre.
Let the canonical algebra `L` be condensable, the free `L`-modules on
`T (ι b, 𝟙)` and on `T (𝟙, ι' b)` be isomorphic, and `b ↦` the free module on `T (ι b, 𝟙)` be a
full functor.  Then for every object `G` of the Drinfeld centre of the category of `L`-modules
that centralizes the image of `P` and lies over the free module on `T (ι ψ, 𝟙)`, there is a
braided functor from the category of super vector spaces to the centralizer of the image of
`P` that is a minimal extension and sends the fermion to an object isomorphic to `G`. -/
theorem exists_isMinimalExtension [IsFusion ℂ P]
    (hM : HasTrivialMugerCenter P) (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hL : IsCondensable ℂ (canonicalAlgebra ι ι' T))
    (hfull : (RevBraided.toRev ι ⋙ fstFunctor T ⋙
      ProjMod.free (canonicalAlgebra ι ι' T)).Full)
    (κ : ∀ b : B, (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj b)) ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj ((sndFunctor T).obj (ι'.obj b)))
    {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hβψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    {G : DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T))}
    (hG : centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage G)
    (u : (DrinfeldCenter.forget (ProjMod (canonicalAlgebra ι ι' T))).obj G ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj ψ))) :
    ∃ (j : SVec.1 ⥤
        (centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage).FullSubcategory)
      (_ : j.Braided), IsMinimalExtension j ∧ Nonempty ((j.obj SVec.fermion).obj ≅ G) := by
  have hT : IsDeligneProduct ℂ T := Fact.out
  have hb : IsProdBraided T := Fact.out
  have hN : IsFusion ℂ N := hι.isFusion
  have hN' : IsFusion ℂ N' := hι'.isFusion
  have := hι.faithful
  have := ProjMod.central_full hM hL.2.2
  have := ProjMod.central_faithful_of_finrank_eq_one hL.2.2
  have := hT.additive_fstFunctor
  have h1N' : 𝟙 (𝟙_ N' ⊗ 𝟙_ N') ≠ 0 := by
    have : Simple (𝟙_ N') := IsFusion.simple_unit ℂ N'
    intro h0
    apply id_nonzero (𝟙_ N')
    rw [← (λ_ (𝟙_ N')).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ N')).hom, h0, zero_comp,
      comp_zero]
  -- the braiding of `T (ι ψ, 𝟙)` with itself
  have hβι : (β_ (ι.obj ψ) (ι.obj ψ)).hom = -𝟙 (ι.obj ψ ⊗ ι.obj ψ) := by
    have h1 := Functor.LaxBraided.braided (F := ι) ψ ψ
    rw [hβψ, Functor.map_neg, ι.map_id, Preadditive.comp_neg, Category.comp_id] at h1
    rw [← cancel_mono (Functor.LaxMonoidal.μ ι ψ ψ), ← h1, Preadditive.neg_comp,
      Category.id_comp]
  have hβr : (β_ ((RevBraided.toRev ι).obj ψ) ((RevBraided.toRev ι).obj ψ)).hom =
      -𝟙 ((RevBraided.toRev ι).obj ψ ⊗ (RevBraided.toRev ι).obj ψ) := by
    change (β_ (ι.obj ψ) (ι.obj ψ)).inv = -𝟙 (ι.obj ψ ⊗ ι.obj ψ)
    refine Iso.inv_ext ?_
    rw [hβι, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp]
  obtain ⟨-, hKF, hKM⟩ := ProjMod.factorization_central ℂ hM hL
  refine DrinfeldCenter.exists_isMinimalExtension_centralizer_essImage
    (ProjMod.central (canonicalAlgebra ι ι' T)) (RevBraided.toRev ι ⋙ fstFunctor T)
    (ι' ⋙ sndFunctor T) hKM ProjMod.exists_retract_forget_central
    hfull eψ (hb.braiding_map_unit_eq_neg hT hβr) hψ κ ?_ ?_ ?_ hG u
  · intro c b
    exact hb.centralize_obj_obj (centralize_unit_right _) (centralize_unit_left _)
  · intro c b h
    exact Centralize.of_map ι ((RevBraided.centralize_iff _ _).1
      (hb.centralize_left hT h1N' (centralize_unit_left _) h))
  · intro S hS h1 h2
    obtain ⟨x, y, -, -, hcx, hcy, ⟨e⟩⟩ := hb.exists_iso_obj_of_simple_of_centralize hT hS h1 h2
    have hx := hι.essImage_of_centralize hψ ((RevBraided.centralize_iff _ _).1 hcx)
    have hy := hι'.essImage_of_centralize hψ hcy
    obtain ⟨t⟩ := nonempty_obj_iso_tensor_obj_unit T ((RevBraided.toRev ι).obj hx.witness)
      (ι'.obj hy.witness)
    exact ⟨hx.witness, hy.witness,
      ⟨e ≪≫ T.mapIso (Iso.prod hx.getIso.symm hy.getIso.symm) ≪≫ t⟩⟩

/-- **The central charge of the product of two minimal extensions.**  Under the hypotheses of
`TensorCat.canonicalAlgebra.exists_isMinimalExtension`, with `ψ` transparent, the
multiplicative central charge of `P` for the positive ribbon structure is a sixteenth root of
unity. -/
theorem centralCharge_pow_sixteen {θ : 𝟭 P ≅ 𝟭 P} (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hM : HasTrivialMugerCenter P) (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hL : IsCondensable ℂ (canonicalAlgebra ι ι' T))
    (hθL : θ.hom.app (canonicalAlgebra ι ι' T) = 𝟙 (canonicalAlgebra ι ι' T))
    (hfull : (RevBraided.toRev ι ⋙ fstFunctor T ⋙
      ProjMod.free (canonicalAlgebra ι ι' T)).Full)
    (κ : ∀ b : B, (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj b)) ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj ((sndFunctor T).obj (ι'.obj b)))
    {ψ : B} (hψm : mugerCenter B ψ) (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hβψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ)) :
    centralCharge (RingHom.id ℂ) θ ^ 16 = 1 := by
  have hc : ∀ d : Discrete PUnit.{1}, Centralize
      ((Functor.fromPUnit ((fstFunctor T).obj ((RevBraided.toRev ι).obj ψ))).obj d)
      (canonicalAlgebra ι ι' T) := fun _ => centralize_fstFunctor ι ι' T Fact.out hψm
  have hP : IsFusion ℂ P := hθ.1.1
  obtain ⟨j, hj, hmin, -⟩ := exists_isMinimalExtension ι ι' T hM hι hι' hL hfull κ eψ hβψ
    hψ (ProjMod.centralizer_essImage_centralRev _ hc ⟨PUnit.unit⟩) (Iso.refl _)
  let _ := ProjMod.pivotal hθ.1.2.1 hθL
  have := ProjMod.central_full hM hL.2.2
  have := ProjMod.central_faithful_of_finrank_eq_one hL.2.2
  exact DrinfeldCenter.centralCharge_pow_sixteen_of_isMinimalExtension
    (ProjMod.central (canonicalAlgebra ι ι' T)) (ProjMod.isPositiveSpherical_toReal hθ hL hθL)
    (hθ.isModular hM) (ProjMod.preservesTwist_central hθ hM hL hθL) hmin

/-- **The boson of the centralizer of the canonical algebra.**  Under the hypotheses of
`TensorCat.canonicalAlgebra.exists_isMinimalExtension`, if the multiplicative central charge
of `P` is `1`, the Drinfeld centre of the category of modules over the canonical algebra has
an object `e` that centralizes the image of `P`, with `e ⊗ e ≅ 𝟙`, whose braiding with itself
is the identity and whose double braiding with `G` is `-𝟙`. -/
theorem exists_boson_of_centralCharge_eq_one {θ : 𝟭 P ≅ 𝟭 P}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter P)
    (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hL : IsCondensable ℂ (canonicalAlgebra ι ι' T))
    (hθL : θ.hom.app (canonicalAlgebra ι ι' T) = 𝟙 (canonicalAlgebra ι ι' T))
    (hfull : (RevBraided.toRev ι ⋙ fstFunctor T ⋙
      ProjMod.free (canonicalAlgebra ι ι' T)).Full)
    (κ : ∀ b : B, (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj b)) ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj ((sndFunctor T).obj (ι'.obj b)))
    {ψ : B} (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hβψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    {G : DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T))}
    (hG : centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage G)
    (u : (DrinfeldCenter.forget (ProjMod (canonicalAlgebra ι ι' T))).obj G ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj ψ)))
    (h1 : centralCharge (RingHom.id ℂ) θ = 1) :
    ∃ e : DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T)),
      centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage e ∧
        Nonempty (e ⊗ e ≅ 𝟙_ (DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T)))) ∧
        (β_ e e).hom = 𝟙 (e ⊗ e) ∧ (β_ G e).hom ≫ (β_ e G).hom = -𝟙 (G ⊗ e) := by
  have hP : IsFusion ℂ P := hθ.1.1
  obtain ⟨j, hj, hmin, ⟨i⟩⟩ := exists_isMinimalExtension ι ι' T hM hι hι' hL hfull κ eψ
    hβψ hψ hG u
  let _ := ProjMod.pivotal hθ.1.2.1 hθL
  have := ProjMod.central_full hM hL.2.2
  have := ProjMod.central_faithful_of_finrank_eq_one hL.2.2
  exact DrinfeldCenter.exists_boson_of_centralCharge_eq_one
    (ProjMod.central (canonicalAlgebra ι ι' T)) (ProjMod.isPositiveSpherical_toReal hθ hL hθL)
    (hθ.isModular hM) (ProjMod.preservesTwist_central hθ hM hL hθL) hmin i h1

/-- **The fermion and the boson of the centralizer of the canonical algebra.**  Under the
hypotheses of `TensorCat.canonicalAlgebra.exists_isMinimalExtension`, with `ψ` transparent, if
the multiplicative central charge of `P` is `1`, the Drinfeld centre of the category of modules
over the canonical algebra has objects `G` and `e` that centralize the image of `P`, with `G`
over the free module on `T (ι ψ, 𝟙)`, with `e ⊗ e ≅ 𝟙`, the braiding of `e` with itself the
identity and the double braiding of `G` and `e` equal to `-𝟙`. -/
theorem exists_fermion_boson_of_centralCharge_eq_one {θ : 𝟭 P ≅ 𝟭 P}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter P)
    (hι : IsMinimalExtension ι) (hι' : IsMinimalExtension ι')
    (hL : IsCondensable ℂ (canonicalAlgebra ι ι' T))
    (hθL : θ.hom.app (canonicalAlgebra ι ι' T) = 𝟙 (canonicalAlgebra ι ι' T))
    (hfull : (RevBraided.toRev ι ⋙ fstFunctor T ⋙
      ProjMod.free (canonicalAlgebra ι ι' T)).Full)
    (κ : ∀ b : B, (ProjMod.free (canonicalAlgebra ι ι' T)).obj
        ((fstFunctor T).obj ((RevBraided.toRev ι).obj b)) ≅
      (ProjMod.free (canonicalAlgebra ι ι' T)).obj ((sndFunctor T).obj (ι'.obj b)))
    {ψ : B} (hψm : mugerCenter B ψ) (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (hβψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    (h1 : centralCharge (RingHom.id ℂ) θ = 1) :
    ∃ G e : DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T)),
      centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage G ∧
        Nonempty ((DrinfeldCenter.forget (ProjMod (canonicalAlgebra ι ι' T))).obj G ≅
          (ProjMod.free (canonicalAlgebra ι ι' T)).obj
            ((fstFunctor T).obj ((RevBraided.toRev ι).obj ψ))) ∧
        centralizer (ProjMod.central (canonicalAlgebra ι ι' T)).essImage e ∧
        Nonempty (e ⊗ e ≅ 𝟙_ (DrinfeldCenter (ProjMod (canonicalAlgebra ι ι' T)))) ∧
        (β_ e e).hom = 𝟙 (e ⊗ e) ∧ (β_ G e).hom ≫ (β_ e G).hom = -𝟙 (G ⊗ e) := by
  have hc : ∀ d : Discrete PUnit.{1}, Centralize
      ((Functor.fromPUnit ((fstFunctor T).obj ((RevBraided.toRev ι).obj ψ))).obj d)
      (canonicalAlgebra ι ι' T) := fun _ => centralize_fstFunctor ι ι' T Fact.out hψm
  have hG := ProjMod.centralizer_essImage_centralRev _ hc ⟨PUnit.unit⟩
  obtain ⟨e, he, hε, hβ, hGe⟩ := exists_boson_of_centralCharge_eq_one ι ι' T hθ hM hι hι' hL
    hθL hfull κ eψ hβψ hψ hG (Iso.refl _) h1
  exact ⟨_, e, hG, ⟨Iso.refl _⟩, he, hε, hβ, hGe⟩

end canonicalAlgebra

end TensorCat
