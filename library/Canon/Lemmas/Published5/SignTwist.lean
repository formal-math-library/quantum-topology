/-
A central functor over `V ↦ V ⊗ 𝟙` with other half-braidings.
-/
import Canon.Lemmas.Published5.RepCentral
import Canon.Lemmas.Published5.TwistedCentralFunctor
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The functor `V ↦ V ⊗ 𝟙` with other half-braidings

Let the group with two elements act trivially on its rational representations. An equivariant object
is a representation with a second, outer action of the group. Besides the half-braidings that
exchange the vectors of `V` with the equivariant objects, the functor `V ↦ V ⊗ 𝟙` has others: the
part of `V` where `-1` acts as `-1` passes an equivariant object with the inner action of `-1`.

* `Published5.innerTwist`: the central functor with these half-braidings.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

section Act

variable {G : Type w} [CommGroup G] {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- When a commutative group acts trivially, each of its elements acts on the equivariant objects by
morphisms. -/
def actBy (g : G) (Y : Equivariant (GroupAction.trivial G B)) : Y ⟶ Y :=
  ⟨(Y.u g).hom, fun h => by
    have h1 := Y.comm h g
    have h2 := Y.comm g h
    rw [mul_comm] at h2
    exact h1.trans h2.symm⟩

theorem comp_actBy (g : G) {Y Z : Equivariant (GroupAction.trivial G B)} (f : Y ⟶ Z) :
    f ≫ actBy g Z = actBy g Y ≫ f :=
  Equivariant.hom_ext (f.2 g)

theorem actBy_tensor (g : G) (Y Z : Equivariant (GroupAction.trivial G B)) :
    actBy g (Y ⊗ Z) = actBy g Y ⊗ₘ actBy g Z := by
  refine Equivariant.hom_ext ?_
  rw [Equivariant.tensorHom_val]
  exact Category.id_comp _

theorem actBy_actBy {g : G} (hg : g * g = 1) (Y : Equivariant (GroupAction.trivial G B)) :
    actBy g Y ≫ actBy g Y = 𝟙 Y := by
  refine Equivariant.hom_ext ?_
  have h1 (h : G) : (Y.u h).hom ≫ (Y.u h).hom = (Y.u (h * h)).hom :=
    (Y.comm h h).trans (Category.id_comp _)
  have h2 := h1 1
  rw [mul_one] at h2
  exact (h1 g).trans (hg ▸ (cancel_epi (Y.u 1).hom).1 (h2.trans (Category.comp_id _).symm))

/-- The representations of a group in a braided category form a braided category. -/
@[instance_reducible]
def trivialBraided [BraidedCategory B] : BraidedCategory (Equivariant (GroupAction.trivial G B)) :=
  .ofFaithful (Equivariant.forget _) (fun X Y => Equivariant.isoMk (β_ X.obj Y.obj) fun g => by
      change (β_ X.obj Y.obj).hom ≫ 𝟙 _ ≫ ((Y.u g).hom ⊗ₘ (X.u g).hom) =
        (𝟙 _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ≫ (β_ X.obj Y.obj).hom
      rw [Category.id_comp, Category.id_comp]
      exact (BraidedCategory.braiding_naturality (X.u g).hom (Y.u g).hom).symm) fun X Y =>
    (Category.id_comp _).trans (Category.comp_id _).symm

end Act

section Sign

/-- The sign representation of the group with two elements. -/
def rationalSign : Rep.FinDim ℚ ℤˣ :=
  ⟨Rep.of (DistribMulAction.toModuleEnd ℚ ℚ), inferInstanceAs (Module.Finite ℚ ℚ)⟩

theorem rationalSign_neg_one (x : ℚ) : rationalSign.obj.ρ (-1) x = -x := by
  change (-1 : ℤˣ) • x = -x
  simp

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear ℚ B]
  {F : Rep.FinDim ℚ ℤˣ ⥤ Equivariant (GroupAction.trivial ℤˣ B)} [F.Monoidal]
  {e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ B ⟶ (F.obj V).obj)}

/-- The element `-1` acts as `-1` on the multiple of the unit object by the sign representation. -/
theorem actBy_rationalSign (h : Equivariant.IsRepEmbeddingVia F e) :
    actBy (-1) (F.obj rationalSign) = -𝟙 _ :=
  Equivariant.hom_ext ((h.2.1 rationalSign _).1 (LinearMap.ext fun x => by
    have h1 : e rationalSign x ≫ (actBy (-1) (F.obj rationalSign)).1 =
        e rationalSign (rationalSign.obj.ρ (-1) x) :=
      (Category.id_comp _).symm.trans (h.2.2.1 rationalSign (-1) x)
    refine h1.trans ((congrArg (e rationalSign) (rationalSign_neg_one x)).trans ?_)
    change e rationalSign (-x) = e rationalSign x ≫ (-𝟙 _)
    simp))

/-- The unit object is a direct summand of its multiple by the sign representation. -/
theorem exists_retraction_rationalSign (h : Equivariant.IsRepEmbeddingVia F e) :
    ∃ p : (F.obj rationalSign).obj ⟶ 𝟙_ B, e rationalSign (1 : ℚ) ≫ p = 𝟙 (𝟙_ B) := by
  obtain ⟨p, hp⟩ := (h.2.1 rationalSign (𝟙_ B)).2 (LinearMap.toSpanSingleton ℚ (𝟙_ B ⟶ 𝟙_ B) (𝟙 _))
  exact ⟨p, (LinearMap.congr_fun hp (1 : ℚ)).trans (one_smul ℚ _)⟩

end Sign

section Twist

/-- The rational representations of the group with two elements. -/
abbrev SignCat := Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))

/-- The rational representations of the group with two elements, with an outer action of it. -/
abbrev OuterSignCat := Equivariant (GroupAction.trivial ℤˣ SignCat)

/-- The inner action of `-1`. -/
def innerSign (Y : OuterSignCat) : Y ⟶ Y :=
  ⟨actBy (-1) Y.obj, fun g => (comp_actBy (-1) (Y.u g).hom).symm⟩

theorem comp_innerSign {Y Z : OuterSignCat} (f : Y ⟶ Z) : f ≫ innerSign Z = innerSign Y ≫ f :=
  Equivariant.hom_ext (comp_actBy (-1) f.1)

theorem innerSign_tensor (Y Z : OuterSignCat) :
    innerSign (Y ⊗ Z) = innerSign Y ⊗ₘ innerSign Z := by
  refine Equivariant.hom_ext ?_
  rw [Equivariant.tensorHom_val]
  exact actBy_tensor (-1) Y.obj Z.obj

theorem innerSign_innerSign (Y : OuterSignCat) : innerSign Y ≫ innerSign Y = 𝟙 Y :=
  Equivariant.hom_ext (actBy_actBy (by simp) Y.obj)

variable (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ) OuterSignCat)
  {e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ]
    (𝟙_ SignCat ⟶ ((Φ.toFunctor ⋙ Center.forget OuterSignCat).obj V).obj)}
  (h : Equivariant.IsRepEmbeddingVia (Φ.toFunctor ⋙ Center.forget OuterSignCat) e)

include h in
theorem innerSign_eq_id (V : Rep.FinDim ℚ ℤˣ) : innerSign (Φ.toFunctor.obj V).1 = 𝟙 _ :=
  Equivariant.hom_ext ((h.2.1 V _).1 (LinearMap.ext fun x =>
    (comp_actBy (-1) (e V x)).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- The central functor over `V ↦ V ⊗ 𝟙` in which the part of `V` where `-1` acts as `-1` passes an
object with the inner action of `-1`. -/
def innerTwist : CentralFunctor (Rep.FinDim ℚ ℤˣ) OuterSignCat :=
  twistCentralFunctor (κ := actBy (-1)) (θ := innerSign) (comp_actBy (-1)) (actBy_tensor (-1))
    (actBy_actBy (by simp)) rfl comp_innerSign innerSign_tensor innerSign_innerSign Φ
    (innerSign_eq_id Φ h)

theorem isRepEmbeddingVia_innerTwist : Equivariant.IsRepEmbeddingVia
    ((innerTwist Φ h).toFunctor ⋙ Center.forget OuterSignCat) e :=
  isRepEmbeddingVia_twistCentralFunctor (comp_actBy (-1)) (actBy_tensor (-1))
    (actBy_actBy (by simp)) rfl comp_innerSign innerSign_tensor innerSign_innerSign Φ
    (innerSign_eq_id Φ h) h

/-- An object on which the inner action of `-1` is `-1`. -/
theorem exists_innerSign_eq_neg : ∃ (Y : OuterSignCat) (p : 𝟙_ (ModuleCat.{0} ℚ) ⟶ Y.obj.obj)
    (q : Y.obj.obj ⟶ 𝟙_ (ModuleCat.{0} ℚ)), innerSign Y = -𝟙 Y ∧ p ≫ q = 𝟙 _ := by
  have h1 := isRepEmbeddingVia_repCentralFunctor (k := ℚ)
    (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  obtain ⟨q, hq⟩ := exists_retraction_rationalSign h1
  exact ⟨⟨_, fun _ => Iso.refl _, fun _ _ => rfl⟩, _, q,
    Equivariant.hom_ext (actBy_rationalSign h1), hq⟩

theorem id_eq_zero_of_comp_eq_id {B : Type u} [Category.{v} B] [Preadditive B] {X Y : B}
    {f : X ⟶ Y} {r : Y ⟶ X} (h : f ≫ r = 𝟙 X) (hY : 𝟙 Y = 0) : 𝟙 X = 0 := by
  rw [← h, ← Category.id_comp r, hY, zero_comp, comp_zero]

/-- The half-braidings are others. -/
theorem exists_halfBraiding_innerTwist_ne : ∃ Y : OuterSignCat,
    (((innerTwist Φ h).toFunctor.obj rationalSign).2.β Y).hom ≠
      ((Φ.toFunctor.obj rationalSign).2.β Y).hom := by
  obtain ⟨Y, p, q, hY, hpq⟩ := exists_innerSign_eq_neg
  obtain ⟨r, hr⟩ := exists_retraction_rationalSign h
  refine ⟨Y, fun h1 => one_ne_zero (α := ℚ) ?_⟩
  have h2 := h1.symm.trans (halfBraiding_twistCentralFunctor (comp_actBy (-1)) (actBy_tensor (-1))
    (actBy_actBy (by simp)) rfl comp_innerSign innerSign_tensor innerSign_innerSign Φ
    (innerSign_eq_id Φ h) (actBy_rationalSign h) hY)
  have h3 : ((Φ.toFunctor.obj rationalSign).2.β Y).hom = 0 := by
    have h4 : (2 : ℚ) • ((Φ.toFunctor.obj rationalSign).2.β Y).hom = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h2
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have h4 : 𝟙 ((Φ.toFunctor.obj rationalSign).1 ⊗ Y) = 0 := by
    rw [← Iso.hom_inv_id ((Φ.toFunctor.obj rationalSign).2.β Y), h3, zero_comp]
  have h5 : 𝟙 (𝟙_ SignCat ⊗ Y.obj) = 0 :=
    id_eq_zero_of_comp_eq_id (f := e rationalSign (1 : ℚ) ▷ Y.obj) (r := r ▷ Y.obj)
      (by rw [← comp_whiskerRight, hr, id_whiskerRight]) (congrArg Subtype.val h4)
  have h6 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := id_eq_zero_of_comp_eq_id hpq
    (congrArg Subtype.val (id_eq_zero_of_comp_eq_id (λ_ Y.obj).inv_hom_id h5))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h6) (1 : ℚ)

end Twist

end Published5
