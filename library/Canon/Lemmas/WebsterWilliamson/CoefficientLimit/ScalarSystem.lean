import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.ScalarMaps
import Canon.Lemmas.WebsterWilliamson.CoefficientLimit.StrictCocone
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Extensions of scalars to the members of a directed system

Let an algebra `B` be the union of a directed system of fields. The idempotent completion of the
extension of scalars of a linear category to `B` is the colimit of the idempotent completions of the
extensions of scalars to these fields.

## Main definitions and results

* `WebsterWilliamson.ScalarExtension.karoubiExtension C`: the idempotent completions of the
  extensions of scalars of `C`, as a functor of the algebra.
* `WebsterWilliamson.ScalarExtension.isBicolimit_karoubiCocone`: the colimit.
-/

open CategoryTheory Idempotents Published2 ComplementaryLemmas.DirectedPseudoColimit
open scoped Pseudofunctor.StrongTrans

noncomputable section

universe w

namespace WebsterWilliamson.ScalarExtension

theorem eqToHom_mk_f {D : Type*} [Category* D] {X : D} {p q : X ⟶ X} {hp : p ≫ p = p}
    {hq : q ≫ q = q} (e : (⟨X, p, hp⟩ : Karoubi D) = ⟨X, q, hq⟩) : (eqToHom e).f = q := by
  obtain rfl : p = q := by simpa using e
  rfl

variable {R : Type} [CommRing R]

/-- The idempotent completions of the extensions of scalars of a linear category. -/
def karoubiExtension (C : Type w) [Category.{w} C] [Preadditive C] [Linear R C] :
    CommAlgCat.{0} R ⥤ Cat.{w, w} where
  obj A := .of (Karoubi (ScalarExtension R A C))
  map φ := ((functorExtension₂ _ _).obj (extend C φ.hom)).toCatHom
  map_id A := by
    change ((functorExtension₂ _ _).obj (extend C (.id R A))).toCatHom = _
    rw [extend_id]
    rfl
  map_comp φ ψ := by
    change ((functorExtension₂ _ _).obj (extend C (ψ.hom.comp φ.hom))).toCatHom = _
    rw [extend_comp]
    rfl

variable {C : Type w} [Category.{w} C] [Preadditive C] [Linear R C] {I : Type w} [Preorder I]
  {A : I ⥤ CommAlgCat.{0} R} {B : CommAlgCat.{0} R} {t : ∀ i, A.obj i ⟶ B}
  (ht : ∀ ⦃i j : I⦄ (f : i ⟶ j), A.map f ≫ t j = t i)

include ht in
theorem extend_map_map {i j : I} (f : i ⟶ j) {X Y : ScalarExtension R (A.obj i) C} (g : X ⟶ Y) :
    (extend C (t j).hom).map ((extend C (A.map f).hom).map g) = (extend C (t i).hom).map g := by
  rw [← ht f]
  exact (LinearMap.rTensor_comp_apply (X.obj ⟶ Y.obj) (t j).hom.toLinearMap
    (A.map f).hom.toLinearMap g).symm

include ht in
theorem karoubiExtension_map_comp ⦃i j : I⦄ (f : i ⟶ j) :
    (A ⋙ karoubiExtension C).map f ≫ (karoubiExtension C).map (t j) =
      (karoubiExtension C).map (t i) ≫ 𝟙 _ := by
  rw [Category.comp_id, ← ht f]
  exact ((karoubiExtension C).map_comp _ _).symm

variable (C A t) in
/-- The cocone of the extensions of scalars to the union of a system of algebras. -/
def karoubiCocone : (A ⋙ karoubiExtension C).toPseudofunctor' ⟶
    Bicolimit.constant (LocallyDiscrete I) ((karoubiExtension C).obj B) :=
  strictCocone _ (fun i ↦ (karoubiExtension C).map (t i)) (karoubiExtension_map_comp ht)

theorem legIso_karoubiCocone_hom_app_f {i j : I} (h : i ≤ j)
    (x : Karoubi (ScalarExtension R (A.obj i) C)) :
    ((legIso (karoubiCocone C A t ht) h).hom.app x).f = (extend C (t i).hom).map x.p := by
  let P : Karoubi (ScalarExtension R B C) := ((functorExtension₂ _ _).obj (extend C (t j).hom)).obj
    (((functorExtension₂ _ _).obj (extend C (A.map (homOfLE h)).hom)).obj x)
  let Q : Karoubi (ScalarExtension R B C) :=
    ((functorExtension₂ _ _).obj (extend C (t i).hom)).obj x
  have e : P = Q := congr(($(karoubiExtension_map_comp (C := C) ht (homOfLE h))).toFunctor.obj x)
  exact (congrArg Karoubi.Hom.f (legIso_strictCocone_hom_app (A ⋙ karoubiExtension C)
    (fun i ↦ (karoubiExtension C).map (t i)) (karoubiExtension_map_comp ht) h x)).trans
      (eqToHom_mk_f e)

variable [IsDirected I (· ≤ ·)] (h : ∀ b : B, ∃ i a, t i a = b)

include ht h in
/-- Every map with coefficients in the union comes from a member of the system. -/
theorem exists_extend_map_eq (i : I) {X Y : C} (f : (of R B C).obj X ⟶ (of R B C).obj Y) :
    ∃ (j : I) (_ : i ≤ j) (g : (of R (A.obj j) C).obj X ⟶ (of R (A.obj j) C).obj Y),
      (extend C (t j).hom).map g = f := by
  induction f using hom_induction with
  | homMk b f =>
    obtain ⟨i', a, rfl⟩ := h b
    obtain ⟨j, hi, hi'⟩ := directed_of (· ≤ ·) i i'
    exact ⟨j, hi, homMk (A.map (homOfLE hi') a) f,
      congrArg (homMk · f) congr($(ht (homOfLE hi')) a)⟩
  | add f f' hf hf' =>
    obtain ⟨j, hj, g, hg⟩ := hf
    obtain ⟨j', -, g', hg'⟩ := hf'
    obtain ⟨l, hl, hl'⟩ := directed_of (· ≤ ·) j j'
    let e (j : I) (hj : j ≤ l) (g : (of R (A.obj j) C).obj X ⟶ (of R (A.obj j) C).obj Y) :
        (of R (A.obj l) C).obj X ⟶ (of R (A.obj l) C).obj Y :=
      (extend C (A.map (homOfLE hj)).hom).map g
    have he (j : I) (hj : j ≤ l) (g) :
        (extend C (t l).hom).map (e j hj g) = (extend C (t j).hom).map g := extend_map_map ht _ g
    refine ⟨l, hj.trans hl, e j hl g + e j' hl' g', ?_⟩
    rw [← hg, ← hg', ← he j hl, ← he j' hl']
    exact map_add _ _ _

include h in
/-- The extension of scalars to the union of a directed system of fields is a colimit. -/
theorem isBicolimit_karoubiCocone [Nonempty I] [∀ i, (extend C (t i).hom).Faithful] :
    Bicolimit.IsBicolimit (karoubiCocone C A t ht) := by
  refine (isBicolimit_iff _).2 ⟨fun z ↦ ?_, fun i x y g g' e ↦ ⟨i, le_rfl, ?_⟩, fun i x y ψ ↦ ?_⟩
  · obtain ⟨X, p, hp⟩ := z
    obtain ⟨i, _, p, rfl⟩ := exists_extend_map_eq ht h (Classical.arbitrary I)
      (X := X.obj) (Y := X.obj) p
    exact ⟨i, ⟨(of R (A.obj i) C).obj X.obj, p, (extend C (t i).hom).map_injective
      (((extend C (t i).hom).map_comp _ _).trans hp)⟩, ⟨.refl _⟩⟩
  · exact congrArg _ (((functorExtension₂ _ _).obj (extend C (t i).hom)).map_injective e)
  · obtain ⟨j, hj, g, hg⟩ := exists_extend_map_eq ht h i (X := x.X.obj) (Y := y.X.obj) ψ.f
    have h₁ {X : ScalarExtension R (A.obj i) C} (p : X ⟶ X) := extend_map_map ht (homOfLE hj) p
    refine ⟨j, hj, ⟨g, (extend C (t j).hom).map_injective ?_⟩, Karoubi.hom_ext _ _ ?_⟩
    · exact ((extend C (t j).hom).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (h₁ x.p)
        (((extend C (t j).hom).map_comp _ _).trans (congrArg₂ (· ≫ ·) hg (h₁ y.p)))).trans
          (ψ.comm.trans hg.symm))
    · exact (congrArg₂ (· ≫ ·) (legIso_karoubiCocone_hom_app_f ht hj x) rfl).trans
        (((Karoubi.p_comp ψ).trans (Karoubi.comp_p ψ).symm).trans
          (congrArg₂ (· ≫ ·) hg.symm (legIso_karoubiCocone_hom_app_f ht hj y).symm))

end WebsterWilliamson.ScalarExtension
