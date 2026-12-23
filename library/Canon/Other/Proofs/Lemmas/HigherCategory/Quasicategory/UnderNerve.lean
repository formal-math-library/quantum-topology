import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveFunctor
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Base change along the nerve of a coslice category

The base change of the nerve of a functor `s : C ⥤ L` along `nerve (Under l) ⟶ nerve L` is the nerve
of the category of structured arrows from `l` to `s`. For a simplex of `nerve L` this category
deforms into the part over a horn of positive index, so that base change along
`nerve (Under l) ⟶ nerve L` carries right anodyne maps to right anodyne maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace SSet.underNerve

variable {C L : Type} [SmallCategory C] [SmallCategory L] (s : C ⥤ L) (l : L)

/-- The object of the coslice category given by a structured arrow. -/
def toUnder : StructuredArrow l s ⥤ Under l where
  obj X := Under.mk X.hom
  map f := Under.homMk (s.map f.right) (StructuredArrow.w f)

/-- A chain of structured arrows is known by its chain in `C` and its chain under `l`. -/
theorem pair_injective {J : Type} [Category J] {F F' : J ⥤ StructuredArrow l s}
    (h₁ : F ⋙ StructuredArrow.proj l s = F' ⋙ StructuredArrow.proj l s)
    (h₂ : F ⋙ toUnder s l = F' ⋙ toUnder s l) : F = F' := by
  refine CategoryTheory.Functor.ext (fun j ↦ ?_) fun j k a ↦ ?_
  · have e₁ : (F.obj j).right = (F'.obj j).right := Functor.congr_obj h₁ j
    have e₂ : Under.mk (F.obj j).hom = Under.mk (F'.obj j).hom := Functor.congr_obj h₂ j
    revert e₁ e₂
    generalize F.obj j = X
    generalize F'.obj j = Y
    obtain ⟨⟨⟨⟩⟩, b, f⟩ := X
    obtain ⟨⟨⟨⟩⟩, c, g⟩ := Y
    rintro (rfl : b = c) e₂
    have : f = g := by
      injection e₂ with _ _ h₃
    subst this
    rfl
  · apply StructuredArrow.ext
    have := Functor.congr_hom h₁ a
    simpa using! this

/-- Chains in `C` and under `l` over the same chain of `L` come from structured arrows. -/
theorem exists_pair {J : Type} [Category J] (x : J ⥤ C) (w : J ⥤ Under l)
    (h : x ⋙ s = w ⋙ Under.forget l) :
    ∃ F : J ⥤ StructuredArrow l s, F ⋙ StructuredArrow.proj l s = x ∧ F ⋙ toUnder s l = w := by
  have key : ∀ {a b : L} (f : l ⟶ a) (e : a = b), Under.mk (f ≫ eqToHom e) = Under.mk f := by
    rintro a _ f rfl
    simp
  have hw : ∀ {j k : J} (a : j ⟶ k), (w.obj j).hom ≫ (w.map a).right = (w.obj k).hom :=
    fun a ↦ Under.w (w.map a)
  have he : ∀ j : J, s.obj (x.obj j) = (w.obj j).right := Functor.congr_obj h
  have hm : ∀ {j k : J} (a : j ⟶ k),
      s.map (x.map a) = eqToHom (he j) ≫ (w.map a).right ≫ eqToHom (he k).symm :=
    fun a ↦ Functor.congr_hom h a
  let F : J ⥤ StructuredArrow l s :=
    { obj := fun j ↦ StructuredArrow.mk ((w.obj j).hom ≫ eqToHom (he j).symm)
      map := fun {j k} a ↦ StructuredArrow.homMk (x.map a) (by
        simp only [StructuredArrow.mk_hom_eq_self, hm a]
        rw [← hw a]
        simp) }
  refine ⟨F, rfl, CategoryTheory.Functor.ext (fun j ↦ (key _ _).trans ?_) fun j k a ↦ ?_⟩
  · exact (StructuredArrow.eq_mk (w.obj j)).symm
  · apply Under.UnderMorphism.ext
    change s.map (x.map a) = _
    have hr : ∀ {X Y : Under l} (p : X = Y),
        (eqToHom p).right = eqToHom (congrArg (·.right) p) := by
      rintro X _ rfl
      rfl
    simp [hm a, toUnder, F]
    erw [hr]

variable {s l}

variable {B : SSet.{0}} (e : nerve C ≅ B) (π : B ⟶ nerve L) (he : e.hom ≫ π = nerveMap s)

include he

/-- The structured arrows, as simplices of `B` and chains under `l` with the same image. -/
theorem bijective_pair (m : SimplexCategoryᵒᵖ) :
    (∀ x : (nerve (StructuredArrow l s)).obj m,
      π.app m ((nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x) =
        (nerveMap (Under.forget l)).app m ((nerveMap (toUnder s l)).app m x)) ∧
    (Function.Injective fun x : (nerve (StructuredArrow l s)).obj m ↦
      ((nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x,
        (nerveMap (toUnder s l)).app m x)) ∧
    ∀ (b : B.obj m) (w : (nerve (Under l)).obj m),
      π.app m b = (nerveMap (Under.forget l)).app m w →
      ∃ x : (nerve (StructuredArrow l s)).obj m,
        (nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x = b ∧
          (nerveMap (toUnder s l)).app m x = w := by
  refine ⟨fun x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app he m) _, fun x y hxy ↦ ?_,
    fun b w hbw ↦ ?_⟩
  · exact pair_injective s l (((isIso_iff_bijective (e.hom.app m)).1 inferInstance).1
      (congrArg Prod.fst hxy)) (congrArg Prod.snd hxy)
  · obtain ⟨c, rfl⟩ := ((isIso_iff_bijective (e.hom.app m)).1 inferInstance).2 b
    obtain ⟨F, hF, hF'⟩ := exists_pair s l c w
      ((ConcreteCategory.congr_hom (NatTrans.congr_app he m) c).symm.trans hbw)
    exact ⟨F, congrArg (e.hom.app m) hF, hF'⟩

/-- The map from structured arrows to the base change. -/
noncomputable def toComplex : nerve (StructuredArrow l s) ⟶
    (baseChange.complex (nerveMap (Under.forget l)) π : SSet.{0}) :=
  Subcomplex.lift (lift (nerveMap (StructuredArrow.proj l s) ≫ e.hom) (nerveMap (toUnder s l)))
    (by rintro m - ⟨x, rfl⟩; exact (bijective_pair e π he m).1 x)

/-- The base change is the nerve of the structured arrows. -/
theorem isIso_toComplex : IsIso (toComplex (l := l) e π he) := by
  have : ∀ m, IsIso ((toComplex (l := l) e π he).app m) := fun m ↦ by
    obtain ⟨-, hinj, hsurj⟩ := bijective_pair (l := l) e π he m
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨⟨b, w⟩, hbw⟩
    obtain ⟨x, hx, hx'⟩ := hsurj b w hbw
    exact ⟨x, Subtype.ext (Prod.ext hx hx')⟩
  exact NatIso.isIso_of_isIso_app _

/-- If `B` is the nerve of `C`, base change along `nerve (Under l) ⟶ nerve L` carries a subcomplex
`A` of `B` to a right anodyne map as soon as the structured arrows over `A` are right anodyne among
all of them. -/
theorem rightAnodyne_map_of_preimage (A : B.Subcomplex)
    (h : rightAnodyne (A.preimage (nerveMap (StructuredArrow.proj l s) ≫ e.hom)).ι) :
    rightAnodyne (baseChange.map (nerveMap (Under.forget l)) (π := A.ι ≫ π) A.ι rfl) := by
  let p : nerve (StructuredArrow l s) ⟶ B := nerveMap (StructuredArrow.proj l s) ≫ e.hom
  let v := nerveMap (toUnder s l)
  let f : (A.preimage p : SSet.{0}) ⟶
      (baseChange.complex (nerveMap (Under.forget l)) (A.ι ≫ π) : SSet.{0}) :=
    { app := fun m ↦ ↾fun x ↦
        ⟨(⟨p.app m x.1, x.2⟩, v.app m x.1), (bijective_pair e π he m).1 x.1⟩
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (Prod.ext (Subtype.ext (NatTrans.naturality_apply p a x.1))
          (NatTrans.naturality_apply v a x.1)) }
  have hf : IsIso f := by
    have : ∀ m, IsIso (f.app m) := fun m ↦ by
      obtain ⟨-, hinj, hsurj⟩ := bijective_pair (l := l) e π he m
      rw [isIso_iff_bijective]
      refine ⟨fun x y hxy ↦ Subtype.ext (hinj ?_), ?_⟩
      · exact Prod.ext (congrArg (fun z ↦ z.1.1.1) hxy) (congrArg (fun z ↦ z.1.2) hxy)
      · rintro ⟨⟨b, w⟩, hbw⟩
        obtain ⟨x, hx, hx'⟩ := hsurj b.1 w hbw
        exact ⟨⟨x, show p.app m x ∈ A.obj m from hx ▸ b.2⟩,
          Subtype.ext (Prod.ext (Subtype.ext hx) hx')⟩
    exact NatIso.isIso_of_isIso_app f
  have := isIso_toComplex (l := l) e π he
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 h
  exact Arrow.isoMk (asIso f) (asIso (toComplex e π he)) rfl

omit he

/-- The monotone map moving the predecessor of `i` to `i`. -/
def push {N : ℕ} (i a : Fin (N + 1)) : Fin (N + 1) :=
  if a.1 + 1 = i.1 then i else a

/-- Pushing moves points upwards. -/
theorem le_push {N : ℕ} (i a : Fin (N + 1)) : a ≤ push i a := by
  unfold push
  split <;> omega

/-- Pushing is monotone. -/
theorem monotone_push {N : ℕ} (i : Fin (N + 1)) : Monotone (push i) := by
  intro a b hab
  unfold push
  split <;> split <;> omega

variable {N : ℕ} (i : Fin (N + 1)) (t : ULift.{0} (Fin (N + 1)) ⥤ L)

/-- Moving structured arrows away from the predecessor of `i`. -/
def pushFunctor : StructuredArrow l t ⥤ StructuredArrow l t where
  obj X := StructuredArrow.mk (X.hom ≫ t.map (homOfLE (le_push i X.right.down) :
    X.right ⟶ ULift.up (push i X.right.down)))
  map {X Y} f := StructuredArrow.homMk (homOfLE (monotone_push i (leOfHom f.right))) (by
    simp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right, Category.assoc,
      ← Functor.map_comp]
    rw [← StructuredArrow.w f, Category.assoc, ← Functor.map_comp]
    rfl)

/-- Structured arrows move towards their push. -/
def pushTrans : 𝟭 (StructuredArrow l t) ⟶ pushFunctor i t where
  app X := StructuredArrow.homMk (homOfLE (le_push i X.right.down)) rfl

/-- The structured arrows over a horn of positive index are right anodyne among all of them. -/
theorem rightAnodyne_horn_preimage {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i)
    (t : ULift.{0} (Fin (n + 2)) ⥤ L) :
    rightAnodyne ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).preimage
      (nerveMap (StructuredArrow.proj l t) ≫ (stdSimplex.isoNerve (n + 1)).inv)).ι := by
  let H := NerveFunctor.cylinderMap (pushTrans (l := l) i t)
  have mem : ∀ (m : SimplexCategoryᵒᵖ) (F : (nerve (StructuredArrow l t)).obj m),
      F ∈ ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).preimage
        (nerveMap (StructuredArrow.proj l t) ≫ (stdSimplex.isoNerve (n + 1)).inv)).obj m ↔
      ∃ j ≠ i, ∀ k, (F.obj k).right.down ≠ j := by
    intro m F
    change Set.range (fun k ↦ (F.obj k).right.down) ∪ {i} ≠ Set.univ ↔ _
    simp [Set.ne_univ_iff_exists_notMem]
  have vert : ∀ (m : SimplexCategoryᵒᵖ) (F : (nerve (StructuredArrow l t)).obj m)
      (e : (Δ[1] : SSet.{0}).obj m) (k : Fin (m.unop.len + 1)),
      ((H.app m (F, e)).obj k).right.down =
        if stdSimplex.asOrderHom e k = 0 then (F.obj k).right.down
        else push i (F.obj k).right.down := by
    intro m F e k
    change (((ComposableArrows.mk₁ (pushTrans i t)).obj (stdSimplex.asOrderHom e k)).obj
      (F.obj k)).right.down = _
    generalize stdSimplex.asOrderHom e k = c
    fin_cases c <;> rfl
  refine rightAnodyne_of_deformation _ H (NerveFunctor.nerveHomotopy (pushTrans i t)).h₀ ?_
  rintro m ⟨F, e⟩ hz
  refine (mem m (H.app m (F, e))).2 ?_
  rcases hz with ⟨-, he⟩ | ⟨hF, -⟩
  · refine ⟨⟨i.1 - 1, by omega⟩, by simp [Fin.ext_iff]; omega, fun k ↦ ?_⟩
    have hk : stdSimplex.asOrderHom e k ≠ 0 := fun hk ↦ he (Set.eq_univ_iff_forall.2 fun c ↦ by
      fin_cases c
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr rfl)
    rw [vert, if_neg hk, push]
    split <;> simp [Fin.ext_iff] <;> omega
  · obtain ⟨j, hji, hj⟩ := (mem m F).1 hF
    refine ⟨j, hji, fun k ↦ ?_⟩
    rw [vert, push]
    split_ifs
    · exact hj k
    · exact hji.symm
    · exact hj k

/-- Base change along `nerve (Under l) ⟶ nerve L` preserves right anodyne maps. -/
theorem rightAnodyne_baseChange_map {B B' : SSet.{0}} {i : B ⟶ B'} (hi : rightAnodyne i)
    {π : B ⟶ nerve L} {π' : B' ⟶ nerve L} (h : i ≫ π' = π) :
    rightAnodyne (baseChange.map (nerveMap (Under.forget l)) i h) := by
  refine SSet.rightAnodyne_baseChange_map (fun n j hj σ ↦ ?_) hi h
  let t := (nerveFunctor.fullyfaithful.preimage (X := Cat.of (ULift.{0} (Fin (n + 2))))
    (Y := Cat.of L) ((stdSimplex.isoNerve (n + 1)).inv ≫ σ)).toFunctor
  have ht : (stdSimplex.isoNerve (n + 1)).inv ≫ σ = nerveMap t :=
    (nerveFunctor.fullyfaithful.map_preimage (X := Cat.of (ULift.{0} (Fin (n + 2))))
      (Y := Cat.of L) _).symm
  exact rightAnodyne_map_of_preimage (stdSimplex.isoNerve (n + 1)).symm σ ht _
    (rightAnodyne_horn_preimage j hj t)

end SSet.underNerve
