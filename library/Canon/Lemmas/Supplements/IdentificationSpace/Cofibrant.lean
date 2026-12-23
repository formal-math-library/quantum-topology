import Canon.Lemmas.Supplements.IdentificationSpace.LiftHom
import Canon.Lemmas.Supplements.IdentificationSpace.SquareLift

/-!
# Lifts from cofibrant linear Gray categories

A linear Gray category is cofibrant when its strict functors lift along all strict functors that are
surjective on objects and on 1-morphisms and full and faithful on 2-morphisms.

## Main definitions

* `Supplements.IdentificationSpace.IsCofibrant C`
* `Supplements.IdentificationSpace.IsCovering p`

## Main results

* `Supplements.IdentificationSpace.IsCofibrant.exists_lift`
* `Supplements.IdentificationSpace.IsCofibrant.exists_lift_path`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type}

/-- A linear Gray category is *cofibrant* when lifts of all its objects and 1-morphisms along a
family of strict functors can be chosen so as to respect units, composites and tensor products. -/
def IsCofibrant (C : LinearGrayCat.{w, u} k ι) : Prop :=
  ∀ {T : LinearGrayCat.{w, u} k ι} {K : Type} {T' : K → LinearGrayCat.{w, u} k ι}
    (G : ∀ a, T ⟶ T' a) (Y : ∀ a, C ⟶ T' a),
    (∀ i j (x : C.hom i j), ∃ x', IsOver G Y (idArr x) (idArr x')) →
    (∀ i j (x y : C.hom i j) (x' y' : T.hom i j), IsOver G Y (idArr x) (idArr x') →
      IsOver G Y (idArr y) (idArr y') → ∀ p : x ⟶ y, ∃ q : x' ⟶ y', IsOver G Y (arr p) (arr q)) →
    ∀ a, ∃ P : LinearGrayCat.ValuesOver (G a) (Y a), ∀ {i j : ι} {x y : C.hom i j} (p : x ⟶ y),
      IsOver G Y (arr p) (arr (P.map p))

/-- A strict functor is a *covering* when it is surjective on objects and on the 1-morphisms between
any two objects. -/
structure IsCovering {D D' : LinearGrayCat.{w, u} k ι} (Φ : D' ⟶ D) : Prop where
  exists_obj {i j : ι} (x : D.hom i j) : ∃ x', LinearGrayCat.Functor.obj Φ i j x' = x
  exists_hom {i j : ι} {x y : D'.hom i j}
    (p : LinearGrayCat.Functor.obj Φ i j x ⟶ LinearGrayCat.Functor.obj Φ i j y) :
    ∃ q : x ⟶ y, ((LinearGrayCat.Functor.fn Φ i j).map x y).obj q = p

section TwoFun

variable {B B' : LinearTwoCat.{w, u} k} {f : B → B'} {F : LinearTwoFun B B' f}

/-- An equivalence over a given one, with given ends. -/
theorem exists_path (hF : ∀ x y, (F.map x y).IsEquivalence)
    (hF' : ∀ {x y : B} (p : f x ⟶ f y), ∃ q, (F.map x y).obj q = p) {α β : B} {ξ : Path B'}
    (hα : f α = ξ.src) (hβ : f β = ξ.tgt) :
    ∃ t : Path B, t.src = α ∧ t.tgt = β ∧ mapPath F t = ξ := by
  obtain ⟨ξ₀, ξ₁, m, hm⟩ := ξ
  dsimp only at hα hβ
  subst hα hβ
  obtain ⟨q, rfl⟩ := hF' m
  exact ⟨⟨α, β, q, isEquivalence_of_map hF hm⟩, rfl, rfl, rfl⟩

/-- A square between equivalences over a given one, with given sides. -/
theorem exists_path_hom (hF : ∀ x y, (F.map x y).IsEquivalence) {t t' : Path B}
    {a : t.src ⟶ t'.src} {b : t.tgt ⟶ t'.tgt} {x : mapPath F t ⟶ mapPath F t'}
    (ha : (F.map _ _).obj a = Path.Hom.src x) (hb : (F.map _ _).obj b = Path.Hom.tgt x) :
    ∃ q : t ⟶ t', Path.Hom.src q = a ∧ Path.Hom.tgt q = b ∧ mapPathHom F q = x := by
  obtain ⟨x₀, x₁, x⟩ := x
  dsimp only at ha hb
  subst ha hb
  have := hF t.src t'.tgt
  change (F.map _ _).obj a ≫ (F.map _ _).obj t'.mor ≅ (F.map _ _).obj t.mor ≫ (F.map _ _).obj b at x
  let e : a ≫ t'.mor ≅ t.mor ≫ b := (F.map _ _).preimageIso
    (eqToIso (F.map_comp a t'.mor) ≪≫ x ≪≫ eqToIso (F.map_comp t.mor b).symm)
  have he : mapSquare F e = x := Iso.ext (by simp [mapSquare, e])
  exact ⟨⟨a, b, e⟩, rfl, rfl, congrArg (fun j => (⟨_, _, j⟩ : Path.Hom _ _)) he⟩

end TwoFun

section Path

variable {C D D' : LinearGrayCat.{w, u} k ι}

/-- The ends of an equivalence and its image. -/
inductive End
  /-- The source. -/
  | src
  /-- The target. -/
  | tgt
  /-- The image. -/
  | image

variable (D D') in
/-- The values of ends and images. -/
abbrev endCat : End → LinearGrayCat.{w, u} k ι
  | .src | .tgt => D'
  | .image => path D

/-- The ends of equivalences and their images. -/
def ends (Φ : D' ⟶ D) : ∀ s, path D' ⟶ endCat D D' s
  | .src => pathSource D'
  | .tgt => pathTarget D'
  | .image => pathMap Φ

/-- Two ends and an image. -/
def endsOf (a b : C ⟶ D') (x : C ⟶ path D) : ∀ s, C ⟶ endCat D D' s
  | .src => a
  | .tgt => b
  | .image => x

variable {Φ : D' ⟶ D} (hΦ : IsCovering Φ)
  (hΦ' : ∀ i j (x y : D'.hom i j), ((LinearGrayCat.Functor.fn Φ i j).map x y).IsEquivalence)
  {a b : C ⟶ D'} {x : C ⟶ path D} (ha : a ≫ Φ = x ≫ (pathSource D : path D ⟶ D))
  (hb : b ≫ Φ = x ≫ (pathTarget D : path D ⟶ D)) {i j : ι}

include hΦ hΦ' ha hb in
theorem exists_end_obj (y : C.hom i j) :
    ∃ y', IsOver (ends Φ) (endsOf a b x) (idArr y) (idArr y') := by
  have e {E : LinearGrayCat.{w, u} k ι} {V V' : C ⟶ E} (h : V = V') :
      LinearGrayCat.Functor.obj V i j y = LinearGrayCat.Functor.obj V' i j y := by rw [h]
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_path (hΦ' i j) hΦ.exists_hom (e ha) (e hb)
  refine ⟨t, fun s => (mapArr_id (LinearGrayCat.Functor.fn (ends Φ s) i j) t).trans
    (Eq.trans (congrArg idArr ?_)
      (mapArr_id (LinearGrayCat.Functor.fn (endsOf a b x s) i j) y).symm)⟩
  cases s
  exacts [h₁, h₂, h₃]

include hΦ' ha hb in
theorem exists_end_hom {y z : C.hom i j} {y' z' : (path D').hom i j}
    (h : IsOver (ends Φ) (endsOf a b x) (idArr y) (idArr y'))
    (h' : IsOver (ends Φ) (endsOf a b x) (idArr z) (idArr z')) (p : y ⟶ z) :
    ∃ q : y' ⟶ z', IsOver (ends Φ) (endsOf a b x) (arr p) (arr q) := by
  have e {E : LinearGrayCat.{w, u} k ι} {V V' : C ⟶ E} (h : V = V') :
      mapArr (LinearGrayCat.Functor.fn V i j) (arr p) =
        mapArr (LinearGrayCat.Functor.fn V' i j) (arr p) := by rw [h]
  let v (s : End) := castArr (((LinearGrayCat.Functor.fn (endsOf a b x s) i j).map y z).obj p)
    (h.obj_eq s).symm (h'.obj_eq s).symm
  have hv (s : End) : arr (v s) = mapArr (LinearGrayCat.Functor.fn (endsOf a b x s) i j) (arr p) :=
    arr_castArr _ _ _
  obtain ⟨q, h₁, h₂, h₃⟩ := exists_path_hom (hΦ' i j) (t := y') (t' := z') (a := v .src)
    (b := v .tgt) (x := v .image)
    (eq_of_arr ((congrArg (mapArr (LinearGrayCat.Functor.fn Φ i j)) (hv .src)).trans
      ((e ha).trans (congrArg (mapArr (source _)) (hv .image)).symm)))
    (eq_of_arr ((congrArg (mapArr (LinearGrayCat.Functor.fn Φ i j)) (hv .tgt)).trans
      ((e hb).trans (congrArg (mapArr (target _)) (hv .image)).symm)))
  refine ⟨q, fun s => Eq.trans ?_ (hv s)⟩
  cases s
  exacts [congrArg arr h₁, congrArg arr h₂, congrArg arr h₃]

include hΦ hΦ' ha hb in
/-- A strict functor from a cofibrant linear Gray category to equivalences lifts along coverings,
with given ends. -/
theorem IsCofibrant.exists_path_functor (hC : IsCofibrant C) : ∃ V : C ⟶ path D',
    V ≫ (pathSource D' : path D' ⟶ D') = a ∧ V ≫ (pathTarget D' : path D' ⟶ D') = b ∧
      V ≫ (pathMap Φ : path D' ⟶ path D) = x := by
  obtain ⟨P, hP⟩ := hC (ends Φ) (endsOf a b x) (fun _ _ => exists_end_obj hΦ hΦ' ha hb)
    (fun _ _ _ _ _ _ h h' => exists_end_hom hΦ' ha hb h h') .src
  have hs {E : LinearGrayCat.{w, u} k ι} (i j : ι) (x y : (path E).hom i j) :
      ((LinearGrayCat.Functor.fn (pathSource E) i j).map x y).IsEquivalence :=
    (isEquivalence_source _).1 x y
  have (i j : ι) (x y : (path D').hom i j) :
      ((LinearGrayCat.Functor.fn (ends Φ .src) i j).map x y).IsEquivalence := hs i j x y
  let V : C ⟶ path D' := P.lift
  have h₁ : V ≫ (pathSource D' : path D' ⟶ D') = a := P.lift_comp
  have h₃ : V ≫ (pathMap Φ : path D' ⟶ path D) = x :=
    functor_ext_of_comp (G := (pathSource D : path D ⟶ D)) hs (fun i j p => hP p.hom .image)
      ((congrArg (· ≫ Φ) h₁).trans ha)
  exact ⟨V, h₁, functor_ext_of_comp (G := Φ) hΦ' (fun i j p => hP p.hom .tgt)
    ((congrArg (· ≫ (pathTarget D : path D ⟶ D)) h₃).trans hb.symm), h₃⟩

end Path

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Z Z' : StrictIdentified.{w, u} (k := k) π}

/-- Equivalences from a cofibrant multifusion 2-category lift along coverings. -/
theorem IsCofibrant.exists_lift (hX : IsCofibrant X.toCentralCat.toGrayCat) {p : Z' ⟶ Z}
    (hp : IsCovering p.toHom.functor) (x : X ⟶ Z) : ∃ y : X ⟶ Z', y ≫ p = x := by
  have hp' := fun i j => (isEquivalence_fn p i j).1
  have ho (i j : Fin 1) (y : X.toCentralCat.toGrayCat.hom i j) : ∃ y', IsOver (K := Unit)
      (fun _ => p.toHom.functor) (fun _ => x.toHom.functor) (idArr y) (idArr y') := by
    obtain ⟨y', hy⟩ := hp.exists_obj (LinearGrayCat.Functor.obj x.toHom.functor i j y)
    exact ⟨y', fun _ => (mapArr_id _ _).trans ((congrArg idArr hy).trans (mapArr_id _ _).symm)⟩
  obtain ⟨P, -⟩ := hX _ _ ho (fun i j y z y' z' hy hz q => by
    obtain ⟨q', hq⟩ := hp.exists_hom (castArr (((LinearGrayCat.Functor.fn x.toHom.functor i j).map
      y z).obj q) (hy.obj_eq ()).symm (hz.obj_eq ()).symm)
    exact ⟨q', fun _ => (congrArg arr hq).trans (arr_castArr _ _ _)⟩) ()
  obtain ⟨y, -, hy⟩ := exists_lift_hom p x P.lift P.lift_comp.symm
  exact ⟨y, hy⟩

/-- Equivalences from a cofibrant multifusion 2-category to a path object lift along coverings, with
given ends. -/
theorem IsCofibrant.exists_lift_path (hX : IsCofibrant X.toCentralCat.toGrayCat) {p : Z' ⟶ Z}
    (hp : IsCovering p.toHom.functor) (x : X ⟶ pathObject Z) (a b : X ⟶ Z')
    (ha : a ≫ p = x ≫ pathObjectSource Z) (hb : b ≫ p = x ≫ pathObjectTarget Z) :
    ∃ y : X ⟶ pathObject Z', y ≫ pathObjectSource Z' = a ∧ y ≫ pathObjectTarget Z' = b ∧
      y ≫ pathObjectMap p = x := by
  have e {Z : StrictIdentified.{w, u} (k := k) π} {g g' : X ⟶ Z} (h : g = g') :
      g.toHom.functor = g'.toHom.functor := by rw [h]
  obtain ⟨V, h₁, h₂, h₃⟩ := hX.exists_path_functor hp (fun i j => (isEquivalence_fn p i j).1) (e ha)
    (e hb)
  obtain ⟨y, rfl, hy⟩ := exists_lift_hom (pathObjectSource Z') a V h₁.symm
  have hyx : y ≫ pathObjectMap p = x := hom_ext (pathObjectSource Z) h₃ (by
    rw [Category.assoc, pathObjectMap_source, ← Category.assoc, hy, ha])
  refine ⟨y, hy, hom_ext p h₂ ?_, hyx⟩
  rw [Category.assoc, ← pathObjectMap_target, ← Category.assoc, hyx, hb]

end Supplements.IdentificationSpace
