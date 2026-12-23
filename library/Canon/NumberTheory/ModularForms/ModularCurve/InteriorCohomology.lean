import Canon.Lemmas.ComplementaryLemmas.EtalePush.PostComp
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Interior cohomology of a relative curve

Let `s : U → B` be a curve over `B` with a compactification `a : C → B`, `j : U → C`, whose boundary
is finite over `B`. For a torsion étale sheaf `F` on `U`, Deligne's `R¹s̃_! F` is the image of
`R¹s_! F → R¹s_* F`. It is `R¹a_*(j_* F)`: the map `R¹a_*(j_! F) → R¹a_*(j_* F)` is an epimorphism,
because `j_* F / j_! F` lives on the boundary, and `R¹a_*(j_* F) → R¹s_* F` is a monomorphism.

## Main definitions

* `ComplementaryLemmas.CurveCompactification`: a compactification with finite boundary.
* `ComplementaryLemmas.CurveCompactification.cohomology`: the sheaves `R^n a_*(j_* F)`.
* `ComplementaryLemmas.CurveCompactification.Extension`: a finite map between two curves that extends to
  their compactifications. It acts on cohomology by `Extension.pullback` and `Extension.push`.
* `ComplementaryLemmas.CurveCompactification.Extension.restrict`: the base change map of cohomology.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {U V B : Scheme.{u}}

/-- A compactification of `s : U → B` whose boundary is finite over `B`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
structure CurveCompactification (s : U ⟶ B) where
  /-- The compactification `C`. -/
  C : Scheme.{u}
  /-- The structure map of `C`. -/
  a : C ⟶ B
  /-- `C` is proper over `B`. -/
  isProper_a : IsProper a
  /-- The inclusion `j : U → C`. -/
  j : U ⟶ C
  /-- `j` is an open immersion. -/
  isOpenImmersion_j : IsOpenImmersion j
  /-- `j` is a map over `B`. -/
  j_a : j ≫ a = s
  /-- The boundary `C ∖ U`, as a closed subscheme `i : Z → C`, is finite over `B`. -/
  finite_boundary : ∃ (Z : Scheme.{u}) (i : Z ⟶ C), IsClosedImmersion i ∧
    Set.range i = (Set.range j)ᶜ ∧ IsFinite (i ≫ a)

namespace CurveCompactification

variable {s : U ⟶ B} {s' : V ⟶ B} (K : CurveCompactification s) (K' : CurveCompactification s')
  {J : Type*} [Category* J] (n : ℕ) (F : J ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
  (G : J ⥤ Sheaf V.smallEtaleTopology AddCommGrpCat.{u})

/-- The sheaves `R^n a_*(j_* F)` on `B`, for a diagram of étale sheaves `F` on `U`. For `n = 1` and
torsion sheaves `F` this is Deligne's `R¹s̃_! F`.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def cohomology : J ⥤ Sheaf B.smallEtaleTopology AddCommGrpCat.{u} :=
  (F ⋙ etalePush K.j) ⋙ K.a.etaleHigherDirectImage n

/-- An extension of `q : V → U` to a finite map between compactifications.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
structure Extension (q : V ⟶ U) where
  /-- The extension of `q`. -/
  r : K'.C ⟶ K.C
  /-- It is finite. -/
  isFinite_r : IsFinite r
  /-- It is a map over `B`. -/
  r_a : r ≫ K.a = K'.a
  /-- It extends `q`. -/
  q_j : q ≫ K.j = K'.j ≫ r

variable {K K' F G} {q : V ⟶ U} (e : K.Extension K' q)

/-- The pull-back of cohomology along `q`, for a map `F → q_* G` on coefficients.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def Extension.pullback (u : F ⟶ G ⋙ etalePush q) : K.cohomology n F ⟶ K'.cohomology n G :=
  have := e.isFinite_r
  higherPullback e.r K.a K'.a e.r_a (extendPullback q K.j K'.j e.r e.q_j u) n

/-- The push-forward of cohomology along `q`, for a map `q_* G → F` on coefficients.
See more: deligne-bourbaki-355, p. 26, formula (4.5).
Catalogue: nt-con-hecke-correspondence-2. -/
def Extension.push (t : G ⋙ etalePush q ⟶ F) : K'.cohomology n G ⟶ K.cohomology n F :=
  have := e.isFinite_r
  higherTrace e.r K.a K'.a e.r_a (extendTrace q K.j K'.j e.r e.q_j t) n

variable {B₀ : Scheme.{u}} {s₀ : V ⟶ B₀} {K₀ : CurveCompactification s₀} {i : B₀ ⟶ B} [IsFinite i]

variable (K₀ i) in
/-- A compactification over `B₀` as a compactification over `B`, for a finite map `i : B₀ → B`.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def over : CurveCompactification (s₀ ≫ i) where
  C := K₀.C
  a := K₀.a ≫ i
  isProper_a := have := K₀.isProper_a; inferInstance
  j := K₀.j
  isOpenImmersion_j := K₀.isOpenImmersion_j
  j_a := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i) K₀.j_a)
  finite_boundary := by
    obtain ⟨Z, z, h₁, h₂, _⟩ := K₀.finite_boundary
    exact ⟨Z, z, h₁, h₂, by rw [← Category.assoc]; infer_instance⟩

/-- The base change map `i^* R^n a_*(j_* F) → R^n a₀_*(j₀_* G)` for a finite map `i : B₀ → B`, a
curve `V` over `B₀` with a map `q : V → U` over `i`, and a map `F → q_* G` on coefficients.
See more: deligne-bourbaki-355, (4.7).
Catalogue: nt-def-mod-p-hecke-operator. -/
def Extension.restrict (e : K.Extension (K₀.over i) q) (u : F ⟶ G ⋙ etalePush q) :
    K.cohomology n F ⋙ i.etaleBaseChange.sheafPullback AddCommGrpCat.{u} _ _ ⟶
      K₀.cohomology n G :=
  (((i.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).whiskerRight J).homEquiv
    (K.cohomology n F) (K₀.cohomology n G)).symm (e.pullback n u ≫
      Functor.whiskerLeft (G ⋙ etalePush K₀.j) (higherDirectImageThenPushIso K₀.a i _ rfl n).inv)

end CurveCompactification

end ComplementaryLemmas
