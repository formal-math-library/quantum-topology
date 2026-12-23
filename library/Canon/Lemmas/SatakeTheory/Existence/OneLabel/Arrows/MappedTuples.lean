import Canon.Lemmas.LanglandsSpectral.SL.TupleUniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ExistsEvaluation

/-!
# Images of tuples of values

A map of categories of operators takes tuples of the values of the parts of a chain, and the arrows
between them, to tuples of the images and arrows between these, also when the images are values of
the parts of a chain in a larger diagram.

## Main results

* `SatakeTheory.PartValues.IsLevelTuple.exists_iso`: tuples of the same values are isomorphic.
* `SatakeTheory.PartValues.IsLevelTuple.map`, `SatakeTheory.PartValues.IsLevelMap.map`: images.
-/

universe w u v u' v'

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsSpectral

namespace SatakeTheory.PartValues

section

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows J n}
  {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {A : PartValues π P σ} {l l' : Fin (n + 1)}
  {h : l ≤ l'} {T T' : E} {f : T ⟶ T'}
  {p p₀ : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
  {p' p₀' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b)}

/-- An arrow between tuples with equal projections. -/
theorem IsLevelMap.congr (hf : A.IsLevelMap h p p' f) (hp : ∀ b, p b = p₀ b)
    (hp' : ∀ b, p' b = p₀' b) : A.IsLevelMap h p₀ p₀' f :=
  funext hp ▸ funext hp' ▸ hf

/-- An arrow between tuples of equal values. -/
theorem IsLevelMap.comp_eqToHom {A' : PartValues π P σ} (e : A = A')
    (hf : A.IsLevelMap h p p' f) : A'.IsLevelMap h (fun b => p b ≫ eqToHom (by rw [e]))
      (fun b => p' b ≫ eqToHom (by rw [e])) f := by
  subst e
  simpa using hf

/-- An arrow between two tuples of a level keeps the projections. -/
theorem IsLevelMap.comp_proj {p' : ∀ b : Fin (π.obj (σ.obj l)).card,
    T' ⟶ A.functor.obj (position l b)} (hf : A.IsLevelMap (le_refl l) p p' f)
    (b : Fin (π.obj (σ.obj l)).card) : f ≫ p' b = p b := by
  obtain ⟨r, hr, e⟩ := hf.exists_input b
  exact e.trans (hr b (by rw [show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _,
    positionMap_id]))

/-- Two tuples of a level are isomorphic. -/
theorem IsLevelTuple.exists_iso (hP : IsOperatorCategory P)
    {p' : ∀ b : Fin (π.obj (σ.obj l)).card, T' ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) (hp' : A.IsLevelTuple l p') :
    ∃ i : T ≅ T', A.IsLevelMap (le_refl l) p p' i.hom := by
  obtain ⟨f, hf, -⟩ := existsUnique_isLevelMap hP (le_refl l) hp hp'
  obtain ⟨g, hg, -⟩ := existsUnique_isLevelMap hP (le_refl l) hp' hp
  exact ⟨⟨f, g, (existsUnique_isLevelMap hP _ hp hp).unique (hf.comp hP hp hg) hp.isLevelMap_id,
    (existsUnique_isLevelMap hP _ hp' hp').unique (hg.comp hP hp' hf) hp'.isLevelMap_id⟩, hf⟩

end

variable {J J' : Type w} [Category.{0} J] [Category.{0} J'] {q : J' ⥤ J} {π : J ⥤ FinPtd.{w}}
  {n : ℕ} {σ : ComposableArrows J' n} {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}} {A : PartValues π P (σ ⋙ q)}
  {A' : PartValues (q ⋙ π) P' σ} (R : OperatorMap P' P)
  (e : SubOperation.along q π σ ⋙ A.functor = A'.functor ⋙ R.functor) {l l' : Fin (n + 1)}
  {T T' : E'} {p : ∀ b : Fin ((q ⋙ π).obj (σ.obj l)).card, T ⟶ A'.functor.obj (position l b)}

/-- **The image of a tuple** of values is a tuple of their images. -/
theorem IsLevelTuple.map (hp : A'.IsLevelTuple l p) : A.IsLevelTuple l fun b =>
    R.functor.map (p b) ≫ eqToHom (Functor.congr_obj e (position l b)).symm := by
  refine ⟨(R.obj_eq T).trans hp.obj_eq, ?_⟩
  have key {x : Fin ((q ⋙ π).obj (σ.obj l)).card → E}
      (e : ∀ b, R.functor.obj (A'.functor.obj (position l b)) = x b) :
      IsOperatorTuple P fun b => R.functor.map (p b) ≫ eqToHom (e b) := by
    obtain rfl : (fun b => R.functor.obj (A'.functor.obj (position l b))) = x := funext e
    simpa using isOperatorTuple_op R (c := fun b => ⟨_, hp.isOperatorTuple.obj_member b⟩)
      hp.isOperatorTuple hp.obj_eq
  exact key fun b => (Functor.congr_obj e (position l b)).symm

/-- **The image of an arrow between tuples** of values is one between the tuples of the images. -/
theorem IsLevelMap.map {h : l ≤ l'}
    {p' : ∀ b : Fin ((q ⋙ π).obj (σ.obj l')).card, T' ⟶ A'.functor.obj (position l' b)}
    {f : T ⟶ T'} (hf : A'.IsLevelMap h p p' f) : A.IsLevelMap h
      (fun b => R.functor.map (p b) ≫ eqToHom (Functor.congr_obj e (position l b)).symm)
      (fun b => R.functor.map (p' b) ≫ eqToHom (Functor.congr_obj e (position l' b)).symm)
      (R.functor.map f) := by
  refine ⟨?_, fun b => ?_⟩
  · let φ := (q ⋙ π).map (σ.map (homOfLE h))
    have : P'.IsHomLift φ f := hf.isHomLift
    refine IsHomLift.of_fac' P φ _ ((R.obj_eq T).trans (IsHomLift.domain_eq P' φ f))
      ((R.obj_eq T').trans (IsHomLift.codomain_eq P' φ f)) ?_
    rw [R.map_eq, IsHomLift.fac' P' φ f]
    simp
  obtain ⟨r, hr, hfr⟩ := hf.exists_input b
  have key {x y : SubOperation (q ⋙ π) σ} (g : x ⟶ y) :
      eqToHom (Functor.congr_obj e x).symm ≫ A.functor.map ((SubOperation.along q π σ).map g) =
        R.functor.map (A'.functor.map g) ≫ eqToHom (Functor.congr_obj e y).symm := by
    rw [← Functor.comp_map, Functor.congr_hom e g]
    simp
  refine ⟨R.functor.map r ≫ eqToHom (Functor.congr_obj e (inputs h b)).symm, fun a hab => ?_, ?_⟩
  · rw [Category.assoc, ← hr a hab]
    exact (congrArg (R.functor.map r ≫ ·) (key (toPosition h hab))).trans
      (R.functor.map_comp_assoc _ _ _).symm
  · rw [Category.assoc, ← R.functor.map_comp_assoc, hfr, R.functor.map_comp_assoc]
    exact congrArg (R.functor.map r ≫ ·) (key (toOutput (π := q ⋙ π) (σ := σ) h b)).symm

end SatakeTheory.PartValues
