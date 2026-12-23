/-
Pointed braided categories as relative modular categories: the conditions one by one.
-/
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Grading
import Canon.ModifiedTrace
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.ModifiedTrace.PointedExample
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# The conditions of a relative modular category in a pointed braided category

For the pointed braided category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group
`A` with values in a field `k`, with the quadratic form of `b` as twist, every object is simple
and projective, the scalar of an endomorphism is a trace on the projective objects, and the
partial traces do not change scalars.  Given a function `p` from `A` to a group `G` of degrees
and an additive map `ι` from a group `Z` to `A`, the conditions of a relative modular category
for the classes `p x = g` and the objects of the degrees `ι z` are reduced here to conditions on
`b`, `p` and `ι`, one condition at a time.

## Main results

* `TensorCat.Pointed.isSimple`, `TensorCat.Pointed.projective`: every object is simple and
  projective.
* `TensorCat.Pointed.nonempty_monoidal_discrete`: the objects of the degrees `ι z` are the values
  of a monoidal functor on the discrete monoidal category of `Z`.
* `TensorCat.Pointed.isRightTrace_scalarTrace`: the scalar is a trace on the projective objects.
* `TensorCat.Pointed.isGrading_degree`, `TensorCat.Pointed.exists_decomposition_model`,
  `TensorCat.Pointed.sigma_free_model`, `TensorCat.Pointed.exists_pairing_model`,
  `TensorCat.Pointed.generic_semisimple_model`, `TensorCat.Pointed.exists_trace_model`: the
  conditions on the grading, the realisation, the pairing, the generic classes and the trace.
* `TensorCat.Pointed.orbit_model`, `TensorCat.Pointed.encircle_diag_model`,
  `TensorCat.Pointed.encircle_offdiag_model`: the parts of the condition on the trace.
* `TensorCat.Pointed.isRightTrace_id_eq`, `TensorCat.Pointed.sum_smul_ne_zero`: a trace for the
  quadratic twist has the same value on all identities, so that weighted sums of endomorphisms
  of scalar `1` do not vanish in characteristic zero.

The last part shows that the empty set of degrees is small and symmetric, and gives a function
on `ℤ/4` that fixes `0` and is not additive, for examples.
-/

universe w₂ w₁ v u

namespace TensorCat

namespace Pointed

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Ring

variable {A : Type u} {R : Type v} [AddCommGroup A] [CommRing R] {b : Bicharacter A R}

/-- Every object is the direct sum of the family consisting of itself alone. -/
theorem exists_bicone_self (x : Pointed b) :
    ∃ c : Bicone (fun _ : Fin 1 => x), c.pt = x ∧ Nonempty c.IsBilimit := by
  refine ⟨{ pt := x, π := fun _ => 𝟙 _, ι := fun _ => 𝟙 _, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ ?_⟩⟩
  · rw [Subsingleton.elim j j']
    simp
  · simp

/-- The double braiding of two objects is the scalar `b(x, y) b(y, x)`. -/
theorem doubleBraiding_eq_smul (x y : Pointed b) :
    (β_ x y).hom ≫ (β_ y x).hom =
      ((b.toFun x.deg y.deg * b.toFun y.deg x.deg : Rˣ) : R) • 𝟙 (x ⊗ y) :=
  hom_ext (by simp)

/-- The quadratic twist of an object on whose degree the quadratic form is `1` is the
identity. -/
theorem quadraticTwist_hom_app_eq_id {x : Pointed b} (h : b.toFun x.deg x.deg = 1) :
    (quadraticTwist b).hom.app x = 𝟙 x :=
  hom_ext (by
    rw [quadraticTwist, scalar_autOfUnits_hom_app, Bicharacter.quadratic, h]
    rfl)

/-- For the quadratic twist the evaluation on the other side has scalar `1`. -/
theorem scalar_twistedEvaluation_quadraticTwist (x : Pointed b) :
    scalar (ModifiedTrace.twistedEvaluation (quadraticTwist b) x) = 1 := by
  have h := congrArg Units.val (b.quadratic_mul_neg x.deg)
  rw [Units.val_mul, Units.val_one] at h
  simp only [ModifiedTrace.twistedEvaluation, quadraticTwist, scalar_comp, scalar_whiskerRight,
    scalar_autOfUnits_hom_app, scalar_braiding_hom, scalar_evaluation, deg_rightDual, mul_one]
  exact h

/-- For the quadratic twist the right partial trace does not change the scalar of a
morphism. -/
theorem scalar_rightPartialTrace_quadraticTwist {v v' : Pointed b} (w : Pointed b)
    (f : v ⊗ w ⟶ v' ⊗ w) :
    scalar (ModifiedTrace.rightPartialTrace (quadraticTwist b) w f) = scalar f := by
  have h := scalar_twistedEvaluation_quadraticTwist w
  simp [ModifiedTrace.rightPartialTrace, h]

/-- The objects of the degrees `ι z`, for an additive map `ι` into the group of degrees, are the
values of a monoidal functor on the discrete monoidal category of the source of `ι`. -/
theorem nonempty_monoidal_discrete {Z : Type w₂} [AddCommGroup Z] (ι : Z →+ A) :
    Nonempty (Discrete.functor fun z : Z => (⟨ι z⟩ : Pointed b)).Monoidal := by
  have hmap : ∀ {X Y : Discrete Z} (f : X ⟶ Y),
      scalar ((Discrete.functor fun z : Z => (⟨ι z⟩ : Pointed b)).map f) = 1 := by
    intro X Y f
    obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 X), CategoryTheory.Functor.map_id]
    rfl
  exact ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfUnit 1 (map_zero ι).symm
      μIso := fun X Y => isoOfUnit 1 (map_add ι X.as Y.as).symm
      μIso_hom_natural_left := fun f X' => hom_ext (by simp [hmap])
      μIso_hom_natural_right := fun X' f => hom_ext (by simp [hmap])
      associativity := fun X Y Z => hom_ext (by simp [hmap])
      left_unitality := fun X => hom_ext (by simp [hmap])
      right_unitality := fun X => hom_ext (by simp [hmap]) }⟩

end Ring

section Field

variable {A : Type} {k : Type} [AddCommGroup A] [Field k] {b : Bicharacter A k}

/-- Every object of the pointed category is simple: its endomorphisms are the scalars. -/
theorem isSimple (x : Pointed b) : ModifiedTrace.IsSimple k x := by
  constructor
  · intro a c h
    simpa using congrArg scalar h
  · intro f
    exact ⟨scalar f, (eq_scalar_smul_id f).symm⟩

/-- Every object of the pointed category over a field is projective. -/
theorem projective (x : Pointed b) : Projective x := by
  refine ⟨fun {E X} f e he => ?_⟩
  have he0 : scalar e ≠ 0 := by
    intro h0
    have h1 : e ≫ 𝟙 X = e ≫ 0 := hom_ext (by simp [h0])
    exact id_ne_zero X ((cancel_epi e).1 h1)
  have hdeg : E.deg = X.deg := by
    by_contra h
    exact he0 (scalar_eq_zero e h)
  by_cases hx : x.deg = X.deg
  · refine ⟨ofScalar (scalar f / scalar e) (hx.trans hdeg.symm), hom_ext ?_⟩
    rw [scalar_comp, scalar_ofScalar, div_mul_cancel₀ _ he0]
  · exact ⟨0, by rw [zero_comp, eq_zero_of_deg_ne f hx]⟩

/-- The evaluation `x^* ⊗ x ⟶ 𝟙` of an object of the pointed category is an epimorphism. -/
theorem epi_evaluation (x : Pointed b) : Epi (ε_ x xᘁ) := by
  refine ⟨fun {W} f g h => hom_ext ?_⟩
  have h1 := congrArg scalar h
  simpa using h1

/-- The family of linear forms on the endomorphisms of the projective objects of the pointed
category that sends an endomorphism to its scalar. -/
def scalarTrace (P : (isProjective (Pointed b)).FullSubcategory) : (P.obj ⟶ P.obj) →ₗ[k] k :=
  ModifiedTrace.Example.scalarForm 1 P.obj

/-- The scalar is a trace on the projective objects for the quadratic twist. -/
theorem isRightTrace_scalarTrace :
    ModifiedTrace.IsRightTrace (quadraticTwist b) (isProjective (Pointed b)) scalarTrace := by
  refine ⟨isRibbon_quadraticTwist b,
    ⟨⟨fun _ _ => projective _⟩, fun _ _ _ => ⟨projective _, projective _⟩⟩, ?_, ?_⟩
  · intro V W f g
    simp [scalarTrace, mul_comm]
  · intro V W h f
    simp only [scalarTrace, ModifiedTrace.Example.scalarForm_apply,
      scalar_rightPartialTrace_quadraticTwist]

/-- The scalar trace is not zero. -/
theorem scalarTrace_ne_zero : (scalarTrace : ∀ P : (isProjective (Pointed b)).FullSubcategory,
    (P.obj ⟶ P.obj) →ₗ[k] k) ≠ 0 := by
  intro h
  have h1 := congrArg (fun t : ∀ P : (isProjective (Pointed b)).FullSubcategory,
    (P.obj ⟶ P.obj) →ₗ[k] k => t ⟨𝟙_ _, projective _⟩ (𝟙 _)) h
  simp [scalarTrace] at h1

end Field

section Model

/-! ### The conditions of a relative modular category, in a pointed category -/

variable {A : Type} {k : Type} [AddCommGroup A] [Field k] (b : Bicharacter A k)
  {G : Type w₁} [AddCommGroup G] {Z : Type w₂} [AddCommGroup Z] (p : A → G) (ι : Z →+ A)

/-- The family of classes of objects of the pointed category given by a function on the group
of degrees is a grading when the function is additive. -/
theorem isGrading_degree (π : A →+ G) :
    RelativeModular.IsGrading fun (g : G) (x : Pointed b) => π x.deg = g := by
  refine ⟨fun {g h V W} hV hW => ?_, fun {g V} hV => ?_, fun {g h V W} hV hW hne f => ?_⟩
  · change π (V.deg + W.deg) = g + h
    rw [map_add, hV, hW]
  · change π (-V.deg) = -g
    rw [map_neg, hV]
  · refine eq_zero_of_deg_ne f fun hdeg => hne ?_
    rw [← hV, ← hW, hdeg]

omit [AddCommGroup G] in
/-- Every object of the pointed category is a direct sum of one homogeneous object. -/
theorem exists_decomposition_model (V : Pointed b) :
    ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → Pointed b) (c : Bicone W),
      c.pt = V ∧ Nonempty c.IsBilimit ∧ ∀ i, p (W i).deg = g i := by
  obtain ⟨c, hc, hc'⟩ := exists_bicone_self V
  exact ⟨1, fun _ => p V.deg, fun _ => V, c, hc, hc', fun _ => rfl⟩

/-- Tensoring with an object of non-zero degree gives a simple object that is not isomorphic
to the given one. -/
theorem sigma_free_model (hι : Function.Injective ι) (t : Z) (ht : t ≠ 0) (V : Pointed b) :
    ModifiedTrace.IsSimple k ((⟨ι t⟩ : Pointed b) ⊗ V) ∧
      IsEmpty ((⟨ι t⟩ : Pointed b) ⊗ V ≅ V) := by
  refine ⟨isSimple _, ⟨fun e => ht (hι ?_)⟩⟩
  have h : ι t + V.deg = V.deg := deg_eq_of_iso e
  rw [map_zero]
  exact add_eq_right.1 h

/-- The double braiding with the objects of the degrees `ι t` is given by a pairing. -/
theorem exists_pairing_model (ψ : G → Z → kˣ) (hψ₁ : ∀ g h t, ψ (g + h) t = ψ g t * ψ h t)
    (hψ₂ : ∀ g s t, ψ g (s + t) = ψ g s * ψ g t)
    (hψ : ∀ x z, b.toFun x (ι z) * b.toFun (ι z) x = ψ (p x) z) :
    ∃ ψ : G → Z → kˣ,
      (∀ g h t, ψ (g + h) t = ψ g t * ψ h t) ∧ (∀ g s t, ψ g (s + t) = ψ g s * ψ g t) ∧
        ∀ (g : G) (V : Pointed b), p V.deg = g → ∀ t : Z,
          (β_ V (⟨ι t⟩ : Pointed b)).hom ≫ (β_ (⟨ι t⟩ : Pointed b) V).hom =
            (ψ g t : k) • 𝟙 (V ⊗ (⟨ι t⟩ : Pointed b)) := by
  refine ⟨ψ, hψ₁, hψ₂, fun g V hV t => ?_⟩
  rw [doubleBraiding_eq_smul, hψ, hV]

omit [AddCommGroup G] in
/-- Every class of homogeneous objects of the pointed category is semisimple. -/
theorem generic_semisimple_model (g : G) :
    (∀ V : Pointed b, p V.deg = g → ∃ (n : ℕ) (W : Fin n → Pointed b) (c : Bicone W),
      c.pt = V ∧ Nonempty c.IsBilimit ∧ ∀ i, p (W i).deg = g ∧ ModifiedTrace.IsSimple k (W i)) ∧
      ∀ V W : Pointed b, p V.deg = g → p W.deg = g → ModifiedTrace.IsSimple k V →
        ModifiedTrace.IsSimple k W → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 := by
  refine ⟨fun V hV => ?_, fun V W _ _ _ _ hVW f => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_bicone_self V
    exact ⟨1, fun _ => V, c, hc, hc', fun _ => ⟨hV, isSimple V⟩⟩
  · refine eq_zero_of_deg_ne f fun hdeg => ?_
    exact hVW.false (isoOfUnit 1 hdeg)

omit [AddCommGroup G] in
/-- Representatives `s g i` of the orbits of the degrees in the fibre of `p` over `g` under the
image of `ι` give simple objects of non-zero scalar trace, with an epimorphism as evaluation,
that represent the orbits of the simple objects of degree `g`. -/
theorem orbit_model (n : G → ℕ) (s : ∀ g, Fin (n g) → A) (g : G) (hs : ∀ i, p (s g i) = g)
    (hs' : ∀ x, p x = g → ∃! i, ∃ z, x = ι z + s g i) :
    (∀ i, p (⟨s g i⟩ : Pointed b).deg = g ∧ ModifiedTrace.IsSimple k (⟨s g i⟩ : Pointed b) ∧
        Epi (ε_ (⟨s g i⟩ : Pointed b) (⟨s g i⟩ : Pointed b)ᘁ) ∧
        scalarTrace ⟨⟨s g i⟩, projective _⟩ (𝟙 (⟨s g i⟩ : Pointed b)) ≠ 0) ∧
      ∀ V : Pointed b, p V.deg = g → ModifiedTrace.IsSimple k V →
        ∃! i, ∃ z : Z, Nonempty (V ≅ (⟨ι z⟩ : Pointed b) ⊗ (⟨s g i⟩ : Pointed b)) := by
  refine ⟨fun i => ⟨hs i, isSimple _, epi_evaluation _, ?_⟩, fun V hV _ => ?_⟩
  · simp [scalarTrace]
  · refine (existsUnique_congr fun i => exists_congr fun z => ?_).mp (hs' V.deg hV)
    exact (nonempty_iso_iff V _).symm

/-- The circles coloured by the `n` objects of the degrees `s l`, weighted by their scalar
traces, around the object `x ⊗ x^*`: the sum is `n` times the composite of the evaluation on the
other side and the coevaluation. -/
theorem encircle_diag_model {n : ℕ} (s : Fin n → A) (ζ : k) (hn : (n : k) = ζ) (x : Pointed b) :
    ∑ l, scalarTrace ⟨⟨s l⟩, projective _⟩ (𝟙 (⟨s l⟩ : Pointed b)) •
        ModifiedTrace.rightPartialTrace (quadraticTwist b) (⟨s l⟩ : Pointed b)
          ((β_ (x ⊗ xᘁ) (⟨s l⟩ : Pointed b)).hom ≫ (β_ (⟨s l⟩ : Pointed b) (x ⊗ xᘁ)).hom) =
      (ζ / scalarTrace ⟨x, projective _⟩ (𝟙 x)) •
        (ModifiedTrace.twistedEvaluation (quadraticTwist b) x ≫ η_ x xᘁ) := by
  refine hom_ext ?_
  rw [scalar_sum]
  simp only [scalar_smul, scalarTrace, ModifiedTrace.Example.scalarForm_apply, scalar_id,
    smul_eq_mul, div_one, scalar_rightPartialTrace_quadraticTwist, scalar_comp,
    scalar_braiding_hom, deg_tensorObj, deg_rightDual, add_neg_cancel, Bicharacter.zero_left,
    Bicharacter.zero_right, Units.val_one, mul_one, scalar_twistedEvaluation_quadraticTwist,
    scalar_coevaluation, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hn

/-- The circles coloured by the objects of the degrees `s l`, weighted by their scalar traces,
around the object `x ⊗ y^*`: the sum vanishes when the sum of the double braidings
`b(x - y, s l) b(s l, x - y)` does. -/
theorem encircle_offdiag_model {n : ℕ} (s : Fin n → A) (x y : Pointed b)
    (hmod : ∑ l, ((b.toFun (x.deg - y.deg) (s l) * b.toFun (s l) (x.deg - y.deg) : kˣ) : k) =
      0) :
    ∑ l, scalarTrace ⟨⟨s l⟩, projective _⟩ (𝟙 (⟨s l⟩ : Pointed b)) •
        ModifiedTrace.rightPartialTrace (quadraticTwist b) (⟨s l⟩ : Pointed b)
          ((β_ (x ⊗ yᘁ) (⟨s l⟩ : Pointed b)).hom ≫ (β_ (⟨s l⟩ : Pointed b) (x ⊗ yᘁ)).hom) =
      0 := by
  refine hom_ext ?_
  rw [scalar_sum]
  simp only [scalar_smul, scalarTrace, ModifiedTrace.Example.scalarForm_apply, scalar_id,
    smul_eq_mul, mul_one, one_mul, scalar_rightPartialTrace_quadraticTwist, scalar_comp,
    scalar_braiding_hom, deg_tensorObj, deg_rightDual, scalar_zero, ← sub_eq_add_neg,
    ← Units.val_mul]
  exact hmod

omit [AddCommGroup G] in
/-- The scalar trace, representatives `s g i` of the orbits of the degrees under the image of
`ι`, and a scalar `ζ` satisfy the conditions on the trace and on the circles coloured by the
Kirby colours, when every generic class has `ζ` orbits and the sums of the double braidings
over the representatives of a class vanish. -/
theorem exists_trace_model (X : Set G) (n : G → ℕ) (s : ∀ g, Fin (n g) → A) (ζ : k)
    (hζ : ζ ≠ 0) (hs : ∀ g, g ∉ X → ∀ i, p (s g i) = g)
    (hs' : ∀ g, g ∉ X → ∀ x, p x = g → ∃! i, ∃ z, x = ι z + s g i)
    (hn : ∀ h, h ∉ X → (n h : k) = ζ)
    (hmod : ∀ g h, g ∉ X → h ∉ X → ∀ i j, i ≠ j →
      ∑ l, ((b.toFun (s g i - s g j) (s h l) * b.toFun (s h l) (s g i - s g j) : kˣ) : k) = 0) :
    ∃ (t : ∀ P : (isProjective (Pointed b)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
      (n : G → ℕ) (S : ∀ g : G, Fin (n g) → Pointed b)
      (hS : ∀ g i, isProjective (Pointed b) (S g i)) (ζ : k),
      ModifiedTrace.IsRightTrace (quadraticTwist b) (isProjective (Pointed b)) t ∧ t ≠ 0 ∧ ζ ≠ 0 ∧
      (∀ g : G, g ∉ X →
        (∀ i, p (S g i).deg = g ∧ ModifiedTrace.IsSimple k (S g i) ∧
          Epi (ε_ (S g i) (S g i)ᘁ) ∧ t ⟨S g i, hS g i⟩ (𝟙 (S g i)) ≠ 0) ∧
        ∀ V : Pointed b, p V.deg = g → ModifiedTrace.IsSimple k V →
          ∃! i, ∃ z : Z, Nonempty (V ≅ (⟨ι z⟩ : Pointed b) ⊗ S g i)) ∧
      (∀ g h : G, g ∉ X → h ∉ X → ∀ i : Fin (n g),
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) •
            ModifiedTrace.rightPartialTrace (quadraticTwist b) (S h l)
              ((β_ (S g i ⊗ (S g i)ᘁ) (S h l)).hom ≫ (β_ (S h l) (S g i ⊗ (S g i)ᘁ)).hom) =
          (ζ / t ⟨S g i, hS g i⟩ (𝟙 (S g i))) •
            (ModifiedTrace.twistedEvaluation (quadraticTwist b) (S g i) ≫
              η_ (S g i) (S g i)ᘁ)) ∧
      ∀ g h : G, g ∉ X → h ∉ X → ∀ i j : Fin (n g), i ≠ j →
        ∑ l, t ⟨S h l, hS h l⟩ (𝟙 (S h l)) •
            ModifiedTrace.rightPartialTrace (quadraticTwist b) (S h l)
              ((β_ (S g i ⊗ (S g j)ᘁ) (S h l)).hom ≫ (β_ (S h l) (S g i ⊗ (S g j)ᘁ)).hom) =
          0 :=
  ⟨scalarTrace, n, fun g i => ⟨s g i⟩, fun _ _ => projective _, ζ, isRightTrace_scalarTrace,
    scalarTrace_ne_zero, hζ, fun g hg => orbit_model b p ι n s g (hs g hg) (hs' g hg),
    fun g h _ hh i => encircle_diag_model b (s h) ζ (hn h hh) ⟨s g i⟩,
    fun g h hg hh i j hij =>
      encircle_offdiag_model b (s h) ⟨s g i⟩ ⟨s g j⟩ (hmod g h hg hh i j hij)⟩

/-- A trace on the projective objects for the quadratic twist takes the same value on the
identities of all objects. -/
theorem isRightTrace_id_eq {t : ∀ P : (isProjective (Pointed b)).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace (quadraticTwist b) (isProjective (Pointed b)) t)
    (x : Pointed b) (hx : isProjective (Pointed b) x) :
    t ⟨x, hx⟩ (𝟙 x) = t ⟨𝟙_ _, projective _⟩ (𝟙 _) := by
  have a := ht.2.2.2 ⟨𝟙_ _, projective _⟩ x (projective _) (𝟙 _)
  have c := ht.2.2.1 ⟨𝟙_ _ ⊗ x, projective _⟩ ⟨x, hx⟩ (λ_ x).hom (λ_ x).inv
  have hp : ModifiedTrace.rightPartialTrace (quadraticTwist b) x (𝟙 (𝟙_ (Pointed b) ⊗ x)) =
      𝟙 _ :=
    hom_ext (by rw [scalar_rightPartialTrace_quadraticTwist, scalar_id, scalar_id])
  rw [hp] at a
  rw [Iso.hom_inv_id, Iso.inv_hom_id] at c
  rw [← c, a]

/-- For a trace on the projective objects for the quadratic twist, over a field of
characteristic zero, a sum of endomorphisms of scalar `1` weighted by the traces of the
identities of objects `S l` is not zero, when one of these traces is not zero. -/
theorem sum_smul_ne_zero [CharZero k] {t : ∀ P : (isProjective (Pointed b)).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace (quadraticTwist b) (isProjective (Pointed b)) t) {n : ℕ}
    (S : Fin n → Pointed b) (hS : ∀ l, isProjective (Pointed b) (S l)) {W : Pointed b}
    (f : Fin n → (W ⟶ W)) (hf : ∀ l, scalar (f l) = 1) (i₀ : Fin n)
    (hd : t ⟨S i₀, hS i₀⟩ (𝟙 (S i₀)) ≠ 0) :
    ∑ l, t ⟨S l, hS l⟩ (𝟙 (S l)) • f l ≠ 0 := by
  intro h
  have h4 := congrArg scalar h
  rw [scalar_sum, Finset.sum_congr rfl fun l _ => by
    rw [scalar_smul, isRightTrace_id_eq b ht, hf, smul_eq_mul, mul_one]] at h4
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, scalar_zero] at h4
  rw [isRightTrace_id_eq b ht] at hd
  rcases mul_eq_zero.1 h4 with h6 | h6
  · have h7 : n = 0 := by exact_mod_cast h6
    exact (h7 ▸ i₀).elim0
  · exact hd h6

end Model

end Pointed

end TensorCat

namespace RelativeModular

namespace Example

open TensorCat CategoryTheory

open scoped Pointwise

/-- The empty set of degrees is small and symmetric. -/
theorem isSmallSymmetric_empty {G : Type*} [AddCommGroup G] : IsSmallSymmetric (∅ : Set G) := by
  refine ⟨by simp, fun s => ?_⟩
  simp only [Set.vadd_set_empty, Set.iUnion_empty]
  exact Set.empty_ne_univ

/-! ### A function that is not additive -/

/-- The permutation of `ℤ/4` that exchanges `1` and `2`; it fixes `0` and is not additive. -/
def swap12 (x : ZMod 4) : ZMod 4 := if x = 1 then 2 else if x = 2 then 1 else x

/-! ### Two layers of the toric code -/

/-- The product of the pairings of signs of two toric codes, on `(ℤ/2 × ℤ/2) × (ℤ/2 × ℤ/2)`. -/
def doubleToricSign (x y : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : ℤˣ :=
  Pointed.toricSign x.1 y.1 * Pointed.toricSign x.2 y.2

/-- The pairing of signs of two toric codes is multiplicative in the first variable. -/
theorem doubleToricSign_add_left (x y z : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    doubleToricSign (x + y) z = doubleToricSign x z * doubleToricSign y z := by
  have h : ∀ a b c : ZMod 2 × ZMod 2,
      Pointed.toricSign (a + b) c = Pointed.toricSign a c * Pointed.toricSign b c := by decide
  simp only [doubleToricSign, Prod.fst_add, Prod.snd_add, h]
  exact mul_mul_mul_comm _ _ _ _

/-- The pairing of signs of two toric codes is multiplicative in the second variable. -/
theorem doubleToricSign_add_right (x y z : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    doubleToricSign x (y + z) = doubleToricSign x y * doubleToricSign x z := by
  have h : ∀ a b c : ZMod 2 × ZMod 2,
      Pointed.toricSign a (b + c) = Pointed.toricSign a b * Pointed.toricSign a c := by decide
  simp only [doubleToricSign, Prod.fst_add, Prod.snd_add, h]
  exact mul_mul_mul_comm _ _ _ _

/-- The bicharacter of two layers of the toric code; its pointed category consists of the
sixteen simple objects of the product of two toric codes. -/
def doubleToric : Bicharacter ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ℚ :=
  Bicharacter.ofSign ℚ doubleToricSign doubleToricSign_add_left doubleToricSign_add_right

/-- The electric charges of the two layers. -/
def electric : ZMod 2 × ZMod 2 →+ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  (AddMonoidHom.inl (ZMod 2) (ZMod 2)).prodMap (AddMonoidHom.inl (ZMod 2) (ZMod 2))

/-- Representatives of the sixteen degrees modulo the electric charges: the group generated by
the magnetic charge of the first layer and its product with the magnetic charge of the second
layer and the electric charge of the first. -/
def orbitRep : Fin 4 → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ![((0, 0), (0, 0)), ((0, 1), (0, 0)), ((1, 0), (0, 1)), ((1, 1), (0, 1))]

end Example

end RelativeModular
