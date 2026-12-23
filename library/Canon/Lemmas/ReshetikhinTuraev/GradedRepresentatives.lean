/-
Refined surgery values and the representatives of the simple objects.
-/
import Canon.Lemmas.ReshetikhinTuraev.ColouredTraceIso
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.ReshetikhinTuraev.Refined.RootNormalisation

/-!
# The representatives of the simple objects in refined surgery values

The Kirby colour is a sum over the isomorphism classes of simple objects, written with a
representative of each class.  Its parts of prescribed degrees give a framed link the same values
with all systems of representatives.

## Main results

* `ReshetikhinTuraev.isGradedEvaluation_iff_of_complete`: the evaluation by the parts of the Kirby
  colour of any system of representatives.
* `FurtherTheory.isTuraevNormalisedSpinRefinement_iff_of_complete`,
  `FurtherTheory.isTuraevNormalisedCohomologyRefinement_iff_of_complete`: the conditions on the
  grading, read from any family that contains every simple object.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- **The parts of the Kirby colour do not depend on the representatives**: let `S` contain each
simple object up to isomorphism exactly once.  A scalar is a value of a framed link whose components
are coloured by the parts of degrees `d` of the Kirby colour if and only if it is one for the sum
over `S`. -/
theorem isGradedEvaluation_iff_of_complete [HasFiniteBiproducts C] (θ : 𝟭 C ≅ 𝟭 C) {J : Type*}
    [Fintype J] (S : J → C) [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {G : Type*} (deg : SimpleClass C → G)
    {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → G) (F : k) :
    IsGradedEvaluation k θ deg L d F ↔
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w) (d' : Component w → G),
        Braid.IsFramedClosure w L e ∧ (∀ i, d' (e i) = d i) ∧
          F = braidClosureValue.gradedKirbySum k θ S (fun i => deg (.mk (S i))) w d' := by
  have key [Fintype (SimpleClass C)] {n : ℕ} (w : List (Fin (n - 1) × Bool))
      (d' : Component w → G) :
      braidClosureValue.gradedKirbySum k θ S (fun i => deg (.mk (S i))) w d' =
        braidClosureValue.gradedKirbySum k θ (fun a : SimpleClass C => a.out) deg w d' := by
    refine Fintype.sum_equiv
      (Equiv.arrowCongr (Equiv.refl _) (SimpleClass.equivOfComplete S hinj hsurj)) _ _
        fun col => ?_
    have e (c : Component w) : S (col c) ≅ (SimpleClass.mk (S (col c))).out :=
      (SimpleClass.nonempty_out_mk_iso (S (col c))).some.symm
    have hT := colouredTrace_congr_of_iso θ S (fun a : SimpleClass C => a.out) w col
      (fun c => .mk (S (col c))) e
    have hP : ∏ c, ribbonScalarDim k θ (S (col c)) =
        ∏ c, ribbonScalarDim k θ (SimpleClass.mk (S (col c))).out :=
      Finset.prod_congr rfl fun c _ => ribbonScalarDim_eq_of_iso k θ (e c)
    rw [hP, hT]
    rfl
  constructor
  · rintro ⟨n, w, e, d', he, hd, _, _, rfl⟩
    exact ⟨n, w, e, d', he, hd, (key w d').symm⟩
  · rintro ⟨n, w, e, d', he, hd, rfl⟩
    let _ : Fintype (SimpleClass C) := .ofEquiv J (SimpleClass.equivOfComplete S hinj hsurj)
    exact ⟨n, w, e, d', he, hd, inferInstance, inferInstance, key w d'⟩

end ReshetikhinTuraev

namespace FurtherTheory

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- A scalar double braiding is the same for isomorphic objects. -/
private theorem doubleBraiding_of_iso {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') {s : k}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = s • 𝟙 (X ⊗ Y)) :
    (β_ X' Y').hom ≫ (β_ Y' X').hom = s • 𝟙 (X' ⊗ Y') := by
  have h' : (e.hom ⊗ₘ f.hom) ≫ (β_ X' Y').hom ≫ (β_ Y' X').hom =
      (e.hom ⊗ₘ f.hom) ≫ (s • 𝟙 (X' ⊗ Y')) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      reassoc_of% h]
    simp
  exact (cancel_epi _).1 h'

variable (θ : 𝟭 C ≅ 𝟭 C) {J : Type*} (S : J → C) [∀ i, Simple (S i)]

/-- The characters given by invertible simple objects can be read from any system of
representatives. -/
private theorem exists_class_iff (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {G : Type*}
    [CommGroup G] (deg : SimpleClass C → G) (χ : G →* kˣ) (t : k) :
    (∃ a : SimpleClass C, (IsInvertible a.out ∧ ∀ b : SimpleClass C,
        (β_ a.out b.out).hom ≫ (β_ b.out a.out).hom =
          ((χ (deg b) : kˣ) : k) • 𝟙 (a.out ⊗ b.out)) ∧ deg a = 1 ∧ twistScalar k θ a.out = t) ↔
      ∃ i, (IsInvertible (S i) ∧ ∀ j, (β_ (S i) (S j)).hom ≫ (β_ (S j) (S i)).hom =
          ((χ (deg (.mk (S j))) : kˣ) : k) • 𝟙 (S i ⊗ S j)) ∧
        deg (.mk (S i)) = 1 ∧ twistScalar k θ (S i) = t := by
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, h1, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hsurj a.out inferInstance
    obtain rfl : a = .mk (S i) := by
      rw [← SimpleClass.mk_out a]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩
    exact ⟨i, ⟨ha.of_iso e, fun j => doubleBraiding_of_iso e
      (SimpleClass.nonempty_out_mk_iso (S j)).some (hb _)⟩, h1, (twistScalar_eq_of_iso k θ e).symm⟩
  · rintro ⟨i, ⟨ha, hb⟩, h1, rfl⟩
    have e := (SimpleClass.nonempty_out_mk_iso (S i)).some
    refine ⟨.mk (S i), ⟨ha.of_iso e.symm, fun b => ?_⟩, h1, twistScalar_eq_of_iso k θ e⟩
    obtain ⟨j, ⟨f⟩⟩ := hsurj b.out inferInstance
    obtain rfl : b = .mk (S j) := by
      rw [← SimpleClass.mk_out b]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨f⟩
    exact doubleBraiding_of_iso e.symm f.symm (hb j)

variable [RightRigidCategory C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] {G : Type*} [CommGroup G]
  (deg : SimpleClass C → G) (D z : k)

/-- **The refined invariant of a generalised spin structure does not depend on the representatives
of the simple objects**: the invertible objects that give the characters of the grading group may be
read from any family `S` that contains every simple object up to isomorphism. -/
theorem isTuraevNormalisedSpinRefinement_iff_of_complete [ConnectedSpace M]
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} {c : G} (σ : Manifold.GeneralisedSpinStructure o p₀ c) :
    IsTuraevNormalisedSpinRefinement k θ deg D σ z ↔
      (∃ (_ : IsFusion k C) (γ : FusionGrading k G C), γ.deg = deg ∧ IsModular k θ ∧
        (c * c = 1 ∧ ∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1) ∧ ∀ χ : G →* kˣ, ∃ i,
          (IsInvertible (S i) ∧ ∀ j, (β_ (S i) (S j)).hom ≫ (β_ (S j) (S i)).hom =
            ((χ (deg (.mk (S j))) : kˣ) : k) • 𝟙 (S i ⊗ S j)) ∧
          deg (.mk (S i)) = 1 ∧ twistScalar k θ (S i) = χ c) ∧
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ gaussSum k θ (-1) ≠ 0 ∧
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : k), Kirby.IsSurgeryExterior L T M o g ∧
          (∀ i, σ.IsMeridianValue g T i (d i)) ∧ IsGradedEvaluation k θ deg L d F ∧
            z = rootNormalisedEvaluation k θ D L F := by
  refine and_congr_left' (exists_congr fun _ => exists_congr fun γ => and_congr_right ?_)
  rintro rfl
  exact and_congr_right' (and_congr_right' (forall_congr' fun χ =>
    exists_class_iff θ S hsurj γ.deg χ (χ c)))

/-- **The refined invariant of a class does not depend on the representatives of the simple
objects**: the invertible objects that give the characters of the grading group may be read from any
family `S` that contains every simple object up to isomorphism. -/
theorem isTuraevNormalisedCohomologyRefinement_iff_of_complete
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (o : Manifold.Orientation (𝓡 3) M)
    {x₀ : M} (h : FundamentalGroup M x₀ →* G) :
    IsTuraevNormalisedCohomologyRefinement k θ deg D o h z ↔
      (∃ (_ : IsFusion k C) (γ : FusionGrading k G C), γ.deg = deg ∧ IsModular k θ ∧
        (∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1) ∧ ∀ χ : G →* kˣ, ∃ i,
          (IsInvertible (S i) ∧ ∀ j, (β_ (S i) (S j)).hom ≫ (β_ (S j) (S i)).hom =
            ((χ (deg (.mk (S j))) : kˣ) : k) • 𝟙 (S i ⊗ S j)) ∧
          deg (.mk (S i)) = 1 ∧ twistScalar k θ (S i) = 1) ∧
      (D ≠ 0 ∧ D ^ 2 = premodularDim k θ) ∧ gaussSum k θ (-1) ≠ 0 ∧
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : k), Kirby.IsSurgeryExterior L T M o g ∧
          (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧ IsGradedEvaluation k θ deg L d F ∧
            z = rootNormalisedEvaluation k θ D L F := by
  refine and_congr_left' (exists_congr fun _ => exists_congr fun γ => and_congr_right ?_)
  rintro rfl
  exact and_congr_right' (and_congr_right' (forall_congr' fun χ =>
    exists_class_iff θ S hsurj γ.deg χ 1))

end FurtherTheory
