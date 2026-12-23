/-
Graded vector spaces in the matrix model: the associativity hexagon of the relabelling
functor with a scalar.
-/
import Canon.Lemmas.TensorCat.VecG.Cohomologous

/-!
# The hexagon of the relabelling functor, up to a scalar

Let `ω` and `ω'` be 3-cocycles on a group `G` and `ψ` a 2-cochain. The relabelling functor
`TensorCat.VecG.relabel ω'` from `Vec_G^ω` to `Vec_G^ω'` with the scalars `ψ g h` as tensorator
satisfies the associativity hexagon of a monoidal functor exactly when `ω'` is `ω` times the
coboundary of `ψ`. This file computes both composites of the hexagon and compares them up to
a scalar `s`:

* `TensorCat.VecG.relabel_hexagon_smul_iff`: on objects `X`, `Y`, `Z`, the composite through
  the associator of `Vec_G^ω'` is `s` times the composite through the image of the associator
  of `Vec_G^ω` exactly when
  `ω' a b c * ψ b c * ψ a (b * c) = s * (ω a b c * ψ a b * ψ (a * b) c)` for the degrees
  `a`, `b`, `c` of all basis vectors of `X`, `Y`, `Z`.
* `TensorCat.VecG.smul_relabel_hexagon_iff`: the same with the scalar on the other side.
* `TensorCat.VecG.tensorator_natural`: the tensorator is natural in both arguments.
-/

namespace TensorCat

namespace VecG

universe u v

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω ω' : groupCohomology.mulCocycles₃ G kˣ} (ψ : G → G → kˣ)

/-- Two monomial morphisms whose bijections agree are equal exactly when they have the same
scalars. -/
theorem mono_eq_mono_iff {X Y : VecG k ω} {e e' : X.ι ≃ Y.ι} {he : Obj.DegPreserving X Y e}
    {he' : Obj.DegPreserving X Y e'} (hee' : ∀ i, e i = e' i) (s s' : X.ι → k) :
    mono e he s = mono e' he' s' ↔ ∀ i, s i = s' i := by
  constructor
  · intro h i
    have h1 := congrArg (fun f => mat f i (e i)) h
    simpa only [mat_mono_apply, if_pos, (hee' i).symm] using h1
  · intro h
    exact mono_congr hee' h

/-- A scalar multiple of a monomial morphism is the monomial morphism with the scalars
multiplied. -/
theorem smul_mono {X Y : VecG k ω} (c : k) (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) : c • mono e he s = mono e he (fun i => c * s i) := by
  apply hom_ext
  intro i j
  rw [mat_smul, Matrix.smul_apply, mat_mono_apply, mat_mono_apply]
  split_ifs <;> simp

/-- The tensorator of the relabelling functor is natural in both arguments. -/
theorem tensorator_natural {X X' Y Y' : VecG k ω} (f : X ⟶ X') (g : Y ⟶ Y') :
    (relabelMap ω' f ⊗ₘ relabelMap ω' g) ≫ (tensorator (ω' := ω') ψ X' Y').hom =
      (tensorator ψ X Y).hom ≫ relabelMap ω' (f ⊗ₘ g) := by
  have h1 : relabelMap ω' (f ⊗ₘ g) = relabelMap ω' (f ▷ Y) ≫ relabelMap ω' (X' ◁ g) := by
    rw [tensorHom_def]
    rfl
  rw [tensorHom_def, Category.assoc, tensorator_natural_right, ← Category.assoc,
    tensorator_natural_left, Category.assoc, h1]

/-- The two composites of the associativity hexagon of the relabelling functor with
tensorator `ψ`, compared up to a scalar `s`: the composite through the associator of the
target is `s` times the composite through the image of the associator of the source exactly
when `ω' a b c * ψ b c * ψ a (b * c) = s * (ω a b c * ψ a b * ψ (a * b) c)` at the degrees of
all basis vectors of the three objects. -/
theorem relabel_hexagon_smul_iff (s : k) (X Y Z : VecG k ω) :
    (α_ (relabelObj ω' X) (relabelObj ω' Y) (relabelObj ω' Z)).hom ≫
        relabelObj ω' X ◁ (tensorator ψ Y Z).hom ≫ (tensorator ψ X (Y ⊗ Z)).hom =
      s • ((tensorator (ω' := ω') ψ X Y).hom ▷ relabelObj ω' Z ≫
        (tensorator ψ (X ⊗ Y) Z).hom ≫ relabelMap ω' (α_ X Y Z).hom) ↔
    ∀ (i : X.ι) (j : Y.ι) (l : Z.ι),
      (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * (ψ (Y.deg j) (Z.deg l) : k) *
          (ψ (X.deg i) (Y.deg j * Z.deg l) : k) =
        s * ((ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * (ψ (X.deg i) (Y.deg j) : k) *
          (ψ (X.deg i * Y.deg j) (Z.deg l) : k)) := by
  rw [tensorator_hom, tensorator_hom, tensorator_hom, tensorator_hom, associator_hom_eq,
    associator_hom_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, smul_mono]
  refine (mono_eq_mono_iff (fun _ => rfl) _ _).trans ?_
  constructor
  · intro h i j l
    have h' := h ((i, j), l)
    change (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
        (ψ (X.deg i) (Y.deg j * Z.deg l) : k)) =
      s * ((ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
        (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k))) at h'
    rw [mul_assoc, h']
    ring
  · rintro h ⟨⟨i, j⟩, l⟩
    change (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
        (ψ (X.deg i) (Y.deg j * Z.deg l) : k)) =
      s * ((ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
        (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k)))
    rw [← mul_assoc, h i j l]
    ring

/-- The two composites of the associativity hexagon of the relabelling functor with
tensorator `ψ`, compared up to a scalar `s` on the other side: `s` times the composite through
the associator of the target is the composite through the image of the associator of the
source exactly when `s * (ω' a b c * ψ b c * ψ a (b * c)) = ω a b c * ψ a b * ψ (a * b) c` at
the degrees of all basis vectors of the three objects. -/
theorem smul_relabel_hexagon_iff (s : k) (X Y Z : VecG k ω) :
    s • ((α_ (relabelObj ω' X) (relabelObj ω' Y) (relabelObj ω' Z)).hom ≫
        relabelObj ω' X ◁ (tensorator ψ Y Z).hom ≫ (tensorator ψ X (Y ⊗ Z)).hom) =
      (tensorator (ω' := ω') ψ X Y).hom ▷ relabelObj ω' Z ≫
        (tensorator ψ (X ⊗ Y) Z).hom ≫ relabelMap ω' (α_ X Y Z).hom ↔
    ∀ (i : X.ι) (j : Y.ι) (l : Z.ι),
      s * ((ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * (ψ (Y.deg j) (Z.deg l) : k) *
          (ψ (X.deg i) (Y.deg j * Z.deg l) : k)) =
        (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * (ψ (X.deg i) (Y.deg j) : k) *
          (ψ (X.deg i * Y.deg j) (Z.deg l) : k) := by
  rw [tensorator_hom, tensorator_hom, tensorator_hom, tensorator_hom, associator_hom_eq,
    associator_hom_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, smul_mono]
  refine (mono_eq_mono_iff (fun _ => rfl) _ _).trans ?_
  constructor
  · intro h i j l
    have h' := h ((i, j), l)
    change s * ((ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
        (ψ (X.deg i) (Y.deg j * Z.deg l) : k))) =
      (ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
        (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k)) at h'
    rw [mul_assoc, h']
    ring
  · rintro h ⟨⟨i, j⟩, l⟩
    change s * ((ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
        (ψ (X.deg i) (Y.deg j * Z.deg l) : k))) =
      (ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
        (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k))
    rw [← mul_assoc (ω'.1 _ _ _ : k), h i j l]
    ring

end VecG

end TensorCat
