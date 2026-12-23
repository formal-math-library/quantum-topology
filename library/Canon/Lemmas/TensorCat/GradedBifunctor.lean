/-
Parts of a given degree, and natural transformations of bifunctors given on homogeneous objects.
-/
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingDual
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors of graded categories on homogeneous objects

Let `γ` be a grading of `C` by a finite group.

* `TensorCat.Grading.hom_ext_map`: a morphism out of the value of an additive functor is
  determined by homogeneous objects.
* `TensorCat.Grading.part γ a X`: the part of degree `a` of `X`, with `partι` and `partπ`.
* `TensorCat.Grading.extendNat γ τ`: the natural transformation of additive bifunctors with the
  values `τ` on homogeneous objects.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u v' u'

namespace Grading

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C) {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Two morphisms out of the value of an additive functor are equal when they agree on the values
of the homogeneous objects. -/
theorem hom_ext_map (Φ : C ⥤ D) [Φ.Additive] {X : C} {Z : D} {f f' : Φ.obj X ⟶ Z}
    (h : ∀ (a : G) (x : C), γ.component a x → ∀ i : x ⟶ X, Φ.map i ≫ f = Φ.map i ≫ f') :
    f = f' := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have key : ∀ i, Φ.map (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f =
      Φ.map (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) ≫ f' := fun i => by
    rw [← Category.assoc e.hom, Φ.map_comp, Category.assoc, Category.assoc,
      h _ _ (hY i) (b.ι i ≫ e.inv)]
  have hs := congrArg Φ.map (sum_bicone_idem hb e)
  rw [Φ.map_sum, Φ.map_id] at hs
  rw [← Category.id_comp f, ← Category.id_comp f', ← hs, Preadditive.sum_comp,
    Preadditive.sum_comp, Finset.sum_congr rfl fun i _ => key i]

section Part

variable [DecidableEq G] [IsIdempotentComplete C]

/-- The projection of an object onto its part of a degree splits. -/
theorem exists_part (a : G) (X : C) :
    ∃ (Y : C) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = γ.proj a X :=
  IsIdempotentComplete.idempotents_split X (γ.proj a X) (by rw [proj_comp_proj, if_pos rfl])

/-- The part of degree `a` of an object. -/
def part (a : G) (X : C) : C :=
  (γ.exists_part a X).choose

/-- The inclusion of the part of degree `a`. -/
def partι (a : G) (X : C) : γ.part a X ⟶ X :=
  (γ.exists_part a X).choose_spec.choose

/-- The projection to the part of degree `a`. -/
def partπ (a : G) (X : C) : X ⟶ γ.part a X :=
  (γ.exists_part a X).choose_spec.choose_spec.choose

@[reassoc (attr := simp)]
theorem partι_π (a : G) (X : C) : γ.partι a X ≫ γ.partπ a X = 𝟙 (γ.part a X) :=
  (γ.exists_part a X).choose_spec.choose_spec.choose_spec.1

@[reassoc (attr := simp)]
theorem partπ_ι (a : G) (X : C) : γ.partπ a X ≫ γ.partι a X = γ.proj a X :=
  (γ.exists_part a X).choose_spec.choose_spec.choose_spec.2

/-- The part of degree `a` has degree `a`. -/
theorem part_mem (a : G) (X : C) : γ.component a (γ.part a X) := by
  refine γ.of_forall_hom_eq_zero fun b Z hb hZ f => ?_
  have h : γ.proj a X ≫ (γ.partπ a X ≫ f) = 0 := by
    rw [γ.proj_naturality a (γ.partπ a X ≫ f), proj_of_mem γ hZ, if_neg (Ne.symm hb), comp_zero]
  rw [← γ.partπ_ι, Category.assoc, γ.partι_π_assoc] at h
  rw [← Category.id_comp f, ← γ.partι_π a X, Category.assoc, h, comp_zero]

/-- The part of a homogeneous object in another degree includes as zero. -/
theorem partι_eq_zero {a g : G} {X : C} (hX : γ.component g X) (ha : a ≠ g) :
    γ.partι a X = 0 := by
  rw [← Category.id_comp (γ.partι a X), ← γ.partι_π a X, Category.assoc, γ.partπ_ι,
    proj_of_mem γ hX, if_neg ha, comp_zero]

variable [Fintype G] {A B : C ⥤ C ⥤ D}

/-- The morphisms `τ a b` given on the homogeneous objects of degrees `a`, `b`, extended to all
objects through their parts. -/
def extendNat (τ : ∀ {a b : G} (x y : C), γ.component a x → γ.component b y →
    ((A.obj x).obj y ⟶ (B.obj x).obj y)) (X Y : C) : (A.obj X).obj Y ⟶ (B.obj X).obj Y :=
  ∑ a : G, ∑ b : G, (A.map (γ.partπ a X)).app Y ≫ (A.obj (γ.part a X)).map (γ.partπ b Y) ≫
    τ (γ.part a X) (γ.part b Y) (γ.part_mem a X) (γ.part_mem b Y) ≫
      (B.obj (γ.part a X)).map (γ.partι b Y) ≫ (B.map (γ.partι a X)).app Y

variable {τ : ∀ {a b : G} (x y : C), γ.component a x → γ.component b y →
    ((A.obj x).obj y ⟶ (B.obj x).obj y)}

/-- On homogeneous objects the extension is the given morphism. -/
theorem extendNat_of_mem [B.Additive] [∀ X, (B.obj X).Additive]
    (hτ : ∀ {a b : G} {x x' y y' : C} (hx : γ.component a x) (hy : γ.component b y)
      (hx' : γ.component a x') (hy' : γ.component b y') (f : x ⟶ x') (f' : y ⟶ y'),
      (A.map f).app y ≫ (A.obj x').map f' ≫ τ x' y' hx' hy' =
        τ x y hx hy ≫ (B.map f).app y ≫ (B.obj x').map f')
    {a b : G} {X Y : C} (hX : γ.component a X) (hY : γ.component b Y) :
    γ.extendNat τ X Y = τ X Y hX hY := by
  rw [extendNat, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [reassoc_of% hτ hX hY (γ.part_mem a X) (γ.part_mem b Y) (γ.partπ a X) (γ.partπ b Y),
      ← Functor.map_comp_assoc, γ.partπ_ι, proj_of_mem γ hY, if_pos rfl,
      CategoryTheory.Functor.map_id, Category.id_comp, ← NatTrans.comp_app, ← Functor.map_comp,
      γ.partπ_ι, proj_of_mem γ hX, if_pos rfl, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.comp_id]
  · intro b' _ hb'
    rw [γ.partι_eq_zero hY hb', Functor.map_zero, zero_comp, comp_zero, comp_zero, comp_zero]
  · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [γ.partι_eq_zero hX ha', Functor.map_zero, zero_app, comp_zero, comp_zero, comp_zero,
      comp_zero]
  · simp

/-- The extension is natural. -/
theorem extendNat_naturality [A.Additive] [∀ X, (A.obj X).Additive] [B.Additive]
    [∀ X, (B.obj X).Additive]
    (hτ : ∀ {a b : G} {x x' y y' : C} (hx : γ.component a x) (hy : γ.component b y)
      (hx' : γ.component a x') (hy' : γ.component b y') (f : x ⟶ x') (f' : y ⟶ y'),
      (A.map f).app y ≫ (A.obj x').map f' ≫ τ x' y' hx' hy' =
        τ x y hx hy ≫ (B.map f).app y ≫ (B.obj x').map f')
    {X X' Y Y' : C} (f : X ⟶ X') (f' : Y ⟶ Y') :
    (A.map f).app Y ≫ (A.obj X').map f' ≫ γ.extendNat τ X' Y' =
      γ.extendNat τ X Y ≫ (B.map f).app Y ≫ (B.obj X').map f' := by
  have hp : ∀ (a : G) {Z Z' : C} (g : Z ⟶ Z'),
      g ≫ γ.partπ a Z' = γ.partπ a Z ≫ (γ.partι a Z ≫ g ≫ γ.partπ a Z') := fun a Z Z' g => by
    rw [γ.partπ_ι_assoc, reassoc_of% γ.proj_naturality a g, ← γ.partπ_ι, Category.assoc,
      γ.partι_π, Category.comp_id]
  have hi : ∀ (a : G) {Z Z' : C} (g : Z ⟶ Z'),
      γ.partι a Z ≫ g = (γ.partι a Z ≫ g ≫ γ.partπ a Z') ≫ γ.partι a Z' := fun a Z Z' g => by
    rw [Category.assoc, Category.assoc, γ.partπ_ι, ← γ.proj_naturality a g, ← γ.partπ_ι a Z,
      Category.assoc, γ.partι_π_assoc]
  have hc : ∀ (Φ : C ⥤ C ⥤ D) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (u : X₁ ⟶ X₂) (u' : X₂ ⟶ X₃)
      (v : Y₁ ⟶ Y₂) (v' : Y₂ ⟶ Y₃),
      ((Φ.map u).app Y₁ ≫ (Φ.obj X₂).map v) ≫ (Φ.map u').app Y₂ ≫ (Φ.obj X₃).map v' =
        (Φ.map (u ≫ u')).app Y₁ ≫ (Φ.obj X₃).map (v ≫ v') := by
    intro Φ X₁ X₂ X₃ Y₁ Y₂ Y₃ u u' v v'
    rw [Category.assoc, NatTrans.naturality_assoc, Functor.map_comp, NatTrans.comp_app,
      Category.assoc, Functor.map_comp]
  simp only [extendNat, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h := hτ (γ.part_mem a X) (γ.part_mem b Y) (γ.part_mem a X') (γ.part_mem b Y')
    (γ.partι a X ≫ f ≫ γ.partπ a X') (γ.partι b Y ≫ f' ≫ γ.partπ b Y')
  have hA := hc A f (γ.partπ a X') f' (γ.partπ b Y')
  rw [hp a f, hp b f', ← hc A (γ.partπ a X) _ (γ.partπ b Y) _] at hA
  simp only [Category.assoc] at hA
  have hB := hc B (γ.partι a X ≫ f ≫ γ.partπ a X') (γ.partι a X')
    (γ.partι b Y ≫ f' ≫ γ.partπ b Y') (γ.partι b Y')
  rw [← hi a f, ← hi b f', ← hc B (γ.partι a X) f (γ.partι b Y) f'] at hB
  simp only [Category.assoc] at hB
  rw [reassoc_of% hA, reassoc_of% h]
  simp only [NatTrans.naturality, NatTrans.naturality_assoc] at hB ⊢
  rw [hB]

end Part

end Grading

end TensorCat
