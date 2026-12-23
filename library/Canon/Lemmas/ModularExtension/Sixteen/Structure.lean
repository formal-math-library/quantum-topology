import Canon.Lemmas.ModularExtension.Sixteen.Invariant
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Minimal extensions of super vector spaces: the simple objects and the invariant

Let `C` be a braided fusion category over `ℂ` with trivial Müger centre and `f` a simple
object with `f ⊗ f ≅ 𝟙`, not isomorphic to the unit object, such that the only simple objects
centralizing `f` are `𝟙` and `f`.  The double braiding of `f` with a simple object is `1` or
`-1`; the simple objects for which it is `-1` are the odd ones.  No pivotal structure is used.

## Main results

* `TensorCat.Sixteen.exists_ising_or_pointed`: besides `𝟙` and `f` there is either exactly one
  simple object `σ`, odd, with `σ ⊗ σ ≅ 𝟙 ⊕ f` (Ising type), or exactly two, an invertible odd
  object `a` and `f ⊗ a` (pointed type).
* `TensorCat.IsMinimalExtension.exists_ising_or_pointed`: the same for the image of the fermion
  in a minimal extension of super vector spaces.
* `TensorCat.IsMinimalExtension.exists_isInvariant`,
  `TensorCat.IsMinimalExtension.isInvariant_unique`: a minimal extension of super vector spaces
  has exactly one braiding invariant `TensorCat.Sixteen.IsInvariant`.
* `TensorCat.IsMinimalExtension.braiding_self_eq_smul_of_isInvariant`,
  `TensorCat.IsMinimalExtension.mul_sqrt_two_eq_of_isInvariant`: the invariant is read off any
  invertible odd simple object, and off any odd simple object `σ` with non-zero morphisms from
  `𝟙` and from the image of the fermion to `σ ⊗ σ`.
-/

namespace TensorCat.Sixteen

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section Parity

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The objects `f` and `X` anticentralize each other when their double braiding is `-1`.  For
`f` the image of the fermion this is `TensorCat.Sixteen.IsOdd`. -/
def Anticentralize (f X : C) : Prop :=
  (β_ f X).hom ≫ (β_ X f).hom = (-1 : ℂ) • 𝟙 (f ⊗ X)

omit [BraidedCategory C] [Linear ℂ C] in
/-- Tensoring on the left with an object `f` such that `f ⊗ f ≅ 𝟙` is faithful. -/
theorem eq_zero_of_whiskerLeft_eq_zero [MonoidalPreadditive C] {f : C} (e : f ⊗ f ≅ 𝟙_ C)
    {X Y : C} (g : X ⟶ Y) (h : f ◁ g = 0) : g = 0 := by
  have h1 : (f ⊗ f) ◁ g = 0 := by
    rw [tensor_whiskerLeft, h, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  have h2 : 𝟙_ C ◁ g = e.inv ▷ X ≫ (f ⊗ f) ◁ g ≫ e.hom ▷ Y := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have h3 : g = (λ_ X).inv ≫ 𝟙_ C ◁ g ≫ (λ_ Y).hom := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h3, h2, h1, zero_comp, comp_zero, zero_comp, comp_zero]

/-- Two objects whose double braidings with `f` are different scalars admit no non-zero
morphism between them, when `f ⊗ f ≅ 𝟙`. -/
theorem eq_zero_of_doubleBraiding_ne [MonoidalPreadditive C] [MonoidalLinear ℂ C] {f : C}
    (e : f ⊗ f ≅ 𝟙_ C) {X Y : C} {a b : ℂ} (hab : a ≠ b)
    (hX : (β_ f X).hom ≫ (β_ X f).hom = a • 𝟙 (f ⊗ X))
    (hY : (β_ f Y).hom ≫ (β_ Y f).hom = b • 𝟙 (f ⊗ Y)) (g : X ⟶ Y) : g = 0 := by
  apply eq_zero_of_whiskerLeft_eq_zero e
  have h := doubleBraiding_naturality_right f g
  rw [hY, ← Category.assoc, hX, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.id_comp] at h
  have h2 : (b - a) • (f ◁ g) = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3).symm hab
  · exact h3

variable [IsFusion ℂ C]

/-- The double braiding of an object `f` with `f ⊗ f ≅ 𝟙` and a simple object is `1` or
`-1`: a simple object centralizes `f` or anticentralizes it. -/
theorem centralize_or_anticentralize {f : C} (e : f ⊗ f ≅ 𝟙_ C) (X : C) [Simple X] :
    Centralize f X ∨ Anticentralize f X := by
  obtain ⟨c, hc1, hc2⟩ := exists_doubleBraiding_eq_smul_of_tensor_self_iso_unit e X
  have h := doubleBraiding_symm_of_smul hc2
  rcases mul_self_eq_one_iff.1 hc1 with rfl | rfl
  · left
    rw [one_smul] at h
    exact h
  · right
    exact h

/-- A simple object does not both centralize and anticentralize an object `f` with
`f ⊗ f ≅ 𝟙`. -/
theorem Anticentralize.not_centralize {f X : C} (e : f ⊗ f ≅ 𝟙_ C) [Simple X]
    (h : Anticentralize f X) : ¬ Centralize f X := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  intro hc
  have hc' : (β_ f X).hom ≫ (β_ X f).hom = (1 : ℂ) • 𝟙 (f ⊗ X) := by
    rw [one_smul]
    exact hc
  exact id_nonzero X (eq_zero_of_doubleBraiding_ne e (by norm_num : (-1 : ℂ) ≠ 1) h hc' (𝟙 X))

omit [IsFusion ℂ C] in
/-- If the double braidings of `f` with `X` and with `Y` are the scalars `a` and `b`, the
double braiding of `f` with `X ⊗ Y` is `a * b`; here for `a = b = -1`: the tensor product of
two objects anticentralizing `f` centralizes `f`. -/
theorem Anticentralize.centralize_tensor [MonoidalPreadditive C] [MonoidalLinear ℂ C] {f X Y : C}
    (hX : Anticentralize f X) (hY : Anticentralize f Y) : Centralize f (X ⊗ Y) := by
  have h := doubleBraiding_tensor_right_of_smul hX hY
  rw [show ((-1 : ℂ) * -1) = 1 by norm_num, one_smul] at h
  exact h

/-- A right dual of a simple object anticentralizing `f` anticentralizes `f`. -/
theorem Anticentralize.of_exactPairing {f X X' : C} (e : f ⊗ f ≅ 𝟙_ C) [Simple X]
    [ExactPairing X X'] (h : Anticentralize f X) : Anticentralize f X' := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hs : Simple X' := simple_of_exactPairing_left ℂ X X'
  rcases centralize_or_anticentralize e X' with hc | ho
  · exfalso
    have hc' : (β_ f X').hom ≫ (β_ X' f).hom = (1 : ℂ) • 𝟙 (f ⊗ X') := by
      rw [one_smul]
      exact hc
    have h1 := doubleBraiding_tensor_right_of_smul hc' h
    have hu : (β_ f (𝟙_ C)).hom ≫ (β_ (𝟙_ C) f).hom = (1 : ℂ) • 𝟙 (f ⊗ 𝟙_ C) := by
      rw [one_smul]
      exact centralize_unit_right f
    have h0 : ε_ X X' = 0 :=
      eq_zero_of_doubleBraiding_ne e (by norm_num : ((1 : ℂ) * -1) ≠ 1) h1 hu _
    have h2 := ExactPairing.evaluation_coevaluation X X'
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h2
    apply id_nonzero X
    calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
      _ = 0 := by rw [← h2, zero_comp, comp_zero]
  · exact ho

/-- In a braided fusion category with trivial Müger centre, an object `f` with `f ⊗ f ≅ 𝟙`
that is simple and not isomorphic to the unit object is anticentralized by some simple
object. -/
theorem exists_simple_anticentralize {f : C} [Simple f] (e : f ⊗ f ≅ 𝟙_ C)
    (hne : IsEmpty (f ≅ 𝟙_ C)) (hM : HasTrivialMugerCenter C) :
    ∃ X : C, Simple X ∧ Anticentralize f X := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  by_contra hcon
  push Not at hcon
  have hall : ∀ Y : C, Centralize f Y := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple ℂ Y
    have hj : ∀ j, Centralize (S j) f := fun j =>
      have := hS j
      ((centralize_or_anticentralize e (S j)).resolve_right (hcon (S j) (hS j))).symm
    exact (Centralize.of_isBilimit hb hj).symm.of_iso_right i.symm
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := hM f ((mugerCenter_iff C).2 hall)
  obtain ⟨j, ⟨u⟩⟩ := exists_iso_of_simple_of_bicone b hb i
  exact hne.false u

/-- The space of morphisms from an object anticentralizing `f` to an object centralizing `f`
has dimension `0`. -/
theorem Anticentralize.finrank_hom_eq_zero {f X Y : C} (e : f ⊗ f ≅ 𝟙_ C) (hX : Anticentralize f X)
    (hY : Centralize f Y) : Module.finrank ℂ (X ⟶ Y) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hY' : (β_ f Y).hom ≫ (β_ Y f).hom = (1 : ℂ) • 𝟙 (f ⊗ Y) := by
    rw [one_smul]
    exact hY
  have : Subsingleton (X ⟶ Y) := ⟨fun g g' => by
    rw [eq_zero_of_doubleBraiding_ne e (by norm_num : (-1 : ℂ) ≠ 1) hX hY' g,
      eq_zero_of_doubleBraiding_ne e (by norm_num : (-1 : ℂ) ≠ 1) hX hY' g']⟩
  exact Module.finrank_zero_of_subsingleton

/-- Let `f` be an object with `f ⊗ f ≅ 𝟙` such that every simple object centralizing `f` is
isomorphic to `𝟙` or to `f`, and let `X` be a simple object anticentralizing `f`.  Then every
simple object anticentralizing `f` is isomorphic to `X` or to `f ⊗ X`. -/
theorem Anticentralize.nonempty_iso_or {f X Y : C} (e : f ⊗ f ≅ 𝟙_ C)
    (hcen : ∀ Z : C, Simple Z → Centralize Z f → Nonempty (Z ≅ 𝟙_ C) ∨ Nonempty (Z ≅ f))
    [Simple X] [Simple Y] (hX : Anticentralize f X) (hY : Anticentralize f Y) :
    Nonempty (Y ≅ X) ∨ Nonempty (Y ≅ f ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have := IsLocallyFinite.hasKernels ℂ C
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have hinv : IsInvertible f := (exists_exactPairing_isIso_iff f).2 ⟨f, ⟨e⟩, ⟨e⟩⟩
  have hs : Simple (Xᘁ) := simple_of_exactPairing_left ℂ X (Xᘁ)
  have hX' : Anticentralize f (Xᘁ) := hX.of_exactPairing e
  have hev : Centralize f (Y ⊗ Xᘁ) := hY.centralize_tensor hX'
  have hnz : ¬ IsZero (Y ⊗ Xᘁ) :=
    not_isZero_tensor_of_isFusion ℂ (Simple.not_isZero Y) (Simple.not_isZero (Xᘁ))
  obtain ⟨Z, hZ, i, p, hip⟩ :=
    (IsSemisimple.isSemisimpleObject (Y ⊗ Xᘁ)).exists_simple_retract hnz
  have hZc : Centralize f Z := by
    have h1 : (β_ f (Y ⊗ Xᘁ)).hom ≫ (β_ (Y ⊗ Xᘁ) f).hom = (1 : ℂ) • 𝟙 (f ⊗ (Y ⊗ Xᘁ)) := by
      rw [one_smul]
      exact hev
    have h2 := doubleBraiding_of_retract_of_smul ⟨i, p, hip⟩ h1
    rw [one_smul] at h2
    exact h2
  have hi : i ≠ 0 := by
    intro h0
    apply id_nonzero Z
    rw [← hip, h0, zero_comp]
  have hpos : Module.finrank ℂ (Z ⟶ Y ⊗ Xᘁ) ≠ 0 := by
    intro h0
    have := Module.finrank_zero_iff.1 h0
    exact hi (Subsingleton.elim _ _)
  rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual ℂ Y (Xᘁ) X Z] at hpos
  rcases hcen Z hZ hZc.symm with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
  · left
    by_contra hn
    apply hpos
    rw [(Linear.homCongr ℂ (Iso.refl Y) (whiskerRightIso u X ≪≫ λ_ X)).finrank_eq,
      finrank_hom_simple_simple ℂ Y X, if_neg hn]
  · right
    have := hinv.simple_tensor_left ℂ X
    by_contra hn
    apply hpos
    rw [(Linear.homCongr ℂ (Iso.refl Y) (whiskerRightIso u X)).finrank_eq,
      finrank_hom_simple_simple ℂ Y (f ⊗ X), if_neg hn]

/-- **The simple objects of a braided fusion category with trivial Müger centre and a
fermion whose centralizer it generates.**  Let `C` be a braided fusion category over `ℂ` with
trivial Müger centre and `f` a simple object, not isomorphic to the unit object, with
`f ⊗ f ≅ 𝟙`, that centralizes itself, such that the only simple objects centralizing `f` are
`𝟙` and `f`.  Then either there is exactly one further simple object `σ`, which anticentralizes
`f`, with `f ⊗ σ ≅ σ` and `σ ⊗ σ ≅ 𝟙 ⊕ f`; or there are exactly two, an invertible object `a`
anticentralizing `f` and `f ⊗ a`.  No pivotal structure enters: the proof only uses the parity
of the simple objects, the sign of their double braiding with `f`. -/
theorem exists_ising_or_pointed {f : C} [Simple f] (e : f ⊗ f ≅ 𝟙_ C)
    (hne : IsEmpty (f ≅ 𝟙_ C)) (hff : Centralize f f)
    (hcen : ∀ Z : C, Simple Z → Centralize Z f → Nonempty (Z ≅ 𝟙_ C) ∨ Nonempty (Z ≅ f))
    (hM : HasTrivialMugerCenter C) :
    (∃ σ : C, Simple σ ∧ Anticentralize f σ ∧ IsEmpty (σ ≅ 𝟙_ C) ∧ IsEmpty (σ ≅ f) ∧
        (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ σ)) ∧
        Nonempty (f ⊗ σ ≅ σ) ∧
        ∃ b : BinaryBicone (𝟙_ C) f, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∨
      (∃ a : C, Simple a ∧ Anticentralize f a ∧ IsEmpty (a ≅ 𝟙_ C) ∧ IsEmpty (a ≅ f) ∧
        IsEmpty (f ⊗ a ≅ a) ∧
        (∀ Y : C, Simple Y →
          Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨ Nonempty (Y ≅ f ⊗ a)) ∧
        IsInvertible a) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have := IsLocallyFinite.hasKernels ℂ C
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have := hasBinaryBiproducts_of_finite_biproducts C
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have h1s : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hinv : IsInvertible f := (exists_exactPairing_isIso_iff f).2 ⟨f, ⟨e⟩, ⟨e⟩⟩
  obtain ⟨X, hXs, hXo⟩ := exists_simple_anticentralize e hne hM
  have hsf : Simple (f ⊗ X) := hinv.simple_tensor_left ℂ X
  have hs' : Simple (Xᘁ) := simple_of_exactPairing_left ℂ X (Xᘁ)
  have hX' : Anticentralize f (Xᘁ) := hXo.of_exactPairing e
  have hu1 : Centralize f (𝟙_ C) := centralize_unit_right f
  have hnot1 : IsEmpty (X ≅ 𝟙_ C) :=
    ⟨fun i => hXo.not_centralize e (hu1.of_iso_right i.symm)⟩
  have hnotf : IsEmpty (X ≅ f) :=
    ⟨fun i => hXo.not_centralize e (hff.of_iso_right i.symm)⟩
  -- the multiplicities of the unit and of `f` in `X ⊗ X*`
  have hm1 : Module.finrank ℂ (𝟙_ C ⟶ X ⊗ Xᘁ) = 1 := finrank_unit_hom_tensor_dual ℂ X (Xᘁ)
  have hmf : Module.finrank ℂ (f ⟶ X ⊗ Xᘁ) = if Nonempty (X ≅ f ⊗ X) then 1 else 0 := by
    rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual ℂ X (Xᘁ) X f]
    exact finrank_hom_simple_simple ℂ X (f ⊗ X)
  -- every simple object is `𝟙`, `f`, `X` or `f ⊗ X`
  have hall : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ X) ∨ Nonempty (Y ≅ f ⊗ X) := by
    intro Y hY
    rcases centralize_or_anticentralize e Y with hc | ho
    · rcases hcen Y hY hc.symm with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hXo.nonempty_iso_or e hcen ho with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  by_cases hfX : Nonempty (f ⊗ X ≅ X)
  · left
    obtain ⟨v⟩ := hfX
    -- the dual of `X` is `X`
    have hd : Nonempty (Xᘁ ≅ X) := by
      rcases hXo.nonempty_iso_or e hcen hX' with h | ⟨⟨w⟩⟩
      · exact h
      · exact ⟨w ≪≫ v⟩
    obtain ⟨d⟩ := hd
    have hmult : ∀ w : SimpleClass C, Module.finrank ℂ (w.out ⟶ X ⊗ X) =
        Module.finrank ℂ (w.out ⟶ (𝟙_ C) ⊞ f) := by
      intro w
      rw [finrank_hom_biprod]
      rcases centralize_or_anticentralize e w.out with hc | ho
      · rcases hcen w.out inferInstance hc.symm with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
        · rw [(Linear.homCongr ℂ t (whiskerLeftIso X d.symm)).finrank_eq, hm1,
            finrank_hom_simple_simple ℂ w.out (𝟙_ C), if_pos ⟨t⟩,
            finrank_hom_simple_simple ℂ w.out f,
            if_neg fun ⟨t'⟩ => hne.false (t'.symm ≪≫ t)]
        · rw [(Linear.homCongr ℂ t (whiskerLeftIso X d.symm)).finrank_eq, hmf, if_pos ⟨v.symm⟩,
            finrank_hom_simple_simple ℂ w.out (𝟙_ C),
            if_neg fun ⟨t'⟩ => hne.false (t.symm ≪≫ t'),
            finrank_hom_simple_simple ℂ w.out f, if_pos ⟨t⟩]
      · rw [ho.finrank_hom_eq_zero e (hXo.centralize_tensor hXo),
          ho.finrank_hom_eq_zero e hu1, ho.finrank_hom_eq_zero e hff]
    obtain ⟨i⟩ := nonempty_iso_of_finrank_hom_eq ℂ hmult
    refine ⟨X, hXs, hXo, hnot1, hnotf, fun Y hY => ?_, ⟨v⟩,
      BinaryBiproduct.bicone (𝟙_ C) f, ⟨BinaryBiproduct.isBilimit _ _⟩, ⟨i⟩⟩
    rcases hall Y hY with h | h | h | ⟨⟨w⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr ⟨w ≪≫ v⟩)
  · right
    have hmult : ∀ w : SimpleClass C, Module.finrank ℂ (w.out ⟶ X ⊗ Xᘁ) =
        Module.finrank ℂ (w.out ⟶ 𝟙_ C) := by
      intro w
      rcases centralize_or_anticentralize e w.out with hc | ho
      · rcases hcen w.out inferInstance hc.symm with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
        · rw [(Linear.homCongr ℂ t (Iso.refl (X ⊗ Xᘁ))).finrank_eq, hm1,
            finrank_hom_simple_simple ℂ w.out (𝟙_ C), if_pos ⟨t⟩]
        · rw [(Linear.homCongr ℂ t (Iso.refl (X ⊗ Xᘁ))).finrank_eq, hmf,
            if_neg fun ⟨t'⟩ => hfX ⟨t'.symm⟩, finrank_hom_simple_simple ℂ w.out (𝟙_ C),
            if_neg fun ⟨t'⟩ => hne.false (t.symm ≪≫ t')]
      · rw [ho.finrank_hom_eq_zero e (hXo.centralize_tensor hX'),
          ho.finrank_hom_eq_zero e hu1]
    obtain ⟨i⟩ := nonempty_iso_of_finrank_hom_eq ℂ hmult
    have hinva : IsInvertible X :=
      (exists_exactPairing_isIso_iff X).2 ⟨Xᘁ, ⟨i⟩, ⟨(β_ _ _) ≪≫ i⟩⟩
    exact ⟨X, hXs, hXo, hnot1, hnotf, ⟨fun i => hfX ⟨i⟩⟩, hall, hinva⟩

end Parity

section Braiding

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- If every morphism `Z ⟶ W` is a multiple of one of them, two non-zero morphisms `Z ⟶ W`
that are eigenvectors of the composition with an endomorphism `T` of `W` have the same
eigenvalue. -/
theorem eq_of_comp_eq_smul {Z W : C} (g₀ : Z ⟶ W) (hspan : ∀ g : Z ⟶ W, ∃ c : ℂ, g = c • g₀)
    (T : W ⟶ W) {g g' : Z ⟶ W} (hg : g ≠ 0) (hg' : g' ≠ 0) {r r' : ℂ} (h : g ≫ T = r • g)
    (h' : g' ≫ T = r' • g') : r = r' := by
  obtain ⟨c, rfl⟩ := hspan g
  obtain ⟨c', rfl⟩ := hspan g'
  have hc : c ≠ 0 := fun h0 => hg (by rw [h0, zero_smul])
  have hc' : c' ≠ 0 := fun h0 => hg' (by rw [h0, zero_smul])
  have hg₀ : g₀ ≠ 0 := fun h0 => hg (by rw [h0, smul_zero])
  rw [Linear.smul_comp, smul_smul, mul_comm, ← smul_smul] at h h'
  have h1 : g₀ ≫ T = r • g₀ := smul_right_injective _ hc h
  have h2 : g₀ ≫ T = r' • g₀ := smul_right_injective _ hc' h'
  by_contra hne
  apply hg₀
  have h3 : (r - r') • g₀ = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
  exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)

/-- If every endomorphism of `X` is a scalar and there is no non-zero morphism `X ⟶ Y`, every
morphism from `X` to an object `W` isomorphic to a direct sum of `X` and `Y` is a multiple of
the inclusion of `X`. -/
theorem exists_eq_smul_inl_comp {X Y W : C} (b : BinaryBicone X Y) (hb : b.IsBilimit)
    (t : W ≅ b.pt) (hend : Function.Bijective (algebraMap ℂ (End X)))
    (hXY : ∀ g : X ⟶ Y, g = 0) (g : X ⟶ W) : ∃ c : ℂ, g = c • (b.inl ≫ t.inv) := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend (g ≫ t.hom ≫ b.fst)
  refine ⟨c, ?_⟩
  have h1 : g = (g ≫ t.hom) ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ t.inv := by
    rw [IsBilimit.binary_total hb]
    simp
  rw [h1, Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc (g ≫ t.hom),
    ← Category.assoc (g ≫ t.hom), ← Category.assoc (g ≫ t.hom), ← Category.assoc (g ≫ t.hom),
    hXY ((g ≫ t.hom) ≫ b.snd), zero_comp, zero_comp, add_zero, Category.assoc g, ← hc,
    Linear.smul_comp, Linear.smul_comp, Category.id_comp]

/-- If every endomorphism of `Y` is a scalar and there is no non-zero morphism `Y ⟶ X`, every
morphism from `Y` to an object `W` isomorphic to a direct sum of `X` and `Y` is a multiple of
the inclusion of `Y`. -/
theorem exists_eq_smul_inr_comp {X Y W : C} (b : BinaryBicone X Y) (hb : b.IsBilimit)
    (t : W ≅ b.pt) (hend : Function.Bijective (algebraMap ℂ (End Y)))
    (hYX : ∀ g : Y ⟶ X, g = 0) (g : Y ⟶ W) : ∃ c : ℂ, g = c • (b.inr ≫ t.inv) := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend (g ≫ t.hom ≫ b.snd)
  refine ⟨c, ?_⟩
  have h1 : g = (g ≫ t.hom) ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ t.inv := by
    rw [IsBilimit.binary_total hb]
    simp
  rw [h1, Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc (g ≫ t.hom),
    ← Category.assoc (g ≫ t.hom), ← Category.assoc (g ≫ t.hom), ← Category.assoc (g ≫ t.hom),
    hYX ((g ≫ t.hom) ≫ b.fst), zero_comp, zero_comp, zero_add, Category.assoc g, ← hc,
    Linear.smul_comp, Linear.smul_comp, Category.id_comp]

variable [MonoidalCategory C] [BraidedCategory C]

/-- The scalar by which an object braids with itself depends only on its isomorphism class. -/
theorem braiding_self_eq_smul_of_iso {X X' : C} (e : X ≅ X') {c : ℂ}
    (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) : (β_ X' X').hom = c • 𝟙 (X' ⊗ X') := by
  have h1 : (β_ X' X').hom = (e.inv ⊗ₘ e.inv) ≫ (β_ X X).hom ≫ (e.hom ⊗ₘ e.hom) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [h1, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, tensorHom_id, id_whiskerRight]

/-- An eigenvector `g : Z ⟶ X ⊗ X` of the braiding of `X` with itself is carried by an
isomorphism `X ≅ X'` to an eigenvector of the braiding of `X'` with itself, with the same
eigenvalue. -/
theorem comp_tensorHom_comp_braiding {X X' Z : C} (e : X ≅ X') {g : Z ⟶ X ⊗ X} {r : ℂ}
    (h : g ≫ (β_ X X).hom = r • g) :
    (g ≫ (e.hom ⊗ₘ e.hom)) ≫ (β_ X' X').hom = r • (g ≫ (e.hom ⊗ₘ e.hom)) := by
  rw [Category.assoc, BraidedCategory.braiding_naturality, ← Category.assoc, h,
    Linear.smul_comp]

omit [Linear ℂ C] [BraidedCategory C] in
/-- Composition with the tensor square of an isomorphism does not annihilate a non-zero
morphism. -/
theorem comp_tensorHom_ne_zero {X X' Z : C} (e : X ≅ X') {g : Z ⟶ X ⊗ X} (hg : g ≠ 0) :
    g ≫ (e.hom ⊗ₘ e.hom) ≠ 0 := by
  intro h0
  apply hg
  have h1 : g = (g ≫ (e.hom ⊗ₘ e.hom)) ≫ (e.inv ⊗ₘ e.inv) := by
    rw [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, tensorHom_id, id_whiskerRight,
      Category.comp_id]
  rw [h1, h0, zero_comp]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- If `X` and `Y` braid with themselves by the scalars `x` and `y`, and their double braiding
is the scalar `b`, then `X ⊗ Y` braids with itself by the scalar `x * y * b`. -/
theorem braiding_tensor_self_of_smul {X Y : C} {x y b : ℂ}
    (hX : (β_ X X).hom = x • 𝟙 (X ⊗ X)) (hY : (β_ Y Y).hom = y • 𝟙 (Y ⊗ Y))
    (hXY : (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 (X ⊗ Y)) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom = (x * y * b) • 𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
  have hYX : (β_ Y X).hom ≫ (β_ X Y).hom = b • 𝟙 (Y ⊗ X) := doubleBraiding_symm_of_smul hXY
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom, hX, hY]
  simp only [id_whiskerRight, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_id, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id, Category.comp_id,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp, hYX]
  simp [smul_smul, mul_comm, mul_left_comm]

/-- An object `σ` whose braiding with itself is a scalar does not have both the unit object
and an object `f` anticentralizing it as retracts of `σ ⊗ σ`, if `σ ⊗ 𝟙` and `σ ⊗ f` are not
zero: the double braiding of `σ` with `σ ⊗ σ` would be a scalar, equal to `1` on the first
retract and to `-1` on the second. -/
theorem false_of_braiding_self_eq_smul {f σ : C} {ξ : ℂ}
    (hξ : (β_ σ σ).hom = ξ • 𝟙 (σ ⊗ σ)) (ho : Anticentralize f σ)
    (r₁ : Retract (𝟙_ C) (σ ⊗ σ)) (r₂ : Retract f (σ ⊗ σ)) (h1 : 𝟙 (σ ⊗ 𝟙_ C) ≠ 0)
    (hf : 𝟙 (σ ⊗ f) ≠ 0) : False := by
  have hd : (β_ σ σ).hom ≫ (β_ σ σ).hom = (ξ * ξ) • 𝟙 (σ ⊗ σ) := by
    rw [hξ, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  have h2 := doubleBraiding_tensor_right_of_smul hd hd
  have h3 := doubleBraiding_of_retract_of_smul r₁ h2
  have h4 := doubleBraiding_of_retract_of_smul r₂ h2
  have h5 : (β_ σ f).hom ≫ (β_ f σ).hom = (-1 : ℂ) • 𝟙 (σ ⊗ f) := doubleBraiding_symm_of_smul ho
  have h6 : (β_ σ (𝟙_ C)).hom ≫ (β_ (𝟙_ C) σ).hom = 𝟙 _ := centralize_unit_right σ
  have e1 : ξ * ξ * (ξ * ξ) = 1 := by
    by_contra hne
    apply h1
    have h7 : (ξ * ξ * (ξ * ξ) - 1) • 𝟙 (σ ⊗ 𝟙_ C) = 0 := by
      rw [sub_smul, ← h3, h6, one_smul, sub_self]
    exact (smul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 hne)
  have e2 : ξ * ξ * (ξ * ξ) = -1 := by
    by_contra hne
    apply hf
    have h7 : (ξ * ξ * (ξ * ξ) - -1) • 𝟙 (σ ⊗ f) = 0 := by
      rw [sub_smul, ← h4, h5, sub_self]
    exact (smul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 hne)
  rw [e1] at e2
  norm_num at e2

end Braiding

section Extension

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : SVec.1 ⥤ M}

/-- An object is odd for a functor from super vector spaces exactly when it anticentralizes
the image of the fermion. -/
theorem isOdd_iff_anticentralize (X : M) :
    IsOdd ι X ↔ Anticentralize (ι.obj SVec.fermion) X := by
  unfold IsOdd Anticentralize
  rw [neg_smul, one_smul]

variable [ι.Braided]

/-- The image of the fermion in a minimal extension of super vector spaces is a simple
object. -/
theorem _root_.TensorCat.IsMinimalExtension.simple_fermion (hι : IsMinimalExtension ι) :
    Simple (ι.obj SVec.fermion) :=
  have := hι.isFusion
  (IsSemisimple.isSemisimpleObject (ι.obj SVec.fermion)).simple_of_bijective ℂ
    hι.bijective_algebraMap_end_fermion

/-- The image of the fermion in a minimal extension of super vector spaces centralizes
itself: its braiding with itself is `-1`. -/
theorem _root_.TensorCat.IsMinimalExtension.centralize_fermion (hι : IsMinimalExtension ι) :
    Centralize (ι.obj SVec.fermion) (ι.obj SVec.fermion) := by
  have := hι.additive
  unfold Centralize
  rw [braiding_map_fermion ι]
  simp

/-- An odd simple object of a minimal extension of super vector spaces is not isomorphic to
the unit object. -/
theorem _root_.TensorCat.IsMinimalExtension.isEmpty_iso_unit_of_isOdd
    (hι : IsMinimalExtension ι) {X : M} [Simple X] (ho : IsOdd ι X) : IsEmpty (X ≅ 𝟙_ M) := by
  have := hι.isFusion
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  exact ⟨fun i => ((isOdd_iff_anticentralize X).1 ho).not_centralize e
    ((centralize_unit_right (ι.obj SVec.fermion)).of_iso_right i.symm)⟩

/-- An odd simple object of a minimal extension of super vector spaces is not isomorphic to
the image of the fermion. -/
theorem _root_.TensorCat.IsMinimalExtension.isEmpty_iso_fermion_of_isOdd
    (hι : IsMinimalExtension ι) {X : M} [Simple X] (ho : IsOdd ι X) :
    IsEmpty (X ≅ ι.obj SVec.fermion) := by
  have := hι.isFusion
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  exact ⟨fun i => ((isOdd_iff_anticentralize X).1 ho).not_centralize e
    (hι.centralize_fermion.of_iso_right i.symm)⟩

/-- **The simple objects of a minimal extension of super vector spaces.**  Let `ψ` be the image
of the fermion in a minimal extension `M` of `sVec`.  Then either `M` has, up to isomorphism,
exactly three simple objects `𝟙`, `ψ` and an odd object `σ`, with `ψ ⊗ σ ≅ σ` and
`σ ⊗ σ ≅ 𝟙 ⊕ ψ` (Ising type); or it has exactly four, `𝟙`, `ψ`, an invertible odd object `a`
and `ψ ⊗ a` (pointed type). -/
theorem _root_.TensorCat.IsMinimalExtension.exists_ising_or_pointed
    (hι : IsMinimalExtension ι) :
    (∃ σ : M, Simple σ ∧ IsOdd ι σ ∧ IsEmpty (σ ≅ 𝟙_ M) ∧
        IsEmpty (σ ≅ ι.obj SVec.fermion) ∧
        (∀ Y : M, Simple Y →
          Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ)) ∧
        Nonempty (ι.obj SVec.fermion ⊗ σ ≅ σ) ∧
        ∃ b : BinaryBicone (𝟙_ M) (ι.obj SVec.fermion),
          Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∨
      (∃ a : M, Simple a ∧ IsOdd ι a ∧ IsEmpty (a ≅ 𝟙_ M) ∧
        IsEmpty (a ≅ ι.obj SVec.fermion) ∧ IsEmpty (ι.obj SVec.fermion ⊗ a ≅ a) ∧
        (∀ Y : M, Simple Y →
          Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ a) ∨
            Nonempty (Y ≅ ι.obj SVec.fermion ⊗ a)) ∧
        IsInvertible a) := by
  have := hι.isFusion
  have := hι.simple_fermion
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  simp only [isOdd_iff_anticentralize]
  exact Sixteen.exists_ising_or_pointed e hι.isEmpty_fermion_iso_unit hι.centralize_fermion
    (fun Z hZ h => hι.nonempty_iso_of_centralize_fermion hZ h) hι.hasTrivialMugerCenter

/-- The tensor square of an invertible odd simple object of a minimal extension of super vector
spaces is isomorphic to the unit object or to the image of the fermion. -/
theorem _root_.TensorCat.IsMinimalExtension.nonempty_tensor_self_iso_of_isOdd
    (hι : IsMinimalExtension ι) {a : M} [Simple a] (ho : IsOdd ι a) (hinv : IsInvertible a) :
    Nonempty (a ⊗ a ≅ 𝟙_ M) ∨ Nonempty (a ⊗ a ≅ ι.obj SVec.fermion) := by
  have := hι.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hs := hinv.simple_tensor_left ℂ a
  have ha := (isOdd_iff_anticentralize a).1 ho
  exact hι.nonempty_iso_of_centralize_fermion hs (ha.centralize_tensor ha).symm

/-- There is no non-zero morphism from the unit object to the image of the fermion in a
minimal extension of super vector spaces. -/
theorem _root_.TensorCat.IsMinimalExtension.hom_unit_fermion_eq_zero
    (hι : IsMinimalExtension ι) (g : 𝟙_ M ⟶ ι.obj SVec.fermion) : g = 0 := by
  have := hι.isFusion
  have := hι.simple_fermion
  have := IsLocallyFinite.hasKernels ℂ M
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  by_contra hg
  have := isIso_of_hom_simple hg
  exact hι.isEmpty_fermion_iso_unit.false (asIso g).symm

/-- There is no non-zero morphism from the image of the fermion to the unit object in a
minimal extension of super vector spaces. -/
theorem _root_.TensorCat.IsMinimalExtension.hom_fermion_unit_eq_zero
    (hι : IsMinimalExtension ι) (g : ι.obj SVec.fermion ⟶ 𝟙_ M) : g = 0 := by
  have := hι.isFusion
  have := hι.simple_fermion
  have := IsLocallyFinite.hasKernels ℂ M
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  by_contra hg
  have := isIso_of_hom_simple hg
  exact hι.isEmpty_fermion_iso_unit.false (asIso g)

/-- **The invariant in the Ising type.**  Let `σ₀` be an odd simple object of a minimal
extension of super vector spaces such that every simple object is isomorphic to `𝟙`, to the
image `ψ` of the fermion or to `σ₀`, and `σ₀ ⊗ σ₀` is a direct sum of `𝟙` and `ψ`.  If the
braiding of `σ₀` with itself acts on the two summands by `r₁` and `r₂`, every invariant `ξ` of
the extension satisfies `ξ √2 = r₁ + r₂`. -/
theorem _root_.TensorCat.IsMinimalExtension.mul_sqrt_two_eq_of_bicone
    (hι : IsMinimalExtension ι) {σ₀ : M} [Simple σ₀] (ho₀ : IsOdd ι σ₀)
    (hall : ∀ Y : M, Simple Y →
      Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ σ₀))
    (b : BinaryBicone (𝟙_ M) (ι.obj SVec.fermion)) (hb : b.IsBilimit) (t : σ₀ ⊗ σ₀ ≅ b.pt)
    {r₁ r₂ : ℂ} (h₁ : (b.inl ≫ t.inv) ≫ (β_ σ₀ σ₀).hom = r₁ • (b.inl ≫ t.inv))
    (h₂ : (b.inr ≫ t.inv) ≫ (β_ σ₀ σ₀).hom = r₂ • (b.inr ≫ t.inv)) {ξ : ℂ}
    (h : IsInvariant ι ξ) : ξ * ((Real.sqrt 2 : ℝ) : ℂ) = r₁ + r₂ := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hiso : ∀ X : M, Simple X → IsOdd ι X → Nonempty (X ≅ σ₀) := by
    intro X hX hoX
    rcases hall X hX with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h
    · exact ((hι.isEmpty_iso_unit_of_isOdd hoX).false u).elim
    · exact ((hι.isEmpty_iso_fermion_of_isOdd hoX).false u).elim
    · exact h
  have hi₀ : b.inl ≫ t.inv ≠ 0 := by
    intro h0
    apply id_nonzero (𝟙_ M)
    have h2 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inl_fst, h2, h0, zero_comp, zero_comp]
  have hj₀ : b.inr ≫ t.inv ≠ 0 := by
    intro h0
    apply id_nonzero (ι.obj SVec.fermion)
    have h2 : b.inr = (b.inr ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inr_snd, h2, h0, zero_comp, zero_comp]
  rcases h with ⟨a, ha, hoa, hβ⟩ | ⟨σ, i, j, s₁, s₂, hσ, hoσ, hi, hj, hs₁, hs₂, hξ⟩
  · exfalso
    obtain ⟨φ⟩ := hiso a ha hoa
    refine false_of_braiding_self_eq_smul (braiding_self_eq_smul_of_iso φ hβ)
      ((isOdd_iff_anticentralize σ₀).1 ho₀) ⟨b.inl ≫ t.inv, t.hom ≫ b.fst, by simp⟩
      ⟨b.inr ≫ t.inv, t.hom ≫ b.snd, by simp⟩ (fun h0 => ?_) (fun h0 => ?_)
    · exact not_isZero_tensor_of_isFusion ℂ (Simple.not_isZero σ₀) (Simple.not_isZero (𝟙_ M))
        ((IsZero.iff_id_eq_zero _).2 h0)
    · exact not_isZero_tensor_of_isFusion ℂ (Simple.not_isZero σ₀)
        (Simple.not_isZero (ι.obj SVec.fermion)) ((IsZero.iff_id_eq_zero _).2 h0)
  · obtain ⟨φ⟩ := hiso σ hσ hoσ
    have e₁ : s₁ = r₁ := eq_of_comp_eq_smul (b.inl ≫ t.inv)
      (exists_eq_smul_inl_comp b hb t (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M))
        hι.hom_unit_fermion_eq_zero) (β_ σ₀ σ₀).hom (comp_tensorHom_ne_zero φ hi) hi₀
      (comp_tensorHom_comp_braiding φ hs₁) h₁
    have e₂ : s₂ = r₂ := eq_of_comp_eq_smul (b.inr ≫ t.inv)
      (exists_eq_smul_inr_comp b hb t
        (IsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj SVec.fermion))
        hι.hom_fermion_unit_eq_zero) (β_ σ₀ σ₀).hom (comp_tensorHom_ne_zero φ hj) hj₀
      (comp_tensorHom_comp_braiding φ hs₂) h₂
    rw [hξ, e₁, e₂]

/-- **The invariant in the pointed type.**  Let `a₀` be an invertible odd simple object of a
minimal extension of super vector spaces such that every simple object is isomorphic to `𝟙`,
to the image `ψ` of the fermion, to `a₀` or to `ψ ⊗ a₀`.  If `a₀` braids with itself by the
scalar `c`, every invariant of the extension is `c`. -/
theorem _root_.TensorCat.IsMinimalExtension.eq_of_braiding_self_eq_smul
    (hι : IsMinimalExtension ι) {a₀ : M} [Simple a₀] (ho₀ : IsOdd ι a₀) (hinv : IsInvertible a₀)
    (hall : ∀ Y : M, Simple Y →
      Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ι.obj SVec.fermion) ∨ Nonempty (Y ≅ a₀) ∨
        Nonempty (Y ≅ ι.obj SVec.fermion ⊗ a₀))
    {c : ℂ} (hc : (β_ a₀ a₀).hom = c • 𝟙 (a₀ ⊗ a₀)) {ξ : ℂ} (h : IsInvariant ι ξ) : ξ = c := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have := hι.additive
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := IsLocallyFinite.hasKernels ℂ M
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  obtain ⟨e⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have hinvψ : IsInvertible (ι.obj SVec.fermion) :=
    (exists_exactPairing_isIso_iff _).2 ⟨_, ⟨e⟩, ⟨e⟩⟩
  have hβψ : (β_ (ι.obj SVec.fermion) (ι.obj SVec.fermion)).hom =
      (-1 : ℂ) • 𝟙 (ι.obj SVec.fermion ⊗ ι.obj SVec.fermion) := by
    rw [braiding_map_fermion ι, neg_smul, one_smul]
  have hψa : (β_ (ι.obj SVec.fermion ⊗ a₀) (ι.obj SVec.fermion ⊗ a₀)).hom =
      c • 𝟙 ((ι.obj SVec.fermion ⊗ a₀) ⊗ (ι.obj SVec.fermion ⊗ a₀)) := by
    have h1 := braiding_tensor_self_of_smul hβψ hc ((isOdd_iff_anticentralize a₀).1 ho₀)
    rwa [show (-1 * c * -1 : ℂ) = c by ring] at h1
  have hiso : ∀ X : M, Simple X → IsOdd ι X →
      Nonempty (X ≅ a₀) ∨ Nonempty (X ≅ ι.obj SVec.fermion ⊗ a₀) := by
    intro X hX hoX
    rcases hall X hX with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | h
    · exact ((hι.isEmpty_iso_unit_of_isOdd hoX).false u).elim
    · exact ((hι.isEmpty_iso_fermion_of_isOdd hoX).false u).elim
    · exact h
  rcases h with ⟨a, ha, hoa, hβ⟩ | ⟨σ, i, j, s₁, s₂, hσ, hoσ, hi, hj, hs₁, hs₂, hξ⟩
  · have h2 : (β_ a a).hom = c • 𝟙 (a ⊗ a) := by
      rcases hiso a ha hoa with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact braiding_self_eq_smul_of_iso φ.symm hc
      · exact braiding_self_eq_smul_of_iso φ.symm hψa
    rw [hβ] at h2
    by_contra hne
    have h3 : (ξ - c) • 𝟙 (a ⊗ a) = 0 := by rw [sub_smul, h2, sub_self]
    exact not_isZero_tensor_of_isFusion ℂ (Simple.not_isZero a) (Simple.not_isZero a)
      ((IsZero.iff_id_eq_zero _).2 ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)))
  · exfalso
    have hss : Simple (σ ⊗ σ) := by
      rcases hiso σ hσ hoσ with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · have := hinv.simple_tensor_left ℂ a₀
        exact Simple.of_iso (φ ⊗ᵢ φ)
      · have := hinvψ.simple_tensor_left ℂ a₀
        have := hinvψ.simple_tensor_right ℂ (ι.obj SVec.fermion ⊗ a₀)
        have := hinv.simple_tensor_right ℂ ((ι.obj SVec.fermion ⊗ a₀) ⊗ ι.obj SVec.fermion)
        exact Simple.of_iso ((φ ⊗ᵢ φ) ≪≫
          (α_ (ι.obj SVec.fermion ⊗ a₀) (ι.obj SVec.fermion) a₀).symm)
    have := isIso_of_hom_simple hi
    have := isIso_of_hom_simple hj
    exact hι.isEmpty_fermion_iso_unit.false (asIso j ≪≫ (asIso i).symm)

/-- **A minimal extension of super vector spaces has a braiding invariant.**  In the Ising
type it is `(r₁ + r₂) / √2` for the scalars by which the braiding of the odd simple object `σ`
with itself acts on the two summands of `σ ⊗ σ`; in the pointed type it is the scalar by which
an odd simple object braids with itself. -/
theorem _root_.TensorCat.IsMinimalExtension.exists_isInvariant (hι : IsMinimalExtension ι) :
    ∃ ξ : ℂ, IsInvariant ι ξ := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, ho, -, -, -, -, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, -, -, -, -, hinv⟩
  · -- Ising type
    have hi : b.inl ≫ t.inv ≠ 0 := by
      intro h0
      apply id_nonzero (𝟙_ M)
      have h2 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inl_fst, h2, h0, zero_comp, zero_comp]
    have hj : b.inr ≫ t.inv ≠ 0 := by
      intro h0
      apply id_nonzero (ι.obj SVec.fermion)
      have h2 : b.inr = (b.inr ≫ t.inv) ≫ t.hom := by simp
      rw [← b.inr_snd, h2, h0, zero_comp, zero_comp]
    obtain ⟨r₁, hr₁⟩ := exists_eq_smul_inl_comp b hb t
      (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M)) hι.hom_unit_fermion_eq_zero
      ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom)
    obtain ⟨r₂, hr₂⟩ := exists_eq_smul_inr_comp b hb t
      (IsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj SVec.fermion))
      hι.hom_fermion_unit_eq_zero ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom)
    exact ⟨(r₁ + r₂) / ((Real.sqrt 2 : ℝ) : ℂ), Or.inr ⟨σ, b.inl ≫ t.inv, b.inr ≫ t.inv, r₁, r₂,
      hσ, ho, hi, hj, hr₁, hr₂, div_mul_cancel₀ _ hs2⟩⟩
  · -- pointed type
    have := hinv.simple_tensor_left ℂ a
    obtain ⟨ξ, hξ⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ (a ⊗ a))
      (β_ a a).hom
    exact ⟨ξ, Or.inl ⟨a, ha, ho, hξ.symm⟩⟩

/-- **A minimal extension of super vector spaces has at most one braiding invariant.** -/
theorem _root_.TensorCat.IsMinimalExtension.isInvariant_unique (hι : IsMinimalExtension ι)
    {ξ ξ' : ℂ} (h : IsInvariant ι ξ) (h' : IsInvariant ι ξ') : ξ = ξ' := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  rcases hι.exists_ising_or_pointed with
    ⟨σ₀, hσ₀, ho₀, -, -, hall, -, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a₀, ha₀, ho₀, -, -, -, hall, hinv⟩
  · obtain ⟨r₁, hr₁⟩ := exists_eq_smul_inl_comp b hb t
      (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ M)) hι.hom_unit_fermion_eq_zero
      ((b.inl ≫ t.inv) ≫ (β_ σ₀ σ₀).hom)
    obtain ⟨r₂, hr₂⟩ := exists_eq_smul_inr_comp b hb t
      (IsLocallyFinite.bijective_algebraMap_end ℂ (ι.obj SVec.fermion))
      hι.hom_fermion_unit_eq_zero ((b.inr ≫ t.inv) ≫ (β_ σ₀ σ₀).hom)
    exact mul_right_cancel₀ hs2
      ((hι.mul_sqrt_two_eq_of_bicone ho₀ hall b hb t hr₁ hr₂ h).trans
        (hι.mul_sqrt_two_eq_of_bicone ho₀ hall b hb t hr₁ hr₂ h').symm)
  · have := hinv.simple_tensor_left ℂ a₀
    obtain ⟨c, hc⟩ := exists_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end ℂ (a₀ ⊗ a₀)) (β_ a₀ a₀).hom
    exact (hι.eq_of_braiding_self_eq_smul ho₀ hinv hall hc.symm h).trans
      (hι.eq_of_braiding_self_eq_smul ho₀ hinv hall hc.symm h').symm

/-- In a minimal extension of super vector spaces with invariant `ξ`, every invertible odd
simple object braids with itself by the scalar `ξ`. -/
theorem _root_.TensorCat.IsMinimalExtension.braiding_self_eq_smul_of_isInvariant
    (hι : IsMinimalExtension ι) {ξ : ℂ} (h : IsInvariant ι ξ) {a : M} [Simple a]
    (ho : IsOdd ι a) (hinv : IsInvertible a) : (β_ a a).hom = ξ • 𝟙 (a ⊗ a) := by
  have := hι.isFusion
  have := hinv.simple_tensor_left ℂ a
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ (a ⊗ a))
    (β_ a a).hom
  rw [hι.isInvariant_unique h (Or.inl ⟨a, inferInstance, ho, hc.symm⟩), hc]

/-- In a minimal extension of super vector spaces with invariant `ξ`, let `σ` be an odd simple
object and `i : 𝟙 ⟶ σ ⊗ σ`, `j : ψ ⟶ σ ⊗ σ` non-zero morphisms, for `ψ` the image of the
fermion, on which the braiding of `σ` with itself acts by the scalars `r₁` and `r₂`.  Then
`ξ √2 = r₁ + r₂`, whatever the choices. -/
theorem _root_.TensorCat.IsMinimalExtension.mul_sqrt_two_eq_of_isInvariant
    (hι : IsMinimalExtension ι) {ξ : ℂ} (h : IsInvariant ι ξ) {σ : M} [Simple σ]
    (ho : IsOdd ι σ) {i : 𝟙_ M ⟶ σ ⊗ σ} {j : ι.obj SVec.fermion ⟶ σ ⊗ σ} {r₁ r₂ : ℂ}
    (hi : i ≠ 0) (hj : j ≠ 0) (h₁ : i ≫ (β_ σ σ).hom = r₁ • i)
    (h₂ : j ≫ (β_ σ σ).hom = r₂ • j) : ξ * ((Real.sqrt 2 : ℝ) : ℂ) = r₁ + r₂ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [hι.isInvariant_unique h (Or.inr ⟨σ, i, j, r₁, r₂, inferInstance, ho, hi, hj, h₁, h₂,
    div_mul_cancel₀ _ hs2⟩), div_mul_cancel₀ _ hs2]

end Extension

end TensorCat.Sixteen
