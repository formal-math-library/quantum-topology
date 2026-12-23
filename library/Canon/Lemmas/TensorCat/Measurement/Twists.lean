import Canon.Lemmas.TensorCat.Measurement.Layout

/-!
# Half and full twists by teleportations

A vacuum pair `a`, `b` stands in front of the strands of the encoded state. If protocols of
pairwise measurements teleport `a` across this pair in both directions, then a protocol carries
the prepared pair to itself with the first two strands of the encoded state exchanged, when both
have the charge `a`. If moreover the double crossing of the partner of a vacuum pair with a
further strand can be undone by measurements, the same holds for the double crossing of a strand
`a` with any strand.

* `TensorCat.Measurement.Teleports`: teleportation across the pair, in both directions.
* `TensorCat.Measurement.Resets`: a double crossing next to a vacuum pair is measured away.
* `TensorCat.Measurement.carried_halfTwist`, `carried_halfTwist_inv`: the exchanges.
* `TensorCat.Measurement.carried_fullTwist`: the double crossings.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [DaggerCategory C] {Z : Type*} [Fintype Z]

/-- Teleportation across a vacuum pair: with three strands `a b a` in front, protocols of
pairwise measurements move the vacuum pair from the first two to the last two and back. -/
def Teleports (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) {a b : C} (u : 𝟙_ C ⟶ a ⊗ b)
    (w : 𝟙_ C ⟶ b ⊗ a) : Prop :=
  ∀ l : List C,
    Carried P (a :: b :: a :: l) (X := a ⊗ strands l) (pairFirst u (a ⊗ strands l))
        (a ◁ pairFirst w (strands l)) ∧
      Carried P (a :: b :: a :: l) (X := a ⊗ strands l) (a ◁ pairFirst w (strands l))
        (pairFirst u (a ⊗ strands l))

/-- The double crossing `M` of the second strand of a vacuum pair with the strand behind it is
measured away. -/
def Resets (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) {a b x : C} (w : 𝟙_ C ⟶ b ⊗ a)
    (M : a ⊗ x ⟶ a ⊗ x) : Prop :=
  ∀ l : List C, Carried P (b :: a :: x :: l) (X := x ⊗ strands l)
    (pairFirst w (x ⊗ strands l) ≫ b ◁ atFirst M (strands l)) (pairFirst w (x ⊗ strands l))

variable [IsFusion ℂ C] [IsUnitaryBraidedFusion C] {P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)}

/-- The exchange by crossings `c : a a → a a` and `d : a b → b a` of one kind, which slide over
the pair `u`: a protocol carries the prepared pair to itself with `c'`, the inverse of `c`, done
to the encoded state. -/
theorem carried_halfTwist_aux (hP : IsPairFamily P) {a b : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C))
    (hT : Teleports P u w) {c c' : a ⊗ a ⟶ a ⊗ a} {d : a ⊗ b ⟶ b ⊗ a} {ω : ℂ} (hω : ω ≠ 0)
    (hd : u ≫ d = ω • w) (hc : c' ≫ c = 𝟙 (a ⊗ a)) (hc' : c' ≫ dagger c' = 𝟙 (a ⊗ a))
    (l : List C) (hfc : ∀ m, Frame (a :: a :: m) (a :: a :: m) (atFirst c (strands m)))
    (hfd : ∀ m, Frame (a :: b :: m) (b :: a :: m) (atFirst d (strands m)))
    (hslide : a ◁ pairFirst u (a ⊗ strands l) ≫ atFirst c (b ⊗ (a ⊗ strands l)) ≫
      a ◁ atFirst d (a ⊗ strands l) = pairFirst u (a ⊗ (a ⊗ strands l)))
    (hX : 𝟙 (a ⊗ (a ⊗ strands l)) ≠ 0) :
    Carried P (a :: b :: a :: a :: l) (X := a ⊗ (a ⊗ strands l))
      (pairFirst u (a ⊗ (a ⊗ strands l)))
      (atFirst c' (strands l) ≫ pairFirst u (a ⊗ (a ⊗ strands l))) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h₁ := (hT (a :: l)).1
  have hg : Frame (a :: a :: b :: a :: l) (a :: b :: a :: a :: l)
      (a ◁ atFirst d (a ⊗ strands l)) := Frame.cons a (hfd (a :: l))
  have hsrc : a ◁ pairFirst u (a ⊗ strands l) ≫ a ◁ atFirst d (a ⊗ strands l) =
      ω • (a ◁ pairFirst w (a ⊗ strands l)) := by
    rw [← whiskerLeft_comp, pairFirst_atFirst, hd]
    simp [pairFirst, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
  have h₂ := ((hT l).1.cons a).frame hg
  rw [hsrc] at h₂
  have h₂ := h₂.smul ω⁻¹ one_ne_zero
  rw [one_smul, smul_smul, inv_mul_cancel₀ hω, one_smul] at h₂
  have hL : atFirst c' (strands l) ≫ dagger (atFirst c' (strands l)) =
      𝟙 (a ⊗ (a ⊗ strands l)) := atFirst_comp_dagger hc' _
  have h₃ := (((hT l).2.cons a).precomp _ hL).frame (Frame.comp (hfc (b :: a :: l)) hg)
  have hmid : (atFirst c' (strands l) ≫ a ◁ a ◁ pairFirst w (strands l)) ≫
      atFirst c (b ⊗ (a ⊗ strands l)) ≫ a ◁ atFirst d (a ⊗ strands l) =
        a ◁ a ◁ pairFirst w (strands l) ≫ a ◁ atFirst d (a ⊗ strands l) := by
    rw [Category.assoc, atFirst_naturality_assoc, atFirst_comp_assoc, hc, atFirst_id,
      Category.id_comp]
  rw [hmid, Category.assoc (atFirst c' (strands l)), hslide] at h₃
  have hw' := whiskerLeft_comp_dagger (a := a) (pairFirst_comp_dagger hw (a ⊗ strands l))
  refine (h₁.trans hP h₂ (pairFirst_comp_dagger hu _) hw' hX).trans hP h₃
    (pairFirst_comp_dagger hu _) ?_ hX
  rw [dagger_comp, Category.assoc, reassoc_of% hg.unitary.1]
  exact whiskerLeft_comp_dagger (whiskerLeft_comp_dagger (pairFirst_comp_dagger hw _))

/-- A protocol exchanges the first two strands of the encoded state, both of charge `a`, by the
inverse of the braiding. -/
theorem carried_halfTwist_inv (hP : IsPairFamily P) {a b : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C))
    (hT : Teleports P u w) {ω : ℂ} (hω : ω ≠ 0) (hd : u ≫ (β_ a b).hom = ω • w)
    (l : List C) (hX : 𝟙 (a ⊗ (a ⊗ strands l)) ≠ 0) :
    Carried P (a :: b :: a :: a :: l) (X := a ⊗ (a ⊗ strands l))
      (pairFirst u (a ⊗ (a ⊗ strands l)))
      (atFirst (β_ a a).inv (strands l) ≫ pairFirst u (a ⊗ (a ⊗ strands l))) :=
  carried_halfTwist_aux hP hu hw hT hω hd (Iso.inv_hom_id _)
    (by rw [dagger_inv_of_dagger_hom _ (IsUnitaryBraidedFusion.dagger_braiding a a),
      Iso.inv_hom_id])
    l (fun m => Frame.cross a a m) (fun m => Frame.cross a b m)
    (slide_braiding u a (a ⊗ strands l)) hX

/-- A protocol exchanges the first two strands of the encoded state, both of charge `a`, by the
braiding. -/
theorem carried_halfTwist (hP : IsPairFamily P) {a b : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C))
    (hT : Teleports P u w) {ω : ℂ} (hω : ω ≠ 0) (hd : u ≫ (β_ b a).inv = ω • w)
    (l : List C) (hX : 𝟙 (a ⊗ (a ⊗ strands l)) ≠ 0) :
    Carried P (a :: b :: a :: a :: l) (X := a ⊗ (a ⊗ strands l))
      (pairFirst u (a ⊗ (a ⊗ strands l)))
      (atFirst (β_ a a).hom (strands l) ≫ pairFirst u (a ⊗ (a ⊗ strands l))) :=
  carried_halfTwist_aux hP hu hw hT hω hd (Iso.hom_inv_id _)
    (by rw [IsUnitaryBraidedFusion.dagger_braiding, Iso.hom_inv_id])
    l (fun m => Frame.crossInv a a m) (fun m => Frame.crossInv a b m)
    (slide_braiding_inv u a (a ⊗ strands l)) hX

/-- A double crossing `M` of the strands `a`, `x`, with inverse `N`: if it is measured away next
to a vacuum pair, a protocol carries the prepared pair to itself with `N` done to the encoded
state. -/
theorem carried_fullTwist (hP : IsPairFamily P) {a b x : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) {w : 𝟙_ C ⟶ b ⊗ a} (hw : w ≫ dagger w = 𝟙 (𝟙_ C))
    (hT : Teleports P u w) {M N : a ⊗ x ⟶ a ⊗ x} (hR : Resets P w M)
    (hNM : N ≫ M = 𝟙 (a ⊗ x)) (hN : N ≫ dagger N = 𝟙 (a ⊗ x))
    (hM : ∀ m, Frame (a :: x :: m) (a :: x :: m) (atFirst M (strands m)))
    (l : List C) (hX : 𝟙 (a ⊗ (x ⊗ strands l)) ≠ 0) :
    Carried P (a :: b :: a :: x :: l) (X := a ⊗ (x ⊗ strands l))
      (pairFirst u (a ⊗ (x ⊗ strands l)))
      (atFirst N (strands l) ≫ pairFirst u (a ⊗ (x ⊗ strands l))) := by
  have hL : atFirst N (strands l) ≫ dagger (atFirst N (strands l)) =
      𝟙 (a ⊗ (x ⊗ strands l)) := atFirst_comp_dagger hN _
  have hF : Frame (a :: b :: a :: x :: l) (a :: b :: a :: x :: l)
      (a ◁ b ◁ atFirst M (strands l)) := Frame.cons a (Frame.cons b (hM l))
  have h₁ := ((hT (x :: l)).1.precomp _ hL).frame hF
  rw [Category.assoc (atFirst N (strands l)), ← pairFirst_naturality, atFirst_comp_assoc, hNM,
    atFirst_id, Category.id_comp, Category.assoc, ← whiskerLeft_comp] at h₁
  have h₂ := ((hR l).cons a).precomp _ hL
  have h₃ := (hT (x :: l)).2.precomp _ hL
  have hiso : ∀ {Y : C} {f : a ⊗ (x ⊗ strands l) ⟶ Y}, f ≫ dagger f = 𝟙 _ →
      (atFirst N (strands l) ≫ f) ≫ dagger (atFirst N (strands l) ≫ f) = 𝟙 _ := by
    intro Y f hf
    rw [dagger_comp, Category.assoc, reassoc_of% hf, hL]
  refine ((h₁.trans hP h₂ (pairFirst_comp_dagger hu _) ?_ hX).trans hP h₃
    (pairFirst_comp_dagger hu _) (hiso (whiskerLeft_comp_dagger (pairFirst_comp_dagger hw _))) hX)
  refine hiso (whiskerLeft_comp_dagger ?_)
  rw [dagger_comp, Category.assoc]
  have hb : b ◁ atFirst M (strands l) ≫ dagger (b ◁ atFirst M (strands l)) = 𝟙 _ :=
    whiskerLeft_comp_dagger (hM l).unitary.1
  rw [reassoc_of% hb]
  exact pairFirst_comp_dagger hw _

end TensorCat.Measurement
