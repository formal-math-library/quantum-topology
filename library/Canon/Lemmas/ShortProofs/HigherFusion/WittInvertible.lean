import Canon.Lemmas.ShortProofs.HigherFusion.InvertibleContext

/-!
# The bimodules of a Morita context are invertible

A linear 2-category with semisimple categories of 1-morphisms and adjoints is generated under
sums and condensations by every family of objects that detects it.  In a Morita context every
nonzero object `x` between two objects `i` and `j` with right dual `y` therefore has the unit of
`i` as a condensate of `x ⊗ y`, generates the 2-category of morphisms from `i` to `j`, and the
tensor products through `j` generate the endomorphisms of `i`: the composites of the bimodules
are dominant, as they are for invertible bimodules.

## Main results

* `ShortProofs.HigherFusion.WittInvertible.generates_of_detectedBy`: detection gives generation.
* `ShortProofs.HigherFusion.WittInvertible.isCondensate_unit`: a unit is a condensate of `x ⊗ y`.
* `ShortProofs.HigherFusion.WittInvertible.generates_single`: one nonzero object generates.
* `ShortProofs.HigherFusion.WittInvertible.generates_tensor`: composition is dominant.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion

namespace ShortProofs.HigherFusion.WittInvertible

variable {k : Type w} [Field k]

/-- A nonzero morphism between simple objects of a presemisimple category is invertible. -/
theorem isIso_of_ne_zero {C : Type*} [Category C] [Preadditive C] [IsPresemisimple C] {X Y : C}
    [Simple X] [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  have : Mono f := Preadditive.mono_of_cancel_zero f fun {W} g hg => by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject W
    have h0 : e.hom ≫ g = 0 := hb.isColimit.hom_ext fun ⟨t⟩ => by
      have := hS t
      by_contra ht
      refine IsPresemisimple.comp_ne_zero (f := b.ι t ≫ e.hom ≫ g)
        (fun h' => ht (h'.trans Limits.comp_zero.symm)) hf ?_
      rw [Category.assoc, Category.assoc, hg, comp_zero, comp_zero]
    rw [← e.inv_hom_id_assoc g, h0, comp_zero]
  exact isIso_of_mono_of_nonzero hf

/-- A nonzero morphism out of a simple object of a presemisimple category is a split
monomorphism. -/
theorem exists_retraction_of_simple {C : Type*} [Category C] [Preadditive C] [IsPresemisimple C]
    {S X : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) : ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  obtain ⟨t, ht⟩ : ∃ t, f ≫ e.inv ≫ b.π t ≠ 0 := by
    by_contra! hall
    have h0 : f ≫ e.inv = 0 := hb.isLimit.hom_ext fun ⟨t⟩ => by simpa using hall t
    exact hf (by rw [← Category.comp_id f, ← e.inv_hom_id, reassoc_of% h0, zero_comp])
  have := hT t
  have := isIso_of_ne_zero ht
  exact ⟨e.inv ≫ b.π t ≫ inv (f ≫ e.inv ≫ b.π t), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (f ≫ e.inv ≫ b.π t)⟩

variable {B : LinearTwoCat.{w, u} k}

/-- A left adjoint is zero against a 1-morphism when the unit is zero against it. -/
theorem isZero_comp_of_whiskerLeft_unit {a y c : B} (S : a ⟶ y) {f : y ⟶ c} {g : c ⟶ y}
    (A : f ⊣ g) (h : S ◁ A.unit = 0) : IsZero (S ≫ f) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h0 : S ◁ (A.unit ▷ f) = 0 := by
    have h1 : (0 : S ≫ 𝟙 y ⟶ S ≫ f ≫ g) ▷ f = 0 := by
      simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k)
        (0 : S ≫ 𝟙 y ⟶ S ≫ f ≫ g) f
    rw [← cancel_epi (α_ S (𝟙 y) f).hom, ← cancel_mono (α_ S (f ≫ g) f).inv]
    simp only [comp_zero, zero_comp, Category.assoc]
    rw [← whisker_assoc, h, h1]
  have ht : S ◁ Bicategory.leftZigzag A.unit A.counit = S ◁ ((λ_ f).hom ≫ (ρ_ f).inv) :=
    congrArg (S ◁ ·) A.left_triangle
  rw [Bicategory.leftZigzag] at ht
  simp only [bicategoricalComp, Bicategory.whiskerLeft_comp, h0, zero_comp] at ht
  calc 𝟙 (S ≫ f) = S ◁ (λ_ f).inv ≫ (S ◁ (λ_ f).hom ≫ S ◁ (ρ_ f).inv) ≫ S ◁ (ρ_ f).hom := by
        simp [← Bicategory.whiskerLeft_comp]
    _ = 0 := by rw [← ht]; simp

/-- In a linear 2-category with semisimple categories of 1-morphisms and adjoints, a family that
detects generates under sums and condensations. -/
theorem generates_of_detectedBy (hss : ∀ a b : B, IsSemisimpleCategory (a ⟶ b))
    (hadj : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) {α : Sort*} {p : α → B}
    (hp : B.DetectedBy p) : B.Generates p := by
  intro y
  have := hss y y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 y)
  have key : ∀ t, ∃ (a : α) (f : y ⟶ p a) (g : p a ⟶ y) (s : 𝟙 y ⟶ f ≫ g)
      (r : f ≫ g ⟶ 𝟙 y), s ≫ r = e.inv ≫ b.π t ≫ b.ι t ≫ e.hom := by
    intro t
    have := hS t
    obtain ⟨a, f, hf⟩ : ∃ a, ∃ f : y ⟶ p a, ¬ IsZero (S t ≫ f) := by
      by_contra! hall
      exact Simple.not_isZero (S t) (hp (S t) hall)
    obtain ⟨g, ⟨A⟩⟩ := (hadj f).1
    have hφ : (ρ_ (S t)).inv ≫ S t ◁ A.unit ≠ 0 := fun h0 => hf <|
      isZero_comp_of_whiskerLeft_unit (S t) A (by
        rw [← (ρ_ (S t)).hom_inv_id_assoc (S t ◁ A.unit), h0, comp_zero])
    obtain ⟨ret, hret⟩ := exists_retraction_of_simple hφ
    let inc : S t ⟶ 𝟙 y := b.ι t ≫ e.hom
    let pr : 𝟙 y ⟶ S t := e.inv ≫ b.π t
    refine ⟨a, f, g, pr ≫ ((ρ_ (S t)).inv ≫ S t ◁ A.unit) ≫ inc ▷ (f ≫ g) ≫ (λ_ _).hom,
      (λ_ _).inv ≫ pr ▷ (f ≫ g) ≫ ret ≫ inc, ?_⟩
    have hip : inc ≫ pr = 𝟙 (S t) := by simp [inc, pr, bicone_ι_π_self]
    calc (pr ≫ ((ρ_ (S t)).inv ≫ S t ◁ A.unit) ≫ inc ▷ (f ≫ g) ≫ (λ_ _).hom) ≫
          (λ_ _).inv ≫ pr ▷ (f ≫ g) ≫ ret ≫ inc
        = pr ≫ ((ρ_ (S t)).inv ≫ S t ◁ A.unit) ≫ (inc ≫ pr) ▷ (f ≫ g) ≫ ret ≫ inc := by simp
      _ = pr ≫ (((ρ_ (S t)).inv ≫ S t ◁ A.unit) ≫ ret) ≫ inc := by simp [hip]
      _ = e.inv ≫ b.π t ≫ b.ι t ≫ e.hom := by rw [hret]; simp [inc, pr]
  choose a f g s r hsr using key
  refine ⟨n, a, f, g, s, r, ?_⟩
  calc ∑ t, s t ≫ r t = e.inv ≫ (∑ t, b.π t ≫ b.ι t) ≫ e.hom := by
        simp [hsr, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 (𝟙 y) := by rw [IsBilimit.total hb]; simp

/-- A family that generates detects. -/
theorem detectedBy_of_generates {α : Sort*} {p : α → B} (hp : B.Generates p) :
    B.DetectedBy p := by
  intro y' y h H
  obtain ⟨n, a, f, g, s, r, hsum⟩ := hp y
  let L := AddMonoidHom.mk' (fun η : 𝟙 y ⟶ 𝟙 y => h ◁ η)
    (LocallyLinear.whiskerLeft_add (k := k) h)
  have hz : h ◁ (∑ t, s t ≫ r t) = 0 := by
    rw [show h ◁ (∑ t, s t ≫ r t) = L (∑ t, s t ≫ r t) from rfl, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 : IsZero (h ≫ f t ≫ g t) := by
      rw [← Category.assoc]
      exact LinearTwoCat.isZero_comp_right (g t) (H (a t) (f t))
    simp [L, h1.eq_of_tgt (h ◁ s t) 0]
  rw [hsum, Bicategory.whiskerLeft_id] at hz
  exact ((IsZero.iff_id_eq_zero _).2 hz).of_iso (ρ_ h).symm

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {ι : Type} {X : CentralCat.{w, u} k ι E}
  {i j l : ι}

/-- The unit of each object generates the endomorphisms of the object. -/
theorem generates_unit (h : InvertibleContext k X) (i : ι) :
    (X.toGrayCat.hom i i).Generates fun _ : PUnit.{1} => X.toGrayCat.unit i :=
  generates_of_detectedBy (fun a b => (h.isFiniteSemisimple i i a b).1)
    (fun f => h.hasAdjoints f) (h.detectedByUnit i)

/-- The unit of `i` is a condensate of `x ⊗ y` when `y` is a right dual of a nonzero `x`. -/
theorem isCondensate_unit (h : InvertibleContext k X) {x : X.toGrayCat.hom i j}
    {y : X.toGrayCat.hom j i} (hxy : X.toGrayCat.IsDualPair x y) (hx : ¬ IsZero (𝟙 x)) :
    (X.toGrayCat.hom i i).IsCondensate (fun _ : PUnit.{1} => X.toGrayCat.tensor x y)
      (X.toGrayCat.unit i) := by
  have := h.isFusion i
  exact FusionTwo.isCondensate_unit_dual X.toGrayCat (fun f => h.hasAdjoints f) hx hxy

/-- A nonzero object has a nonzero right dual. -/
theorem not_isZero_id_dual {x : X.toGrayCat.hom i j} {y : X.toGrayCat.hom j i}
    (hxy : X.toGrayCat.IsDualPair x y) (hx : ¬ IsZero (𝟙 x)) : ¬ IsZero (𝟙 y) := by
  let D := X.toGrayCat
  obtain ⟨ev, coev, ⟨z⟩, -⟩ := hxy
  intro hy
  have hxy' : IsZero (𝟙 (D.tensor x y)) := by
    have := ((D.left x).linear y y).1
    rw [← (D.left x).map_id y]
    exact CategoryTheory.Functor.map_isZero _ hy
  have hc : IsZero coev :=
    (LinearTwoCat.isZero_comp_left coev hxy').of_iso (eqToIso (Strict.comp_id coev).symm)
  have := ((D.right x).linear (D.unit i) (D.tensor x y)).1
  exact hx (IsZero.of_iso (LinearTwoCat.isZero_comp_left _
    (LinearTwoCat.isZero_comp_right _ (CategoryTheory.Functor.map_isZero _ hc))) z.symm)

/-- One nonzero object generates the morphisms between its two objects. -/
theorem generates_single (h : InvertibleContext k X) (x : X.toGrayCat.hom i j)
    (hx : ¬ IsZero (𝟙 x)) :
    (X.toGrayCat.hom i j).Generates fun _ : PUnit.{1} => x := by
  obtain ⟨⟨y, hxy⟩, -⟩ := h.hasDuals x
  have h1 : (X.toGrayCat.hom i j).Generates
      fun v => X.toGrayCat.tensor x (X.toGrayCat.tensor y v) := fun v => by
    have h1 := (isCondensate_unit h hxy hx).map (X.toGrayCat.right v)
    simp only [X.toGrayCat.unit_tensor, X.toGrayCat.tensor_assoc] at h1
    obtain ⟨m, a, f, g, s, r, hsum⟩ := h1
    exact ⟨m, fun _ => v, f, g, s, r, hsum⟩
  refine h1.trans fun v => ?_
  have h2 := (generates_unit h j (X.toGrayCat.tensor y v)).map (X.toGrayCat.left x)
  simpa only [X.toGrayCat.tensor_unit] using h2

/-- Composition through any object is dominant. -/
theorem generates_tensor (h : InvertibleContext k X) (i j l : ι) :
    (X.toGrayCat.hom i l).Generates
      fun p : X.toGrayCat.hom i j × X.toGrayCat.hom j l => X.toGrayCat.tensor p.1 p.2 := by
  intro v
  obtain ⟨x, hx⟩ := h.exists_not_isZero i j
  obtain ⟨⟨y, hxy⟩, -⟩ := h.hasDuals x
  have h1 := (isCondensate_unit h hxy hx).map (X.toGrayCat.right v)
  simp only [X.toGrayCat.unit_tensor, X.toGrayCat.tensor_assoc] at h1
  obtain ⟨m, a, f, g, s, r, hsum⟩ := h1
  exact ⟨m, fun _ => (x, X.toGrayCat.tensor y v), f, g, s, r, hsum⟩

end ShortProofs.HigherFusion.WittInvertible
