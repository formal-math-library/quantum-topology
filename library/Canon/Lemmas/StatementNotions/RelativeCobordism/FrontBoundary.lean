/-
The front boundaries of 2-handlebodies.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.FurtherTheory.HandleSlide.Braided
import Canon.Lemmas.FurtherTheory.HandleSlide.Crossing
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible
import Canon.Lemmas.StatementNotions.RelativeCobordism.BraidingDiagram
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugComposite
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.Invariance
import Canon.StatementNotions.FrontBoundary

/-!
# Front boundaries

All 2-handlebodies whose Kirby tangles are front boundary equivalent have one front boundary.  The
front boundaries of identities, composites, sums and braidings are identities, composites, sums and
the exchanges of handles.

## Main results

* `StatementNotions.IsFrontBoundary.exists_forall_of`: front boundaries exist.
* `StatementNotions.IsFrontBoundary.Of.unique`: a 2-handlebody has one front boundary.
-/

open CategoryTheory MonoidalCategory FurtherTheory FiniteTypeFoundations Kirby
open Kirby.KirbyTangleCat (homMk homMk_surjective)
open Kirby.HandlebodyCat (representatives tangle)
open StatementNotions.RelativeCobordismCat (of)

namespace StatementNotions.IsFrontBoundary

section Strict

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z : C}

/-- A morphism that is the associator satisfies the law of a functor with identity comparisons. -/
theorem strict_associativity {a : (X ⊗ Y) ⊗ Z ⟶ X ⊗ Y ⊗ Z} (h : a = (α_ X Y Z).hom) :
    𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ a =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) := by
  simp [h]

theorem strict_left_unitality {a : 𝟙_ C ⊗ X ⟶ X} (h : a = (λ_ X).hom) :
    (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ a := by
  simp [h]

theorem strict_right_unitality {a : X ⊗ 𝟙_ C ⟶ X} (h : a = (ρ_ X).hom) :
    (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ a := by
  simp [h]

end Strict

variable {X Y Z X' Y' : HandlebodyCat}

/-- A diagram of a morphism is one of its Kirby tangles. -/
theorem mem_representatives {f : X ⟶ Y} {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)}
    (h : homMk D = tangle f) : D ∈ representatives f :=
  ⟨KirbyArcs.isAdmissible_of_tangle f h, h⟩

/-- A 2-handlebody has a Kirby tangle. -/
theorem exists_mem_representatives (f : X ⟶ Y) : ∃ D, D ∈ representatives f :=
  let ⟨D, hD⟩ := homMk_surjective (tangle f)
  ⟨D, mem_representatives hD⟩

/-- **A 2-handlebody has one front boundary.** -/
theorem Of.unique {f : X ⟶ Y} {x y : of X.genus ⟶ of Y.genus} (hx : Of f x) (hy : Of f y) :
    x = y :=
  let ⟨D, hD⟩ := exists_mem_representatives f
  (hx D hD).unique (hy D hD)

/-- **Front boundaries exist**, and they are equal when the Kirby tangles are front boundary
equivalent. -/
theorem exists_forall_of (f : X ⟶ Y) :
    ∃ x : of X.genus ⟶ of Y.genus, ∀ g, boundaryRel f g → Of g x := by
  obtain ⟨D, hD⟩ := exists_mem_representatives f
  obtain ⟨x, hx⟩ := exists_presentsCobordism_iff.2 hD.1
  refine ⟨x, fun g h E hE => hx.of_frontBoundaryEquiv ?_⟩
  rwa [boundaryRel, ← show homMk D = tangle f from hD.2, ← show homMk E = tangle g from hE.2] at h

/-- What one Kirby tangle of a 2-handlebody presents is its front boundary. -/
theorem Of.of_presents {f : X ⟶ Y} {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)}
    (hD : homMk D = tangle f) {x : of X.genus ⟶ of Y.genus} (hx : PresentsCobordism D x) :
    Of f x := by
  obtain ⟨y, hy⟩ := exists_forall_of f
  have h := hy f (boundaryRel_congruence.equivalence.refl f)
  exact (h D (mem_representatives hD)).unique hx ▸ h

/-- **The front boundary of an identity** is the identity. -/
theorem of_id (X : HandlebodyCat) : Of (𝟙 X) (𝟙 (of X.genus)) :=
  .of_presents rfl (presentsCobordism_idDiagram X.genus)

/-- **The front boundary of a composite** is the composite of the front boundaries. -/
theorem Of.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : of X.genus ⟶ of Y.genus} {y : of Y.genus ⟶ of Z.genus}
    (hx : Of f x) (hy : Of g y) : Of (f ≫ g) (x ≫ y) := by
  obtain ⟨D, hD⟩ := exists_mem_representatives f
  obtain ⟨E, hE⟩ := exists_mem_representatives g
  refine .of_presents (D := D.comp E) ?_ ((hx D hD).comp (hy E hE))
  rw [HandlebodyCat.tangle_comp, ← show homMk D = tangle f from hD.2,
    ← show homMk E = tangle g from hE.2]
  rfl

/-- The class of a diagram with renamed ends. -/
theorem exists_heq_homMk {a b a' b' : ℕ} (ha : a' = a) (hb : b = b') (D : KirbyDiagram a b) :
    ∃ E : KirbyDiagram a' b', D ≍ E ∧ homMk E = eqToHom (congrArg KirbyTangleCat.mk ha) ≫
      homMk D ≫ eqToHom (congrArg KirbyTangleCat.mk hb) := by
  subst ha hb
  exact ⟨D, .rfl, by simp⟩

/-- **The front boundary of a boundary connected sum** is the sum of the front boundaries. -/
theorem Of.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {x : of X.genus ⟶ of Y.genus}
    {y : of X'.genus ⟶ of Y'.genus} (hx : Of f x) (hy : Of g y) :
    Of (f ⊗ₘ g) (x ⊗ₘ y) := by
  obtain ⟨D, hD⟩ := exists_mem_representatives f
  obtain ⟨E, hE⟩ := exists_mem_representatives g
  obtain ⟨T, hT, e⟩ := exists_heq_homMk (Nat.mul_add 2 X.genus X'.genus)
    (Nat.mul_add 2 Y.genus Y'.genus).symm (D.tensor E)
  refine .of_presents (D := T) ?_ ((hx D hD).tensor (hy E hE) hT)
  rw [e, HandlebodyCat.tangle_tensorHom, ← show homMk D = tangle f from hD.2,
    ← show homMk E = tangle g from hE.2]
  rfl

/-- The front boundary of a 2-handlebody beside an identity on the right. -/
theorem Of.whiskerRight {f : X ⟶ Y} {x : of X.genus ⟶ of Y.genus} (h : Of f x) (Z : HandlebodyCat) :
    Of (f ▷ Z) (x ▷ of Z.genus) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor (of_id Z)

/-- The front boundary of a 2-handlebody beside an identity on the left. -/
theorem Of.whiskerLeft {f : X ⟶ Y} {x : of X.genus ⟶ of Y.genus} (Z : HandlebodyCat) (h : Of f x) :
    Of (Z ◁ f) (of Z.genus ◁ x) := by
  rw [← id_tensorHom Z f]
  exact (congrArg (Of _) (id_tensorHom (of Z.genus) x)).mp ((of_id Z).tensor h)

theorem of_eqToHom (h : X = Y) :
    Of (eqToHom h) (eqToHom (congrArg (fun Z : HandlebodyCat => of Z.genus) h)) := by
  subst h
  exact of_id X

/-- The front boundaries of associators are associators. -/
theorem of_associator (X Y Z : HandlebodyCat) :
    Of (α_ X Y Z).hom (α_ (of X.genus) (of Y.genus) (of Z.genus)).hom :=
  of_eqToHom (congrArg HandlebodyCat.mk (Nat.add_assoc X.genus Y.genus Z.genus))

theorem of_leftUnitor (X : HandlebodyCat) : Of (λ_ X).hom (λ_ (of X.genus)).hom :=
  of_eqToHom (congrArg HandlebodyCat.mk (Nat.zero_add X.genus))

theorem of_rightUnitor (X : HandlebodyCat) : Of (ρ_ X).hom (ρ_ (of X.genus)).hom :=
  of_eqToHom (congrArg HandlebodyCat.mk (Nat.add_zero X.genus))

/-- **The front boundary of a braiding** is the crossing of two identity cobordisms. -/
theorem exists_of_braiding (X Y : HandlebodyCat) :
    ∃ c, Of (β_ X Y).hom c ∧ IsCobordismBraiding X.genus Y.genus c :=
  let ⟨_, c, hD, hx, hc⟩ := exists_presentsCobordism_braiding X.genus Y.genus
  ⟨c, .of_presents hD hx, hc⟩

/-- The crossing of two identity cobordisms is one class. -/
theorem isCobordismBraiding_unique {s t : ℕ} {c d : of s ⊗ of t ⟶ of t ⊗ of s}
    (hc : IsCobordismBraiding s t c) (hd : IsCobordismBraiding s t d) : c = d := by
  obtain ⟨c', h, rfl⟩ := isCobordismBraiding_iff.1 hc
  obtain ⟨d', h', rfl⟩ := isCobordismBraiding_iff.1 hd
  rw [h.unique (show 0 + s + t ≤ s + t by omega) h']

/-- **The crossings of identity cobordisms are a braiding.** -/
theorem exists_braidedCategory_eq {c : ∀ A B : RelativeCobordismCat, A ⊗ B ≅ B ⊗ A}
    (hc : ∀ s t : ℕ, IsCobordismBraiding s t (c (of s) (of t)).hom) :
    ∃ h : BraidedCategory RelativeCobordismCat, h.braiding = c := by
  obtain ⟨β, h⟩ := exists_braidedCategory
  exact ⟨β, funext₂ fun A B => Iso.ext
    (isCobordismBraiding_unique (isCobordismBraiding_iff.2 (h (of A) (of B))) (hc A B))⟩

end StatementNotions.IsFrontBoundary
