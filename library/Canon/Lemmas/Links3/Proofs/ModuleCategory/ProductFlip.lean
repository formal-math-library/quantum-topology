import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteDuality
import Canon.Published3.ModuleCategory.ProductFlip

/-!
# Flips of bimodule categories over a Deligne product

In the proofs on dualisable tensor categories a module category over a Deligne product is compared
with a bimodule category over the two factors.  These comparisons are the official flips.

## Main results

* `Published3.Links.ProductFlip.isLeftFlipComparison_iff`,
  `Published3.Links.ProductFlip.isFlipToLeft_iff`: the right action moved to the left.
* `Published3.Links.ProductFlip.isRightFlipComparison_iff`,
  `Published3.Links.ProductFlip.isFlipToRight_iff`: the left action moved to the right.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.ProductFlip

open FiniteDuality

variable {k : Type w} [Field k] {C D A : FinTensorCat.{w, w, w + 1} k}

section Left

variable {P : FinTensorCat.Product C D.mop A} {M : FinBimodCat k C D}
  {N : FinBimodCat k A (FinTensorCat.vect k)}

/-- The isomorphisms `F ((c ⊙ₗ m) ⊙ᵣ d) ≅ (c ⊠ d) ⊙ₗ F m` of a flip `F`. -/
def leftIso (F : LeftFlip P M N) (c : C.carrier) (d : D.carrier) (m : M.carrier) :
    F.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) ≅ (box P).obj (c, mop d) ⊙ₗ F.functor.obj m :=
  letI := flipToLeft C.carrier D.carrier M.carrier
  F.iso (c, mop d) m

/-- **Comparisons with a left module category.**  An equivalence `e` from a bimodule category to a
left module category over the product and isomorphisms `e ((c ⊙ₗ m) ⊙ᵣ d) ≅ (c ⊠ d) ⊙ₗ e m` are a
comparison in the sense of the proofs exactly when they are those of an official flip. -/
theorem isLeftFlipComparison_iff (e : M.carrier ≌ N.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : M.carrier),
      e.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) ≅ (box P).obj (c, mop d) ⊙ₗ e.functor.obj m) :
    Canon.IsLeftFlipComparison (C := C.toOther) (D := D.toOther) (P := A.toOther) (box P)
      (E := M.toOther) (E' := N.toOther) e iso ↔
        ∃ F : LeftFlip P M N, F.functor = e.functor ∧ HEq (leftIso F) iso := by
  let _ := flipToLeft C.carrier D.carrier M.carrier
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨e.functor, e.isEquivalence_functor, fun x m => iso x.1 x.2.unmop m,
      fun {x x'} f m => ?_, fun x _ _ h => h₃ x.1 x.2.unmop h,
        fun x x' m => h₄ x.1 x'.1 x.2.unmop x'.2.unmop m, h₅⟩, rfl, HEq.rfl⟩
    change e.functor.map ((f.1 ⊵ₗ m) ⊙ᵣₘ f.2.unmop) ≫ _ = _
    rw [MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) (h₂ x'.1 f.2.unmop m)).trans ?_
    rw [← Category.assoc, h₁ f.1, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
      ← Functor.map_comp]
    exact congrArg (fun g => _ ≫ (box P).map g ⊵ₗ _)
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  · rintro ⟨F, hF, hi⟩
    obtain ⟨V, _, _, _, _⟩ := e
    obtain rfl : F.functor = V := hF
    obtain rfl : leftIso F = iso := eq_of_heq hi
    refine ⟨fun f d m => ?_, fun c _ _ g m => ?_,
      fun c d _ _ h => F.naturality_right (c, mop d) h,
        fun c c' d d' m => F.associativity (c, mop d) (c', mop d') m, F.unitality⟩
    · have h := F.naturality_left (Prod.mkHom f (𝟙 (mop d))) m
      change F.functor.map ((f ⊵ₗ m) ⊙ᵣₘ 𝟙 d) ≫ _ = _ at h
      rwa [MonoidalRightAction.actionHom_id] at h
    · have h := F.naturality_left (Prod.mkHom (𝟙 c) g.mop) m
      change F.functor.map ((𝟙 c ⊵ₗ m) ⊙ᵣₘ g) ≫ _ = _ at h
      rwa [MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHom] at h

/-- **Flips to the left.**  A left module category over the product is the flip of a bimodule
category in the sense of the proofs exactly when there is an official flip between them. -/
theorem isFlipToLeft_iff : Canon.IsFlipToLeft (C := C.toOther) (D := D.toOther) (P := A.toOther)
    (box P) M.toOther N.toOther ↔ Nonempty (LeftFlip P M N) := by
  constructor
  · rintro ⟨e, iso, h⟩
    obtain ⟨F, -⟩ := (isLeftFlipComparison_iff e iso).1 h
    exact ⟨F⟩
  · rintro ⟨F⟩
    have := F.isEquivalence
    exact ⟨F.functor.asEquivalence, leftIso F,
      (isLeftFlipComparison_iff _ _).2 ⟨F, rfl, HEq.rfl⟩⟩

end Left

section Right

variable {P : FinTensorCat.Product C D.mop A} {M : FinBimodCat k D C}
  {N : FinBimodCat k (FinTensorCat.vect k) A}

/-- The isomorphisms `F ((d ⊙ₗ m) ⊙ᵣ c) ≅ F m ⊙ᵣ (c ⊠ d)` of a flip `F`. -/
def rightIso (F : RightFlip P.swap M N) (c : C.carrier) (d : D.carrier) (m : M.carrier) :
    F.functor.obj ((d ⊙ₗ m) ⊙ᵣ c) ≅ F.functor.obj m ⊙ᵣ (box P).obj (c, mop d) :=
  letI := flipToRight D.carrier C.carrier M.carrier
  F.iso m (mop d, c)

/-- **Comparisons with a right module category.**  An equivalence `e` from a bimodule category to a
right module category over the product and isomorphisms `e ((d ⊙ₗ m) ⊙ᵣ c) ≅ e m ⊙ᵣ (c ⊠ d)` are a
comparison in the sense of the proofs exactly when they are those of an official flip, for the
product with its factors exchanged. -/
theorem isRightFlipComparison_iff (e : M.carrier ≌ N.carrier)
    (iso : ∀ (c : C.carrier) (d : D.carrier) (m : M.carrier),
      e.functor.obj ((d ⊙ₗ m) ⊙ᵣ c) ≅ e.functor.obj m ⊙ᵣ (box P).obj (c, mop d)) :
    Canon.IsRightFlipComparison (C := C.toOther) (D := D.toOther) (P := A.toOther) (box P)
      (G := M.toOther) (G' := N.toOther) e iso ↔
        ∃ F : RightFlip P.swap M N, F.functor = e.functor ∧ HEq (rightIso F) iso := by
  let _ := flipToRight D.carrier C.carrier M.carrier
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨e.functor, e.isEquivalence_functor, fun m x => iso x.2 x.1.unmop m,
      fun h x => h₃ x.2 x.1.unmop h, fun m {x x'} f => ?_, fun m x x' => ?_, fun m => ?_⟩, rfl,
        HEq.rfl⟩
    · change e.functor.map ((f.1.unmop ⊵ₗ m) ⊙ᵣₘ f.2) ≫ _ = _
      rw [MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc]
      refine (congrArg (_ ≫ ·) (h₁ f.2 x'.1.unmop m)).trans ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (h₂ x.2 f.1.unmop m)).trans ?_
      rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp]
      exact congrArg (fun g => _ ≫ _ ⊴ᵣ (box P).map g)
        (Prod.ext (Category.id_comp _) (Category.comp_id _))
    · exact (congrArg (fun t => _ ≫ e.functor.obj m ⊴ᵣ t ≫ _)
        (swap_δ P x.2 x'.2 x.1 x'.1)).trans (h₄ x.2 x'.2 x.1.unmop x'.1.unmop m)
    · exact (congrArg (fun t => _ ≫ e.functor.obj m ⊴ᵣ t ≫ _) (swap_η P)).trans (h₅ m)
  · rintro ⟨F, hF, hi⟩
    obtain ⟨V, _, _, _, _⟩ := e
    obtain rfl : F.functor = V := hF
    obtain rfl : rightIso F = iso := eq_of_heq hi
    refine ⟨fun f d m => ?_, fun c _ _ g m => ?_,
      fun c d _ _ h => F.naturality_left h (mop d, c), fun c c' d d' m => ?_, fun m => ?_⟩
    · have h := F.naturality_right m (Prod.mkHom (𝟙 (mop d)) f)
      change F.functor.map ((𝟙 d ⊵ₗ m) ⊙ᵣₘ f) ≫ _ = _ at h
      rwa [MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHom] at h
    · have h := F.naturality_right m (Prod.mkHom g.mop (𝟙 c))
      change F.functor.map ((g ⊵ₗ m) ⊙ᵣₘ 𝟙 c) ≫ _ = _ at h
      rwa [MonoidalRightAction.actionHom_id] at h
    · exact (congrArg (fun t => _ ≫ F.functor.obj m ⊴ᵣ t ≫ _)
        (swap_δ P c c' (mop d) (mop d')).symm).trans (F.associativity m (mop d, c) (mop d', c'))
    · exact (congrArg (fun t => _ ≫ F.functor.obj m ⊴ᵣ t ≫ _) (swap_η P).symm).trans (F.unitality m)

/-- **Flips to the right.**  A right module category over the product is the flip of a bimodule
category in the sense of the proofs exactly when there is an official flip between them, for the
product with its factors exchanged. -/
theorem isFlipToRight_iff : Canon.IsFlipToRight (C := C.toOther) (D := D.toOther) (P := A.toOther)
    (box P) M.toOther N.toOther ↔ Nonempty (RightFlip P.swap M N) := by
  constructor
  · rintro ⟨e, iso, h⟩
    obtain ⟨F, -⟩ := (isRightFlipComparison_iff e iso).1 h
    exact ⟨F⟩
  · rintro ⟨F⟩
    have := F.isEquivalence
    exact ⟨F.functor.asEquivalence, rightIso F,
      (isRightFlipComparison_iff _ _).2 ⟨F, rfl, HEq.rfl⟩⟩

end Right

end Published3.Links.ProductFlip
