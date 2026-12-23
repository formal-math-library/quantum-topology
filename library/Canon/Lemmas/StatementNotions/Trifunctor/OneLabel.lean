/-
Trifunctors out of diagrams over Segal's category.
-/
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.StatementNotions.OneObjectReading
import Canon.Lemmas.StatementNotions.Tricategory.SimplicialCocycle
import Canon.Lemmas.StatementNotions.Trifunctor.Classes
import Canon.Lemmas.StatementNotions.Trifunctor.ThinTarget

/-!
# Trifunctors out of diagrams over Segal's category

A diagram `P` of bicategories over Segal's category `Γ` gives a diagram over the simplices with one
label. The strings of `m` arrows are the objects of `P⟨m⟩`, and the arrows of a string are its
images in `P⟨1⟩`. If the bicategories of morphisms of a tricategory are thin, the trifunctors to it
are the pseudofunctors from `P⟨1⟩` that respect the unit and the products of objects up to
equivalence.

## Main definitions and results

* `StatementNotions.OneLabel.arrow P s ij`: the arrow of a string from the vertex `i` to `j`.
* `StatementNotions.OneLabel.RespectsProducts F`: the unit and the products are respected.
* `StatementNotions.OneLabel.respectsProducts`: trifunctors respect them.
* `StatementNotions.OneLabel.RespectsProducts.trifunctor`: in the thin case there are no further
  conditions.
-/

universe w v u w' v' u' u₀

noncomputable section

open CategoryTheory Bicategory Opposite HigherCat CobordismLurie AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.OneLabel

open Trifunctor Cocycle

variable (P : SegalGamma ⥤ Bicat.{w, v, u}) (s : LabelledSimplex PUnit.{1})

/-- The arrow of a string on two vertices. -/
def arrowOn (θ : Fin 2 →o Fin (s.len + 1)) : (oneLabel ⋙ P).obj (op s) ⥤ᵖ P.obj (1 : ℕ) :=
  restrict (oneLabel ⋙ P) s θ

/-- The arrow of a string from the vertex `i` to the vertex `j`. -/
abbrev arrow {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    (oneLabel ⋙ P).obj (op s) ⥤ᵖ P.obj (1 : ℕ) :=
  arrowOn P s (two ij)

variable {P}

theorem restrict_comp_arrow {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : (restrict (oneLabel ⋙ P) s θ).comp (arrow P ⟨m, s.vert ∘ θ⟩ ij) =
      arrow P s (θ.monotone ij) := by
  have h : θ.comp (two ij) = two (θ.monotone ij) :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  exact ((oneLabel ⋙ P).map_comp (Y := op ⟨m, s.vert ∘ θ⟩) (Z := op (loops 1))
    (Quiver.Hom.op ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩)
    (Quiver.Hom.op ⟨SimplexCategory.mkHom (two ij), fun _ => rfl⟩)).symm.trans
      (congrArg (arrowOn P s) h)

theorem arrow_obj {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)} (ij : i ≤ j)
    (τ : (oneLabel ⋙ P).obj (op s)) :
    (arrow P ⟨m, s.vert ∘ θ⟩ ij).obj ((restrict (oneLabel ⋙ P) s θ).obj τ) =
      (arrow P s (θ.monotone ij)).obj τ :=
  congrArg (fun G : (oneLabel ⋙ P).obj (op s) ⥤ᵖ P.obj (1 : ℕ) => G.obj τ)
    (restrict_comp_arrow s θ ij)

/-- The morphism of `Γ` of the arrow from `i` to `j`. -/
abbrev arrowMap {m : ℕ} {i j : Fin (m + 1)} (ij : i ≤ j) : @Quiver.Hom SegalGamma _ m (1 : ℕ) :=
  SegalGamma.ofSimplex.map (Quiver.Hom.op (SimplexCategory.mkHom (two ij)))

/-- The arrow of a string with one arrow. -/
theorem arrow_zero_one :
    arrow P (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1) = Pseudofunctor.id _ :=
  (congrArg P.map (SegalGamma.hom_ext (f := arrowMap (Fin.zero_le (1 : Fin 2))) (g := 𝟙 _)
    (by decide))).trans (P.map_id _)

/-- The arrow of the string without arrows. -/
theorem arrowMap_zero : arrowMap (le_refl (0 : Fin 1)) = gammaFromZero :=
  SegalGamma.hom_ext (by decide)

/-- The first arrow of a string of two arrows. -/
theorem arrowMap_fst :
    arrowMap (show (0 : Fin 3) ≤ 1 by decide) = SegalGamma.segalMorphism 2 0 :=
  SegalGamma.hom_ext (by decide)

/-- The second arrow of a string of two arrows. -/
theorem arrowMap_snd :
    arrowMap (show (1 : Fin 3) ≤ 2 by decide) = SegalGamma.segalMorphism 2 1 :=
  SegalGamma.hom_ext (by decide)

/-- The composite of a string of two arrows. -/
theorem arrowMap_fold : arrowMap (show (0 : Fin 3) ≤ 2 by decide) = gammaFold :=
  SegalGamma.hom_ext (by decide)

/-- The entries of a pair and their sum, as the arrows of a string. -/
theorem gammaPush_arrowMap {A : Type*} [AddCommMonoid A] (a : Fin 2 → A) :
    gammaPush (arrowMap (show (0 : Fin 3) ≤ 1 by decide)).hom.toFun a 0 = a 0 ∧
      gammaPush (arrowMap (show (1 : Fin 3) ≤ 2 by decide)).hom.toFun a 0 = a 1 ∧
      gammaPush (arrowMap (show (0 : Fin 3) ≤ 2 by decide)).hom.toFun a 0 = a 0 + a 1 := by
  rw [arrowMap_fst, arrowMap_snd, arrowMap_fold]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [gammaPush, SegalGamma.segalMorphism, SegalGamma.ofFun, Fin.sum_univ_two]

section Values

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {a : 𝒯.Obj}

/-- A pseudofunctor from `P⟨1⟩` to the endomorphisms of an object respects the unit and the products
of objects up to equivalence. -/
def RespectsProducts (F : P.obj (1 : ℕ) ⥤ᵖ 𝒯.Hom a a) : Prop :=
  (∀ z : P.obj (0 : ℕ),
    Equivalent (𝒯.Hom a a) (idObj 𝒯.id a) (F.obj ((P.map gammaFromZero).obj z))) ∧
  ∀ z : P.obj (2 : ℕ), Equivalent (𝒯.Hom a a)
    (compObj 𝒯.comp (F.obj ((P.map (SegalGamma.segalMorphism 2 0)).obj z))
      (F.obj ((P.map (SegalGamma.segalMorphism 2 1)).obj z)))
    (F.obj ((P.map gammaFold).obj z))

/-- Equivalent pseudofunctors have equivalent values. -/
theorem equivalent_obj {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {F G : A ⥤ᵖ B}
    (e : Bicategory.Equivalence F G) (x : A) : Equivalent B (F.obj x) (G.obj x) :=
  ⟨e.hom.app x, e.inv.app x, ⟨HomotopyOneCategory.appIso e.unit x⟩,
    ⟨HomotopyOneCategory.appIso e.counit x⟩⟩

section Trifunctors

variable (M : Trifunctor (oneLabel ⋙ P) 𝒯)

/-- The values of a trifunctor on the arrows of strings. -/
theorem map_arrowMap_comp {m : ℕ} {i j : Fin (m + 1)} (ij : i ≤ j) :
    Pseudofunctor.comp (P.map (arrowMap ij))
      (M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)) =
        M.hom (loops m) ij :=
  M.hom_restrict (loops m) (two ij) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)

theorem obj_map_arrowMap {m : ℕ} {i j : Fin (m + 1)} (ij : i ≤ j) (z : P.obj m) :
    (M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)).obj
      ((P.map (arrowMap ij)).obj z) = (M.hom (loops m) ij).obj z :=
  congrArg (fun G : P.obj m ⥤ᵖ 𝒯.Hom (M.obj ⟨⟩) (M.obj ⟨⟩) => G.obj z) (map_arrowMap_comp M ij)

/-- **Trifunctors respect the unit and the products.** -/
theorem respectsProducts :
    RespectsProducts (M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [← arrowMap_zero, obj_map_arrowMap]
    exact equivalent_obj (M.ι (loops 0) (0 : Fin 1)) z
  · rw [← arrowMap_fst, ← arrowMap_snd, ← arrowMap_fold, obj_map_arrowMap, obj_map_arrowMap,
      obj_map_arrowMap]
    exact equivalent_obj (M.χ (loops 2) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3))
      (by decide) (by decide)) z

end Trifunctors

section Thin

variable {F : P.obj (1 : ℕ) ⥤ᵖ 𝒯.Hom a a} (h : RespectsProducts F) {i j k : Fin (s.len + 1)}
  (ij : i ≤ j) (jk : j ≤ k) (τ : (oneLabel ⋙ P).obj (op s))

include h

theorem RespectsProducts.comp : Equivalent (𝒯.Hom a a)
    (compObj 𝒯.comp (F.obj ((arrow P s ij).obj τ)) (F.obj ((arrow P s jk).obj τ)))
    (F.obj ((arrow P s (ij.trans jk)).obj τ)) := by
  have h := h.2 ((restrict (oneLabel ⋙ P) s (three ij jk)).obj τ)
  rw [← arrowMap_fst, ← arrowMap_snd, ← arrowMap_fold] at h
  have e {i' j' : Fin 3} (ij' : i' ≤ j') :
      F.obj ((P.map (arrowMap ij')).obj ((restrict (oneLabel ⋙ P) s (three ij jk)).obj τ)) =
        F.obj ((arrow P s ((three ij jk).monotone ij')).obj τ) :=
    congrArg F.obj (arrow_obj s (three ij jk) ij' τ)
  rwa [e, e, e] at h

theorem RespectsProducts.unit (i : Fin (s.len + 1)) : Equivalent (𝒯.Hom a a) (idObj 𝒯.id a)
    (F.obj ((arrow P s (le_refl i)).obj τ)) := by
  have h := h.1 ((restrict (oneLabel ⋙ P) s (one i)).obj τ)
  rw [← arrowMap_zero] at h
  exact (congrArg F.obj (arrow_obj s (one i) (le_refl (0 : Fin 1)) τ)) ▸ h

variable [∀ b c : 𝒯.Obj, IsThin (𝒯.Hom b c)]

/-- In the thin case, a pseudofunctor that respects the unit and the products is a trifunctor. -/
def RespectsProducts.trifunctor (hP : IsSegal (oneLabel ⋙ P)) : Trifunctor (oneLabel ⋙ P) 𝒯 :=
  ofThinEquivalent hP (fun _ => a) (fun s _ _ ij τ => F.obj ((arrow P s ij).obj τ))
    (fun s _ _ ij _ _ g => F.map ((arrow P s ij).map g))
    (fun s _ θ _ _ ij τ => congrArg F.obj (arrow_obj s θ ij τ))
    (fun s _ _ _ ij jk τ => h.comp s ij jk τ) fun s i τ => h.unit s τ i

theorem RespectsProducts.hom_trifunctor (hP : IsSegal (oneLabel ⋙ P)) :
    (h.trifunctor hP).hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1) = F :=
  IsThin.ext fun x => congrArg (fun G : P.obj (1 : ℕ) ⥤ᵖ P.obj (1 : ℕ) => F.obj (G.obj x))
    arrow_zero_one

end Thin

end Values

end StatementNotions.OneLabel
