import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamExt
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Maps out of quotients by regular sequences in the derived category

Let an object of an abelian category have commuting endomorphisms that are injective, each on the
quotient by the ones before it.  If these endomorphisms are locally nilpotent on the maps from the
object to the translates of a complex, then a complex that receives a non-zero map from the object
receives one from the quotient by all endomorphisms.

## Main results

* `CategoryTheory.Pretriangulated.exists_iterate_eq_zero`: locally nilpotent endomorphisms of
  triangles.
* `ClassicalLanglands.SixOperations.RegularTower.exists_ne_zero`: maps out of the quotients.
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated DerivedCategory

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An endomorphism of a triangle that is locally nilpotent on the maps out of the first two objects
is so on those out of the third one. -/
theorem exists_iterate_eq_zero {T : Triangle C} (hT : T ∈ distTriang C) (m : T ⟶ T) {G : C}
    (h₁ : ∀ (n : ℤ) (f : T.obj₁ ⟶ G⟦n⟧), ∃ c : ℕ, (m.hom₁ ≫ ·)^[c] f = 0)
    (h₂ : ∀ (n : ℤ) (f : T.obj₂ ⟶ G⟦n⟧), ∃ c : ℕ, (m.hom₂ ≫ ·)^[c] f = 0) (n : ℤ)
    (f : T.obj₃ ⟶ G⟦n⟧) : ∃ c : ℕ, (m.hom₃ ≫ ·)^[c] f = 0 := by
  obtain ⟨c, hc⟩ := h₂ n (T.mor₂ ≫ f)
  have h (x : T.obj₃ ⟶ G⟦n⟧) : T.mor₂ ≫ m.hom₃ ≫ x = m.hom₂ ≫ T.mor₂ ≫ x := by
    rw [← assoc, m.comm₂, assoc]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T hT ((m.hom₃ ≫ ·)^[c] f)
    ((Function.Semiconj.iterate_right (f := (T.mor₂ ≫ ·)) h c f).trans hc)
  let e := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app G
  obtain ⟨g', rfl⟩ : ∃ g', g = (shiftFunctor C (1 : ℤ)).map g' ≫ e.inv :=
    ((shiftFunctor C (1 : ℤ)).map_surjective (g ≫ e.hom)).imp fun _ h => e.eq_comp_inv.2 h.symm
  obtain ⟨c', hc'⟩ := h₁ (n - 1) g'
  have h' (x : T.obj₁ ⟶ G⟦n - 1⟧) : T.mor₃ ≫ (m.hom₁ ≫ x)⟦(1 : ℤ)⟧' ≫ e.inv =
      m.hom₃ ≫ T.mor₃ ≫ x⟦(1 : ℤ)⟧' ≫ e.inv := by
    rw [Functor.map_comp, assoc, ← assoc, m.comm₃, assoc]
  refine ⟨c' + c, ?_⟩
  rw [Function.iterate_add_apply, hg]
  refine (Function.Semiconj.iterate_right (f := fun x => T.mor₃ ≫ x⟦(1 : ℤ)⟧' ≫ e.inv) h' c'
    g').symm.trans ?_
  simp only [hc', Functor.map_zero, zero_comp, comp_zero]

end CategoryTheory.Pretriangulated

namespace ClassicalLanglands.SixOperations.RegularTower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {d : ℕ}
  (T : RegularTower C d)

/-- **Maps out of the quotients by a regular sequence.** -/
theorem exists_ne_zero {G : DerivedCategory C}
    (h : ∀ (i : Fin d) (n : ℤ) (f : (singleFunctor C 0).obj (T.obj 0) ⟶ G⟦n⟧),
      ∃ c : ℕ, ((singleFunctor C 0).map (T.endo i 0) ≫ ·)^[c] f = 0) {m : ℤ}
    (h₀ : ∃ f : (singleFunctor C 0).obj (T.obj 0) ⟶ G⟦m⟧, f ≠ 0) (j : ℕ) (hj : j ≤ d) :
    (∀ (i : Fin d) (n : ℤ) (f : (singleFunctor C 0).obj (T.obj j) ⟶ G⟦n⟧),
      ∃ c : ℕ, ((singleFunctor C 0).map (T.endo i j) ≫ ·)^[c] f = 0) ∧
      ∃ f : (singleFunctor C 0).obj (T.obj j) ⟶ G⟦m⟧, f ≠ 0 := by
  induction j with
  | zero => exact ⟨h, h₀⟩
  | succ j ih =>
    obtain ⟨ih, f, hf⟩ := ih (by omega)
    have hS := T.shortExact ⟨j, hj⟩
    refine ⟨fun i => exists_iterate_eq_zero hS.singleTriangle_distinguished
      (ShortComplex.ShortExact.singleTriangle.map hS hS
        { τ₁ := T.endo i j
          τ₂ := T.endo i j
          τ₃ := T.endo i (j + 1)
          comm₁₂ := T.endo_comm _ _ _
          comm₂₃ := T.endo_proj _ _ }) (ih i) (ih i), ?_⟩
    obtain ⟨x, hx, hx'⟩ : ∃ x : (singleFunctor C 0).obj (T.obj j) ⟶ G⟦m⟧, x ≠ 0 ∧
        (singleFunctor C 0).map (T.endo ⟨j, hj⟩ j) ≫ x = 0 := by
      obtain ⟨c, hc⟩ := ih ⟨j, hj⟩ m f
      induction c generalizing f with
      | zero => exact (hf hc).elim
      | succ c ihc => exact (eq_or_ne _ 0).elim (fun h => ⟨f, hf, h⟩) fun h => ihc _ h hc
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hS.singleTriangle_distinguished x hx'
    exact ⟨g, fun h => hx (h ▸ comp_zero)⟩

end ClassicalLanglands.SixOperations.RegularTower
