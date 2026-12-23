import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitary.PositiveStarAlgebra

/-!
# Positive daggers

A dagger on a complex linear category is often called positive when `f† ∘ f = 0` only for `f = 0`.
If the spaces of morphisms are finite-dimensional and orthogonal direct sums exist, then this makes
the category a C*-category.

## Main results

* `TensorCat.isCStarCategory_iff_forall_eq_zero`.
-/

universe v u

namespace TensorCat

open CategoryTheory DaggerCategory Filter Topology

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A finite-dimensional complex vector space is complete for every norm. -/
theorem exists_tendsto_of_finiteDimensional {E : Type v} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (N : Seminorm ℂ E) (h0 : ∀ x, N x = 0 → x = 0) (u : ℕ → E)
    (hu : ∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N (u p - u q) < ε) :
    ∃ x, Tendsto (fun n => N (u n - x)) atTop (𝓝 0) := by
  let g : AddGroupNorm E := { N.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := h0 }
  let : NormedAddCommGroup E := g.toNormedAddCommGroup
  let : NormedSpace ℂ E := { norm_smul_le := fun c x => (map_smul_eq_mul N c x).le }
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine (cauchySeq_tendsto_of_complete (u := u) (Metric.cauchySeq_iff.2 fun ε hε => ?_)).imp
    fun x hx => tendsto_iff_norm_sub_tendsto_zero.1 hx
  simp only [dist_eq_norm]
  exact hu ε hε

/-- With orthogonal direct sums, a sum of two squares is zero only if both summands are. -/
theorem eq_zero_of_comp_dagger_add (hsum : ∀ X Y : C, ∃ (Z : C) (i : X ⟶ Z) (j : Y ⟶ Z),
      i ≫ dagger i = 𝟙 X ∧ j ≫ dagger j = 𝟙 Y ∧ i ≫ dagger j = 0)
    (h : ∀ (X Y : C) (f : X ⟶ Y), f ≫ dagger f = 0 → f = 0) {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (hfg : f ≫ dagger f + g ≫ dagger g = 0) : f = 0 := by
  obtain ⟨W, i, j, hi, hj, hij⟩ := hsum Y Z
  have hji : j ≫ dagger i = 0 := by
    rw [← dagger_dagger (j ≫ dagger i), dagger_comp, dagger_dagger, hij, map_zero]
  have h1 : f ≫ i + g ≫ j = 0 := by
    refine h _ _ _ ?_
    rw [map_add, dagger_comp, dagger_comp, Preadditive.comp_add, Preadditive.add_comp,
      Preadditive.add_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hi, reassoc_of% hj, reassoc_of% hij, reassoc_of% hji]
    simpa using hfg
  have h2 := congrArg (· ≫ dagger i) h1
  simpa [hi, hji] using h2

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

/-- A C*-norm on the endomorphisms of an object restricts to one along an isometry. -/
theorem isCStarNorm_comp {X W : C} {s : X ⟶ W} (hs : s ≫ dagger s = 𝟙 X) {N : End W → ℝ}
    (hN : FurtherTheory.IsCStarNorm ℂ N) :
    FurtherTheory.IsCStarNorm ℂ fun a : End X => N (dagger s ≫ a ≫ s) where
  eq_zero a := by
    refine (hN.eq_zero _).trans ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (fun x : W ⟶ W => s ≫ x ≫ dagger s) h
      simpa [hs, reassoc_of% hs] using h1
    · rw [h, Limits.zero_comp, Limits.comp_zero]
  add_le a b := by
    refine le_of_eq_of_le (congrArg N ?_) (hN.add_le _ _)
    exact (congrArg (dagger s ≫ ·) (Preadditive.add_comp _ _ _ a b s)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  smul c a := by
    refine (congrArg N ?_).trans (hN.smul c _)
    exact (congrArg (dagger s ≫ ·) (Linear.smul_comp _ _ _ c a s)).trans
      (Linear.comp_smul _ _ _ _ _ _)
  mul_le a b := by
    refine le_of_eq_of_le (congrArg N ?_) (hN.mul_le _ _)
    change dagger s ≫ (b ≫ a) ≫ s = (dagger s ≫ b ≫ s) ≫ dagger s ≫ a ≫ s
    simp only [Category.assoc]
    rw [reassoc_of% hs]
  star_mul_self a := by
    refine (congrArg N ?_).trans (hN.star_mul_self _)
    change dagger s ≫ (a ≫ dagger a) ≫ s = (dagger s ≫ a ≫ s) ≫ dagger (dagger s ≫ a ≫ s)
    simp only [dagger_comp, dagger_dagger, Category.assoc]
    rw [reassoc_of% hs]

/-- **A positive dagger gives a C*-category.**  A complex linear category with a dagger, with
finite-dimensional spaces of morphisms and with an orthogonal direct sum for any two objects, is a
C*-category exactly when `f† ∘ f = 0` only for `f = 0`. -/
theorem isCStarCategory_iff_forall_eq_zero [∀ X Y : C, Module.Finite ℂ (X ⟶ Y)]
    (hsum : ∀ X Y : C, ∃ (Z : C) (i : X ⟶ Z) (j : Y ⟶ Z),
      i ≫ dagger i = 𝟙 X ∧ j ≫ dagger j = 𝟙 Y ∧ i ≫ dagger j = 0) :
    IsCStarCategory C ↔ ∀ (X Y : C) (f : X ⟶ Y), f ≫ dagger f = 0 → f = 0 := by
  refine ⟨fun _ X Y f h => ?_, fun h => ⟨fun X Y f => ?_, ?_⟩⟩
  · have h1 := IsCStarCategory.eq_zero_of_dagger_comp_self C (dagger f) (by rwa [dagger_dagger])
    rw [← dagger_dagger f, h1, map_zero]
  · have : FiniteDimensional ℂ (End X) := inferInstanceAs (Module.Finite ℂ (X ⟶ X))
    let b : End X := f ≫ dagger f
    have hb : star b = b := by
      change dagger (f ≫ dagger f) = f ≫ dagger f
      rw [dagger_comp, dagger_dagger]
    have hpos (t : ℝ) (p : End X) (ht : 0 < t) (hp : star p = p)
        (h0 : p * b * p + (t : ℂ) • (p * p) = 0) : p = 0 := by
      have h1 := eq_zero_of_comp_dagger_add hsum h (((√t : ℝ) : ℂ) • (show X ⟶ X from p))
        ((show X ⟶ X from p) ≫ f) ?_
      · exact (smul_eq_zero.1 h1).resolve_left
          (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ht))
      · have hp' : dagger (C := C) (X := X) (Y := X) p = p := hp
        rw [dagger_comp, dagger_smul, hp', Linear.smul_comp, Linear.comp_smul, smul_smul,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le, add_comm]
        refine Eq.trans ?_ h0
        congr 1
        change ((show X ⟶ X from p) ≫ f) ≫ dagger f ≫ p = p ≫ (f ≫ dagger f) ≫ p
        simp only [Category.assoc]
    obtain ⟨⟨g, hg, hgg⟩, -⟩ :=
      exists_mul_self_eq (A := End X) (fun a ha => h X X a ha) hb hpos
    refine ⟨g, hgg.symm.trans ?_⟩
    change g ≫ g = g ≫ dagger (C := C) (X := X) (Y := X) g
    exact congrArg _ hg.symm
  · have hfin (X : C) : FiniteDimensional ℂ (End X) := inferInstanceAs (Module.Finite ℂ (X ⟶ X))
    have hN (X : C) : ∃ N : End X → ℝ, FurtherTheory.IsCStarNorm ℂ N :=
      exists_isCStarNorm fun a c h0 => eq_zero_of_comp_dagger_add hsum h a c h0
    choose N hN using hN
    have hn {X Y W : C} {s : X ⟶ W} (hs : s ≫ dagger s = 𝟙 X) {t : Y ⟶ W}
        (ht : t ≫ dagger t = 𝟙 Y) (f : X ⟶ Y) :
        √(N X (f ≫ dagger f)) = N W (dagger s ≫ f ≫ t) := by
      rw [← Real.sqrt_sq ((hN W).nonneg (dagger s ≫ f ≫ t)), ← (hN W).star_mul_self,
        ← FurtherTheory.cStarNorm_unique (isCStarNorm_comp hs (hN W)) (hN X)]
      refine congrArg (fun a => √(N W a)) ?_
      change dagger s ≫ (f ≫ dagger f) ≫ s = (dagger s ≫ f ≫ t) ≫ dagger (dagger s ≫ f ≫ t)
      simp only [dagger_comp, dagger_dagger, Category.assoc]
      rw [reassoc_of% ht]
    have hdef (X Y : C) (f : X ⟶ Y) (h0 : √(N X (f ≫ dagger f)) = 0) : f = 0 :=
      h X Y f (((hN X).eq_zero _).1 ((Real.sqrt_eq_zero ((hN X).nonneg _)).1 h0))
    refine ⟨fun X Y => Seminorm.of (fun f => √(N X (f ≫ dagger f))) (fun f g => ?_)
      (fun c f => ?_), hdef, fun X Y => exists_tendsto_of_finiteDimensional _ (hdef X Y),
      fun X Y Z f g => ?_, fun X Y f => ?_⟩
    · obtain ⟨W, s, t, hs, ht, -⟩ := hsum X Y
      rw [hn hs ht, hn hs ht, hn hs ht]
      refine le_of_eq_of_le (congrArg (N W) ?_) ((hN W).add_le _ _)
      exact (congrArg (dagger s ≫ ·) (Preadditive.add_comp _ _ _ f g t)).trans
        (Preadditive.comp_add _ _ _ _ _ _)
    · obtain ⟨W, s, t, hs, ht, -⟩ := hsum X Y
      rw [hn hs ht, hn hs ht]
      refine (congrArg (N W) ?_).trans ((hN W).smul _ _)
      exact (congrArg (dagger s ≫ ·) (Linear.smul_comp _ _ _ c f t)).trans
        (Linear.comp_smul _ _ _ _ _ _)
    · obtain ⟨V, i, j, hi, hj, -⟩ := hsum X Y
      obtain ⟨W, k, r, hk, hr, -⟩ := hsum V Z
      have hs : (i ≫ k) ≫ dagger (i ≫ k) = 𝟙 X := by
        rw [dagger_comp, Category.assoc, reassoc_of% hk, hi]
      have ht : (j ≫ k) ≫ dagger (j ≫ k) = 𝟙 Y := by
        rw [dagger_comp, Category.assoc, reassoc_of% hk, hj]
      change √(N X ((f ≫ g) ≫ dagger (f ≫ g))) ≤
        √(N X (f ≫ dagger f)) * √(N Y (g ≫ dagger g))
      rw [hn hs hr, hn hs ht, hn ht hr, mul_comm]
      refine le_of_eq_of_le (congrArg (N W) ?_) ((hN W).mul_le _ _)
      change dagger (i ≫ k) ≫ (f ≫ g) ≫ r =
        (dagger (i ≫ k) ≫ f ≫ j ≫ k) ≫ dagger (j ≫ k) ≫ g ≫ r
      simp only [Category.assoc, dagger_comp]
      rw [reassoc_of% hk, reassoc_of% hj]
    · change √(N X ((f ≫ dagger f) ≫ dagger (f ≫ dagger f))) = √(N X (f ≫ dagger f)) ^ 2
      rw [Real.sq_sqrt ((hN X).nonneg _), ← Real.sqrt_sq ((hN X).nonneg (f ≫ dagger f)),
        ← (hN X).star_mul_self]
      rfl

end TensorCat
