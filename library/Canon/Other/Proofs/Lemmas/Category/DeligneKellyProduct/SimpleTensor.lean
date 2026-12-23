import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SemisimpleField
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Decomposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.FusionProduct

/-!
# Simple objects of Deligne–Kelly products over algebraically closed fields

Over an algebraically closed field the simple objects of a Deligne–Kelly product of
ind-completions of finite semisimple categories are exactly the pure tensors of simple objects.
-/

open CategoryTheory Limits

namespace Canon

universe v

namespace IsDeligneKellyProduct

variable {k : Type v} [Field k] [IsAlgClosed k] {M : Type (v + 1)} [Category.{v} M]
  [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M] {N : Type (v + 1)} [Category.{v} N]
  [Abelian N] [Linear k N]
  [IsIndFiniteSemisimple k N] {P : Type (v + 1)} [Category.{v} P] [Abelian P] [Linear k P]
  [IsIndFiniteSemisimple k P] {F : M ⥤ N ⥤ P}

/-- Over an algebraically closed field pure tensors of simple objects are simple. -/
theorem simple_obj (h : IsDeligneKellyProduct k F) (s : M) (t : N) [Simple s] [Simple t] :
    Simple ((F.obj s).obj t) := by
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  have : IsLocallyPresentable.{v} M := IsIndFiniteSemisimple.isLocallyPresentable k
  have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) t ‹_›
  refine IsIndFiniteSemisimple.simple_of_scalarEnd (k := k)
    (h.not_isZero_obj (Simple.not_isZero s) (Simple.not_isZero t)) fun f ↦ ?_
  obtain ⟨r, a, b, rfl⟩ := h.exists_eq_sum f
  choose x hx using fun i ↦ IsIndFiniteSemisimple.exists_smul_eq k s (a i)
  choose y hy using fun i ↦ IsIndFiniteSemisimple.exists_smul_eq k t (b i)
  refine ⟨∑ i, x i * y i, ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := (h.isCocontinuousBilinear.cocontinuousLinear_left s).linear
  have := (h.isCocontinuousBilinear.cocontinuousLinear_right t).linear
  have hFa : (F.map (a i)).app t = x i • 𝟙 ((F.obj s).obj t) := by
    rw [← hx i]
    exact ((F.flip.obj t).map_smul (x i) _).trans
      (congrArg (x i • ·) ((F.flip.obj t).map_id s))
  rw [hFa, ← hy i, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Category.id_comp, smul_smul]

/-- Over an algebraically closed field each simple object is a pure tensor of simple objects. -/
theorem exists_iso_simple_obj (h : IsDeligneKellyProduct k F) (S : P) [Simple S] :
    ∃ (s : M) (t : N), Simple s ∧ Simple t ∧ Nonempty (S ≅ (F.obj s).obj t) := by
  obtain ⟨m, n, hm, hn, ⟨r⟩⟩ := h.exists_retract_simple S
  obtain ⟨ι, _, s, hs, p, q, hpq⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k m
  obtain ⟨κ, _, t, ht, p', q', hpq'⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k n
  by_contra hne
  push Not at hne
  have hz : ∀ i j (f : S ⟶ (F.obj (s i)).obj (t j)), f = 0 := fun i j f ↦ by
    by_contra hf
    have := hs i
    have := ht j
    have := h.simple_obj (s i) (t j)
    have := isIso_of_hom_simple hf
    exact (hne (s i) (t j) (hs i) (ht j)).false (asIso f)
  have := (h.isCocontinuousBilinear.cocontinuousLinear_left m).additive
  have := (h.isCocontinuousBilinear.cocontinuousLinear_right n).additive
  have h0 : r.i = 0 := by
    rw [← Category.comp_id r.i, ← (F.obj m).map_id, ← hpq', Functor.map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Functor.map_comp, ← Category.assoc]
    have h1 : r.i ≫ (F.obj m).map (p' j) = 0 := by
      have := (h.isCocontinuousBilinear.cocontinuousLinear_right (t j)).additive
      have hm1 : ∑ i, (F.map (p i)).app (t j) ≫ (F.map (q i)).app (t j) = 𝟙 _ := by
        refine Eq.trans ?_ (((F.flip.obj (t j)).map_sum _ _).symm.trans
          ((congrArg (F.flip.obj (t j)).map hpq).trans ((F.flip.obj (t j)).map_id m)))
        exact Finset.sum_congr rfl fun i _ ↦ ((F.flip.obj (t j)).map_comp _ _).symm
      rw [← Category.comp_id (r.i ≫ (F.obj m).map (p' j)), ← hm1, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hz i j _)).trans zero_comp)
    rw [h1, zero_comp]
  exact id_nonzero S (by rw [← r.retract, h0, zero_comp])

end IsDeligneKellyProduct

end Canon
