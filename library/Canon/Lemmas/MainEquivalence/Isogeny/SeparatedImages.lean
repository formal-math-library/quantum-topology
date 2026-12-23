import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Objects that are sums of direct images

Let `F i` be finitely many triangulated functors that detect zero objects together, and `N i` the
direct image of `E` along `F i`.  If `F i` sends `N i` to `E` and the other `N j` to zero, an object
that all `F i` send to `E` is the sum of the `N i`.

## Main results

* `CategoryTheory.Functor.exists_bijective_map_comp`: composites of couniversal arrows.
* `CategoryTheory.Functor.bijective_map_comp_of_separated`: the sum.
-/

namespace CategoryTheory.Functor

open Limits Pretriangulated

/-- Couniversal arrows to several functors compose with one to a functor before them. -/
theorem exists_bijective_map_comp {C D E ι : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : ι → D ⥤ E} {H : ι → C ⥤ E} (e : ∀ i, H i ≅ F ⋙ G i) {M : C} {N : D} {P : E}
    {v : F.obj M ⟶ N} (hv : ∀ V, Function.Bijective fun a : V ⟶ M => F.map a ≫ v)
    {c : ∀ i, (G i).obj N ⟶ P}
    (hc : ∀ V, Function.Bijective fun (a : V ⟶ N) i => (G i).map a ≫ c i) :
    ∃ w : ∀ i, (H i).obj M ⟶ P,
      ∀ V, Function.Bijective fun (a : V ⟶ M) i => (H i).map a ≫ w i := by
  refine ⟨fun i => (e i).hom.app M ≫ (G i).map v ≫ c i, fun V => ?_⟩
  have h : Function.Bijective fun (b : ∀ i, (F ⋙ G i).obj V ⟶ P) i => (e i).hom.app V ≫ b i :=
    Function.Bijective.piMap fun i => ((e i).app V).homFromEquiv.symm.bijective
  refine (congrArg Function.Bijective (funext fun a => funext fun i => ?_)).mp
    (h.comp ((hc _).comp (hv V)))
  simp

variable {ι : Type} {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Finite ι] [HasFiniteBiproducts C] (F : ι → C ⥤ D) [∀ i, (F i).CommShift ℤ]
  [∀ i, (F i).IsTriangulated]

/-- **An object with the values of a sum of direct images** at separated functors is their sum. -/
theorem bijective_map_comp_of_separated {N : ι → C} {E : D} {w : ∀ i, (F i).obj (N i) ⟶ E}
    (hw : ∀ i V, Function.Bijective fun a : V ⟶ N i => (F i).map a ≫ w i) [∀ i, IsIso (w i)]
    (h₀ : ∀ i j, j ≠ i → IsZero ((F i).obj (N j)))
    (hF : ∀ V, (∀ i, IsZero ((F i).obj V)) → IsZero V) {O : C} (c : ∀ i, (F i).obj O ⟶ E)
    [∀ i, IsIso (c i)] (V : C) :
    Function.Bijective fun (a : V ⟶ O) i => (F i).map a ≫ c i := by
  choose φ hφ using fun i => (hw i O).2 (c i)
  dsimp only at hφ
  let Φ : O ⟶ ⨁ N := biproduct.lift φ
  have hπ (i) : IsIso ((F i).map (biproduct.π N i)) := by
    classical
    refine ⟨(F i).map (biproduct.ι N i), ?_, ?_⟩
    · have := Fintype.ofFinite ι
      rw [← (F i).map_comp, ← (F i).map_id, ← biproduct.total (f := N),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), (F i).map_add, left_eq_add, (F i).map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [(F i).map_comp, (h₀ i j (Finset.ne_of_mem_erase hj)).eq_of_tgt ((F i).map _) 0, zero_comp]
    · rw [← (F i).map_comp, biproduct.ι_π_self, (F i).map_id]
  have hΦ (i) : IsIso ((F i).map Φ) := by
    have h : (F i).map Φ ≫ (F i).map (biproduct.π N i) ≫ w i = c i := by
      rw [← Category.assoc, ← (F i).map_comp, biproduct.lift_π, hφ]
    exact IsIso.of_isIso_fac_right h
  have : IsIso Φ := by
    obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle Φ
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hF Z fun i => ?_)
    exact (Triangle.isZero₃_iff_isIso₁ _ ((F i).map_distinguished _ hT)).2 (hΦ i)
  have h₁ : Function.Bijective fun (a : V ⟶ O) i => a ≫ φ i := by
    refine ⟨fun a b hab => (cancel_mono Φ).1 (biproduct.hom_ext _ _ fun i => ?_), fun b =>
      ⟨biproduct.lift b ≫ CategoryTheory.inv Φ, funext fun i => ?_⟩⟩
    · rw [Category.assoc, Category.assoc, biproduct.lift_π]
      exact congrFun hab i
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((IsIso.inv_comp_eq Φ).2 (biproduct.lift_π φ i).symm)).trans (biproduct.lift_π b i))
  refine (congrArg Function.Bijective (funext fun a => funext fun i => ?_)).mp
    ((Function.Bijective.piMap fun i => hw i V).comp h₁)
  simp [Pi.map, hφ]

end CategoryTheory.Functor
