import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TensorNilpotence

/-!
# Compact objects and right adjoints of actions

Let the objects `X` of a triangulated category `D` act on a triangulated category `C` by functors
`T X` with right adjoints `R X`, exactly in `X`. The objects `X` for which `R X` keeps compact
objects are closed under cones and retracts, although nothing is known about triangles between the
values of the functors `R X`. So if this holds for compact generators of `D`, it does for all
compact objects.

## Main results

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_exact`: an object between two compact ones.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_of_generators`: the functors `T X`.
* `SatakeTheory.CoarseFunctor.factorsFiniteSums_rightAdjoint_of_generators`: the functors `R X`.
-/

universe w v v' u u'

open CategoryTheory Limits Opposite Pretriangulated Triangulated.CompactThick
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `Z` is compact if two compact objects `A` and `B` have maps `B ⟶ Z ⟶ A` through the
first of which all maps to `Z` factor that the second one kills. -/
theorem factorsFiniteSums_of_exact {A B Z : C} (b : B ⟶ Z) (a : Z ⟶ A)
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ Z), f ≫ a = 0 → ∃ g, g ≫ b = f)
    (hA : factorsFiniteSums.{w} C A) (hB : factorsFiniteSums.{w} C B) :
    factorsFiniteSums.{w} C Z := by
  classical
  intro J Y _ f
  have hsq (s : Finset J) : sigmaRestrict Y s ≫ sigmaRestrict Y s = sigmaRestrict Y s := by
    conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j hj => by
      rw [Category.assoc, ← sigmaRestrict, ι_sigmaRestrict_of_mem Y hj]
  obtain ⟨s, hs⟩ := hB Y (b ≫ f)
  obtain ⟨F, i, d, hF⟩ := distinguished_cocone_triangle₁ a
  obtain ⟨j, hj⟩ := h i (comp_distTriang_mor_zero₁₂ _ hF)
  obtain ⟨g, hg⟩ : ∃ g : A ⟶ ∐ Y, f - f ≫ sigmaRestrict Y s = a ≫ g :=
    Triangle.yoneda_exact₂ _ hF _ (by
      change i ≫ _ = 0
      rw [← hj, Category.assoc, Preadditive.comp_sub, ← Category.assoc b, hs, sub_self, comp_zero])
  obtain ⟨t, ht⟩ := hA Y g
  have hf : f = f ≫ sigmaRestrict Y s + a ≫ g := by rw [← hg]; abel
  refine ⟨s ∪ t, ?_⟩
  rw [hf, Preadditive.add_comp, Category.assoc, Category.assoc,
    comp_sigmaRestrict_mono Y Finset.subset_union_right ht,
    comp_sigmaRestrict_mono Y Finset.subset_union_left (hsq s)]

instance : (factorsFiniteSums.{w} C).IsStableUnderRetracts where
  of_retract r hY J Z _ f := by
    obtain ⟨s, hs⟩ := hY Z (r.r ≫ f)
    exact ⟨s, by simpa using congrArg (r.i ≫ ·) hs⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [LocallySmall.{w} D] {ι : Type w} {G : ι → D} (hc : ∀ i, factorsFiniteSums.{w} D (G i))
  (hgen : ∀ X : D, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
  {T : D ⥤ C ⥤ C} [∀ M, (T.flip.obj M).CommShift ℤ] [∀ M, (T.flip.obj M).IsTriangulated]

include hc hgen

/-- **Compact objects act by functors that keep compact objects** if compact generators do. -/
theorem factorsFiniteSums_of_generators [HasCoproducts.{w} C]
    (hT : ∀ i M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} C ((T.obj (G i)).obj M))
    {X : D} (hX : factorsFiniteSums.{w} D X) {M : C} (hM : factorsFiniteSums.{w} C M) :
    factorsFiniteSums.{w} C ((T.obj X).obj M) := by
  let Q := (factorsFiniteSums.{w} C).inverseImage (T.flip.obj M)
  have : Q.IsStableUnderRetracts := ⟨fun r hY =>
    (factorsFiniteSums.{w} C).prop_of_retract (r.map (T.flip.obj M)) hY⟩
  exact prop_of_factorsFiniteSums G Q hc (fun i => hT i M hM) hgen hX

/-- **The right adjoints of the actions of compact objects keep compact objects** if those of
compact generators do. -/
theorem factorsFiniteSums_rightAdjoint_of_generators {R : D → C ⥤ C} (adj : ∀ X, T.obj X ⊣ R X)
    (hR : ∀ i (n : ℤ) M, factorsFiniteSums.{w} C M →
      factorsFiniteSums.{w} C ((R ((G i)⟦n⟧)).obj M))
    {X : D} (hX : factorsFiniteSums.{w} D X) {M : C} (hM : factorsFiniteSums.{w} C M) :
    factorsFiniteSums.{w} C ((R X).obj M) := by
  let P := factorsFiniteSums.{w} C
  let r {a b : D} (u : a ⟶ b) := (conjugateEquiv (adj b) (adj a) (T.map u)).app M
  have hr {a b : D} (u : a ⟶ b) {Y : C} (f : Y ⟶ (R b).obj M) :
      ((adj a).homEquiv _ _).symm (f ≫ r u) = (T.map u).app Y ≫ ((adj b).homEquiv _ _).symm f := by
    rw [(adj a).homEquiv_counit, (adj b).homEquiv_counit, Functor.map_comp, Category.assoc,
      conjugateEquiv_counit, NatTrans.naturality_assoc]
  -- the value at an object between two others
  have key (t : Triangle D) (ht : t ∈ distTriang D) (h₁ : P ((R t.obj₁).obj M))
      (h₃ : P ((R t.obj₃).obj M)) : P ((R t.obj₂).obj M) := by
    refine factorsFiniteSums_of_exact (r t.mor₂) (r t.mor₁) (fun Y f hf => ?_) h₁ h₃
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (T.obj t.obj₃).obj Y ⟶ M,
        ((adj t.obj₂).homEquiv _ _).symm f = (T.map t.mor₂).app Y ≫ ψ :=
      Triangle.yoneda_exact₂ _ ((T.flip.obj Y).map_distinguished t ht) _ (by
        have := (adj t.obj₁).isLeftAdjoint
        refine (hr t.mor₁ f).symm.trans ?_
        rw [hf, (adj t.obj₁).homEquiv_counit, Functor.map_zero, zero_comp]
        rfl)
    refine ⟨(adj t.obj₃).homEquiv _ _ ψ, ((adj t.obj₂).homEquiv _ _).symm.injective ?_⟩
    rw [hr, Equiv.symm_apply_apply, hψ]
  let E : Dᵒᵖ ⥤ C := rightAdjoints adj ⋙ (evaluation C C).obj M
  let Q : ObjectProperty D := fun X => ∀ n : ℤ, P (E.obj (op (X⟦n⟧)))
  have : Q.IsStableUnderRetracts := ⟨fun r hY n =>
    P.prop_of_retract (((r.map (shiftFunctor D n)).op).map E) (hY n)⟩
  have : Q.IsStableUnderShift ℤ := ⟨fun a => ⟨fun Y hY n =>
    P.prop_of_iso (E.mapIso ((shiftFunctorAdd D a n).app Y).symm.op) (hY (a + n))⟩⟩
  have : Q.IsTriangulatedClosed₂ := .mk' fun t ht h₁ h₃ n =>
    key _ (Triangle.shift_distinguished _ ht n) (h₁ n) (h₃ n)
  have : Q.IsTriangulated := { exists_zero := ⟨0, isZero_zero D, fun n J Y _ f => ⟨∅, by
    have h := (shiftFunctor D n).map_isZero (isZero_zero D)
    have h' : IsZero ((R ((0 : D)⟦n⟧)).obj M) := (IsZero.iff_id_eq_zero _).2
      (((adj _).homEquiv _ _).symm.injective (((T.flip.obj _).map_isZero h).eq_of_src _ _))
    exact h'.eq_of_src _ _⟩⟩ }
  exact P.prop_of_iso (E.mapIso ((shiftFunctorZero D ℤ).app X).symm.op)
    (prop_of_factorsFiniteSums G Q hc (fun i n => hR i n M hM) hgen hX 0)

end SatakeTheory.CoarseFunctor

end
