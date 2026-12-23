import Canon.Lemmas.MicrolocalSheaf.Manifold.RelativeMap
import Canon.MicrolocalSheaf.MicroSupport

/-!
# First properties of the micro-support

The micro-support is closed, depends only on the isomorphism class, is unchanged by shifts and
satisfies the triangle inequality; the zero object has empty micro-support.

## Main results

* `MicrolocalSheaf.isClosed_microSupport`, `MicrolocalSheaf.microSupport_congr`.
* `MicrolocalSheaf.microSupport_shift`, `MicrolocalSheaf.microSupport_obj₂_subset`.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]

section Topological

variable {X : TopCat.{u}} [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {Ω : Opens X} {x : X}

/-- In a distinguished triangle, if the supported stalks of the outer objects vanish, so does
that of the middle one. -/
theorem SupportStalkVanishes.obj₂
    {T : Triangle (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X))} (hT : T ∈ distTriang _)
    (h₁ : SupportStalkVanishes Ω x T.obj₁) (h₃ : SupportStalkVanishes Ω x T.obj₃) :
    SupportStalkVanishes Ω x T.obj₂ := by
  intro i V hV s
  obtain ⟨W, hW, hxW, hs⟩ := h₃ i V hV (s ≫ (shiftFunctor _ i).map T.mor₂)
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT i)
    ((DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω hW) ≫ s) (by
      show _ ≫ (i.negOnePow • (shiftFunctor _ i).map T.mor₂) = 0
      exact (Preadditive.comp_zsmul (R := T.obj₃⟦i⟧)
        ((DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω hW) ≫ s)
        ((shiftFunctor _ i).map T.mor₂) i.negOnePow).trans
        ((congrArg _ ((Category.assoc _ _ _).trans hs)).trans (zsmul_zero _)))
  obtain ⟨W', hW', hxW', hs'⟩ := h₁ i W hxW t
  refine ⟨W', hW'.trans hW, hxW', ?_⟩
  rw [← relativeOpenSheafMap_comp Ω hW' hW, Functor.map_comp, Category.assoc]
  refine (congrArg (CategoryStruct.comp
    ((DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω hW'))) ht).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (fun z => CategoryStruct.comp z
    ((Triangle.shiftFunctor (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) i).obj T).mor₁)
    hs').trans zero_comp

/-- The supported stalks of a zero object vanish. -/
theorem supportStalkVanishes_of_isZero
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)} (hF : IsZero F) :
    SupportStalkVanishes Ω x F :=
  fun i V hV _ => ⟨V, le_rfl, hV, ((Functor.map_isZero (shiftFunctor _ i) hF)).eq_of_tgt _ _⟩

end Topological

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]
  {F G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))}

/-- The micro-support is closed. -/
theorem isClosed_microSupport : IsClosed (microSupport I F) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  simp only [microSupport, mem_compl_iff, mem_ofPred_eq, not_forall, exists_prop] at hp
  obtain ⟨U, hU, hno⟩ := hp
  filter_upwards [eventually_mem_nhds_iff.2 hU] with q hq h using hno (h U hq)

/-- The micro-support is monotone in the set of failing test data. -/
theorem microSupport_subset_of_imp
    (h : ∀ (Ω : Opens (TopCat.of M)) (x : M),
      SupportStalkVanishes Ω x G → SupportStalkVanishes Ω x F) :
    microSupport I F ⊆ microSupport I G := by
  intro p hp U hU
  obtain ⟨x, φ, O, hφ, hxO, hφx, hxU, hnot⟩ := hp U hU
  exact ⟨x, φ, O, hφ, hxO, hφx, hxU, fun hv => hnot (h _ _ hv)⟩

/-- Isomorphic objects have the same micro-support. -/
theorem microSupport_congr (e : F ≅ G) : microSupport I F = microSupport I G :=
  Subset.antisymm (microSupport_subset_of_imp fun _ _ => SupportStalkVanishes.of_iso e.symm)
    (microSupport_subset_of_imp fun _ _ => SupportStalkVanishes.of_iso e)

/-- A shift does not change the micro-support. -/
theorem microSupport_shift (n : ℤ) : microSupport I (F⟦n⟧) = microSupport I F :=
  Subset.antisymm (microSupport_subset_of_imp fun _ _ => (supportStalkVanishes_shift_iff F n).2)
    (microSupport_subset_of_imp fun _ _ => (supportStalkVanishes_shift_iff F n).1)

/-- The micro-support of the middle object of a distinguished triangle lies in the union of those
of the outer objects. -/
theorem microSupport_obj₂_subset
    {T : Triangle (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M)))}
    (hT : T ∈ distTriang _) :
    microSupport I T.obj₂ ⊆ microSupport I T.obj₁ ∪ microSupport I T.obj₃ := by
  intro p hp
  by_contra hn
  simp only [microSupport, mem_union, mem_ofPred_eq, not_or, not_forall, exists_prop] at hn
  obtain ⟨⟨U₁, hU₁, h₁⟩, ⟨U₃, hU₃, h₃⟩⟩ := hn
  obtain ⟨x, φ, O, hφ, hxO, hφx, hxU, hnot⟩ := hp _ (inter_mem hU₁ hU₃)
  exact hnot (SupportStalkVanishes.obj₂ hT
    (not_not.1 fun hv => h₁ ⟨x, φ, O, hφ, hxO, hφx, hxU.1, hv⟩)
    (not_not.1 fun hv => h₃ ⟨x, φ, O, hφ, hxO, hφx, hxU.2, hv⟩))

/-- A zero object has empty micro-support. -/
theorem microSupport_eq_empty_of_isZero (hF : IsZero F) : microSupport I F = ∅ :=
  eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨x, φ, O, hφ, -, -, -, hnot⟩ := hp univ univ_mem
    exact hnot (supportStalkVanishes_of_isZero hF)

end Manifold

end MicrolocalSheaf
