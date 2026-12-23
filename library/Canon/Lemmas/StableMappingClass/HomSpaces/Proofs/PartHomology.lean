/-
Adding a fixed part is an isomorphism in homology in the stable range.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Component
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.ParametrisedBordisms
import Canon.Lemmas.StableMappingClass.EarleEells.Proofs.Fills
import Canon.Lemmas.StableMappingClass.HomSpaces.BarHomology
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.UnionNaturality
import Canon.Lemmas.StableMappingClass.HomSpaces.SurfaceEuler
import Canon.Lemmas.StableMappingClass.Holed.Proofs.GluingHomology

/-!
# Adding a fixed part in the stable range

The classifying maps of two components commute up to homotopy with adding a part, so in the
degrees in which extension by the identity is bijective in homology of mapping class groups,
adding the part is an isomorphism in rational homology.

## Main results

* `StableMappingClass.HomSpaces.isHomologyIsoIn_of_square`
* `StableMappingClass.HomSpaces.isHomologyIsoIn_of_square_right`
* `StableMappingClass.HomSpaces.IsAdded.exists_isHomologyIsoIn`
-/

open CategoryTheory Bundle Set Function HigherBord CobordismProgram Opposite
open StableMappingClass.Classifying (Marking homSSet barSSet barMap)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

universe u

/-- In a square commuting up to homotopy with isomorphisms in homology along one direction, an
isomorphism in a degree on one side gives one on the other. -/
theorem isHomologyIsoIn_of_square {k : Type u} [CommRing k] {n : ℕ} {P P' Q Q' : SSet.{u}}
    {f : P ⟶ Q} {f' : P' ⟶ Q'} {α : P ⟶ P'} {β : Q ⟶ Q'} (H : SSet.Homotopy (f ≫ β) (α ≫ f'))
    (hf : IsHomologyIso k f) (hf' : IsHomologyIso k f') (hβ : IsHomologyIsoIn k n β) :
    IsHomologyIsoIn k n α := by
  refine ⟨fun c hc => ?_, fun z hz e he => ?_⟩
  · obtain ⟨y, hy, e₁, he₁⟩ := hβ.1 _ (isCycle_chainMap f' hc)
    obtain ⟨w, hw, e₂, he₂⟩ := hf.1 n y hy
    obtain ⟨e₃, he₃⟩ := exists_chainBoundary_eq_sub H w hw
    obtain ⟨e', he'⟩ := hf'.2 n (c - chainMap α n w) (hc.sub (isCycle_chainMap α hw))
      (e₁ + chainMap β _ e₂ + e₃) (by
        rw [map_sub, map_add, map_add, ← chainMap_chainBoundary, ← he₁, ← he₂, he₃, map_sub,
          chainMap_comp, chainMap_comp]
        abel)
    exact ⟨w, hw, e', he'⟩
  · obtain ⟨e₃, he₃⟩ := exists_chainBoundary_eq_sub H z hz
    obtain ⟨e₁, he₁⟩ := hβ.2 _ (isCycle_chainMap f hz) (chainMap f' _ e + e₃) (by
      rw [map_add, ← chainMap_chainBoundary, ← he, he₃, chainMap_comp, chainMap_comp]
      abel)
    exact hf.2 n z hz e₁ he₁

/-- In a commuting square with isomorphisms in homology along one direction, an isomorphism in a
degree on the first side gives one on the second. -/
theorem isHomologyIsoIn_of_square_right {k : Type u} [CommRing k] {n : ℕ} {P P' Q Q' : SSet.{u}}
    {f : P ⟶ Q} {f' : P' ⟶ Q'} {α : P ⟶ P'} {β : Q ⟶ Q'} (h : f ≫ β = α ≫ f')
    (hf : IsHomologyIso k f) (hf' : IsHomologyIso k f') (hα : IsHomologyIsoIn k n α) :
    IsHomologyIsoIn k n β := by
  have hcomm : ∀ (m : ℕ) (x : Chains k P m),
      chainMap β m (chainMap f m x) = chainMap f' m (chainMap α m x) := fun m x => by
    rw [← chainMap_comp, ← chainMap_comp, h]
  refine ⟨fun c hc => ?_, fun z hz e he => ?_⟩
  · obtain ⟨y, hy, e₁, he₁⟩ := hf'.1 n c hc
    obtain ⟨x, hx, e₂, he₂⟩ := hα.1 y hy
    refine ⟨chainMap f n x, isCycle_chainMap f hx, e₁ + chainMap f' _ e₂, ?_⟩
    rw [map_add, ← chainMap_chainBoundary, ← he₁, ← he₂, map_sub, hcomm]
    abel
  · obtain ⟨x, hx, e₁, he₁⟩ := hf.1 n z hz
    obtain ⟨e', he'⟩ := hf'.2 n _ (isCycle_chainMap α hx) (e - chainMap β _ e₁) (by
      rw [map_sub, ← chainMap_chainBoundary, ← he₁, map_sub, ← he, ← hcomm]
      abel)
    obtain ⟨e'', he''⟩ := hα.2 x hx e' he'
    refine ⟨e₁ + chainMap f _ e'', ?_⟩
    rw [map_add, ← chainMap_chainBoundary, ← he₁, ← he'']
    abel

variable {A B A' B' : CobObj ComplexModel ComplexFibre 2 0}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] [T2Space S'] [CompactSpace S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {K : Marking A B S} {K' : Marking A' B' S'} {e : S → S'} {v : homSSet A B ⟶ homSSet A' B'}
  {R : Set ((ℕ → ℝ) × ℝ)}

/-- **Adding a part is an isomorphism in rational homology in the stable range.** -/
theorem IsAdded.exists_isHomologyIsoIn (h : IsAdded K K' o o' e v R) {g r g' r' n : ℕ}
    (hS : Surface.IsOfType S g r 0) (hr : 1 ≤ r) (hS' : Surface.IsOfType S' g' r' 0)
    (hr' : 1 ≤ r') (hn : 3 * n + 3 ≤ g) :
    ∃ vc : (K.component : SSet.{0}) ⟶ K'.component,
      vc ≫ K'.component.ι = K.component.ι ≫ v ∧ IsHomologyIsoIn ℚ n vc := by
  have := hS.connectedSpace
  have := hS'.connectedSpace
  have hb := nonempty_boundary hS hr
  have hb' := nonempty_boundary hS' hr'
  obtain ⟨φ, hφ⟩ := exists_hom_apply_mk h.contMDiff h.injective h.preserves
  obtain ⟨vc, hvc, hom⟩ := h.exists_componentMap hb hb' hφ
  obtain ⟨f, hf, hfi⟩ := K.exists_isHomologyIso ℚ hb
    (EarleEells.fillsDiffeoFamilies_of_isOfType o hr hS)
  obtain ⟨f', hf', hfi'⟩ := K'.exists_isHomologyIso ℚ hb'
    (EarleEells.fillsDiffeoFamilies_of_isOfType o' hr' hS')
  obtain ⟨H⟩ := hom hf hf'
  have hiso := isHomologyIsoIn_of_square H hfi hfi' (isHomologyIsoIn_rat
    (isHomologyIsoIn_barMap φ n (bijective_trivialMap_of_apply_mk hS hr hS' hr'
      (h.contMDiff.continuous.isClosedEmbedding h.injective) h.contMDiff h.preserves hφ hn)))
  have hmem : ∀ (D : SimplexCategoryᵒᵖ) (G : (K.component : SSet.{0}).obj D),
      v.app D G.1 ∈ K'.component.obj D := fun D G i => by
    rw [← NatTrans.naturality_apply v]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hvc (op ⦋0⦌)) ⟨_, G.2 i⟩
    exact e ▸ (vc.app (op ⦋0⦌) ⟨_, G.2 i⟩).2
  let v' : (K.component : SSet.{0}) ⟶ K'.component :=
    { app := fun D => ↾fun G => ⟨v.app D G.1, hmem D G⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun G =>
        Subtype.ext (NatTrans.naturality_apply v θ G.1) }
  refine ⟨v', rfl, isHomologyIsoIn_of_square_right
    (f := K.componentInclusion) (f' := K'.componentInclusion) ?_
    (K.isHomologyIso_componentInclusion ℚ).1 (K'.isHomologyIso_componentInclusion ℚ).1 hiso⟩
  refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hvc D) G).symm

end StableMappingClass.HomSpaces
