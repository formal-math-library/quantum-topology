/-
Derived adjunctions computed by alternating Čech complexes.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.CechResolution
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.ResolutionAdjunction
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Derived adjunctions computed by alternating Čech complexes

Let a functor assign to each object a diagram of its restrictions to the intersections of members of
a cover, extended again to the whole, so that its total complexes are resolutions.  If the values of
a right adjoint `R` of an exact functor `L` on these restrictions are the values of exact functors,
the functor on derived categories induced by the total complexes of the latter is right adjoint to
`L`.

## Main definitions and results

* `FurtherTheory.PushforwardAdjunction.quasiIso_resolve_app`: total complexes are resolutions.
* `FurtherTheory.PushforwardAdjunction.derivedAdjunction`: the adjunction.
-/

universe w w₁ w₂ v v' v'' u u' u''

open CategoryTheory Limits AlternatingCech

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {E : Type u} [Category.{v} E] [Abelian E]
  (Φ : E ⥤ Finset ι ⥤ E) [Φ.Additive] (η : 𝟭 E ⟶ Φ ⋙ (evaluation (Finset ι) E).obj ∅)
  [∀ M, IsIso (η.app M)]

/-- **Total complexes are resolutions** if exact functors that jointly reflect isomorphisms each
invert the transition maps along one index. -/
theorem quasiIso_resolve_app {σ : Type*} {B : σ → Type u''} [∀ i, Category.{v''} (B i)]
    [∀ i, Abelian (B i)] {V : ∀ i, E ⥤ B i} (hV : JointlyReflectIsomorphisms V)
    [∀ i, (V i).Additive] [∀ i, PreservesFiniteLimits (V i)] [∀ i, PreservesFiniteColimits (V i)]
    (hloc : ∀ i, ∃ j, ∀ M s, IsIso ((V i).map
      ((Φ.obj M).map (homOfLE (Finset.subset_insert j s))))) (K : CochainComplex E ℤ) :
    QuasiIso ((resolve Φ η).app K) :=
  (hV.quasiIso_iff _).2 fun i ↦ by
    obtain ⟨j, hj⟩ := hloc i
    exact quasiIso_map_resolve Φ η (V i) K j fun n s ↦ hj (K.X n) s

variable {D : Type u'} [Category.{v'} D] [Abelian D] {R : E ⥤ D} [R.Additive]

omit [LinearOrder ι] [Fintype ι] in
instance : (Φ ⋙ (Functor.whiskeringRight (Finset ι) E D).obj R).Additive where
  map_add {M N f g} := NatTrans.ext <| funext fun s ↦ by
    change R.map ((Φ.map (f + g)).app s) = R.map ((Φ.map f).app s) + R.map ((Φ.map g).app s)
    rw [Φ.map_add, NatTrans.app_add, R.map_add]

variable {Φ} {Ψ : E ⥤ Finset ι ⥤ D} [Ψ.Additive]
  (κ : Ψ ⟶ Φ ⋙ (Functor.whiskeringRight (Finset ι) E D).obj R)

/-- The comparison of two ways to compute the values of a functor on total complexes. -/
def totalComparison : totalOn Ψ (isUpperFamily_nonemptyFamily ι) ⟶
    totalOn Φ (isUpperFamily_nonemptyFamily ι) ⋙ R.mapHomologicalComplex (.up ℤ) :=
  totalOnMap _ κ ≫ (totalOnPostcompIso Φ _ R).inv

variable (hκ : ∀ M (s : Finset ι), s.Nonempty → IsIso ((κ.app M).app s))

include hκ in
theorem quasiIso_totalComparison_app (K : CochainComplex E ℤ) :
    QuasiIso ((totalComparison κ).app K) := by
  have : QuasiIso ((totalOnMap (isUpperFamily_nonemptyFamily ι) κ).app K) :=
    quasiIso_mapTotal _ _ fun s hs ↦ by
      have (n : ℤ) : IsIso ((((systemMap κ).app K).app s).f n) :=
        hκ (K.X n) s (mem_nonemptyFamily.1 hs)
      have := HomologicalComplex.Hom.isIso_of_components (((systemMap κ).app K).app s)
      infer_instance
  rw [totalComparison, NatTrans.comp_app]
  infer_instance

variable [∀ s, PreservesFiniteLimits (Ψ ⋙ (evaluation (Finset ι) D).obj s)]
  [∀ s, PreservesFiniteColimits (Ψ ⋙ (evaluation (Finset ι) D).obj s)]

include hκ in
theorem mapsQuasiIsos_totalOn_comp : CochainComplex.MapsQuasiIsos
    (totalOn Φ (isUpperFamily_nonemptyFamily ι) ⋙ R.mapHomologicalComplex (.up ℤ)) :=
  ⟨fun {K K'} f _ ↦ by
    have := quasiIso_totalComparison_app κ hκ K
    have := quasiIso_totalComparison_app κ hκ K'
    have := quasiIso_totalOn_map Ψ (isUpperFamily_nonemptyFamily ι) f
    have h : QuasiIso ((totalComparison κ).app K ≫ (totalOn Φ (isUpperFamily_nonemptyFamily ι) ⋙
        R.mapHomologicalComplex (.up ℤ)).map f) := by
      rw [← NatTrans.naturality]
      infer_instance
    exact quasiIso_of_comp_left ((totalComparison κ).app K) _⟩

variable [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} D] {L : D ⥤ E} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ R)
  (hη : ∀ K, QuasiIso ((resolve Φ η).app K))
  (hcon : ∀ s : Finset ι, s.Nonempty → ∃ j, ∀ M t,
    IsIso ((Φ.obj ((Φ.obj M).obj s)).map (homOfLE (Finset.subset_insert j t))))

/-- **The functor induced by the total complexes is right adjoint to the exact functor `L`**, for a
right adjoint `R` of `L` whose values on the restrictions to non-empty subsets are those of `Ψ`. -/
def derivedAdjunction : L.mapDerivedCategory ⊣
    CochainComplex.descend (totalOn Ψ (isUpperFamily_nonemptyFamily ι)) :=
  have := mapsQuasiIsos_totalOn_comp κ hκ
  (mapDerivedOfResolution adj (resolve Φ η) hη fun K ↦
    quasiIso_map_resolve_total Φ η R (isUpperFamily_nonemptyFamily ι) ((system Φ).obj K) fun s hs ↦
      (hcon s (mem_nonemptyFamily.1 hs)).imp fun _ hj n t ↦ hj (K.X n) t).ofNatIsoRight
    (CochainComplex.descendIsoOfQuasiIso (totalComparison κ)
      (quasiIso_totalComparison_app κ hκ)).symm

end FurtherTheory.PushforwardAdjunction

end
