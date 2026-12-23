import Canon.Models.DiagramSpectra.LoopPostcomp
import Canon.AlgebraicTopology.Spectrum.Diagram.Stable

/-!
# Elementary criteria for weak homotopy equivalences

A map along which continuous maps from compact Hausdorff spaces lift uniquely is a weak homotopy
equivalence; in particular the counit of compactly generated refinement is one.  Weak homotopy
equivalences compose and cancel on the left.
-/

open scoped unitInterval Topology Topology.Homotopy
open WeakEquivalence KTop Topology

noncomputable section

namespace DiagramSpectraModels

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous injection through which every continuous map from a compact Hausdorff space
factors is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_lift (f : C(X, Y)) (hinj : Function.Injective f)
    (hlift : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, Y)),
      ∃ g' : C(K, X), f.comp g' = g) : f.IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_of_help fun n a b hab => ?_
  obtain ⟨c, hc⟩ := hlift (Fin n → I) b
  refine ⟨c, fun z => hinj ((ContinuousMap.congr_fun hc z).trans (hab z).symm), ?_⟩
  rw [hc]
  exact ⟨ContinuousMap.HomotopyRel.refl b _⟩

/-- The identity is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_id : (ContinuousMap.id X).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_lift _ (fun _ _ h => h) fun _ _ _ _ g => ⟨g, ContinuousMap.id_comp g⟩

/-- The counit `k Y → Y` of compactly generated refinement. -/
def kifyCounit (Y : Type) [TopologicalSpace Y] : C(kify Y, Y) :=
  ⟨fromK (T := Y), WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := Y)⟩

/-- A continuous map from a compact Hausdorff space lifts to the compactly generated
refinement. -/
theorem continuous_toK_of_compact {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {g : K → Y} (hg : Continuous g) : Continuous fun k => (toK (g k) : WithGeneratedByTopology KTest.{0} Y) := by
  have hK : IsGeneratedBy KTest.{0} K :=
    (KTop.isGeneratedBy_iff _).2 (inferInstanceAs (CompactlyGeneratedSpace K))
  exact continuous_toK_comp (A := GeneratedByTopCat.of K) g hg

/-- The counit of compactly generated refinement is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_kifyCounit : (kifyCounit Y).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_lift _ (WithGeneratedByTopology.equiv).injective
    fun K _ _ _ g =>
      ⟨⟨fun k : K => toK (T := Y) (g k), continuous_toK_of_compact g.continuous⟩, ContinuousMap.ext fun _ => rfl⟩

/-- The map on path components of a composite. -/
theorem onPathComponents_comp (g : C(Y, Z)) (f : C(X, Y)) :
    (g.comp f).onPathComponents = g.onPathComponents ∘ f.onPathComponents :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

/-- The map on homotopy groups of a composite. -/
theorem onHomotopyGroup_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : X) :
    (g.comp f).onHomotopyGroup (Fin n) x =
      g.onHomotopyGroup (Fin n) (f x) ∘ f.onHomotopyGroup (Fin n) x :=
  funext fun a => Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl

/-- A composite of weak homotopy equivalences is one. -/
theorem isWeakHomotopyEquiv_comp {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquiv)
    (hf : f.IsWeakHomotopyEquiv) : (g.comp f).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun n x => ?_⟩
  · rw [onPathComponents_comp]
    exact hg.1.comp hf.1
  · rw [onHomotopyGroup_comp]
    exact (hg.2 n (f x)).comp (hf.2 n x)

/-- If `g` and `g ∘ f` are weak homotopy equivalences then so is `f`. -/
theorem isWeakHomotopyEquiv_of_comp_left {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquiv)
    (hgf : (g.comp f).IsWeakHomotopyEquiv) : f.IsWeakHomotopyEquiv := by
  refine ⟨?_, fun n x => ?_⟩
  · have h := hgf.1
    rw [onPathComponents_comp] at h
    exact (Function.Bijective.of_comp_iff' hg.1 _).1 h
  · have h := hgf.2 n x
    rw [onHomotopyGroup_comp] at h
    exact (Function.Bijective.of_comp_iff' (hg.2 n (f x)) _).1 h

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_subsingleton [Subsingleton X] [Subsingleton Y] (f : C(X, Y))
    (x : X) : f.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_lift f (fun _ _ _ => Subsingleton.elim _ _)
    fun _ _ _ _ _ => ⟨ContinuousMap.const _ x, ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

end DiagramSpectraModels
