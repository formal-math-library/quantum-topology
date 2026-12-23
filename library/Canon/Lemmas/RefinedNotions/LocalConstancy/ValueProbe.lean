/-
Bounded maps of the values of the algebra of classical observables.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation

/-!
# The linear forms on the values of the algebra of observables

The values of the prefactorization algebra of classical observables are convenient vector spaces
under the pairings with sections.  Maps of the values that come from maps of observables are bounded
when those are, for example the coderivations of insertions.

## Main definitions

* `BVTheory.valueProbe`: the linear forms.
* `BVTheory.coderivationLinear`: coderivations as linear maps.

## Main results

* `BVTheory.LInfinityTheory.isConvenientOn_valueProbe`: the values are convenient.
* `BVTheory.isScalarlyBoundedMap_valueProbe`: bounded maps of the values.
-/

open TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {F : PrefactorizationAlgebra.{u} ℝ M}

/-- The linear forms on the values of an algebra of observables: the pairings with sections. -/
abbrev valueProbe (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet E) (U : Opens M) (p : ℤ) :
    Set ((F.obj U).X p → ℝ) :=
  {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)}

variable {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet E}

/-- A set of elements is bounded when the set of their observables is. -/
theorem isScalarlyBounded_valueProbe {U : Opens M} {p : ℤ} {B : Set ((F.obj U).X p)} :
    IsScalarlyBounded (fun φ : valueProbe e U p => φ.1) B ↔
      IsScalarlyBounded (observableValue (U : Set M)) (e U p '' B) := by
  refine ⟨fun h s => ?_, fun h φ => ?_⟩
  · obtain ⟨c, hc⟩ := h ⟨_, s, rfl⟩
    exact ⟨c, by rintro _ ⟨a, ha, rfl⟩; exact hc a ha⟩
  · obtain ⟨_, s, rfl⟩ := φ
    obtain ⟨c, hc⟩ := h s
    exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩

/-- A map of values is bounded when it comes from a bounded map of observables. -/
theorem isScalarlyBoundedMap_valueProbe {U W : Opens M} {p q : ℤ} {S : Set (Jet E)}
    (hS : ∀ a, e U p a ∈ S) {f : (F.obj U).X p → (F.obj W).X q} {g : Jet E → Jet E}
    (hfg : ∀ a, e W q (f a) = g (e U p a))
    (hg : IsScalarlyBoundedMap (observableValue (U : Set M)) (observableValue (W : Set M)) S g) :
    IsScalarlyBoundedMap (fun φ : valueProbe e U p => φ.1) (fun φ : valueProbe e W q => φ.1)
      Set.univ f := fun B _ hB => by
  have h := hg (e U p '' B) (by rintro _ ⟨a, -, rfl⟩; exact hS a)
    (isScalarlyBounded_valueProbe.1 hB)
  refine isScalarlyBounded_valueProbe.2 ?_
  rw [Set.image_image] at h ⊢
  simpa only [hfg] using h

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]

/-- The action of a family of operators on sequences of coefficients as a linear map. -/
def coderivationLinear (k : ℤ) (P : (k : ℕ) → MultiOp E k) : Jet E →ₗ[ℝ] Jet E where
  toFun := coderivation k P
  map_add' := coderivation_add P
  map_smul' := coderivation_smul P

variable [MeasurableSpace M]

/-- **The values of the algebra of classical observables are convenient vector spaces.** -/
theorem LInfinityTheory.isConvenientOn_valueProbe {T : LInfinityTheory n M}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e) (U : Opens M)
    (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
    IsConvenientOn (fun φ : valueProbe e U p => φ.1) Set.univ := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ ℝ)
  have hS : ∀ a, IsClassicalObservable (U : Set M) p (e U p a) :=
    fun a => (hF.range_eq U p).subset ⟨a, rfl⟩
  have hc := isConvenientOn_observableValue (E := T.bundle) U.isOpen p
  have hsmul : ∀ (c : ℝ) (a : (F.obj U).X p), e U p (c • a) = c • e U p a :=
    fun c a => (e U p).map_smul c a
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, fun x _ h => ?_,
    fun x t B _ _ hB ht hd => ?_⟩
  · rintro ⟨_, s, rfl⟩ x - y -
    simp only [map_add]
    exact hc.map_add s _ (hS x) _ (hS y)
  · rintro ⟨_, s, rfl⟩ c x -
    simp only [hsmul]
    exact hc.map_smul s c _ (hS x)
  · refine hF.injective U p ?_
    rw [map_zero]
    exact hc.eq_zero _ (hS x) fun s => h ⟨_, s, rfl⟩
  · obtain ⟨O, hO, hlim⟩ := hc.exists_tendsto (fun j => e U p (x j)) t (e U p '' B)
      (fun j => hS _) (by rintro _ ⟨a, -, rfl⟩; exact hS a) (isScalarlyBounded_valueProbe.1 hB) ht
      fun j k => by
        obtain ⟨b, hb, hjk⟩ := hd j k
        exact ⟨_, ⟨b, hb, rfl⟩, by rw [← map_sub, hjk, hsmul]⟩
    obtain ⟨a, rfl⟩ := (hF.range_eq U p).superset hO
    exact ⟨a, trivial, by rintro ⟨_, s, rfl⟩; exact hlim s⟩

end BVTheory
