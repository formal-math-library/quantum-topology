/-
Complete systems of circles on an open surface, their moves, and the circles they kill.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Logic.Relation

/-!
# Complete systems of circles

The interior of the surface of a balanced diagram is an open surface whose ends are the sutures,
and each family of circles of the diagram is complete: every component left by it has an end.
Two such systems are joined when, after a renumbering, smooth isotopies and handleslides lead
from one to the other through complete systems.

A family kills a set when every local cocycle, with values in any group, that has a potential on
each member of the family has one on the set.  For the circles of a diagram this is the same as
being null-homotopic in the compression body that they define.

## Main definitions

* `Sutured.Slides.IsKilledBy A S`.
* `Sutured.Slides.IsCompleteSystem γ`, `Sutured.Slides.IsSystemStep γ γ'`,
  `Sutured.Slides.SystemsJoined γ γ'`.

## Main results

* `Sutured.Slides.IsKilledBy.trans`, `Sutured.Slides.SystemsJoined.trans`.
* `Sutured.Slides.isCircleIsotopy_comp`, `Sutured.Slides.isCircleHandleslide_comp`: moves are
  carried along embeddings.
* `Sutured.Slides.isCircleHandleslide_of_smooth`: a smooth handleslide is a handleslide.
-/

open Set Topology Function FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

section Killed

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} {A : ι → Set X} {B : κ → Set X}
  {S T : Set X}

/-- Every local cocycle with a potential on each `A i` has one on `S`. -/
def IsKilledBy (A : ι → Set X) (S : Set X) : Prop :=
  ∀ (G : Type) [Group G] (φ : X → X → G), IsLocalCocycle φ → (∀ i, Killed φ (A i)) → Killed φ S

/-- A member of a family is killed by it. -/
theorem isKilledBy_self (A : ι → Set X) (i : ι) : IsKilledBy A (A i) :=
  fun _ _ _ _ h => h i

/-- A subset of a killed set is killed. -/
theorem IsKilledBy.mono (h : IsKilledBy A S) (hT : T ⊆ S) : IsKilledBy A T :=
  fun G _ φ hφ hA => (h G φ hφ hA).mono hT

/-- A set killed by a family whose members are killed by a second one is killed by the second. -/
theorem IsKilledBy.trans (h : IsKilledBy B S) (hB : ∀ k, IsKilledBy A (B k)) : IsKilledBy A S :=
  fun G _ φ hφ hA => h G φ hφ fun k => hB k G φ hφ hA

end Killed

section Systems

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n m k : ℕ}
  {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X} {γ'' : Fin k → Circle → X}

/-- The circles `γ` form a *complete system*: they are smoothly embedded and disjoint and every
component of their complement has a closure that is not compact. -/
structure IsCompleteSystem (γ : Fin n → Circle → X) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)
  disjoint : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))
  reaches : ∀ p ∉ ⋃ i, range (γ i),
    ¬IsCompact (closure (connectedComponentIn (⋃ i, range (γ i))ᶜ p))

/-- One smooth isotopy or one smooth handleslide from a complete system to a complete system. -/
def IsSystemStep (γ γ' : Fin n → Circle → X) : Prop :=
  IsCompleteSystem γ ∧ IsCompleteSystem γ' ∧
    (IsSmoothCircleIsotopy ∅ γ γ' ∨ IsSmoothHandleslide ∅ γ γ')

/-- After a renumbering, isotopies and handleslides lead from one system to the other. -/
def SystemsJoined (γ : Fin n → Circle → X) (γ' : Fin m → Circle → X) : Prop :=
  ∃ σ : Fin n ≃ Fin m, Relation.ReflTransGen IsSystemStep γ (γ' ∘ σ)

/-- A complete system stays one under renumbering. -/
theorem IsCompleteSystem.comp (h : IsCompleteSystem γ) (σ : Fin m ≃ Fin n) :
    IsCompleteSystem (γ ∘ σ) := by
  have hU : (⋃ i, range ((γ ∘ σ) i)) = ⋃ i, range (γ i) :=
    σ.surjective.iUnion_comp fun i => range (γ i)
  exact ⟨fun i => h.isSmoothEmbedding _, h.disjoint.comp_of_injective σ.injective,
    fun p hp => by rw [hU] at hp ⊢; exact h.reaches p hp⟩

/-- The stationary isotopy between systems with the same circles. -/
theorem IsCompleteSystem.isSystemStep (h : IsCompleteSystem γ) {δ : Fin n → Circle → X}
    (hδ : IsCompleteSystem δ) (he : range (range ∘ δ) = range (range ∘ γ)) : IsSystemStep γ δ :=
  ⟨h, hδ, Or.inl ⟨fun i q => γ i q.2,
    fun i => (h.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, he.symm,
    fun _ _ => ⟨fun i => ⟨h.isSmoothEmbedding i, disjoint_empty _⟩, h.disjoint⟩⟩⟩

/-- A move stays a move under a renumbering of both systems. -/
theorem IsSystemStep.comp {δ : Fin n → Circle → X} (h : IsSystemStep γ δ) (σ : Fin m ≃ Fin n) :
    IsSystemStep (γ ∘ σ) (δ ∘ σ) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁.comp σ, h₂.comp σ, ?_⟩
  rcases h₃ with ⟨F, hF, h0, h1, ht⟩ | ⟨τ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, -, hdis,
    hbd⟩
  · refine Or.inl ⟨fun i => F (σ i), fun i => hF _, ?_, ?_,
      fun t hmem => ⟨fun i => (ht t hmem).1 _, (ht t hmem).2.comp_of_injective σ.injective⟩⟩
    · exact (σ.surjective.range_comp fun i => range fun u => F i (0, u)).trans
        (h0.trans (σ.surjective.range_comp (range ∘ γ)).symm)
    · exact (σ.surjective.range_comp fun i => range fun u => F i (1, u)).trans
        (h1.trans (σ.surjective.range_comp (range ∘ δ)).symm)
  · refine Or.inr ⟨(σ.trans τ).trans σ.symm, σ.symm i, σ.symm j, σ.symm.injective.ne hij,
      fun l hlj => ?_, U, P, hU, hsub, hinj, hP, hdiff, disjoint_empty _, fun l hli hlj => ?_, ?_⟩
    · simpa using hl (σ l) fun h => hlj (by rw [← h, σ.symm_apply_apply])
    · exact hdis _ (fun h => hli (by rw [← h, σ.symm_apply_apply]))
        (fun h => hlj (by rw [← h, σ.symm_apply_apply]))
    · simpa using hbd

/-- Being joined is reflexive. -/
theorem SystemsJoined.refl (γ : Fin n → Circle → X) : SystemsJoined γ γ :=
  ⟨Equiv.refl _, .refl⟩

/-- One move joins. -/
theorem IsSystemStep.systemsJoined {δ : Fin n → Circle → X} (h : IsSystemStep γ δ) :
    SystemsJoined γ δ :=
  ⟨Equiv.refl _, .single h⟩

/-- Being joined is transitive. -/
theorem SystemsJoined.trans (h : SystemsJoined γ γ') (h' : SystemsJoined γ' γ'') :
    SystemsJoined γ γ'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨σ.trans τ, hσ.trans (Relation.ReflTransGen.lift (fun δ : Fin m → Circle → X => δ ∘ σ)
    (fun _ _ hab => hab.comp σ) _ _ hτ)⟩

/-- Systems with the same circles are joined. -/
theorem IsCompleteSystem.systemsJoined (h : IsCompleteSystem γ) (h' : IsCompleteSystem γ')
    (σ : Fin n ≃ Fin m) (he : ∀ i, range (γ' (σ i)) = range (γ i)) : SystemsJoined γ γ' :=
  ⟨σ, .single (h.isSystemStep (h'.comp σ) (congrArg range (funext he)))⟩

end Systems

section Smooth

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
  {γ γ' : Fin n → Circle → X}

/-- A smooth handleslide that keeps the numbering is a handleslide. -/
theorem isCircleHandleslide_of_smooth {i j : Fin n} (hij : i ≠ j)
    (hl : ∀ l, l ≠ j → range (γ' l) = range (γ l)) {U : Set ℂ} {P : ℂ → X}
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (γ l)))
    (hbd : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4), P '' Metric.sphere 1 (1 / 4)} :
      Set (Set X)) = {range (γ i), range (γ j), range (γ' j)}) :
    Manifold3.IsCircleHandleslide univ ∅ γ γ' := by
  have hc : Continuous fun z : Manifold3.discWithHoles 2 => P z :=
    continuousOn_iff_continuous_domRestrict.1 (hP.continuousOn.mono hsub)
  have : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 isCompact_discWithHoles_two
  refine ⟨i, j, hij, hl, ⟨_, hc⟩, (hc.isClosedEmbedding fun z w h =>
    Subtype.ext (hinj (hsub z.2) (hsub w.2) h)).isEmbedding, ?_, fun l hli hlj => ?_, ?_⟩
  · exact (subset_univ _).trans_eq sdiff_empty.symm
  · have h := hdis l hli hlj
    rwa [image_eq_range] at h
  · have key : ∀ (c : ℂ) (r : ℝ), Metric.sphere c r ⊆ Manifold3.discWithHoles 2 →
        (fun z : Manifold3.discWithHoles 2 => P z) '' {z | ‖(z : ℂ) - c‖ = r} =
          P '' Metric.sphere c r := fun c r hs => by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm]
      exact ⟨fun ⟨z, hz, he⟩ => ⟨z, hz, he⟩,
        fun ⟨z, hz, he⟩ => ⟨⟨z, hs (mem_sphere_iff_norm.2 hz)⟩, hz, he⟩⟩
    have h3 := key 0 3 fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      refine mem_discWithHoles_two.2 ⟨hz.le, by norm_num [hz], ?_⟩
      have := norm_sub_norm_le z 1
      norm_num [hz] at this
      linarith
    have h0 := key 0 (1 / 4) fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      refine mem_discWithHoles_two.2 ⟨by norm_num [hz], hz.ge, ?_⟩
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_sub_rev] at this
      norm_num [hz] at this
      linarith
    have h1 := key 1 (1 / 4) fun z hz => by
      rw [mem_sphere_iff_norm] at hz
      refine mem_discWithHoles_two.2 ⟨?_, ?_, hz.ge⟩
      · have := norm_sub_norm_le z 1
        norm_num [hz] at this
        linarith
      · have := norm_sub_norm_le (1 : ℂ) z
        rw [norm_sub_rev] at this
        norm_num [hz] at this
        linarith
    simp only [sub_zero] at h3 h0
    simpa [h3, h0, h1] using hbd

end Smooth

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {γ γ' : Fin n → Circle → X} {f : X → Y}

/-- An embedding carries isotopies of families of circles to isotopies in its image. -/
theorem isCircleIsotopy_comp (hf : IsEmbedding f)
    (h : Manifold3.IsCircleIsotopy univ ∅ γ γ') :
    Manifold3.IsCircleIsotopy (range f) ∅ (fun i => f ∘ γ i) fun i => f ∘ γ' i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨fun i => f ∘ F i, fun i => hf.continuous.comp (hF i), fun i => ?_, fun i => ?_,
    fun t => ⟨fun i => ⟨hf.comp ((ht t).1 i).1, ?_⟩, fun i j hij => ?_⟩⟩
  · rw [range_comp f (γ i), ← h0 i, ← range_comp]
    rfl
  · rw [range_comp f (γ' i), ← h1 i, ← range_comp]
    rfl
  · rw [sdiff_empty]
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  · have h := (disjoint_image_iff hf.injective).2 ((ht t).2 hij)
    rw [← range_comp, ← range_comp] at h
    exact h

/-- An embedding carries handleslides to handleslides in its image. -/
theorem isCircleHandleslide_comp (hf : IsEmbedding f)
    (h : Manifold3.IsCircleHandleslide univ ∅ γ γ') :
    Manifold3.IsCircleHandleslide (range f) ∅ (fun i => f ∘ γ i) fun i => f ∘ γ' i := by
  obtain ⟨i, j, hij, hl, P, hP, -, hdis, hbd⟩ := h
  refine ⟨i, j, hij, fun l hlj => ?_, (⟨f, hf.continuous⟩ : C(X, Y)).comp P, hf.comp hP, ?_,
    fun l hli hlj => ?_, ?_⟩
  · rw [range_comp f, range_comp f, hl l hlj]
  · rw [sdiff_empty]
    rintro _ ⟨z, rfl⟩
    exact mem_range_self _
  · rw [range_comp f (γ l), ContinuousMap.coe_comp, range_comp]
    exact (disjoint_image_iff hf.injective).2 (hdis l hli hlj)
  · have h := congrArg (fun S : Set (Set X) => (fun T => f '' T) '' S) hbd
    simpa only [image_insert_eq, image_singleton, ← image_comp, ← range_comp,
      ContinuousMap.coe_comp, ContinuousMap.coe_mk] using h

end Transfer

end Sutured.Slides

end
