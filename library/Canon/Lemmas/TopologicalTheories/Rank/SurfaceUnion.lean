/-
The surfaces of two pieces of a 4-manifold taken together.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.Solvable.Transfer

/-!
# The surfaces of two pieces together

Let two maps embed open sets of two spaces disjointly into a third, the sum of whose second
homologies is that of the third.  Then surface bases that meet in pairs in the pieces form one in
the whole, with whatever depths the two maps give.

## Main results

* `FarTopology.Rank.exists_surfaces_union`.
-/

open CategoryTheory AlgebraicTopology Function Set Topology TopManifold

noncomputable section

namespace FarTopology.Rank

/-- **The surfaces of two pieces together.** -/
theorem exists_surfaces_union {V₁ V₂ X : Type} [TopologicalSpace V₁] [TopologicalSpace V₂]
    [TopologicalSpace X] {k₁ k₂ : ℕ}
    {N : Fin k₁ ⊕ Fin k₁ → ∀ x : V₁, Subgroup (FundamentalGroup V₁ x)}
    {N' : Fin k₂ ⊕ Fin k₂ → ∀ x : V₂, Subgroup (FundamentalGroup V₂ x)}
    (m : ℕ)
    {e₁ : C(V₁, X)} {e₂ : C(V₂, X)} {U₁ : Set V₁} {U₂ : Set V₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : IsOpenEmbedding (U₁.domRestrict e₁)) (hf₂ : IsOpenEmbedding (U₂.domRestrict e₂))
    (hdisj : ∀ x ∈ U₁, ∀ y ∈ U₂, e₁ x ≠ e₂ y)
    (hH : Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))).hom p.1 +
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2)
    {S₁ : Fin k₁ ⊕ Fin k₁ → Set V₁} {S₂ : Fin k₂ ⊕ Fin k₂ → Set V₂}
    (b₁ : Module.Basis (Fin k₁ ⊕ Fin k₁) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V₁)))
    (b₂ : Module.Basis (Fin k₂ ⊕ Fin k₂) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V₂)))
    (hS₁ : ∀ s, IsFramedSurface (N s) (S₁ s)) (hS₂ : ∀ s, IsFramedSurface (N' s) (S₂ s))
    (hSU₁ : ∀ s, S₁ s ⊆ U₁) (hSU₂ : ∀ s, S₂ s ⊆ U₂)
    (hN₁ : ∀ s, ∀ x, (N s x).map (FundamentalGroup.map e₁ x) ≤
      derivedSeries (FundamentalGroup X (e₁ x)) (surfaceDepth m s))
    (hN₂ : ∀ s, ∀ x, (N' s x).map (FundamentalGroup.map e₂ x) ≤
      derivedSeries (FundamentalGroup X (e₂ x)) (surfaceDepth m s))
    (hb₁ : ∀ s, IsSurfaceClass (S₁ s) (b₁ s)) (hb₂ : ∀ s, IsSurfaceClass (S₂ s) (b₂ s))
    (hp₁ : MeetInPairs S₁) (hp₂ : MeetInPairs S₂) :
    ∃ (k : ℕ) (S : Fin k ⊕ Fin k → Set X)
      (b : Module.Basis (Fin k ⊕ Fin k) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))),
      (∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s)) ∧ (∀ s, IsSurfaceClass (S s) (b s)) ∧
        MeetInPairs S := by
  let E : (Fin k₁ ⊕ Fin k₁) ⊕ (Fin k₂ ⊕ Fin k₂) ≃ Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
  let gl : Fin k₁ → Fin (k₁ + k₂) := fun a => finSumFinEquiv (.inl a)
  let gr : Fin k₂ → Fin (k₁ + k₂) := fun a => finSumFinEquiv (.inr a)
  have hEl : ∀ s : Fin k₁ ⊕ Fin k₁, E (.inl s) = s.map gl gl := by rintro (a | a) <;> rfl
  have hEr : ∀ s : Fin k₂ ⊕ Fin k₂, E (.inr s) = s.map gr gr := by rintro (a | a) <;> rfl
  let T : Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂) → Set X := fun s =>
    Sum.elim (fun s => e₁ '' S₁ s) (fun s => e₂ '' S₂ s) (E.symm s)
  have hTl : ∀ s : Fin k₁ ⊕ Fin k₁, T (s.map gl gl) = e₁ '' S₁ s := fun s => by simp [T, ← hEl]
  have hTr : ∀ s : Fin k₂ ⊕ Fin k₂, T (s.map gr gr) = e₂ '' S₂ s := fun s => by simp [T, ← hEr]
  have hcases : ∀ P : Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂) → Prop,
    (∀ s : Fin k₁ ⊕ Fin k₁, P (s.map gl gl)) →
      (∀ s : Fin k₂ ⊕ Fin k₂, P (s.map gr gr)) → ∀ s, P s := fun P h₁ h₂ s => by
    obtain ⟨a | a, rfl⟩ := E.surjective s
    · exact hEl a ▸ h₁ a
    · exact hEr a ▸ h₂ a
  have hdisj' : ∀ s t, Disjoint (e₁ '' S₁ s) (e₂ '' S₂ t) := fun s t => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact hdisj x (hSU₁ s hx) y (hSU₂ t hy) h.symm
  have hq₁ := hp₁.image e₁ hU₁ hSU₁ hf₁
  have hq₂ := hp₂.image e₂ hU₂ hSU₂ hf₂
  let _ : Module ℤ
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V₁)) ×
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V₂))) := Prod.instModule
  let F := ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)).hom.coprod
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)).hom)
  let L := LinearEquiv.ofBijective F hH
  have hbl : ∀ s, (((b₁.prod b₂).map L).reindex E) (s.map gl gl) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)).hom (b₁ s) := fun s => by
    rw [← hEl, Module.Basis.reindex_apply, E.symm_apply_apply, Module.Basis.map_apply]
    show F ((b₁.prod b₂) (.inl s)) = _
    simp [F]
  have hbr : ∀ s, (((b₁.prod b₂).map L).reindex E) (s.map gr gr) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)).hom (b₂ s) := fun s => by
    rw [← hEr, Module.Basis.reindex_apply, E.symm_apply_apply, Module.Basis.map_apply]
    show F ((b₁.prod b₂) (.inr s)) = _
    simp [F]
  refine ⟨k₁ + k₂, T, ((b₁.prod b₂).map L).reindex E, hcases _ (fun s => ?_) (fun s => ?_),
    hcases _ (fun s => ?_) (fun s => ?_), fun j => ?_, hcases _ (fun s => ?_) (fun s => ?_)⟩
  · rw [hTl, show surfaceDepth m (s.map gl gl) = surfaceDepth m s by rcases s with a | a <;> rfl]
    exact (hS₁ s).image e₁ hU₁ (hSU₁ s) hf₁ fun x _ => hN₁ s x
  · rw [hTr, show surfaceDepth m (s.map gr gr) = surfaceDepth m s by rcases s with a | a <;> rfl]
    exact (hS₂ s).image e₂ hU₂ (hSU₂ s) hf₂ fun x _ => hN₂ s x
  · rw [hTl, hbl]
    exact (hb₁ s).image e₁ (hf₁.isEmbedding.comp (IsEmbedding.inclusion (hSU₁ s)))
  · rw [hTr, hbr]
    exact (hb₂ s).image e₂ (hf₂.isEmbedding.comp (IsEmbedding.inclusion (hSU₂ s)))
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · show MeetOnceTransversely (T ((Sum.inl j).map gl gl)) (T ((Sum.inr j).map gl gl))
      rw [hTl, hTl]
      exact hq₁.1 j
    · show MeetOnceTransversely (T ((Sum.inl j).map gr gr)) (T ((Sum.inr j).map gr gr))
      rw [hTr, hTr]
      exact hq₂.1 j
  · refine hcases _ (fun t hst hsw => ?_) fun t _ _ => hTl s ▸ hTr t ▸ hdisj' s t
    rw [show (s.map _ _).swap = s.swap.map _ _ from by rcases s with a | a <;> rfl] at hsw
    rw [hTl, hTl]
    exact hq₁.2 s t (fun h => hst (h ▸ rfl)) fun h => hsw (h ▸ rfl)
  · refine hcases _ (fun t _ _ => hTr s ▸ hTl t ▸ (hdisj' t s).symm) fun t hst hsw => ?_
    rw [show (s.map _ _).swap = s.swap.map _ _ from by rcases s with a | a <;> rfl] at hsw
    rw [hTr, hTr]
    exact hq₂.2 s t (fun h => hst (h ▸ rfl)) fun h => hsw (h ▸ rfl)

end FarTopology.Rank

end
