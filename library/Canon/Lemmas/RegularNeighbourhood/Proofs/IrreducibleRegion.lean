/-
A region of space which both of its boundary surfaces carry is irreducible.
-/
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.AnnulusIncompressible
import Canon.Lemmas.RegularNeighbourhood.Proofs.NestedSpheres
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Manifold3.Irreducible

/-!
# Irreducible regions of space

Let the frontier of a compact connected set of three-space consist of two connected parts, each of
which carries the fundamental group of the set.  If some map of the set to the circle is not
homotopic to a constant, then the set is irreducible.

Route: a sphere in the set bounds a ball of space by Alexander's theorem.  The ball cannot contain
the whole frontier, since the set is compact, and if it contains no part of the frontier it lies in
the set.  If it contains one part, the sphere separates the two parts.  A map to the circle has a
logarithm on the sphere, so it can be changed on one side to a map which has a logarithm there; the
changed map and the quotient of the two maps are then trivial on the fundamental group.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_log_of_separated`: maps to the circle on a space with
  two parts which carry its fundamental group and are separated by a simply connected set.
* `ComparisonTheorems.RegularNeighbourhood.isIrreducible_of_surjective`: the region is irreducible.
-/

open Function Metric Set Topology

namespace ComparisonTheorems.RegularNeighbourhood

section Circle

variable {S T Y : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Y]
  [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- A map to the circle has a logarithm if it has one on a part which carries the fundamental
group. -/
theorem exists_log_of_surjective {i : C(S, Y)} {s : S}
    (hi : Surjective (FundamentalGroup.map i s)) (f : C(Y, Circle)) (Q : C(S, ℝ))
    (hQ : ∀ x, Circle.exp (Q x) = f (i x)) : ∃ F : C(Y, ℝ), ∀ y, Circle.exp (F y) = f y := by
  refine Circle.exists_lift_of_forall_map_eq_one f (i s) fun α => ?_
  obtain ⟨β, rfl⟩ := hi α
  have h : f.comp i = Circle.exp.comp Q := ContinuousMap.ext fun x => (hQ x).symm
  have h1 : FundamentalGroup.map (f.comp i) s β = 1 := by
    rw [h, FundamentalGroup.map_comp_apply]
    have : FundamentalGroup.map Q s β = 1 := Subsingleton.elim _ _
    rw [this, map_one]
  rw [← FundamentalGroup.map_comp_apply]
  exact h1

/-- **Maps to the circle on a separated space.**  Let a simply connected set separate two parts of a
normal space, each of which carries the fundamental group.  Then every map to the circle has a
logarithm. -/
theorem exists_log_of_separated [NormalSpace Y] {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) [SimplyConnectedSpace ↥(A ∩ B)] [LocallyPathConnectedSpace ↥(A ∩ B)]
    {i : C(S, Y)} {j : C(T, Y)} {s : S} {t : T} (hi : Surjective (FundamentalGroup.map i s))
    (hj : Surjective (FundamentalGroup.map j t)) (hiA : ∀ x, i x ∈ A) (hjB : ∀ x, j x ∈ B)
    (g : C(Y, Circle)) : ∃ F : C(Y, ℝ), ∀ y, Circle.exp (F y) = g y := by
  classical
  obtain ⟨l, hl⟩ := Manifold3.exists_lift_circle (g.restrict (A ∩ B))
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB) l
  let G : Y → Circle := fun y => if y ∈ A then g y else Circle.exp (L y)
  have hGA : ∀ y ∈ A, G y = g y := fun y hy => if_pos hy
  have hGB : ∀ y ∈ B, G y = Circle.exp (L y) := fun y hy => by
    by_cases h : y ∈ A
    · rw [hGA y h]
      have h1 := hl ⟨y, h, hy⟩
      rw [← hL] at h1
      exact h1.symm
    · exact if_neg h
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← hAB]
    exact (g.continuous.continuousOn.congr hGA).union_of_isClosed
      ((Circle.exp.continuous.comp L.continuous).continuousOn.congr hGB) hA hB
  obtain ⟨P, hP⟩ := exists_log_of_surjective hj ⟨G, hG⟩ (L.comp j) fun x => (hGB _ (hjB x)).symm
  obtain ⟨R, hR⟩ := exists_log_of_surjective hi (g * (⟨G, hG⟩ : C(Y, Circle))⁻¹) 0 fun x => by
    simp [hGA _ (hiA x)]
  refine ⟨R + P, fun y => ?_⟩
  rw [ContinuousMap.add_apply, Circle.exp_add, hR, hP]
  simp

end Circle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Irreducible regions.**  A compact connected set of three-space is irreducible if its frontier
consists of two connected parts, each of which carries the fundamental group, and some map of the
set to the circle has no logarithm. -/
theorem isIrreducible_of_surjective {C S T : Set E3} (hC : IsCompact C) [PathConnectedSpace C]
    [LocallyPathConnectedSpace C] (hfr : frontier C = S ∪ T) (hS : IsPreconnected S)
    (hT : IsPreconnected T) (hSC : S ⊆ C) (hTC : T ⊆ C) {s : S} {t : T}
    (hs : Surjective (FundamentalGroup.map (ContinuousMap.inclusion hSC) s))
    (ht : Surjective (FundamentalGroup.map (ContinuousMap.inclusion hTC) t))
    {g : C(C, Circle)} (hg : ¬ ∃ F : C(C, ℝ), ∀ y, Circle.exp (F y) = g y) :
    Manifold3.IsIrreducible C := by
  intro c hc
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  -- the collar is open in space
  have hco : IsOpenEmbedding fun p => (c p : E3) := by
    refine .of_continuous_injective_isOpenMap (continuous_subtype_val.comp hc.continuous)
      (Subtype.val_injective.comp hc.injective) ?_
    refine TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3) (fun p => ?_)
      (fun y => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact ⟨((chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
      L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  obtain ⟨f, hf, hfo, hfS⟩ := Manifold3.exists_ball_of_bicollar_euclidean hco
  set U : Set E3 := f '' {x | ‖(x : E3)‖ < 1} with hU
  set B : Set E3 := range fun v => (c (v, 0) : E3) with hB
  have hUB : Disjoint U B := by
    rw [hU, ← hfS]
    exact (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun p hp hp' => (ne_of_lt hp) hp')
  have hrange : range f = U ∪ B := by
    rw [hU, ← hfS, ← image_union, ← image_univ]
    congr 1
    ext p
    simpa using le_iff_lt_or_eq.1 (mem_closedBall_zero_iff.1 p.2)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hBC : B ⊆ interior C := by
    rintro _ ⟨v, rfl⟩
    exact interior_maximal (range_subset_iff.2 fun p => (c p).2) hco.isOpen_range ⟨(v, 0), rfl⟩
  have hne : (range f ∩ C).Nonempty := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
    have h : (c (⟨x, hx⟩, 0) : E3) ∈ B := ⟨⟨x, hx⟩, rfl⟩
    exact ⟨_, hrange ▸ Or.inr h, (c (⟨x, hx⟩, 0)).2⟩
  -- each part of the frontier lies on one side of the sphere
  have hside : ∀ A ⊆ frontier C, IsPreconnected A → A ⊆ U ∨ A ⊆ (range f)ᶜ := fun A hA hAc =>
    hAc.subset_or_subset hfo hcl.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (hrange ▸ subset_union_left)) fun x hx => by
        by_contra! h
        rw [mem_union, not_or, mem_compl_iff, not_not, hrange] at h
        exact (hA hx).2 (hBC (h.2.resolve_left h.1))
  -- the sphere does not separate the parts
  have hsep : ∀ {S T : Set E3} (hSC : S ⊆ C) (hTC : T ⊆ C) {s : S} {t : T},
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion hSC) s) →
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion hTC) t) →
      S ⊆ U → T ⊆ (range f)ᶜ → False := by
    intro S T hSC hTC s t hs ht hSU hTf
    let k : sphere (0 : E3) 1 → C := fun v => c (v, 0)
    have hk : IsEmbedding k := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    have hkr : range k = ((↑) ⁻¹' range f ∩ (↑) ⁻¹' Uᶜ : Set C) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        have h : (k v : E3) ∈ B := ⟨v, rfl⟩
        exact ⟨hrange ▸ Or.inr h, disjoint_right.1 hUB h⟩
      · rintro ⟨h1, h2⟩
        rw [mem_preimage, hrange] at h1
        obtain ⟨v, hv⟩ := h1.resolve_left h2
        exact ⟨v, Subtype.ext hv⟩
    let e := hk.toHomeomorph.trans (Homeomorph.setCongr hkr)
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace ↥((↑) ⁻¹' range f ∩ (↑) ⁻¹' Uᶜ : Set C) :=
      e.symm.toHomotopyEquiv.simplyConnectedSpace
    have : LocallyPathConnectedSpace (sphere (0 : E3) 1) :=
      have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    have : LocallyPathConnectedSpace ↥((↑) ⁻¹' range f ∩ (↑) ⁻¹' Uᶜ : Set C) :=
      e.symm.isOpenEmbedding.locallyPathConnectedSpace
    exact hg (exists_log_of_separated (hcl.preimage continuous_subtype_val)
      (hfo.isClosed_compl.preimage continuous_subtype_val) (eq_univ_of_forall fun y => by
        by_cases h : (y : E3) ∈ U
        · exact Or.inl (hrange ▸ Or.inl h)
        · exact Or.inr h) hs ht (fun x => hrange ▸ Or.inl (hSU x.2))
      (fun x h => hTf x.2 (hrange ▸ Or.inl h)) g)
  rcases hside S (hfr ▸ subset_union_left) hS with h1 | h1 <;>
    rcases hside T (hfr ▸ subset_union_right) hT with h2 | h2
  · -- the ball and the set fill the space
    exfalso
    have h3 : C ∪ range f = interior C ∪ U := by
      refine Subset.antisymm (union_subset (fun x hx => ?_) ?_)
        (union_subset_union interior_subset (hrange ▸ subset_union_left))
      · by_cases h : x ∈ interior C
        · exact Or.inl h
        · exact Or.inr ((hfr.subset ⟨subset_closure hx, h⟩).elim (fun h => h1 h) fun h => h2 h)
      · rw [hrange]
        exact union_subset subset_union_right (hBC.trans subset_union_left)
    have h4 : IsClopen (C ∪ range f) :=
      ⟨hC.isClosed.union hcl, h3 ▸ isOpen_interior.union hfo⟩
    refine noncompact_univ E3 ?_
    rw [← h4.eq_univ (hne.mono fun x hx => Or.inl hx.2)]
    exact hC.union (isCompact_range hf.continuous)
  · exact (hsep hSC hTC hs ht h1 h2).elim
  · exact (hsep hTC hSC ht hs h2 h1).elim
  · -- the ball lies in the set
    have : PreconnectedSpace (closedBall (0 : E3) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have h3 : range f ⊆ interior C := subset_interior_of_disjoint_frontier
      (isPreconnected_range hf.continuous) (disjoint_left.2 fun x hx hx' =>
        (hfr.subset hx').elim (fun h => h1 h hx) fun h => h2 h hx) hne
    have h4 : ∀ x, f x ∈ C := fun x => interior_subset (h3 ⟨x, rfl⟩)
    refine ⟨codRestrict f C h4, hf.codRestrict C h4, ?_, ?_⟩
    · convert hfo.preimage (continuous_subtype_val (p := (· ∈ C))) using 1
      ext y
      simp [hU, Subtype.ext_iff]
    · ext y
      have h5 := Set.ext_iff.1 hfS y
      simpa [Subtype.ext_iff, hB] using h5

end ComparisonTheorems.RegularNeighbourhood
