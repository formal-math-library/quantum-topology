/-
Families of embedded circles permuted by a fixed-point-free involution.
-/
import Canon.Lemmas.Topology.CircleInvolution
import Canon.Lemmas.Combinatorics.InvolutionPairs

/-!
# Embedded circles permuted by a fixed-point-free involution

Let `τ` be a fixed-point-free involution of a Hausdorff space.  An embedded circle that `τ` maps
to itself can be parametrised so that `τ` becomes the antipodal map, and a family of pairwise
disjoint embedded circles that `τ` permutes can be parametrised so that `τ` is the antipodal map
on each circle mapped to itself and carries the parametrisation of each other circle to that of
its image.  These are the parametrisations of the boundary circles of a fundamental domain of a
free involution along which the domain is glued to give the quotient.

## Main results

* `Circle.exists_homeomorph_apply_comp_neg`: reparametrisation of one invariant circle.
* `Circle.exists_family_apply_involution`: reparametrisation of a permuted family of circles.
* `Circle.exists_involutive_image_range_eq`: an involution that maps the union of finitely many
  pairwise disjoint embedded circles into itself permutes the circles.
* `Circle.exists_fold_tube_of_involution`: the circles mapped to themselves are numbered by
  `Fin a`, the pairs of exchanged circles by `Fin b × Bool`, with adapted parametrisations.
-/

open Set Function

namespace Circle

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- An embedded circle `c` that a map `τ` sends to itself, on which `τ` is a continuous involution
without fixed points, can be reparametrised by a homeomorphism `h` of the circle so that `τ`
becomes the antipodal map: `τ (c (h z)) = c (h (-z))`. -/
theorem exists_homeomorph_apply_comp_neg {τ : X → X} {c : Circle → X} (hc : Continuous c)
    (hci : Injective c) (hτc : ContinuousOn τ (range c)) (hmaps : ∀ z, τ (c z) ∈ range c)
    (hinv : ∀ z, τ (τ (c z)) = c z) (hfree : ∀ z, τ (c z) ≠ c z) :
    ∃ h : Circle ≃ₜ Circle, ∀ z, τ (c (h z)) = c (h (-z)) := by
  -- the circle as a homeomorphism onto its image
  let e : Circle ≃ₜ range c := (hc.isClosedEmbedding hci).isEmbedding.toHomeomorph
  have he : ∀ z, (e z : X) = c z := fun z => rfl
  have hτc' : Continuous fun z => τ (c z) :=
    hτc.comp_continuous hc fun z => mem_range_self z
  -- the involution read on the circle
  let s : Circle → Circle := fun z => e.symm ⟨τ (c z), hmaps z⟩
  have hs : ∀ z, c (s z) = τ (c z) := fun z => by
    rw [← he, e.apply_symm_apply]
  have hsc : Continuous s := e.symm.continuous.comp (hτc'.subtype_mk _)
  have hsinv : ∀ z, s (s z) = z := fun z => hci (by rw [hs, hs, hinv])
  have hsfree : ∀ z, s z ≠ z := fun z hz => hfree z (by rw [← hs, hz])
  let S : Circle ≃ₜ Circle :=
    { toFun := s
      invFun := s
      left_inv := hsinv
      right_inv := hsinv
      continuous_toFun := hsc
      continuous_invFun := hsc }
  obtain ⟨h, hh⟩ := exists_homeomorph_apply_neg S hsinv hsfree
  exact ⟨h, fun z => by rw [← hs]; exact congrArg c (hh z)⟩

/-- Let `τ` be a continuous involution without fixed points of a Hausdorff space and `c k` a
family of pairwise disjoint embedded circles that `τ` permutes: it maps the circle `c k` onto
the circle `c (σ k)`.  Then the circles have parametrisations `γ k` such that `τ` is the antipodal
map on each circle mapped to itself, `τ (γ k z) = γ k (-z)`, and carries the parametrisation of
each other circle to that of its image, `τ (γ k z) = γ (σ k) z`. -/
theorem exists_family_apply_involution {ι : Type*} {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {c : ι → Circle → X}
    (hc : ∀ k, Continuous (c k)) (hci : ∀ k, Injective (c k))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {σ : ι → ι}
    (hσ : ∀ k, τ '' range (c k) = range (c (σ k))) :
    ∃ γ : ι → Circle → X, (∀ k, Continuous (γ k)) ∧ (∀ k, Injective (γ k)) ∧
      (∀ k, range (γ k) = range (c k)) ∧ (∀ k, σ k = k → ∀ z, τ (γ k z) = γ k (-z)) ∧
      ∀ k, σ k ≠ k → ∀ z, τ (γ k z) = γ (σ k) z := by
  classical
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  -- the permutation of the circles is an involution
  have hσσ : ∀ k, σ (σ k) = k := by
    intro k
    by_contra hne
    have h1 : range (c (σ (σ k))) = range (c k) := by
      rw [← hσ, ← hσ, image_image]
      simp [hτ]
    have h2 : Disjoint (range (c (σ (σ k)))) (range (c k)) := hcd hne
    rw [h1, disjoint_self] at h2
    exact (range_nonempty (c k)).ne_empty h2
  have hτinj : Injective τ := fun x y hxy => by rw [← hτ x, ← hτ y, hxy]
  -- the invariant circles, reparametrised
  have hfix : ∀ k, σ k = k → ∃ h : Circle ≃ₜ Circle, ∀ z, τ (c k (h z)) = c k (h (-z)) := by
    intro k hk
    refine exists_homeomorph_apply_comp_neg (hc k) (hci k) hτc.continuousOn (fun z => ?_)
      (fun z => hτ _) (fun z => hfree _)
    have := hσ k
    rw [hk] at this
    rw [← this]
    exact mem_image_of_mem τ (mem_range_self z)
  choose! h hh using hfix
  refine ⟨fun k => if σ k = k then c k ∘ h k else if k < σ k then c k else τ ∘ c (σ k),
    fun k => ?_, fun k => ?_, fun k => ?_, fun k hk z => ?_, fun k hk z => ?_⟩
  · dsimp only
    split_ifs
    · exact (hc k).comp (h k).continuous
    · exact hc k
    · exact hτc.comp (hc _)
  · dsimp only
    split_ifs
    · exact (hci k).comp (h k).injective
    · exact hci k
    · exact hτinj.comp (hci _)
  · dsimp only
    split_ifs
    · rw [range_comp, (h k).surjective.range_eq, image_univ]
    · rfl
    · rw [range_comp, hσ, hσσ]
  · simp only [if_pos hk, comp_apply]
    exact hh k hk z
  · have hk' : ¬ k = σ k := fun h => hk h.symm
    simp only [if_neg hk, hσσ, if_neg hk']
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, comp_apply, hτ]
    · rw [if_pos hgt, if_neg (not_lt.2 hgt.le), comp_apply]

/-- A continuous involution `τ` that maps the union of finitely many pairwise disjoint embedded
circles into itself permutes the circles: it maps the circle `c k` onto a circle `c (σ k)`, and
`σ` is an involution. -/
theorem exists_involutive_image_range_eq {ι : Type*} [Finite ι] {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) {c : ι → Circle → X} (hc : ∀ k, Continuous (c k))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hmaps : ∀ k z, τ (c k z) ∈ ⋃ l, range (c l)) :
    ∃ σ : ι → ι, Involutive σ ∧ ∀ k, τ '' range (c k) = range (c (σ k)) := by
  have hclosed : ∀ l, IsClosed (range (c l)) := fun l => (isCompact_range (hc l)).isClosed
  -- the image of a circle is connected, so it lies in one circle
  have hsub : ∀ k, ∃ l, τ '' range (c k) ⊆ range (c l) := by
    intro k
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hmaps k 1)
    refine ⟨l, ?_⟩
    have hpre : IsPreconnected (τ '' range (c k)) :=
      (isPreconnected_range (hc k)).image τ hτc.continuousOn
    have hv : IsClosed (⋃ m ∈ {m : ι | m ≠ l}, range (c m)) :=
      (Set.toFinite _).isClosed_biUnion fun m _ => hclosed m
    have hdisj : range (c l) ∩ ⋃ m ∈ {m : ι | m ≠ l}, range (c m) = ∅ := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_iUnion₂_right]
      intro m hm
      exact hcd (Ne.symm hm)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (hclosed l) hv
      (by
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨m, hm⟩ := mem_iUnion.1 (hmaps k z)
        by_cases hml : m = l
        · exact Or.inl (hml ▸ hm)
        · exact Or.inr (mem_biUnion (show m ∈ {m : ι | m ≠ l} from hml) hm))
      (by rw [hdisj, inter_empty]) with h | h
    · exact h
    · exfalso
      have h1 : τ (c k 1) ∈ range (c l) ∩ ⋃ m ∈ {m : ι | m ≠ l}, range (c m) :=
        ⟨hl, h (mem_image_of_mem τ (mem_range_self 1))⟩
      rw [hdisj] at h1
      exact h1
  choose σ hσ using hsub
  have hττ : ∀ s : Set X, τ '' (τ '' s) = s := fun s => by
    rw [image_image]
    simp [hτ]
  have hσσ : Involutive σ := by
    intro k
    by_contra hne
    have h1 : range (c k) ⊆ range (c (σ (σ k))) := by
      rw [← hττ (range (c k))]
      exact (image_mono (hσ k)).trans (hσ (σ k))
    exact (disjoint_left.1 (hcd hne)) (h1 (mem_range_self 1)) (mem_range_self 1)
  refine ⟨σ, hσσ, fun k => (hσ k).antisymm ?_⟩
  have h2 := image_mono (f := τ) (hσ (σ k))
  rwa [hττ, hσσ k] at h2

/-- **Circles exchanged by a free involution.**  Let `τ` be a continuous involution without
fixed points of a Hausdorff space that maps the union of finitely many pairwise disjoint embedded
circles `c k` into itself.  Then the circles can be numbered by `Fin a ⊕ Fin b × Bool` and
parametrised anew so that `τ` is the antipodal map on each circle of the first kind and carries
the parametrisation of the circle `(i, s)` of the second kind to that of the circle `(i, !s)`. -/
theorem exists_fold_tube_of_involution {ι : Type*} [Finite ι] {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {c : ι → Circle → X}
    (hc : ∀ k, Continuous (c k)) (hci : ∀ k, Injective (c k))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hmaps : ∀ k z, τ (c k z) ∈ ⋃ l, range (c l)) :
    ∃ (a b : ℕ) (e : Fin a ⊕ Fin b × Bool ≃ ι) (γ : ι → Circle → X),
      (∀ k, Continuous (γ k)) ∧ (∀ k, Injective (γ k)) ∧ (∀ k, range (γ k) = range (c k)) ∧
      (∀ i z, τ (γ (e (Sum.inl i)) z) = γ (e (Sum.inl i)) (-z)) ∧
      ∀ i s z, τ (γ (e (Sum.inr (i, s))) z) = γ (e (Sum.inr (i, !s))) z := by
  obtain ⟨σ, hσσ, hσ⟩ := exists_involutive_image_range_eq hτc hτ hc hcd hmaps
  obtain ⟨a, b, e, he1, he2⟩ := hσσ.exists_equiv_sum_prod_bool
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_family_apply_involution hτc hτ hfree hc hci hcd hσ
  refine ⟨a, b, e, γ, h1, h2, h3, fun i z => h4 _ (he1 i) z, fun i s z => ?_⟩
  rw [← he2]
  refine h5 _ (fun h => ?_) z
  rw [he2] at h
  have := e.injective h
  simp at this

end Circle
