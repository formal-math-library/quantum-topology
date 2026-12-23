import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam

/-!
# Links with one image and one direction

A connected part of a link lies on one component. Two links that cover the same points, every
component running the same way at one of its points,
differ by a numbering and by changes of parameter, so they are isotopic.

## Main results

* `Canon.Link.isIsotopic_of_image_eq`
-/

noncomputable section

open Set

namespace Canon.Link

variable {L L' : Link}

/-- A connected part of a link lies on one of its components. -/
theorem exists_subset_range (L : Link) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsPreconnected A) (hne : A.Nonempty) (h : A ⊆ L.image) : ∃ m, A ⊆ range (L.curve m) := by
  obtain ⟨x, hx⟩ := hne
  have hclosed : ∀ k, IsClosed (range (L.curve k)) := fun k => by
    rw [← (L.periodic k).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth k).continuous).isClosed
  obtain ⟨m, hm⟩ := mem_iUnion.1 (h hx)
  refine ⟨m, fun y hy => by_contra fun hym => ?_⟩
  obtain ⟨q, -, hq, hq'⟩ := isPreconnected_closed_iff.1 hA (range (L.curve m))
    (⋃ j : {j // j ≠ m}, range (L.curve j)) (hclosed m)
    (isClosed_iUnion_of_finite fun j : {j // j ≠ m} => hclosed j)
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hz)
      by_cases e : j = m
      exacts [.inl (e ▸ hj), .inr (mem_iUnion.2 ⟨⟨j, e⟩, hj⟩)])
    ⟨x, hx, hm⟩
    ⟨y, hy, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hy)
      exact mem_iUnion.2 ⟨⟨j, fun e => hym (e ▸ hj)⟩, hj⟩⟩
  obtain ⟨⟨j, hj⟩, s, hs⟩ := mem_iUnion.1 hq'
  obtain ⟨t, ht⟩ := hq
  exact hj (L.eq_imp j m s t (hs.trans ht.symm)).1

/-- Each component of a link lies on one component of a link that covers all its points. -/
theorem exists_range_subset_of_image_subset (h : L.image ⊆ L'.image) (i : Fin L.numComponents) :
    ∃ j, range (L.curve i) ⊆ range (L'.curve j) :=
  L'.exists_subset_range (isPreconnected_range (L.smooth i).continuous) (range_nonempty _)
    ((subset_iUnion (fun k => range (L.curve k)) i).trans h)

/-- Two links with the same points, every component of the first running at one point the way of
the second, differ by a numbering and by changes of parameter. -/
theorem exists_reparam_of_image_eq (h : L.image = L'.image)
    (hdir : ∀ i, ∃ s j t, L.curve i s = L'.curve j t ∧
      ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        0 < ℓ (deriv (L.curve i) s) * ℓ (deriv (L'.curve j) t)) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → CircleReparam),
      ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u) := by
  choose e he using exists_range_subset_of_image_subset h.subset
  choose e' he' using exists_range_subset_of_image_subset h.superset
  have hinv : ∀ i, e' (e i) = i := fun i => by
    obtain ⟨t, ht⟩ := he' (e i) (he i ⟨0, rfl⟩)
    exact (L.eq_imp _ _ _ _ ht).1
  have hinv' : ∀ j, e (e' j) = j := fun j => by
    obtain ⟨t, ht⟩ := he (e' j) (he' j ⟨0, rfl⟩)
    exact (L'.eq_imp _ _ _ _ ht).1
  have hrep : ∀ i, ∃ g : CircleReparam, ∀ t, L.curve i t = L'.curve (e i) (g.toFun t) := by
    intro i
    obtain ⟨r, g, hg⟩ := exists_circleReparam (L.smooth i) (L'.smooth (e i)) (L.periodic i)
      (L'.periodic (e i)) (L.deriv_ne_zero i) (L'.deriv_ne_zero (e i))
      (fun s t h => (L.eq_imp i i s t h).2) (fun s t h => (L'.eq_imp _ _ s t h).2) (he i)
    cases r
    · exact ⟨g, hg⟩
    exfalso
    obtain ⟨s, j, t, hst, ℓ, hℓ⟩ := hdir i
    obtain rfl : j = e i := by
      obtain ⟨w, hw⟩ := he i ⟨s, rfl⟩
      exact (L'.eq_imp _ _ _ _ (hw.trans hst)).1.symm
    have hgs : L'.curve (e i) (g.toFun (-s)) = L.curve i s := by simpa using (hg (-s)).symm
    obtain ⟨k, hk⟩ := (L'.eq_imp _ _ _ t (hgs.trans hst)).2
    have hd := ((L'.smooth (e i)).differentiable (by simp) (g.toFun (-s))).hasDerivAt.scomp s
      ((g.differentiable (-s)).hasDerivAt.comp s (hasDerivAt_neg s))
    have hfun : (L'.curve (e i) ∘ (g.toFun ∘ Neg.neg)) = L.curve i := funext fun u => by
      simpa using (hg (-u)).symm
    have hper : deriv (L'.curve (e i)) (g.toFun (-s)) = deriv (L'.curve (e i)) t := by
      have : (fun u => L'.curve (e i) (u + (k : ℝ))) = L'.curve (e i) := funext fun u => by
        simpa using (L'.periodic (e i)).int_mul k u
      rw [hk, ← deriv_comp_add_const (L'.curve (e i)) (k : ℝ), this]
    rw [hfun] at hd
    rw [hd.deriv, hper, map_smul, smul_eq_mul, mul_assoc] at hℓ
    nlinarith [g.deriv_pos (-s), mul_self_nonneg (ℓ (deriv (L'.curve (e i)) t))]
  choose g hg using hrep
  exact ⟨⟨e, e', hinv, hinv'⟩, g, fun i t => hg i t⟩

/-- Two links with the same points, every component of the first running at one point the way of
the second, are isotopic. -/
theorem isIsotopic_of_image_eq (h : L.image = L'.image)
    (hdir : ∀ i, ∃ s j t, L.curve i s = L'.curve j t ∧
      ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        0 < ℓ (deriv (L.curve i) s) * ℓ (deriv (L'.curve j) t)) :
    L.IsIsotopic L' := by
  obtain ⟨e, g, hg⟩ := exists_reparam_of_image_eq h hdir
  exact ⟨e, .refl, g, hg⟩

/-- Two links with the same points, every component of the first having at one point velocity a
positive multiple of that of the second, differ by a numbering and by changes of parameter. -/
theorem exists_reparam_of_image_eq_of_direction (h : L.image = L'.image)
    (hd : ∀ i, ∃ t j s, L.curve i t = L'.curve j s ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) t = r • deriv (L'.curve j) s) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → CircleReparam),
      ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u) :=
  exists_reparam_of_image_eq h fun i => by
    obtain ⟨t, j, s, hts, r, hr, hv⟩ := hd i
    refine ⟨t, j, s, hts, innerSL ℝ (deriv (L'.curve j) s), ?_⟩
    rw [hv, map_smul, smul_eq_mul, mul_assoc]
    have hne := L'.deriv_ne_zero j s
    exact mul_pos hr (mul_self_pos.2 (by simpa using hne))

/-- Two links with the same points, every component of the first having at one point velocity a
positive multiple of that of the second, are isotopic. -/
theorem isIsotopic_of_image_eq_of_direction (h : L.image = L'.image)
    (hd : ∀ i, ∃ t j s, L.curve i t = L'.curve j s ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) t = r • deriv (L'.curve j) s) :
    L.IsIsotopic L' := by
  obtain ⟨e, g, hg⟩ := exists_reparam_of_image_eq_of_direction h hd
  exact ⟨e, .refl, g, hg⟩

end Canon.Link
