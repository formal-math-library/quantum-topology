/-
Piecewise linear approximations of homeomorphisms of finite graphs.
-/
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Gluing

/-!
# Piecewise linear approximation on a graph

A homeomorphism of finite graphs becomes piecewise linear after a homeomorphism that keeps the
vertices and the edges.

## Main results

* `PL.exists_graph_approximation`
-/

open Set Geometry Canon
open NormalSurfaces.Conjugacy

namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ F}

/-- **Piecewise linear approximation on a graph.**  After a homeomorphism `u` that keeps the
vertices and the edges, a homeomorphism `f` of finite graphs is piecewise linear. -/
theorem exists_graph_approximation (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hK2 : ∀ s ∈ K.faces, s.card ≤ 2) (hL2 : ∀ s ∈ L.faces, s.card ≤ 2) (f : K.space ≃ₜ L.space) :
    ∃ (u : K.space ≃ₜ K.space) (τ : E → F), IsPiecewiseAffineOn τ K.space ∧
      (∀ x : K.space, τ x = f (u x)) ∧ ∀ s ∈ K.faces, ∀ x : K.space,
        (u x : E) ∈ convexHull ℝ (s : Set E) ↔ (x : E) ∈ convexHull ℝ (s : Set E) := by
  classical
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have : Finite K.faces := hK
  -- the homeomorphism as a map of the surrounding space
  let f' : E → F := fun x => if h : x ∈ K.space then f ⟨x, h⟩ else 0
  have hf' : ∀ x : K.space, f' x = f x := fun x => dif_pos x.2
  have hfc : ContinuousOn f' K.space := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp f.continuous).congr fun x => (hf' x).symm)
  have hfi : InjOn f' K.space := fun x hx y hy h => by
    rw [hf' ⟨x, hx⟩, hf' ⟨y, hy⟩] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  have hsK : ∀ s : K.faces, convexHull ℝ (s.1 : Set E) ⊆ K.space := fun s =>
    K.convexHull_subset_space s.2
  -- every part of the second graph is covered by segments
  have hseg : ∀ A ⊆ L.space, InSegments L A := fun A hA => by
    have key : ∀ t ∈ L.faces, ∃ p : F × F, convexHull ℝ (t : Set F) = segment ℝ p.1 p.2 :=
      fun t ht => by
        have h1 := (L.nonempty_of_mem_faces ht).card_pos
        have h2 := hL2 t ht
        obtain h | h : t.card = 1 ∨ t.card = 2 := by omega
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
          exact ⟨(a, a), by simp⟩
        · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
          exact ⟨(a, b), by rw [Finset.coe_pair, convexHull_pair]⟩
    choose! p hp using key
    refine ⟨hL.toFinset.image p, fun q hq => ?_, fun y hy => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
      rw [← hp t (hL.mem_toFinset.1 ht)]
      exact L.convexHull_subset_space (hL.mem_toFinset.1 ht)
    · obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 (hA hy)
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem p (hL.mem_toFinset.2 ht)))
        (hp t ht ▸ hyt)
  -- the parts of the map
  have hφ : ∀ s : K.faces, ∃ φ, IsPiecewiseAffineBijOn φ (convexHull ℝ (s.1 : Set E))
      (f' '' convexHull ℝ (s.1 : Set E)) ∧ ∀ v ∈ s.1, φ v = f' v := by
    rintro ⟨s, hs⟩
    have h1 := (K.nonempty_of_mem_faces hs).card_pos
    have h2 := hK2 s hs
    obtain h | h : s.card = 1 ∨ s.card = 2 := by omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      refine ⟨fun _ => f' a, ⟨⟨continuousOn_const, fun x _ => ?_⟩, ?_⟩, by simp⟩
      · exact ⟨univ, Filter.univ_mem, {ContinuousAffineMap.const ℝ E (f' a)}, finite_singleton _,
          fun y _ => ⟨_, rfl, rfl⟩⟩
      · simp
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
      have hs' := hsK ⟨_, hs⟩
      simp only [Finset.coe_pair, convexHull_pair] at hs' ⊢
      have harc := (Jordan.isArc_segment hab).image (hfc.mono hs') (hfi.mono hs')
      obtain ⟨φ, hφ, ha, hb⟩ := exists_bijOn_segment hL hab harc (hseg _ (by
        rintro _ ⟨x, hx, rfl⟩
        rw [hf' ⟨x, hs' hx⟩]
        exact (f _).2))
      exact ⟨φ, hφ, by simp [ha, hb]⟩
  choose φ hφ hφv using hφ
  -- the common points of two simplices are vertices
  have hvert : ∀ s t : K.faces, s ≠ t → ∀ x ∈ convexHull ℝ (s.1 : Set E),
      x ∈ convexHull ℝ (t.1 : Set E) → x ∈ s.1 ∧ x ∈ t.1 := fun s t hst x hs ht => by
    have h1 := K.inter_subset_convexHull s.2 t.2 ⟨hs, ht⟩
    rw [← Finset.coe_inter] at h1
    have h2 : (s.1 ∩ t.1).card ≤ 1 := by
      by_contra h
      have h3 := hK2 s s.2
      have h4 := hK2 t t.2
      have h5 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s.1) (s₂ := t.1))
        (by omega)
      have h6 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s.1) (s₂ := t.1))
        (by omega)
      exact hst (Subtype.ext (h5.symm.trans h6))
    have h3 : (↑(s.1 ∩ t.1) : Set E).Subsingleton := fun a ha b hb =>
      Finset.card_le_one.1 h2 a ha b hb
    rw [h3.convex.convexHull_eq] at h1
    exact Finset.mem_inter.1 (Finset.mem_coe.1 h1)
  obtain ⟨τ, hτ, hτφ⟩ := exists_isPiecewiseAffineOn_glue
    (fun s : K.faces => s.1.finite_toSet.isClosed_convexHull ℝ)
    (fun s => (hφ s).isPiecewiseAffineOn) fun s t x hx => by
      by_cases hst : s = t
      · rw [hst]
      · obtain ⟨h1, h2⟩ := hvert s t hst x hx.1 hx.2
        rw [hφv s x h1, hφv t x h2]
  have hmaps : ∀ s : K.faces, ∀ x ∈ convexHull ℝ (s.1 : Set E),
      τ x ∈ f' '' convexHull ℝ (s.1 : Set E) := fun s x hx => by
    rw [hτφ s hx]
    exact (hφ s).bijOn.mapsTo hx
  have hinj : ∀ s : K.faces, InjOn τ (convexHull ℝ (s.1 : Set E)) := fun s =>
    (hφ s).bijOn.injOn.congr fun x hx => (hτφ s hx).symm
  have hface : ∀ x ∈ K.space, ∃ s : K.faces, x ∈ convexHull ℝ (s.1 : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨⟨s, hs⟩, hxs⟩
  have hmem : ∀ s : K.faces, ∀ x ∈ K.space, τ x ∈ f' '' convexHull ℝ (s.1 : Set E) →
      x ∈ convexHull ℝ (s.1 : Set E) := fun s x hx h => by
    obtain ⟨t, ht⟩ := hface x hx
    by_cases hst : s = t
    · exact hst ▸ ht
    obtain ⟨y, hy, hyx⟩ := h
    obtain ⟨z, hz, hzx⟩ := hmaps t x ht
    obtain rfl : y = z := hfi (hsK s hy) (hsK t hz) (hyx.trans hzx.symm)
    obtain ⟨h1, h2⟩ := hvert s t hst y hy hz
    rw [← hinj t hz ht (by rw [hτφ t hz, hφv t y h2, hyx])]
    exact hy
  have hL' : ∀ x ∈ K.space, τ x ∈ L.space := fun x hx => by
    obtain ⟨s, hs⟩ := hface x hx
    obtain ⟨y, hy, h⟩ := hmaps s x hs
    rw [← h, hf' ⟨y, hsK s hy⟩]
    exact (f _).2
  have hK' : K.space = ⋃ s : K.faces, convexHull ℝ (s.1 : Set E) := by
    ext x
    exact ⟨fun hx => mem_iUnion.2 (hface x hx), fun hx => (mem_iUnion.1 hx).elim fun s h => hsK s h⟩
  rw [← hK'] at hτ
  let e₀ : K.space → L.space := fun x => ⟨τ x, hL' x x.2⟩
  have he₀ : Continuous e₀ := (continuousOn_iff_continuous_domRestrict.1 hτ.1).subtype_mk _
  have hbij : Function.Bijective e₀ := by
    constructor
    · intro x y hxy
      have h : τ x = τ y := congrArg Subtype.val hxy
      obtain ⟨s, hs⟩ := hface x x.2
      exact Subtype.ext (hinj s hs (hmem s y y.2 (h ▸ hmaps s x hs)) h)
    · intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      obtain ⟨s, hs⟩ := hface x x.2
      obtain ⟨z, hz, hzx⟩ := (hφ s).bijOn.surjOn (mem_image_of_mem f' hs)
      refine ⟨⟨z, hsK s hz⟩, Subtype.ext ?_⟩
      rw [← hf' x, ← hzx]
      exact hτφ s hz
  let e : K.space ≃ₜ L.space := he₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij)
  refine ⟨e.trans f.symm, τ, hτ, fun x => ?_, fun s hs x => ?_⟩
  · rw [Homeomorph.trans_apply, f.apply_symm_apply]
    rfl
  · have h : τ x = f' (e.trans f.symm x) := by
      rw [hf', Homeomorph.trans_apply, f.apply_symm_apply]
      rfl
    constructor
    · exact fun h1 => hmem ⟨s, hs⟩ x x.2 (h ▸ mem_image_of_mem f' h1)
    · intro h1
      obtain ⟨y, hy, hyx⟩ := hmaps ⟨s, hs⟩ x h1
      rwa [← hfi (hsK ⟨s, hs⟩ hy) (Subtype.prop _) (hyx.trans h)]

end PL
