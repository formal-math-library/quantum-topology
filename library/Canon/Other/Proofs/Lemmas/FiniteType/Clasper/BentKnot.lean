import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteData

/-!
# The knot with the bent lines

A map that fixes space off the slab and keeps the shadows only slides a knot in lines along
itself, so a bend of the slab followed by such a slide carries the knot onto the knot with the
bent lines as arcs, with the same parameter outside the slab.

## Main results

* `Canon.PlaneMotion.MeetsInLines.image_range_eq`
* `Canon.Clasper.RouteData.exists_bent_parameter`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {C S : Set ℂ} {K : Knot}

/-- A bijection of space that fixes the outside of the slab and keeps the shadows keeps a knot
that meets the slab in lines, as a set. -/
theorem MeetsInLines.image_range_eq (h : MeetsInLines K C S) {σ : V → V} (hσ : Bijective σ)
    (hfix : ∀ p ∉ slab C, σ p = p) (hsh : ∀ p, shadow (σ p) = shadow p) :
    σ '' range K.curve = range K.curve := by
  have hslab : ∀ p, σ p ∈ slab C ↔ p ∈ slab C := fun p => by
    refine ⟨fun hm => by_contra fun hp => hp (hfix p hp ▸ hm), fun hp => by_contra fun hm => ?_⟩
    exact hm (by rw [hσ.1 (hfix _ hm)]; exact hp)
  have hmem : ∀ p, σ p ∈ range K.curve ↔ p ∈ range K.curve := fun p => by
    by_cases hp : p ∈ slab C
    · have e : ∀ {r}, r ∈ slab C → (r ∈ range K.curve ↔ shadow r ∈ S) := fun {r} hr =>
        ⟨fun hk => (h.inter_slab.subset ⟨hk, hr⟩).1,
          fun hs => (h.inter_slab.symm.subset ⟨hs, hr.2⟩).1⟩
      rw [e hp, e ((hslab p).2 hp), hsh]
    · rw [hfix p hp]
  ext p
  obtain ⟨r, rfl⟩ := hσ.2 p
  rw [hσ.1.mem_set_image, hmem]

end Canon.PlaneMotion

namespace Canon.Clasper.RouteData

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs slabConj toSlab ofSlab toSlab_ofSlab ofSlab_toSlab
  MeetsInLines IsArcs)

variable {M : LeafModel} (D : RouteData M)

/-- A bend that carries the lines to the bent lines, after a slide along vertical lines, carries
the knot onto the knot with the bent arcs; at some time outside the slab both run as the knot. -/
theorem exists_bent_parameter {K : Knot} (hK : MeetsInLines K D.C' D.points)
    (hA : IsArcs D.C' D.points (chartArcs D.Lo D.Hi D.bentArcs)) {β σ : V → V}
    (hσ : Bijective σ) (hσshadow : ∀ p, shadow (σ p) = shadow p)
    (hfix : ∀ p, shadow p ∉ D.C' ∨ p 2 ∉ Icc D.Lo D.Hi → β p = p ∧ σ p = p)
    (hline : ∀ q ∈ D.points, ∀ u ∈ Icc D.Lo D.Hi, β (point q u) = D.bentArcs q u) :
    range (hK.replace hA).curve = slabConj D.Lo D.Hi (β ∘ σ) '' range K.curve ∧
      ∃ t, (hK.replace hA).curve t = slabConj D.Lo D.Hi (β ∘ σ) (K.curve t) ∧
        deriv (hK.replace hA).curve t = deriv (slabConj D.Lo D.Hi (β ∘ σ) ∘ K.curve) t := by
  have hLH : D.Lo < D.Hi := by
    linarith [D.Lo_lt, M.lo_lt, M.lt_hi, M.delta_mem.1, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop,
      D.ztop_lt]
  have hw := sub_pos.2 hLH
  have hout : ∀ p, p ∉ PlaneMotion.slab D.C' →
      shadow (toSlab D.Lo D.Hi p) ∉ D.C' ∨ toSlab D.Lo D.Hi p 2 ∉ Icc D.Lo D.Hi := fun p hp => by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [PlaneMotion.shadow_toSlab] at h1
    simp only [PlaneMotion.toSlab_apply_two, mem_Icc] at h2
    exact hp ⟨h1, by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have hβ : ∀ p ∉ PlaneMotion.slab D.C', slabConj D.Lo D.Hi β p = p := fun p hp => by
    simp [slabConj, (hfix _ (hout p hp)).1, ofSlab_toSlab hLH]
  have hσ' : ∀ p ∉ PlaneMotion.slab D.C', slabConj D.Lo D.Hi σ p = p := fun p hp => by
    simp [slabConj, (hfix _ (hout p hp)).2, ofSlab_toSlab hLH]
  have hcomp : slabConj D.Lo D.Hi (β ∘ σ) = slabConj D.Lo D.Hi β ∘ slabConj D.Lo D.Hi σ :=
    funext fun p => by simp [slabConj, toSlab_ofSlab hLH]
  have hcurve : (hK.replace hA).curve = slabConj D.Lo D.Hi β ∘ K.curve :=
    hK.replace_curve_eq_comp hA hβ fun q hq z hz => by
      simp only [slabConj, chartArcs, comp_apply]
      rw [← hline q hq _ ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩]
      congr 2
  have hbij : Bijective (slabConj D.Lo D.Hi σ) :=
    (Bijective.comp ⟨PlaneMotion.injective_ofSlab hLH, fun p => ⟨_, ofSlab_toSlab hLH p⟩⟩
      (hσ.comp ⟨PlaneMotion.injective_toSlab hLH, fun p => ⟨_, toSlab_ofSlab hLH p⟩⟩))
  refine ⟨?_, ?_⟩
  · rw [hcurve, range_comp, hcomp, image_comp,
      hK.image_range_eq hbij hσ' fun p => by simp [slabConj, hσshadow]]
  · obtain ⟨t, ht⟩ := hK.exists_notMem
    have hev : (hK.replace hA).curve =ᶠ[𝓝 t] slabConj D.Lo D.Hi (β ∘ σ) ∘ K.curve := by
      filter_upwards [K.contDiff_curve.continuous.continuousAt.eventually
        ((PlaneMotion.isClosed_slab hK.isClosed).isOpen_compl.mem_nhds ht)] with s hs
      simp [hcurve, hcomp, hσ' _ hs]
    exact ⟨t, hev.eq_of_nhds, hev.deriv_eq⟩

end Canon.Clasper.RouteData
