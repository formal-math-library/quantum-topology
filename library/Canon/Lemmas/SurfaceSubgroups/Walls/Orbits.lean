/-
Wall systems from finitely many orbits of walls with cocompact stabilisers.
-/
import Canon.Lemmas.SurfaceSubgroups.Walls.System

/-!
# Wall systems from separating subgroups

If any two points at infinity are separated by a wall that is invariant under a subgroup of `Γ`
acting cocompactly on the points that see the wall large, then, `Γ` being discrete and cocompact,
the orbits of finitely many of these walls form a wall system: by compactness finitely many walls
separate the ends of all geodesics through a compact fundamental set.

* `SurfaceSubgroups.Walls.IsCocompactWall`: the hypothesis on a wall.
* `SurfaceSubgroups.Walls.exists_wallSystem`: the wall system.
-/

open Set Metric Filter Topology

namespace SurfaceSubgroups.Walls

open Hyperbolic UpperHalfSpace

/-- The wall with side `U` is cocompact in `Γ`: elements of `Γ` that preserve the wall move every
point that sees two of its frontier points at visual distance at least `ε` into a compact set
depending only on `ε`. -/
def IsCocompactWall (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (U : Set IdealSphere) :
    Prop :=
  ∀ ε > 0, ∃ B : Set UpperHalfSpace, IsCompact B ∧ ∀ x,
    (∃ a ∈ frontier U, ∃ b ∈ frontier U, ε ≤ visualDist x a b) →
      ∃ g ∈ Γ, g x ∈ B ∧ (idealHomeo g '' U = U ∨ idealHomeo g '' U = outside U)

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The image under a product is the image of the image. -/
theorem image_idealHomeo_mul (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (U : Set IdealSphere) :
    idealHomeo (g * h) '' U = idealHomeo g '' (idealHomeo h '' U) := by
  rw [image_image]
  exact image_congr fun ξ _ => idealMap_mul g h ξ

/-- Only finitely many translates of a cocompact wall have diameter above a given bound. -/
theorem finite_large_translates
    (hdisc : ∀ R, {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ Γ ∧ dist basePoint (f basePoint) ≤ R}.Finite)
    {U : Set IdealSphere} (hU : IsWallSide U) (hco : IsCocompactWall Γ U) {ε : ℝ} (hε : 0 < ε) :
    {V | (∃ g ∈ Γ, V = idealHomeo g '' U ∨ V = idealHomeo g '' outside U) ∧
      ∃ a ∈ frontier V, ∃ b ∈ frontier V, ε ≤ dist a b}.Finite := by
  obtain ⟨B, hB, hco⟩ := hco (ε / 2) (by linarith)
  obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall basePoint
  refine (((hdisc R).image fun f => idealHomeo f '' U).union
    ((hdisc R).image fun f => idealHomeo f '' outside U)).subset ?_
  rintro V ⟨⟨g, hg, hV⟩, a, ha, b, hb, hab⟩
  have hfr : frontier V = idealHomeo g '' frontier U := by
    rcases hV with rfl | rfl
    · rw [(idealHomeo g).image_frontier]
    · rw [← hU.frontier_outside, (idealHomeo g).image_frontier]
  rw [hfr] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨h, hh, hhB, hhU⟩ := hco (g⁻¹ basePoint) ⟨a', ha', b', hb', by
    rw [← visualDist_idealMap g, ← IsometryEquiv.mul_apply, mul_inv_cancel]
    change ε / 2 ≤ visualDist basePoint (idealMap g a') (idealMap g b')
    rw [visualDist_basePoint]
    exact div_le_div_of_nonneg_right hab (by norm_num)⟩
  -- the element `f = g * h⁻¹` is one of finitely many
  have hf : g * h⁻¹ ∈ {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ Γ ∧ dist basePoint (f basePoint) ≤ R} := by
    refine ⟨Γ.mul_mem hg (Γ.inv_mem hh), ?_⟩
    have e : (g * h⁻¹) (h (g⁻¹ basePoint)) = basePoint := by
      rw [← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, inv_mul_cancel_right,
        mul_inv_cancel]
      rfl
    calc dist basePoint ((g * h⁻¹) basePoint)
        = dist ((g * h⁻¹) (h (g⁻¹ basePoint))) ((g * h⁻¹) basePoint) := by rw [e]
      _ = dist (h (g⁻¹ basePoint)) basePoint := (g * h⁻¹).dist_eq _ _
      _ ≤ R := hR hhB
  have key : idealHomeo g '' U = idealHomeo (g * h⁻¹) '' U ∨
      idealHomeo g '' U = idealHomeo (g * h⁻¹) '' outside U := by
    rcases hhU with e | e
    · left
      nth_rw 2 [← e]
      rw [← image_idealHomeo_mul, inv_mul_cancel_right]
    · right
      rw [← e, ← image_idealHomeo_mul, inv_mul_cancel_right]
  have key' : idealHomeo g '' outside U = idealHomeo (g * h⁻¹) '' outside U ∨
      idealHomeo g '' outside U = idealHomeo (g * h⁻¹) '' U := by
    rw [image_outside]
    rcases key with e | e
    · exact Or.inl (by rw [e, image_outside])
    · refine Or.inr ?_
      rw [e, image_outside, (hU.image _).outside_outside]
  rcases hV with rfl | rfl
  · exact key.elim (fun e => Or.inl ⟨_, hf, e.symm⟩) fun e => Or.inr ⟨_, hf, e.symm⟩
  · exact key'.elim (fun e => Or.inr ⟨_, hf, e.symm⟩) fun e => Or.inl ⟨_, hf, e.symm⟩

/-- Around a geodesic whose ends are separated by a wall, the wall separates the ends with a
definite margin. -/
theorem exists_mem_nhds_margin {U : Set IdealSphere} (hU : IsWallSide U) {x : UpperHalfSpace}
    {ξ : IdealSphere} (hξ : ξ ∈ U) (hη : visualAntipode x ξ ∈ outside U) :
    ∃ N ∈ 𝓝 (x, ξ), ∃ ε > 0, ∀ q : UpperHalfSpace × IdealSphere, q ∈ N →
      q.2 ∈ U ∧ visualAntipode q.1 q.2 ∈ outside U ∧
      ∀ c ∈ frontier U, ε ≤ visualDist q.1 (visualAntipode q.1 q.2) c := by
  have hopen : IsOpen {q : UpperHalfSpace × IdealSphere |
      q.2 ∈ U ∧ visualAntipode q.1 q.2 ∈ outside U} :=
    (hU.isOpen.preimage continuous_snd).inter
      ((isOpen_outside U).preimage continuous_visualAntipode)
  obtain ⟨N, hN, hxN, hNsub⟩ :=
    exists_compact_subset hopen (x := (x, ξ)) ⟨hξ, hη⟩
  refine ⟨N, mem_interior_iff_mem_nhds.1 hxN, ?_⟩
  set F : (UpperHalfSpace × IdealSphere) × IdealSphere → ℝ :=
    fun q => visualDist q.1.1 (visualAntipode q.1.1 q.1.2) q.2 with hF
  have h1 : Continuous fun q : (UpperHalfSpace × IdealSphere) × IdealSphere => q.1.1 :=
    continuous_fst.fst
  have h2 : Continuous fun q : (UpperHalfSpace × IdealSphere) × IdealSphere =>
      visualAntipode q.1.1 q.1.2 :=
    Continuous.comp (g := fun q : UpperHalfSpace × IdealSphere => visualAntipode q.1 q.2)
      (f := Prod.fst) continuous_visualAntipode continuous_fst
  have hFc : Continuous F := Continuous.comp
    (g := fun q : UpperHalfSpace × IdealSphere × IdealSphere => visualDist q.1 q.2.1 q.2.2)
    (f := fun q : (UpperHalfSpace × IdealSphere) × IdealSphere =>
      (q.1.1, visualAntipode q.1.1 q.1.2, q.2)) continuous_visualDist
    (h1.prodMk (h2.prodMk continuous_snd))
  obtain ⟨q₀, hq₀, hmin⟩ := (hN.prod isClosed_frontier.isCompact).exists_isMinOn
    (s := N ×ˢ frontier U) ⟨((x, ξ), hU.frontier_nonempty.some),
      interior_subset hxN, hU.frontier_nonempty.some_mem⟩ hFc.continuousOn
  rw [isMinOn_iff] at hmin
  refine ⟨F q₀, ?_, fun q hq => ⟨(hNsub hq).1, (hNsub hq).2, fun c hc => hmin (q, c) ⟨hq, hc⟩⟩⟩
  have hne : visualAntipode q₀.1.1 q₀.1.2 ≠ q₀.2 := fun e => by
    have h1 := (hNsub hq₀.1).2
    have h2 := hq₀.2
    rw [← hU.frontier_outside, frontier, (isOpen_outside U).interior_eq] at h2
    exact h2.2 (e ▸ h1)
  have := visualHeight_pos q₀.1.1 (visualAntipode q₀.1.1 q₀.1.2)
  have := visualHeight_pos q₀.1.1 q₀.2
  exact div_pos (dist_pos.2 hne) (by positivity)

/-- A wall system from cocompact walls separating any two points at infinity. -/
theorem exists_wallSystem {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ x, ∃ g ∈ Γ, g x ∈ K)
    (hdisc : ∀ R, {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ Γ ∧ dist basePoint (f basePoint) ≤ R}.Finite)
    (hsep : ∀ ξ η : IdealSphere, ξ ≠ η →
      ∃ U, IsWallSide U ∧ IsCocompactWall Γ U ∧ ξ ∈ U ∧ η ∈ outside U) :
    Nonempty (WallSystem Γ) := by
  have hloc : ∀ q : UpperHalfSpace × IdealSphere, ∃ U, IsWallSide U ∧ IsCocompactWall Γ U ∧
      ∃ N ∈ 𝓝 q, ∃ ε > 0, ∀ q' : UpperHalfSpace × IdealSphere, q' ∈ N →
        q'.2 ∈ U ∧ visualAntipode q'.1 q'.2 ∈ outside U ∧
        ∀ c ∈ frontier U, ε ≤ visualDist q'.1 (visualAntipode q'.1 q'.2) c := fun q => by
    obtain ⟨U, hU, hco, hξ, hη⟩ := hsep q.2 (visualAntipode q.1 q.2) (visualAntipode_ne _ _).symm
    exact ⟨U, hU, hco, exists_mem_nhds_margin hU hξ hη⟩
  choose U hU hco N hN ε hε hmargin using hloc
  obtain ⟨t, -, ht⟩ := (hK.prod isCompact_univ).elim_nhds_subcover N fun q _ => hN q
  obtain ⟨e, he, hle⟩ : ∃ e > 0, ∀ q ∈ t, e ≤ ε q := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, hmin⟩ := t.exists_min_image ε hne
      exact ⟨ε q, hε q, hmin⟩
  refine ⟨⟨{V | ∃ q ∈ t, ∃ g ∈ Γ, V = idealHomeo g '' U q ∨ V = idealHomeo g '' outside (U q)},
    ?_, ?_, ?_, ?_, e, he, ?_⟩⟩
  · rintro V ⟨q, -, g, -, rfl | rfl⟩
    · exact (hU q).image _
    · exact (hU q).outside.image _
  · rintro V ⟨q, hq, g, hg, rfl | rfl⟩
    · exact ⟨q, hq, g, hg, Or.inr (image_outside _ _).symm⟩
    · exact ⟨q, hq, g, hg, Or.inl (by rw [← image_outside, (hU q).outside_outside])⟩
  · rintro f hf V ⟨q, hq, g, hg, rfl | rfl⟩
    · exact ⟨q, hq, f * g, Γ.mul_mem hf hg, Or.inl (image_idealHomeo_mul _ _ _).symm⟩
    · exact ⟨q, hq, f * g, Γ.mul_mem hf hg, Or.inr (image_idealHomeo_mul _ _ _).symm⟩
  · intro δ hδ
    refine (Set.Finite.biUnion t.finite_toSet
      fun q _ => finite_large_translates hdisc (hU q) (hco q) hδ).subset ?_
    rintro V ⟨⟨q, hq, g, hg, hV⟩, hl⟩
    exact mem_biUnion hq ⟨⟨g, hg, hV⟩, hl⟩
  · intro x ξ
    obtain ⟨g, hg, hgx⟩ := hcov x
    obtain ⟨q, hq, hqN⟩ := mem_iUnion₂.1
      (ht (show (g x, idealMap g ξ) ∈ K ×ˢ (univ : Set IdealSphere) from ⟨hgx, mem_univ _⟩))
    obtain ⟨h₁, h₂, h₃⟩ := hmargin q (g x, idealMap g ξ) hqN
    simp only [← idealMap_visualAntipode] at h₂ h₃
    have hback : ∀ p, idealHomeo g⁻¹ (idealMap g p) = p := fun p => by
      rw [idealHomeo_apply, ← idealMap_mul, inv_mul_cancel, idealMap_one]
    refine ⟨idealHomeo g⁻¹ '' U q, ⟨q, hq, g⁻¹, Γ.inv_mem hg, Or.inl rfl⟩,
      ⟨_, h₁, hback ξ⟩, ?_, fun c hc => ?_⟩
    · rw [← image_outside]
      exact ⟨_, h₂, hback _⟩
    · rw [← (idealHomeo g⁻¹).image_frontier] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      rw [← visualDist_idealMap g, idealHomeo_apply, ← idealMap_mul, mul_inv_cancel, idealMap_one]
      exact (hle q hq).trans (h₃ c' hc')

end SurfaceSubgroups.Walls
