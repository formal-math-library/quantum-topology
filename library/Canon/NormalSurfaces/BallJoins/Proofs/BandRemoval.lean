/-
A band removed from the shrinking side.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.BandMerge
import Canon.NormalSurfaces.BallJoins.Proofs.BandSplit
import Canon.NormalSurfaces.BallJoins.Proofs.BandStep
import Canon.NormalSurfaces.BallJoins.Proofs.Joins
import Canon.NormalSurfaces.BallJoins.Proofs.Strip

/-!
# A strip that changes sides on both sides of a face

A strip in an open face changes from the shrinking side to the other in the two tetrahedra at the
face, first in the near one, then in the far one.  If the near ends of the strip lie in one part,
and, when the far ends do too, no connected piece of the smaller side joins the long sides, then
the larger side is a union of balls as soon as the smaller one is.

## Main results

* `NormalSurfaces.hasBallSide_of_strips`: the band removed.
-/

open Set Topology BallCut NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A filling may be read over an equal division. -/
private theorem exists_solid_eq {side side' : Bool → Set (stdSimplex ℝ (Fin 4))} (h : side = side')
    (F : BallFilling simplexBoundary side) :
    ∃ G : BallFilling simplexBoundary side', G.solid false = F.solid false := by
  subst h
  exact ⟨F, rfl⟩

/-- The ball at a strip meets what is left of the side in two discs or in one. -/
private theorem exists_band {side side' : Bool → Set (stdSimplex ℝ (Fin 4))}
    {δ G G' H H' : Set (stdSimplex ℝ (Fin 4))} (F : BallFilling simplexBoundary side)
    (h : IsStrip side side' δ G G' H H') :
    ∃ (F' : BallFilling simplexBoundary side') (n Rn : Set (stdSimplex ℝ (Fin 4))),
      IsBallPair (EuclideanSpace ℝ (Fin 3)) n Rn ∧ n ∩ simplexBoundary = δ ∧ δ ⊆ Rn ∧
      F.solid false = F'.solid false ∪ n ∧
      ((∃ i, F.colour i = true ∧ (G ∩ F.part i).Nonempty ∧ (G' ∩ F.part i).Nonempty) →
        ∃ D C D' C', IsBallPair (EuclideanSpace ℝ (Fin 2)) D C ∧
          IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C' ∧ F'.solid false ∩ n = D ∪ D' ∧
          Disjoint D D' ∧ D ⊆ Rn ∧ D' ⊆ Rn ∧ D ∩ δ = H ∧ D' ∩ δ = H' ∧ H ⊆ C ∧ H' ⊆ C') ∧
      ((¬ ∃ i, F.colour i = true ∧ (G ∩ F.part i).Nonempty ∧ (G' ∩ F.part i).Nonempty) →
        ∃ D C, IsBallPair (EuclideanSpace ℝ (Fin 2)) D C ∧ F'.solid false ∩ n = D ∧ D ⊆ Rn) := by
  have hswap : ∀ i, ((G ∩ F.part i).Nonempty ∧ (G' ∩ F.part i).Nonempty) ↔
      ((F.part i ∩ G).Nonempty ∧ (F.part i ∩ G').Nonempty) := fun i => by
    rw [inter_comm G, inter_comm G']
  by_cases hsame : ∃ i, F.colour i = true ∧ (F.part i ∩ G).Nonempty ∧ (F.part i ∩ G').Nonempty
  · obtain ⟨F', n, Rn, D, C, D', C', hn, hnR, hδ, hs, hD, hD', hd, hDR, hDR', hH, hC, hH', hC',
      hint⟩ := F.exists_band_split h hsame
    refine ⟨F', n, Rn, hn, hnR, hδ, hs,
      fun _ => ⟨D, C, D', C', hD, hD', hint, hd, hDR, hDR', hH, hH', hC, hC'⟩, fun hno => ?_⟩
    exact absurd (hsame.imp fun i hi => ⟨hi.1, (hswap i).2 hi.2⟩) hno
  · obtain ⟨F', n, Rn, D, C, hn, hnR, hδ, hs, hD, hDR, hint⟩ :=
      F.exists_band_merge isBallPair_tetrahedron h hsame
    exact ⟨F', n, Rn, hn, hnR, hδ, hs,
      fun hyes => absurd (hyes.imp fun i hi => ⟨hi.1, (hswap i).1 hi.2⟩) hsame,
      fun _ => ⟨D, C, hD, hint, hDR⟩⟩

/-- The strip with the discs on its long sides is one disc. -/
private theorem exists_disc {side side' : Bool → Set (stdSimplex ℝ (Fin 4))}
    {δ G G' H H' D C D' C' : Set (stdSimplex ℝ (Fin 4))}
    (h : IsStrip side side' δ G G' H H') (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
        (hD' : IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C')
    (hd : Disjoint D D') (hH : D ∩ δ = H) (hH' : D' ∩ δ = H') (hC : H ⊆ C) (hC' : H' ⊆ C') :
    ∃ W, IsBallPair (EuclideanSpace ℝ (Fin 2)) (D ∪ D' ∪ δ) W := by
  have hE := h.isBallPair_side H (by simp)
  have hE' := h.isBallPair_side H' (by simp)
  have h1 := isBallPair_disc_union hD h.isBallPair hE hH hC
    fun x hx => .inl (.inr hx)
  have hint : (D ∪ δ) ∩ D' = H' := by
    rw [union_inter_distrib_right, hd.inter_eq, empty_union, inter_comm, hH']
  have hsub : H' ⊆ (D ∩ C ∪ δ ∩ (G ∪ G' ∪ H ∪ H')) \ (H \ (G ∪ G')) := fun x hx =>
    ⟨.inr ⟨h.rim_subset (.inr hx), .inr hx⟩,
      fun hxH => disjoint_left.1 h.disjoint_sides hxH.1 hx⟩
  have h2 := isBallPair_disc_union h1 hD' hE' hint hsub hC'
  exact ⟨_, by rw [show D ∪ D' ∪ δ = D ∪ δ ∪ D' from union_right_comm D D' δ]; exact h2⟩

/-- No connected piece of the smaller side joins the discs at the far strip. -/
private theorem not_meets_both_discs {side side₁ : τ → Bool → Set (stdSimplex ℝ (Fin 4))} {t : τ}
    {a : Fin 4} (F₁ : ∀ u, BallFilling simplexBoundary (side₁ u))
    {δ G G' H H' A B A' B' : Set (stdSimplex ℝ (Fin 4))}
    (hδ : ∀ x ∈ δ, (x : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0)
    {mid : Bool → Set (stdSimplex ℝ (Fin 4))} (hnear : IsStrip (side t) mid δ G G' H H')
    (hAA' : A ∪ A' ⊆ (F₁ (g.partner (t, a)).1).solid false)
    (hA : IsBallPair (EuclideanSpace ℝ (Fin 2)) A B)
    (hA' : IsBallPair (EuclideanSpace ℝ (Fin 2)) A' B')
    (hAH : A ∩ permPoint (g.vertexMap (t, a)) '' δ = permPoint (g.vertexMap (t, a)) '' H)
    (hAH' : A' ∩ permPoint (g.vertexMap (t, a)) '' δ = permPoint (g.vertexMap (t, a)) '' H')
    (hsep : ∀ S : Set g.space, IsConnected S → S ⊆ gluedSolid g F₁ false →
      (S ∩ (fun y => Quot.mk g.Glued ⟨t, y⟩) '' H).Nonempty →
        ¬ (S ∩ (fun y => Quot.mk g.Glued ⟨t, y⟩) '' H').Nonempty)
    (S : Set g.space) (hS : IsConnected S) (hSS : S ⊆ gluedSolid g F₁ false)
    (hSA : (S ∩ (fun y => Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩) '' A).Nonempty) :
    ¬ (S ∩ (fun y => Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩) '' A').Nonempty := fun hSA' => by
  set σ := g.vertexMap (t, a)
  set t' := (g.partner (t, a)).1
  have hglue : ∀ x : (stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) a = 0 →
      (Quot.mk g.Glued ⟨t', permPoint σ x⟩ : g.space) = Quot.mk _ ⟨t, x⟩ := fun x hx =>
    (Quot.sound ((g.glued_iff _ _).2 ⟨a, hx, rfl, rfl⟩)).symm
  have hc : Continuous fun y : (stdSimplex ℝ (Fin 4)) => (Quot.mk g.Glued ⟨t', y⟩ : g.space) :=
    continuous_quot_mk.comp continuous_sigmaMk
  have hsubS : ∀ {Z : Set (stdSimplex ℝ (Fin 4))}, Z ⊆ A ∪ A' →
      (fun y => Quot.mk g.Glued ⟨t', y⟩) '' Z ⊆ gluedSolid g F₁ false := fun hZ =>
    subset_iUnion_of_subset t' (image_mono (hZ.trans hAA'))
  have hconn := (hS.union hSA (hA.isConnected.image _ hc.continuousOn)).union
    (hSA'.mono (inter_subset_inter_left _ subset_union_left))
    (hA'.isConnected.image _ hc.continuousOn)
  have hmeet : ∀ {Z H₀ : Set (stdSimplex ℝ (Fin 4))}, H₀ ⊆ δ → H₀.Nonempty →
      Z ∩ permPoint σ '' δ = permPoint σ '' H₀ →
        ((fun y => Quot.mk g.Glued ⟨t', y⟩) '' Z ∩
          (fun y => Quot.mk g.Glued ⟨t, y⟩) '' H₀).Nonempty := fun hsub ⟨x, hx⟩ he =>
    ⟨_, ⟨_, (he.superset ⟨x, hx, rfl⟩).1, rfl⟩,
      ⟨x, hx, (hglue x (hδ x (hsub hx)).1).symm⟩⟩
  have hE := hnear.isBallPair_side H (by simp)
  have hE' := hnear.isBallPair_side H' (by simp)
  refine hsep _ hconn (union_subset (union_subset hSS (hsubS subset_union_left))
    (hsubS subset_union_right)) ?_ ?_
  · exact (hmeet (fun x hx => hnear.rim_subset (.inl (.inr hx))) hE.isConnected.nonempty
      hAH).mono (inter_subset_inter_left _ fun z hz => .inl (.inr hz))
  · exact (hmeet (fun x hx => hnear.rim_subset (.inr hx)) hE'.isConnected.nonempty
      hAH').mono (inter_subset_inter_left _ fun z hz => .inr hz)

/-- A side with one ball more in each of two tetrahedra. -/
private theorem gluedSolid_eq_union {side side₁ : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : ∀ u, BallFilling simplexBoundary (side u)) (F₁ : ∀ u, BallFilling simplexBoundary (side₁ u))
    {t t' : τ} [DecidableEq τ] {n n' : Set (stdSimplex ℝ (Fin 4))}
    (hu : ∀ u, (F u).solid false = (F₁ u).solid false ∪
      ((if u = t' then n' else ∅) ∪ if u = t then n else ∅)) :
    gluedSolid g F false = gluedSolid g F₁ false ∪ (fun y => Quot.mk g.Glued ⟨t', y⟩) '' n' ∪
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' n := by
  ext z
  simp only [gluedSolid, mem_iUnion, mem_union, mem_image]
  constructor
  · rintro ⟨u, y, hy, rfl⟩
    rw [hu, mem_union, mem_union] at hy
    rcases hy with hy | hy | hy
    · exact .inl (.inl ⟨u, y, hy, rfl⟩)
    · split_ifs at hy with h
      exacts [.inl (.inr ⟨y, hy, by rw [h]⟩), hy.elim]
    · split_ifs at hy with h
      exacts [.inr ⟨y, hy, by rw [h]⟩, hy.elim]
  · rintro ((⟨u, y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact ⟨u, y, by rw [hu]; exact .inl hy, rfl⟩
    · exact ⟨t', y, by rw [hu, if_pos rfl]; exact .inr (.inl hy), rfl⟩
    · exact ⟨t, y, by rw [hu, if_pos (rfl : t = t)]; exact .inr (.inr hy), rfl⟩

/-- **A band removed from a side keeps it a union of balls.** -/
theorem hasBallSide_of_strips [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    {side side₁ : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
        (F : ∀ t, BallFilling simplexBoundary (side t))
    (hdiv₁ : IsDivision g side₁) (hb : HasBallSide g side₁ false) {t : τ} {a : Fin 4}
    {δ G G' H H' : Set (stdSimplex ℝ (Fin 4))}
    (hδ : ∀ x ∈ δ, (x : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0)
    (hoff : ∀ u, u ≠ t → u ≠ (g.partner (t, a)).1 → side₁ u = side u)
    {mid mid' : Bool → Set (stdSimplex ℝ (Fin 4))} (hnear : IsStrip (side t) mid δ G G' H H')
    (hfar : IsStrip mid' (side₁ (g.partner (t, a)).1) (permPoint (g.vertexMap (t, a)) '' δ)
      (permPoint (g.vertexMap (t, a)) '' G) (permPoint (g.vertexMap (t, a)) '' G')
      (permPoint (g.vertexMap (t, a)) '' H) (permPoint (g.vertexMap (t, a)) '' H'))
    (hne : (g.partner (t, a)).1 ≠ t → mid = side₁ t ∧ mid' = side (g.partner (t, a)).1)
    (heq : (g.partner (t, a)).1 = t → mid' = mid)
    (hboth : ∀ K : BallFilling simplexBoundary (side t),
      ∃ i, K.colour i = true ∧ (G ∩ K.part i).Nonempty ∧ (G' ∩ K.part i).Nonempty)
    (hsep : ∀ K : BallFilling simplexBoundary mid',
      (∃ i, K.colour i = true ∧ (permPoint (g.vertexMap (t, a)) '' G ∩ K.part i).Nonempty ∧
        (permPoint (g.vertexMap (t, a)) '' G' ∩ K.part i).Nonempty) →
      ∀ (F₁ : ∀ u, BallFilling simplexBoundary (side₁ u)) (S : Set g.space),
        IsConnected S → S ⊆ gluedSolid g F₁ false →
          (S ∩ (fun y => Quot.mk g.Glued ⟨t, y⟩) '' H).Nonempty →
            ¬ (S ∩ (fun y => Quot.mk g.Glued ⟨t, y⟩) '' H').Nonempty) :
    HasBallSide g side false := by
  classical
  have := g.t2Space_space
  set σ := g.vertexMap (t, a) with hσ
  set t' := (g.partner (t, a)).1 with ht'
  obtain ⟨Fm, n, Rn, hn, hnR, hδR, hsm, htwo, -⟩ := exists_band (F t) hnear
  obtain ⟨D, C, D', C', hD, hD', hDn, hdd, hDR, hDR', hH, hH', hC, hC'⟩ := htwo (hboth (F t))
  obtain ⟨Ff, hff⟩ : ∃ Ff : BallFilling simplexBoundary mid',
      (t' = t → Ff.solid false = Fm.solid false) ∧
        (t' ≠ t → Ff.solid false = (F t').solid false) := by
    by_cases h : t' = t
    · obtain ⟨K, hK⟩ := exists_solid_eq (heq h).symm Fm
      exact ⟨K, fun _ => hK, fun h' => absurd h h'⟩
    · obtain ⟨K, hK⟩ := exists_solid_eq (hne h).2.symm (F t')
      exact ⟨K, fun h' => absurd h' h, fun _ => hK⟩
  obtain ⟨F', n', Rn', hn', hnR', hδR', hsf, htwo', hone'⟩ := exists_band Ff hfar
  have hex : ∀ u, ∃ K : BallFilling simplexBoundary (side₁ u),
      (u = t' → K.solid false = F'.solid false) ∧
        (u ≠ t' → u = t → K.solid false = Fm.solid false) ∧
        (u ≠ t' → u ≠ t → K.solid false = (F u).solid false) := by
    intro u
    by_cases h : u = t'
    · obtain ⟨K, hK⟩ := exists_solid_eq (side' := side₁ u) (by rw [h]) F'
      exact ⟨K, fun _ => hK, fun h' => absurd h h', fun h' => absurd h h'⟩
    by_cases h' : u = t
    · obtain ⟨K, hK⟩ := exists_solid_eq (side' := side₁ u)
        (by rw [h']; exact (hne fun e => h (h'.trans e.symm)).1) Fm
      exact ⟨K, fun e => absurd e h, fun _ _ => hK, fun _ e => absurd h' e⟩
    · obtain ⟨K, hK⟩ := exists_solid_eq (hoff u h' h).symm (F u)
      exact ⟨K, fun e => absurd e h, fun _ e => absurd e h', fun _ _ => hK⟩
  choose F₁ hF₁ using hex
  have hfar₁ : (F₁ t').solid false = F'.solid false := (hF₁ t').1 rfl
  -- what the near ball meets
  obtain ⟨W, hW⟩ := exists_disc hnear hD hD' hdd hH hH' hC hC'
  let M : Set (stdSimplex ℝ (Fin 4)) := if t' = t then (F₁ t).solid false ∪ n' else (F₁ t).solid
      false
  have hMn : M ∩ n ∪ δ = D ∪ D' ∪ δ := by
    rw [← hDn]
    congr 2
    by_cases h : t' = t
    · simp only [M, if_pos h, (hF₁ t).1 h.symm]
      rw [← hsf, hff.1 h]
    · simp only [M, if_neg h, (hF₁ t).2.1 (Ne.symm h) rfl]
  have hfar' : ∃ D E, IsBallPair (EuclideanSpace ℝ (Fin 2)) D E ∧ D ⊆ Rn' ∧
      ((F₁ t').solid false ∩ n' = D ∨
        ∃ D' E', IsBallPair (EuclideanSpace ℝ (Fin 2)) D' E' ∧ D' ⊆ Rn' ∧
          (F₁ t').solid false ∩ n' = D ∪ D' ∧ Disjoint D D' ∧
          ∀ S, IsConnected S → S ⊆ gluedSolid g F₁ false →
            (S ∩ (fun y => Quot.mk g.Glued ⟨t', y⟩) '' D).Nonempty →
            ¬ (S ∩ (fun y => Quot.mk g.Glued ⟨t', y⟩) '' D').Nonempty) := by
    by_cases h : ∃ i, Ff.colour i = true ∧ (permPoint σ '' G ∩ Ff.part i).Nonempty ∧
        (permPoint σ '' G' ∩ Ff.part i).Nonempty
    · obtain ⟨A, B, A', B', hA, hA', hAn, had, hAR, hAR', hAH, hAH', -, -⟩ := htwo' h
      exact ⟨A, B, hA, hAR, .inr ⟨A', B', hA', hAR', by rw [hfar₁, hAn], had,
        fun S hS hSS hSA hSA' => not_meets_both_discs F₁ hδ hnear (fun x hx => by
          rw [hfar₁]; exact (hAn.superset hx).1) hA hA' hAH hAH' (hsep Ff h F₁) S hS hSS hSA hSA'⟩⟩
    · obtain ⟨A, B, hA, hAn, hAR⟩ := hone' h
      exact ⟨A, B, hA, hAR, .inl (by rw [hfar₁, hAn])⟩
  refine hasBallSide_of_exists F ?_
  have hball := (hb F₁).band (n := n) (n' := n') (M := M) hM hdiv₁ F₁ hδ hn hnR hn' hnR' hfar'
    (fun h => if_neg h) (fun h => if_pos h) hW hMn (union_subset (union_subset hDR hDR') hδR)
  convert hball using 1
  have hu : ∀ u, (F u).solid false = (F₁ u).solid false ∪
      ((if u = t' then n' else ∅) ∪ if u = t then n else ∅) := by
    intro u
    by_cases h : u = t'
    · subst h
      by_cases h' : t' = t
      · rw [if_pos rfl, if_pos h', hfar₁, ← union_assoc, ← hsf, hff.1 h', h', hsm]
      · rw [if_pos rfl, if_neg h', union_empty, hfar₁, ← hsf, hff.2 h']
    by_cases h' : u = t
    · subst h'
      rw [if_neg h, if_pos rfl, empty_union, (hF₁ u).2.1 h rfl, hsm]
    · rw [if_neg h, if_neg h', union_empty, union_empty, (hF₁ u).2.2 h h']
  exact gluedSolid_eq_union F F₁ hu

end NormalSurfaces
