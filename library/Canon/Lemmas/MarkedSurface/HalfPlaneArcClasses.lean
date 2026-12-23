import Canon.Lemmas.MarkedSurface.ArcCurve.CellMove
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.HalfPlaneGraphArc
import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Lemmas.MarkedSurface.Parallel.BridgeRegion
import Canon.Lemmas.MarkedSurface.Parallel.Copies
import Canon.Lemmas.Surface.BoundaryCount

/-!
# The simple arcs of the half-plane

In the closed half-plane with marked points on the boundary line every connected irreducible diagram
is an arc between two marked points, and it is determined by these points up to isotopy.

## Main results

* `MarkedSurface.HalfPlaneGraphArc.exists_isArc`: the diagrams are arcs.
* `MarkedSurface.HalfPlaneGraphArc.ambientIsotopic_of_isArc`: arcs with the same ends are isotopic.
* `MarkedSurface.HalfPlaneGraphArc.ambientIsotopic_of_inter_eq`: diagrams with the same marked
  points are isotopic.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace MarkedSurface.HalfPlaneGraphArc

open Skein.HalfPlaneBand

attribute [local instance] Manifold.HalfPlane.t2Space

/-- A point of the half-plane as a complex number. -/
def toComplex (x : EuclideanHalfSpace 2) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The complex coordinate is continuous. -/
theorem continuous_toComplex : Continuous toComplex :=
  Complex.equivRealProdCLM.symm.continuous.comp ((continuous_val 0).prodMk (continuous_val 1))

/-- A complex number as a point of the half-plane. -/
def ofComplex (z : ℂ) : EuclideanHalfSpace 2 := pt z.re z.im

/-- The point of a complex number depends continuously on it. -/
theorem continuous_ofComplex : Continuous ofComplex :=
  continuous_pt Complex.continuous_re Complex.continuous_im

/-- The complex coordinate determines the point. -/
theorem ofComplex_toComplex (x : EuclideanHalfSpace 2) : ofComplex (toComplex x) = x :=
  pt_val_self x

/-- The point of a number of the half-plane has this coordinate. -/
theorem toComplex_ofComplex {z : ℂ} (hz : 0 ≤ z.re) : toComplex (ofComplex z) = z :=
  Complex.ext ((pt_val_zero z.re z.im).trans (max_eq_left hz)) (pt_val_one z.re z.im)

/-- Different numbers of the half-plane have different points. -/
theorem injOn_ofComplex : InjOn ofComplex {z | 0 ≤ z.re} := fun z hz w hw h => by
  rw [← toComplex_ofComplex hz, h, toComplex_ofComplex hw]

/-- A set of the half-plane is that of its complex coordinates. -/
theorem image_ofComplex_image (J : Set (EuclideanHalfSpace 2)) :
    ofComplex '' (toComplex '' J) = J := by
  rw [image_image]
  simp [ofComplex_toComplex]

/-- A closed curve in the half-plane bounds a disc that meets the boundary line in points of the
curve only. -/
theorem exists_isDisk {J : Set (EuclideanHalfSpace 2)} (hJ : Jordan.IsJordanCurve J) :
    ∃ B, IsDisk B J ∧ ∀ x ∈ B, x.1 0 = 0 → x ∈ J := by
  have hJ' : Jordan.IsJordanCurve (toComplex '' J) := by
    obtain ⟨γ, hγ, hi, rfl⟩ := hJ
    exact ⟨toComplex ∘ γ, continuous_toComplex.comp hγ,
      (Function.LeftInverse.injective ofComplex_toComplex).comp hi, range_comp _ _⟩
  obtain ⟨R, hR⟩ := hJ'.isCompact.isBounded.subset_closedBall 0
  have hin : ∀ z ∈ Jordan.inside (toComplex '' J), 0 ≤ z.re := fun z hz =>
    (inside_subset_rectangle hJ'.isCompact (a := 0) (b := R) (c := -R) (d := R) (by
      rintro _ ⟨x, hx, rfl⟩
      have h := mem_closedBall_zero_iff.1 (hR (mem_image_of_mem _ hx))
      exact ⟨x.2, (Complex.re_le_norm _).trans h, neg_le_of_neg_le (by
        linarith [neg_abs_le (toComplex x).im, Complex.abs_im_le_norm (toComplex x)]),
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h⟩) z hz).1
  have hcell : Jordan.cell (toComplex '' J) ⊆ {z | 0 ≤ z.re} := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    exacts [hin z hz, x.2]
  refine ⟨ofComplex '' Jordan.cell (toComplex '' J), ?_, ?_⟩
  · have h := (isDisk_cell hJ').image_of_injOn continuous_ofComplex.continuousOn
      (injOn_ofComplex.mono hcell)
    rwa [image_ofComplex_image] at h
  · rintro _ ⟨z, hz, rfl⟩ h0
    have h1 : z.re = 0 := by
      rw [← toComplex_ofComplex (hcell hz)]
      exact h0
    rcases hz with hz | ⟨x, hx, rfl⟩
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
        (Jordan.isOpen_inside hJ'.isCompact.isClosed) z hz
      have h2 := hin (z - (ε / 2 : ℝ)) (hb (by simp [abs_of_pos, hε]))
      simp only [Complex.sub_re, Complex.ofReal_re, h1] at h2
      linarith
    · rwa [ofComplex_toComplex]

/-- A point of a diagram that is not marked, near which an irreducible diagram is a line, does not
lie on the boundary line. -/
theorem ne_zero_of_planarAt {K : Set (EuclideanHalfSpace 2)} {x : EuclideanHalfSpace 2} {A : Set ℂ}
    (h : PlanarAt K x A) : x.1 0 ≠ 0 := fun h0 => by
  obtain ⟨e, hx, -⟩ := h
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
    ((Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin).1
      ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, hx⟩)
    ((Manifold.mem_boundary_euclideanHalfSpace_iff x).2 h0)

/-- **The simple curves of the half-plane** with marked points on the boundary line are arcs between
two marked points. -/
theorem exists_isArc {M C : Set (EuclideanHalfSpace 2)} (hM : ∀ x ∈ M, x.1 0 = 0)
    (hC : IsIrreducible M C) (hc : IsConnected (C \ M)) :
    ∃ p ∈ M, ∃ q ∈ M, Jordan.IsArc C p q ∧ ∀ x ∈ C, x.1 0 = 0 → x = p ∨ x = q := by
  have hoff : ∀ x ∈ C, x ∉ M → x.1 0 ≠ 0 := fun x hx hxM => ne_zero_of_planarAt (hC.2.1 x hx hxM)
  rcases hC.exists_circle_or_arc hc with ⟨h0, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, h0, h1, hint, hinj⟩
  · obtain ⟨B, hB, hBM⟩ := exists_isDisk ⟨γ, hγ.continuous, hγ.injective, rfl⟩
    refine (hC.2.2.1 ∅ ⟨B, _, hB, (empty_union _).symm, inter_empty _, ?_, empty_inter _⟩).elim
    exact eq_empty_of_forall_notMem fun x hx =>
      notMem_empty x (h0 ▸ ⟨hBM x hx.1 (hM x hx.2), hx.2⟩)
  · have hends : ∀ x ∈ range γ, x.1 0 = 0 → x = γ 0 ∨ x = γ 1 := by
      rintro _ ⟨t, rfl⟩ hx
      by_contra! h
      exact hoff _ ⟨t, rfl⟩ (hint t (fun e => h.1 (e ▸ rfl)) fun e => h.2 (e ▸ rfl)) hx
    by_cases h : γ 0 = γ 1
    · obtain ⟨B, hB, hBM⟩ := exists_isDisk (isJordanCurve_range_of_loop hγ h hinj)
      refine (hC.2.2.2.2 ⟨B, _, ∅, γ 0, hB, isClosed_empty, (empty_union _).symm,
        (inter_empty B).subset.trans (empty_subset _), ?_, mem_range_self 0⟩).elim
      refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨?_, h0⟩)
      · exact (hends x (hBM x hx.1 (hM x hx.2)) (hM x hx.2)).elim id fun e => e.trans h.symm
      · obtain ⟨f, -, rfl, hf⟩ := hB
        exact image_subset_range _ _ (hf.superset (mem_range_self 0))
    · have hi : Function.Injective γ := fun s t e => by
        rcases hinj s t e with e' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [e', (h e).elim, (h e.symm).elim]
      refine ⟨_, h0, _, h1, ⟨γ ∘ projIcc 0 1 zero_le_one, (hγ.comp continuous_projIcc).continuousOn,
        fun s hs t ht e => ?_, ?_, ?_, ?_⟩, hends⟩
      · simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using hi e
      · rw [image_comp, (projIcc_surjOn _).image_eq_of_mapsTo (mapsTo_univ _ _), image_univ]
      · simp
      · simp

/-- The half-disc of radius `R` is a closed cell. -/
theorem exists_cell {R : ℝ} (hR : 0 < R) : ∃ h : ℂ ≃ₜ ℂ,
    h '' {z | 0 < z.re ∧ ‖z‖ < R} = ball 0 1 ∧ h '' {z | 0 ≤ z.re ∧ ‖z‖ ≤ R} = closedBall 0 1 := by
  have hK : {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} = {z | 0 ≤ z.re} ∩ closedBall 0 R := by
    ext z
    simp
  have hi : interior {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} = {z | 0 < z.re ∧ ‖z‖ < R} := by
    rw [hK, interior_inter, Complex.interior_setOfPred_le_re, interior_closedBall _ hR.ne']
    ext z
    simp
  have hc : IsClosed {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R})
    (hK ▸ (convex_halfSpace_re_ge 0).inter (convex_closedBall _ _))
    (hi ▸ ⟨(R / 2 : ℝ), by simp [hR, abs_of_pos]⟩)
    (isBounded_closedBall.subset (hK ▸ inter_subset_right))
  exact ⟨h, hi ▸ h1, hc.closure_eq ▸ h2⟩

/-- **Arcs of the half-plane with the same ends** are isotopic, as crosscuts of a half-disc. -/
theorem ambientIsotopic_of_isArc {M C C' : Set (EuclideanHalfSpace 2)} (hM : ∀ x ∈ M, x.1 0 = 0)
    {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (hq : q.1 0 = 0) (hC : Jordan.IsArc C p q)
    (hC' : Jordan.IsArc C' p q) (h : ∀ x ∈ C, x.1 0 = 0 → x = p ∨ x = q)
    (h' : ∀ x ∈ C', x.1 0 = 0 → x = p ∨ x = q) : AmbientIsotopic M C C' := by
  obtain ⟨R, hR0, hR⟩ := ((hC.isCompact.union hC'.isCompact).image
    continuous_toComplex).isBounded.subset_ball_lt 0 0
  obtain ⟨H, hb, hcb⟩ := exists_cell hR0
  have hlt : ∀ x ∈ C ∪ C', ‖toComplex x‖ < R := fun x hx =>
    mem_ball_zero_iff.1 (hR (mem_image_of_mem _ hx))
  have hsymm : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 ↔ 0 < (H.symm z).re ∧ ‖H.symm z‖ < R := fun {z} => by
    rw [← hb, H.image_eq_preimage_symm]
    rfl
  have hsymm' : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 ↔ 0 ≤ (H.symm z).re ∧ ‖H.symm z‖ ≤ R :=
    fun {z} => by
      rw [← hcb, H.image_eq_preimage_symm]
      rfl
  have harc : ∀ {D : Set (EuclideanHalfSpace 2)}, Jordan.IsArc D p q →
      Jordan.IsArc (H '' (toComplex '' D)) (H (toComplex p)) (H (toComplex q)) := fun hD =>
    (hD.image continuous_toComplex.continuousOn
      (Function.LeftInverse.injective ofComplex_toComplex).injOn).image
        H.continuous.continuousOn H.injective.injOn
  have hnorm : ∀ x ∈ C, x.1 0 = 0 → ‖H (toComplex x)‖ = 1 := fun x hx h0 => by
    have h1 : H (toComplex x) ∈ closedBall (0 : ℂ) 1 :=
      hsymm'.2 (by simpa using ⟨x.2, (hlt x (.inl hx)).le⟩)
    refine le_antisymm (mem_closedBall_zero_iff.1 h1) (not_lt.1 fun h2 => ?_)
    have h3 := (hsymm.1 (mem_ball_zero_iff.2 h2)).1
    rw [H.symm_apply_apply] at h3
    exact h3.ne' h0
  have hin : ∀ {D : Set (EuclideanHalfSpace 2)}, D ⊆ C ∪ C' → (∀ x ∈ D, x.1 0 = 0 → x = p ∨ x = q) →
      H '' (toComplex '' D) ⊆ ball 0 1 ∪ {H (toComplex p), H (toComplex q)} := by
    rintro D hD hpq _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases h0 : x.1 0 = 0
    · exact .inr ((hpq x hx h0).imp (congrArg (H ∘ toComplex)) (congrArg (H ∘ toComplex)))
    · exact .inl (hsymm.2 (by simpa using ⟨x.2.lt_of_ne' h0, hlt x (hD hx)⟩))
  have hmem : ∀ {D : Set (EuclideanHalfSpace 2)}, ∀ z ∈ ball (0 : ℂ) 1,
      ofComplex (H.symm z) ∈ D ↔ z ∈ H '' (toComplex '' D) := fun {D} z hz => by
    refine ⟨fun h => ⟨_, ⟨_, h, rfl⟩, ?_⟩, ?_⟩
    · rw [toComplex_ofComplex (hsymm.1 hz).1.le, H.apply_symm_apply]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [H.symm_apply_apply, ofComplex_toComplex]
  have hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (ofComplex (H.symm z)).1 0 := fun z hz =>
    (hsymm.1 hz).1.trans_eq (congrArg Complex.re (toComplex_ofComplex (hsymm.1 hz).1.le)).symm
  have key := ambientIsotopic_of_crosscuts (ψ := ofComplex ∘ H.symm) (M := M) (C := C)
    (continuous_ofComplex.comp H.symm.continuous).continuousOn
    (injOn_ofComplex.comp H.symm.injective.injOn fun z hz => (hsymm.1 hz).1.le) ?_ ?_ ?_
    (harc hC) (harc hC') (hnorm p hC.left_mem hp) (hnorm q hC.right_mem hq)
    (hin subset_union_left h) (hin subset_union_right h') hmem
  · convert key
    ext x
    constructor
    · intro hx
      by_cases h0 : x.1 0 = 0
      · refine .inl ⟨(h' x hx h0).elim (fun e => e ▸ hC.left_mem) fun e => e ▸ hC.right_mem, ?_⟩
        rintro ⟨z, hz, rfl⟩
        exact (hpos z hz).ne' h0
      · have hz : H (toComplex x) ∈ ball (0 : ℂ) 1 :=
          hsymm.2 (by simpa using ⟨x.2.lt_of_ne' h0, hlt x (.inr hx)⟩)
        exact .inr ⟨_, ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hz⟩, by simp [ofComplex_toComplex]⟩
    · rintro (⟨hx, hxb⟩ | ⟨z, ⟨hz, hzb⟩, rfl⟩)
      · by_cases h0 : x.1 0 = 0
        · exact (h x hx h0).elim (fun e => e ▸ hC'.left_mem) fun e => e ▸ hC'.right_mem
        · exact (hxb ⟨H (toComplex x), hsymm.2 (by
            simpa using ⟨x.2.lt_of_ne' h0, hlt x (.inl hx)⟩), by simp [ofComplex_toComplex]⟩).elim
      · exact (hmem z hzb).2 hz
  · have : (ofComplex ∘ H.symm) '' ball (0 : ℂ) 1 = {x | 0 < x.1 0 ∧ ‖toComplex x‖ < R} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hpos z hz, ?_⟩
        rw [Function.comp_apply, toComplex_ofComplex (hsymm.1 hz).1.le]
        exact (hsymm.1 hz).2
      · exact fun hx => ⟨H (toComplex x), hsymm.2 ((H.symm_apply_apply _).symm ▸ hx),
          by simp [ofComplex_toComplex]⟩
    rw [this]
    exact (isOpen_lt continuous_const (continuous_val 0)).inter
      (isOpen_lt continuous_toComplex.norm continuous_const)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have h1 := injOn_ofComplex (hsymm'.1 (sphere_subset_closedBall hw)).1 (hsymm.1 hz).1.le e
    exact (mem_ball_zero_iff.1 hz).ne (H.symm.injective h1 ▸ mem_sphere_zero_iff_norm.1 hw)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hx
    exact (hpos z hz).ne' (hM _ hx)

/-- A simple curve of the half-plane has two marked points. -/
theorem exists_inter_eq_pair {M C : Set (EuclideanHalfSpace 2)} (hM : ∀ x ∈ M, x.1 0 = 0)
    (hC : IsIrreducible M C) (hc : IsConnected (C \ M)) : ∃ p q, p ≠ q ∧ C ∩ M = {p, q} := by
  obtain ⟨p, hp, q, hq, h, hpq⟩ := exists_isArc hM hC hc
  refine ⟨p, q, h.ne, Subset.antisymm (fun x hx => hpq x hx.1 (hM x hx.2)) ?_⟩
  rintro x (rfl | rfl)
  exacts [⟨h.left_mem, hp⟩, ⟨h.right_mem, hq⟩]

/-- **The simple curves of the half-plane** with marked points on the boundary line are isotopic
when they have the same marked points. -/
theorem ambientIsotopic_of_inter_eq {M C C' : Set (EuclideanHalfSpace 2)}
    (hM : ∀ x ∈ M, x.1 0 = 0) (hC : IsIrreducible M C) (hc : IsConnected (C \ M))
    (hC' : IsIrreducible M C') (hc' : IsConnected (C' \ M)) (h : C ∩ M = C' ∩ M) :
    AmbientIsotopic M C C' := by
  obtain ⟨p, hp, q, hq, hA, hpq⟩ := exists_isArc hM hC hc
  obtain ⟨p', hp', q', hq', hA', hpq'⟩ := exists_isArc hM hC' hc'
  have h1 : p' = p ∨ p' = q := hpq p' (h.superset ⟨hA'.left_mem, hp'⟩).1 (hM p' hp')
  have h2 : q' = p ∨ q' = q := hpq q' (h.superset ⟨hA'.right_mem, hq'⟩).1 (hM q' hq')
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (hA'.ne rfl).elim
  · exact ambientIsotopic_of_isArc hM (hM _ hp) (hM _ hq) hA hA' hpq hpq'
  · exact ambientIsotopic_of_isArc hM (hM _ hp) (hM _ hq) hA hA'.symm hpq
      fun x hx h0 => (hpq' x hx h0).symm
  · exact (hA'.ne rfl).elim

end MarkedSurface.HalfPlaneGraphArc
