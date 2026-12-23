/-
Two marked points on one component stay so nearby.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.FiniteCover
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage

/-!
# Marked points on one component

Two points of a component of a Riemann surface are joined by a path off any finite set.  Along
such a path off the branches a deformation is defined and carries marks to marks, so the classes
of the curves with two given marks on one component form an open set.

## Main definitions

* `StableMappingClass.Moduli.sameComponentSet`: two marks lie on one component.

## Main results

* `joinedIn_compl_of_mem_connectedComponent`, `isOpen_sameComponentSet`.
* `mk_mem_sameComponentSet_iff`: the set on presentations.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

section Surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Each point has a neighbourhood which is path connected off a finite set and in the closure of
that part. -/
private theorem exists_nhd_isPathConnected_sdiff {E : Set X} (hE : E.Finite) (p : X) :
    ∃ W ∈ 𝓝 p, IsPathConnected (W \ E) ∧ W ⊆ closure (W \ E) := by
  set c := chartAt ℂ p
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source (mem_chart_source ℂ p))
  set B := Metric.ball (c p) r
  set F := c '' (E ∩ c.source)
  have hF : F.Finite := (hE.inter_of_left _).image _
  have himage : c.symm '' (B \ F) = c.symm '' B \ E := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, hzF⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun hy => hzF ⟨_, ⟨hy, c.map_target (hsub hz)⟩, c.right_inv (hsub hz)⟩⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro ⟨w, ⟨hwE, hws⟩, rfl⟩
      exact hy (by rwa [c.left_inv hws])
  have hdense : B ⊆ closure (B \ F) := by
    rw [sdiff_eq]
    exact (Dense.open_subset_closure_inter (by
      simpa [sdiff_eq] using dense_univ.sdiff_finite hF) Metric.isOpen_ball)
  have hne : (B \ F).Nonempty := closure_nonempty_iff.1
    (Nonempty.mono hdense ⟨c p, Metric.mem_ball_self hr⟩)
  have hpath : IsPathConnected (B \ F) :=
    (Metric.isOpen_ball.sdiff hF.isClosed).isConnected_iff_isPathConnected.1
      ⟨hne, Necks.isPreconnected_sdiff_finite (convex_ball _ _) Metric.isOpen_ball hF⟩
  refine ⟨c.symm '' B, ?_, ?_, ?_⟩
  · exact (c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub).mem_nhds
      ⟨c p, Metric.mem_ball_self hr, c.left_inv (mem_chart_source ℂ p)⟩
  · exact himage ▸ hpath.image' (c.continuousOn_symm.mono (sdiff_subset.trans hsub))
  · rintro _ ⟨z, hz, rfl⟩
    rw [← himage]
    exact mem_closure_image ((c.continuousOn_symm _ (hsub hz)).continuousAt
      (c.open_target.mem_nhds (hsub hz))) (hdense hz)

/-- **Two points of a component are joined off any finite set.** -/
theorem joinedIn_compl_of_mem_connectedComponent {E : Set X} (hE : E.Finite) {x y : X}
    (hx : x ∉ E) (hy : y ∉ E) (h : y ∈ connectedComponent x) : JoinedIn Eᶜ x y := by
  set J := {z | JoinedIn Eᶜ x z}
  have key : ∀ p ∈ closure J, ∃ W ∈ 𝓝 p, W ⊆ closure J ∧ W \ E ⊆ J := fun p hp => by
    obtain ⟨W, hW, hpc, hsub⟩ := exists_nhd_isPathConnected_sdiff hE p
    obtain ⟨z, hzW, hzJ⟩ := mem_closure_iff_nhds.1 hp W hW
    have hz : z ∈ W \ E := ⟨hzW, hzJ.target_mem⟩
    have hJ : W \ E ⊆ J := fun w hw =>
      hzJ.trans ((hpc.joinedIn z hz w hw).mono fun _ hv => hv.2)
    exact ⟨W, hW, hsub.trans (closure_mono hJ), hJ⟩
  have hopen : IsOpen (closure J) := isOpen_iff_mem_nhds.2 fun p hp =>
    let ⟨_, hW, hsub, _⟩ := key p hp
    Filter.mem_of_superset hW hsub
  have hyJ : y ∈ closure J := IsClopen.connectedComponent_subset ⟨isClosed_closure, hopen⟩
    (subset_closure (JoinedIn.refl hx)) h
  obtain ⟨W, hW, -, hJ⟩ := key y hyJ
  exact hJ ⟨mem_of_mem_nhds hW, hy⟩

end Surface

variable {g n : ℕ}

/-- **Two marks lie on one component.** -/
def sameComponentSet (g : ℕ) {n : ℕ} (i j : Fin n) : Set (StableNodalCurve.Moduli g n) :=
  {x | ∃ C : StableNodalCurve g n,
    StableNodalCurve.Moduli.mk C = x ∧ C.mark j ∈ connectedComponent (C.mark i)}

/-- The set read off a presentation. -/
theorem mk_mem_sameComponentSet_iff {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {C : StableNodalCurve g n} {P : Set (Sym2 X)} {m : Fin n → X}
    (h : IsPresented C P m) {i j : Fin n} :
    StableNodalCurve.Moduli.mk C ∈ sameComponentSet g i j ↔ m j ∈ connectedComponent (m i) := by
  have key : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      {D : StableNodalCurve g n} {Q : Set (Sym2 Y)} {k : Fin n → Y}, IsPresented D Q k →
      (D.mark j ∈ connectedComponent (D.mark i) ↔ k j ∈ connectedComponent (k i)) := by
    intro Y _ _ _ D Q k hD
    obtain ⟨e, -, he⟩ := hD
    rw [he, he, ← Moduli.image_connectedComponent_eq (φ := e.toEquiv)
      (biholHomeomorph e).isOpenEmbedding
      (by rw [e.toEquiv.surjective.range_eq]; exact isClosed_univ),
      e.toEquiv.injective.mem_set_image]
  refine ⟨?_, fun hm => ⟨C, rfl, (key h).2 hm⟩⟩
  rintro ⟨D, hD, hmem⟩
  exact (key (h.of_mk_eq hD.symm)).1 hmem

/-- **Two marks on one component stay so nearby.** -/
theorem isOpen_sameComponentSet (i j : Fin n) : IsOpen (sameComponentSet g i j) := by
  intro C hC
  have hm := (mk_mem_sameComponentSet_iff (isPresented_self C)).1 hC
  obtain ⟨γ, hγ⟩ := joinedIn_compl_of_mem_connectedComponent (finite_branchSet C)
    (mark_notMem_branchSet C i) (mark_notMem_branchSet C j) hm
  refine ⟨range γ, isCompact_range γ.continuous, ?_, 1, one_pos, fun D hD => ⟨D, rfl, ?_⟩⟩
  · exact disjoint_left.2 fun x ⟨t, ht⟩ hx => hγ t (ht ▸ hx)
  obtain ⟨f, -, hf, hn, hinj, -, U, h, hU, hKU, hh, hfh, -⟩ := hD
  have hmark : ∀ k, C.mark k ∈ range γ → h (C.mark k) = D.mark k := fun k hk => by
    have hk' : C.toGlued (C.mark k) ∉ C.nodeSet := fun hc =>
      mark_notMem_branchSet C k (toGlued_mem_nodeSet_iff.1 hc)
    have hfk := hfh _ (hKU hk)
    have he : D.toGlued (h (C.mark k)) = D.toGlued (D.mark k) :=
      hinj (show f _ ∈ C.nodeSetᶜ by rwa [hfk]) (show f _ ∈ C.nodeSetᶜ by rwa [hf k])
        (hfk.trans (hf k).symm)
    rcases toGlued_eq_iff.1 he with he | he
    · exact he
    · exact absurd (mem_branchSet_iff.2 ⟨_, he, Sym2.mem_mk_right _ _⟩) (mark_notMem_branchSet D k)
  rw [← hmark j ⟨1, γ.target⟩, ← hmark i ⟨0, γ.source⟩]
  exact ((isPreconnected_range γ.continuous).image h
    (hh.continuousOn.mono hKU)).subset_connectedComponent (mem_image_of_mem h ⟨0, γ.source⟩)
    (mem_image_of_mem h ⟨1, γ.target⟩)

end StableMappingClass.Moduli
