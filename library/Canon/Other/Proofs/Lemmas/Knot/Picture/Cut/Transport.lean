import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Regions

/-!
# Pieces carried by a map of space over one of the plane

A homeomorphism of space over one of the plane that carries the part of a link over a region onto
that of another link, forwards along the strands, carries the piece of the first to one of the
second with the same pairing.

## Main definitions

* `PictureHole.map`, `PictureRegion.map`: holes and regions with their crossings moved.

## Main results

* `Link.exists_image_range_eq`;
* `Link.IsPiece.map`.
-/

noncomputable section

open Set Function

namespace Canon

/-- A hole with its point moved, a disc kept. -/
def PictureHole.map (φ : ℝ × ℝ → ℝ × ℝ) : PictureHole → PictureHole
  | .disc c r => .disc c r
  | .crossing P => .crossing (φ P)

/-- A region with the points of its crossings moved. -/
def PictureRegion.map {d : ℕ} (φ : ℝ × ℝ → ℝ × ℝ) (R : PictureRegion d) : PictureRegion d :=
  ⟨R.centre, R.radius, fun i => (R.hole i).map φ⟩

variable {d : ℕ} {R : PictureRegion d} {φ : ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- A homeomorphism of the plane that keeps the discs of the holes moves their points. -/
lemma PictureRegion.mem_map_hole_iff
    (hhole : ∀ i c r, R.hole i = .disc c r → ∀ x, φ x ∈ roundDisc c r ↔ x ∈ roundDisc c r)
    (i : Fin d)
    (x : ℝ × ℝ) : φ x ∈ ((R.map φ).hole i).carrier ↔ x ∈ (R.hole i).carrier := by
  cases h : R.hole i with
  | disc c r =>
    simpa [PictureRegion.map, PictureHole.map, h, PictureHole.carrier] using hhole i c r h x
  | crossing P => simp [PictureRegion.map, PictureHole.map, h, PictureHole.carrier]

/-- It carries the interior to the interior. -/
lemma PictureRegion.mem_map_interior_iff
    (hbig : ∀ x, φ x ∈ openRoundDisc R.centre R.radius ↔ x ∈ openRoundDisc R.centre R.radius)
    (hhole : ∀ i c r, R.hole i = .disc c r → ∀ x, φ x ∈ roundDisc c r ↔ x ∈ roundDisc c r)
    (x : ℝ × ℝ) : φ x ∈ (R.map φ).interior ↔ x ∈ R.interior := by
  simp only [PictureRegion.interior, mem_sdiff, mem_iUnion, PictureRegion.mem_map_hole_iff hhole]
  exact and_congr_left' (hbig x)

/-- It carries a proper region to a proper one. -/
theorem PictureRegion.IsProper.map (hR : R.IsProper)
    (hbig : ∀ x, φ x ∈ openRoundDisc R.centre R.radius ↔ x ∈ openRoundDisc R.centre R.radius)
    (hhole : ∀ i c r, R.hole i = .disc c r → ∀ x, φ x ∈ roundDisc c r ↔ x ∈ roundDisc c r) :
    (R.map φ).IsProper := by
  refine ⟨hR.radius_pos, fun i c r h => ?_, fun i y hy => ?_,
    fun i j hij => Set.disjoint_left.2 fun y hyi hyj => ?_⟩
  · cases hi : R.hole i with
    | disc c' r' =>
      simp only [PictureRegion.map, PictureRegion.hole_mk, hi, PictureHole.map,
          PictureHole.disc.injEq] at h
      exact h.2 ▸ hR.hole_radius_pos i c' r' hi
    | crossing P => simp [PictureRegion.map, hi, PictureHole.map] at h
  · obtain ⟨x, rfl⟩ := φ.surjective y
    exact (hbig x).2 (hR.subset i ((PictureRegion.mem_map_hole_iff hhole i x).1 hy))
  · obtain ⟨x, rfl⟩ := φ.surjective y
    exact Set.disjoint_left.1 (hR.disjoint hij) ((PictureRegion.mem_map_hole_iff hhole i x).1 hyi)
      ((PictureRegion.mem_map_hole_iff hhole j x).1 hyj)

namespace Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {L L' : Link}

/-- A homeomorphism that matches the points of two links in an open set carries a component
inside it onto a component. -/
theorem exists_image_range_eq (ψ : E3 ≃ₜ E3) {V : Set E3} (hV : IsOpen V)
    (himg : ∀ x ∈ V, ψ x ∈ L'.image ↔ x ∈ L.image) {i : Fin L.numComponents}
    (hi : range (L.curve i) ⊆ V) : ∃ j, ψ '' range (L.curve i) = range (L'.curve j) := by
  have himgi : range (L.curve i) ⊆ L.image := subset_iUnion (fun k => range (L.curve k)) i
  obtain ⟨j, hj⟩ := L'.exists_subset_range
    ((isPreconnected_range (L.smooth i).continuous).image ψ ψ.continuous.continuousOn)
    ((range_nonempty _).image ψ) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (himg x (hi hx)).2 (himgi hx))
  refine ⟨j, hj.antisymm ?_⟩
  have hclosed : ∀ k, IsClosed (range (L.curve k)) := fun k => by
    rw [← (L.periodic k).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth k).continuous).isClosed
  set u : Set E3 := ψ.symm ⁻¹' (V ∩ (⋃ k : {k // k ≠ i}, range (L.curve k))ᶜ)
  have hu : IsOpen u :=
    (hV.inter (isClosed_iUnion_of_finite fun k : {k // k ≠ i} => hclosed k).isOpen_compl).preimage
      ψ.symm.continuous
  have hv : IsOpen (ψ '' range (L.curve i))ᶜ := (ψ.isClosedMap _ (hclosed i)).isOpen_compl
  intro y hy
  by_contra hyB
  obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_range (L'.smooth j).continuous u _ hu hv
    (fun z _ => by
      by_cases hz : z ∈ ψ '' range (L.curve i)
      · obtain ⟨x, hx, rfl⟩ := hz
        refine Or.inl ?_
        simp only [u, mem_preimage, ψ.symm_apply_apply]
        refine ⟨hi hx, fun hxC => ?_⟩
        obtain ⟨⟨k, hk⟩, s, hs⟩ := mem_iUnion.1 hxC
        obtain ⟨t, ht⟩ := hx
        exact hk (L.eq_imp k i s t (hs.trans ht.symm)).1
      · exact Or.inr hz)
    (by
      refine ⟨ψ (L.curve i 0), hj ⟨_, ⟨0, rfl⟩, rfl⟩, ?_⟩
      simp only [u, mem_preimage, ψ.symm_apply_apply]
      refine ⟨hi ⟨0, rfl⟩, fun hxC => ?_⟩
      obtain ⟨⟨k, hk⟩, s, hs⟩ := mem_iUnion.1 hxC
      exact hk (L.eq_imp k i s 0 hs).1)
    ⟨y, hy, hyB⟩
  have hzL : ψ.symm z ∈ L.image := (himg _ hzu.1).1 (by
    rw [ψ.apply_symm_apply]
    exact mem_iUnion.2 ⟨j, hz⟩)
  obtain ⟨k, hk⟩ := mem_iUnion.1 hzL
  by_cases hki : k = i
  · exact hzv ⟨_, hki ▸ hk, ψ.apply_symm_apply z⟩
  · exact hzu.2 (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)

variable {k : Fin d → ℕ} {l n : ℕ} {hole : ∀ i, Fin (k i) → PictureEnd}
  {rim : Fin l → PictureEnd} {circle : Fin n → Set E3}
  {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- A homeomorphism of space over one of the plane that keeps the discs and carries the link
over the region and its ends onto another link, forwards, carries the piece along. -/
theorem IsPiece.map (h : L.IsPiece R hole rim circle arc) (ψ : E3 ≃ₜ E3) {Ω : Set (ℝ × ℝ)}
    (hbig : ∀ x, φ x ∈ openRoundDisc R.centre R.radius ↔ x ∈ openRoundDisc R.centre R.radius)
    (hhole : ∀ i c r, R.hole i = .disc c r → ∀ x, φ x ∈ roundDisc c r ↔ x ∈ roundDisc c r)
    (hψ : ∀ x, (ψ x 0, ψ x 1) = φ (x 0, x 1)) (hΩ : R.interior ⊆ Ω)
    (hends : ∀ x, ((setsOff hole rim x).1 0, (setsOff hole rim x).1 1) ∈ Ω)
    (himg : ∀ x, (x 0, x 1) ∈ Ω → (ψ x ∈ L'.image ↔ x ∈ L.image))
    (hfwd : ∀ i s, L.shadow i s ∈ Ω → ∀ j t, L'.curve j t = ψ (L.curve i s) →
      ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun u => ψ (L.curve i u)) (a • deriv (L'.curve j) t) s)
    (hholes : ∀ i, L'.IsHoleList ((R.hole i).map φ) fun j => Prod.map ψ id (hole i j))
    (hrim : L'.IsRimList R.centre R.radius fun o => Prod.map ψ id (rim o)) :
    L'.IsPiece (R.map φ) (fun i j => Prod.map ψ id (hole i j)) (fun o => Prod.map ψ id (rim o))
      (fun j => ψ '' circle j) arc := by
  have hint := PictureRegion.mem_map_interior_iff (R := R) hbig hhole
  have hsets : ∀ x,
      setsOff (fun i j => Prod.map ψ id (hole i j)) (fun o => Prod.map ψ id (rim o)) x =
      Prod.map ψ id (setsOff hole rim x) := fun x => by
    rcases x with y | o <;> rfl
  have hback : ∀ j t, L'.shadow j t ∈ (R.map φ).interior →
      ψ.symm (L'.curve j t) ∈ L.image ∧
        ((ψ.symm (L'.curve j t) 0, ψ.symm (L'.curve j t) 1) : ℝ × ℝ) ∈ R.interior :=
    fun j t hjt => by
    have hmem : ((ψ.symm (L'.curve j t) 0, ψ.symm (L'.curve j t) 1) : ℝ × ℝ) ∈ R.interior := by
      rw [← hint, ← hψ, ψ.apply_symm_apply]
      exact hjt
    refine ⟨(himg _ (hΩ hmem)).1 ?_, hmem⟩
    rw [ψ.apply_symm_apply]
    exact mem_iUnion.2 ⟨j, t, rfl⟩
  refine ⟨h.proper.map hbig hhole, hholes, hrim, fun i j s t hs hst => ?_, h.arc_arc,
    fun x => ?_, fun x hx => ?_, fun a b hab => h.circle_injective ?_, ?_⟩
  · obtain ⟨hsL, hsI⟩ := hback i s hs
    obtain ⟨htL, htI⟩ := hback j t (hst ▸ hs)
    obtain ⟨i', s', hi'⟩ := mem_iUnion.1 hsL
    obtain ⟨j', t', hj'⟩ := mem_iUnion.1 htL
    have he : ∀ z : E3, ((ψ.symm z 0, ψ.symm z 1) : ℝ × ℝ) = φ.symm (z 0, z 1) := fun z => by
      apply φ.injective
      rw [φ.apply_symm_apply, ← hψ, ψ.apply_symm_apply]
    refine ψ.symm.injective ?_
    rw [← hi', ← hj']
    refine h.simple i' j' s' t' ?_ ?_
    · show (L.curve i' s' 0, L.curve i' s' 1) ∈ R.interior
      rwa [hi']
    · show ((L.curve i' s' 0, L.curve i' s' 1) : ℝ × ℝ) = (L.curve j' t' 0, L.curve j' t' 1)
      rw [hi', hj', he, he]
      exact congrArg φ.symm hst
  · simp only [hsets, Prod.map_snd, id_eq]
    exact h.arc_flag x
  · simp only [hsets, Prod.map_snd, id_eq] at hx
    simp only [hsets, Prod.map_fst]
    obtain ⟨i, s, δ, hδ, hs, he, hs', he', hin⟩ := h.runsThrough x hx
    have hΩγ : ∀ u ∈ Icc s (s + δ), L.shadow i u ∈ Ω := fun u hu => by
      rcases hu.1.eq_or_lt with rfl | hlt
      · show (L.curve i s 0, L.curve i s 1) ∈ Ω
        rw [hs]
        exact hends x
      rcases hu.2.eq_or_lt with rfl | hlt'
      · show (L.curve i (s + δ) 0, L.curve i (s + δ) 1) ∈ Ω
        rw [he]
        exact hends (arc x)
      exact hΩ (hin u ⟨hlt, hlt'⟩)
    set γ : ℝ → E3 := fun u => ψ (L.curve i u)
    have hγimg : ∀ u ∈ Icc s (s + δ), γ u ∈ L'.image := fun u hu =>
      (himg _ (hΩγ u hu)).2 (mem_iUnion.2 ⟨i, u, rfl⟩)
    have hsI : s ∈ Icc s (s + δ) := left_mem_Icc.2 (by linarith)
    obtain ⟨m, s', hm⟩ := mem_iUnion.1 (hγimg s hsI)
    obtain ⟨σ, hσc, -, hσ⟩ := L'.exists_lift hsI
      (ψ.continuous.comp (L.smooth i).continuous).continuousOn hγimg hm
    have hmono : StrictMonoOn σ (Icc s (s + δ)) :=
      Link.strictMonoOn_lift hσc hσ fun u hu =>
        hfwd i u (hΩγ u (Ioo_subset_Icc_self hu)) m (σ u) (hσ u (Ioo_subset_Icc_self hu))
    have hlt : σ s < σ (s + δ) := hmono hsI (right_mem_Icc.2 (by linarith)) (by linarith)
    have hsh : ∀ u ∈ Icc s (s + δ), L'.shadow m (σ u) = φ (L.shadow i u) := fun u hu => by
      show (L'.curve m (σ u) 0, L'.curve m (σ u) 1) = _
      rw [hσ u hu]
      exact hψ _
    refine ⟨m, σ s, σ (s + δ) - σ s, by linarith, by rw [hσ s hsI]; exact congrArg ψ hs, ?_, ?_, ?_,
      fun v hv => ?_⟩
    · rw [add_sub_cancel, hσ _ (right_mem_Icc.2 (by linarith))]
      exact congrArg ψ he
    · rwa [hsh s hsI, hint]
    · rwa [add_sub_cancel, hsh _ (right_mem_Icc.2 (by linarith)), hint]
    · rw [add_sub_cancel] at hv
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith) hσc hv
      rw [hsh u (Ioo_subset_Icc_self hu), hint]
      exact hin u hu
  · exact image_injective.2 ψ.injective hab
  · set V : Set E3 := (fun x : E3 => (x 0, x 1)) ⁻¹' R.interior
    have hV : IsOpen V := R.isOpen_interior.preimage (by fun_prop)
    have hVimg : ∀ x ∈ V, ψ x ∈ L'.image ↔ x ∈ L.image := fun x hx => himg x (hΩ hx)
    rw [show (fun j => ψ '' circle j) = Set.image ψ ∘ circle from rfl, range_comp, h.range_circle]
    ext X
    constructor
    · rintro ⟨_, ⟨i, rfl, hi⟩, rfl⟩
      obtain ⟨j, hj⟩ := exists_image_range_eq ψ hV hVimg (i := i) (range_subset_iff.2 hi)
      refine ⟨j, hj, fun t => ?_⟩
      obtain ⟨_, ⟨s, rfl⟩, hx⟩ := hj.symm.subset ⟨t, rfl⟩
      show (L'.curve j t 0, L'.curve j t 1) ∈ _
      rw [← hx, hψ, hint]
      exact hi s
    · rintro ⟨j, rfl, hj⟩
      have hsub : range (L'.curve j) ⊆ ψ '' V := range_subset_iff.2 fun t =>
        ⟨_, (hback j t (hj t)).2, ψ.apply_symm_apply _⟩
      obtain ⟨i, hi⟩ := exists_image_range_eq ψ.symm (ψ.isOpenMap V hV) (L := L') (L' := L)
        (fun y ⟨x, hx, hxy⟩ => by rw [← hxy, ψ.symm_apply_apply]; exact (hVimg x hx).symm) hsub
      refine ⟨range (L.curve i), ⟨i, rfl, fun s => ?_⟩, ?_⟩
      · obtain ⟨_, ⟨t, rfl⟩, hx⟩ := hi.symm.subset ⟨s, rfl⟩
        show (L.curve i s 0, L.curve i s 1) ∈ _
        rw [← hx]
        exact (hback j t (hj t)).2
      · rw [← hi, image_image]
        simp

end Link

end Canon
