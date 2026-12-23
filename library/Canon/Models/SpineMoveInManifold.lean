/-
A 2–3 move inside a manifold keeps spines.
-/
import Canon.Models.BipyramidComplements

/-!
# A 2–3 move inside a manifold gives a spine of the same manifold

Let a bipyramid be embedded in a space off its boundary so that a spine of the space meets it in
the dual spine of two tetrahedra.  Replacing this piece by the dual spine of three tetrahedra is a
2–3 move, and the new polyhedron is a spine of the same space: outside the bipyramid the collar is
kept, and inside the complements are homeomorphic relative to the boundary of the bipyramid.

## Main results

* `BipyramidSpines.isSpineRelBoundary_move`: the new polyhedron is a spine, and comes by a move.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Topology

namespace BipyramidSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A piece of a bipyramid lies in it. -/
theorem duals_subset_solid : model.dualTwo ⊆ model.solid ∧ model.dualThree ⊆ model.solid := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← space_two, two, piece, space_imageOfInjOn]
    rintro _ ⟨y, hy, rfl⟩
    exact toPoint_eq y ▸ combine_mem_solid (inTwo_layerSum isAdmissible_twoFs hy).1
  · rw [← space_three, three, piece, space_imageOfInjOn]
    rintro _ ⟨y, hy, rfl⟩
    exact toPoint_eq y ▸ combine_mem_solid (inThree_layerSum isAdmissible_threeFs hy).1

/-- The identity is a PL embedding of the polyhedron of a finite complex. -/
theorem isPLEmbeddingOn_id_space (R : Geometry.SimplicialComplex ℝ E) (hR : R.faces.Finite) :
    IsPLEmbeddingOn R.space id :=
  ⟨injOn_id _, R, rfl, hR, R, hR, rfl, fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩

omit [NormedSpace ℝ E] in
/-- Two spaces that coincide outside an embedded piece have homeomorphic complements when the
complements in the piece are homeomorphic relative to its frontier. -/
theorem nonempty_homeomorph_complements {X A A' : Set E} {B Q Q' : Set (Fin 3 → ℝ)}
    {f : (Fin 3 → ℝ) → E} (hB : IsCompact B) (hinj : InjOn f B) (hcont : ContinuousOn f B)
    (hfX : f '' B ⊆ X) (hopen : IsOpen ((↑) ⁻¹' (f '' (B \ frontier B)) : Set X))
    (hA : ∀ z ∈ B, f z ∈ A ↔ z ∈ Q) (hA' : ∀ z ∈ B, f z ∈ A' ↔ z ∈ Q')
    (hout : ∀ x ∈ X, x ∉ f '' (B \ frontier B) → (x ∈ A ↔ x ∈ A'))
    (φ : ↥(B \ Q) ≃ₜ ↥(B \ Q'))
    (hfix : ∀ z : ↥(B \ Q), (z : Fin 3 → ℝ) ∈ frontier B → (φ z : Fin 3 → ℝ) = z) :
    Nonempty (↥(X \ A) ≃ₜ ↥(X \ A')) := by
  classical
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let e : B ≃ₜ ↥(f '' B) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f B hinj)
    ((hcont.domRestrict).subtype_mk _)
  have he : ∀ y : ↥(f '' B), f (e.symm y) = y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  -- one side of the homeomorphism
  have side : ∀ {A A' : Set E} {Q Q' : Set (Fin 3 → ℝ)}, (∀ z ∈ B, f z ∈ A ↔ z ∈ Q) →
      (∀ z ∈ B, f z ∈ A' ↔ z ∈ Q') →
      (∀ x ∈ X, x ∉ f '' (B \ frontier B) → (x ∈ A ↔ x ∈ A')) →
      ∀ φ : ↥(B \ Q) → ↥(B \ Q'), Continuous φ →
        (∀ z : ↥(B \ Q), (z : Fin 3 → ℝ) ∈ frontier B → (φ z : Fin 3 → ℝ) = z) →
        ∃ Φ : ↥(X \ A) → ↥(X \ A'), Continuous Φ ∧
          (∀ x : ↥(X \ A), (x : E) ∉ f '' (B \ frontier B) → (Φ x : E) = x) ∧
          ∀ (x : ↥(X \ A)) (z : ↥(B \ Q)), f z = x → (Φ x : E) = f (φ z) := by
    intro A A' Q Q' hA hA' hout φ hφ hfix
    let pre : {x : ↥(X \ A) // (x : E) ∈ f '' B} → ↥(B \ Q) := fun x =>
      ⟨e.symm ⟨x.1, x.2⟩, (e.symm ⟨x.1, x.2⟩).2, fun hq =>
        x.1.2.2 (he ⟨x.1, x.2⟩ ▸ (hA _ (e.symm ⟨x.1, x.2⟩).2).2 hq)⟩
    let G : ↥(X \ A) → E := fun x => if h : (x : E) ∈ f '' B then f (φ (pre ⟨x, h⟩)) else x
    have hin : ∀ (x : ↥(X \ A)) (z : ↥(B \ Q)), f z = x → G x = f (φ z) := fun x z hz => by
      have h : (x : E) ∈ f '' B := ⟨z, z.2.1, hz⟩
      simp only [G, dif_pos h]
      refine congrArg (fun w => f (φ w)) (Subtype.ext (hinj (e.symm ⟨x.1, h⟩).2 z.2.1 ?_))
      exact (he ⟨x.1, h⟩).trans hz.symm
    have hid : ∀ x : ↥(X \ A), (x : E) ∉ f '' (B \ frontier B) → G x = x := fun x hx => by
      by_cases h : (x : E) ∈ f '' B
      · obtain ⟨z, hz, hzx⟩ := h
        have hzQ : z ∉ Q := fun hq => x.2.2 (hzx ▸ (hA z hz).2 hq)
        have hzf : z ∈ frontier B := by_contra fun hn => hx ⟨z, ⟨hz, hn⟩, hzx⟩
        rw [hin x ⟨z, hz, hzQ⟩ hzx, hfix ⟨z, hz, hzQ⟩ hzf, hzx]
      · simp only [G, dif_neg h]
    have hmem : ∀ x, G x ∈ X \ A' := fun x => by
      by_cases h : (x : E) ∈ f '' (B \ frontier B)
      · obtain ⟨z, hz, hzx⟩ := h
        rw [hin x ⟨z, hz.1, fun hq => x.2.2 (hzx ▸ (hA z hz.1).2 hq)⟩ hzx]
        exact ⟨hfX (mem_image_of_mem f (φ _).2.1), fun ha => (φ _).2.2 ((hA' _ (φ _).2.1).1 ha)⟩
      · rw [hid x h]
        exact ⟨x.2.1, fun ha => x.2.2 ((hout x x.2.1 h).2 ha)⟩
    have hpre : Continuous pre := (continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2))).subtype_mk _
    have hS : IsClosed {x : ↥(X \ A) | (x : E) ∈ f '' B} :=
      (hB.image_of_continuousOn hcont).isClosed.preimage continuous_subtype_val
    have hT : IsClosed {x : ↥(X \ A) | (x : E) ∉ f '' (B \ frontier B)} :=
      (hopen.preimage (continuous_subtype_val.subtype_mk fun x : ↥(X \ A) => x.2.1)).isClosed_compl
    have hGS : ContinuousOn G {x : ↥(X \ A) | (x : E) ∈ f '' B} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hcont.comp_continuous (continuous_subtype_val.comp (hφ.comp hpre))
        fun x => (φ _).2.1).congr fun x => ?_
      simp only [Set.domRestrict_apply, G, dif_pos (show (x.1 : E) ∈ f '' B from x.2)]
      rfl
    have hGT : ContinuousOn G {x : ↥(X \ A) | (x : E) ∉ f '' (B \ frontier B)} :=
      continuous_subtype_val.continuousOn.congr hid
    have hcover : {x : ↥(X \ A) | (x : E) ∈ f '' B} ∪
        {x : ↥(X \ A) | (x : E) ∉ f '' (B \ frontier B)} = univ :=
      eq_univ_of_forall fun x => (em ((x : E) ∈ f '' B)).imp id
        fun h h' => h (image_mono sdiff_subset h')
    have hG : Continuous G := by
      rw [← continuousOn_univ, ← hcover]
      exact hGS.union_of_isClosed hGT hS hT
    exact ⟨fun x => ⟨G x, hmem x⟩, hG.subtype_mk _, hid, hin⟩
  obtain ⟨Φ, hΦ, hΦid, hΦin⟩ := side hA hA' hout φ φ.continuous hfix
  have hfix' : ∀ z : ↥(B \ Q'), (z : Fin 3 → ℝ) ∈ frontier B →
      (φ.symm z : Fin 3 → ℝ) = z := fun z hz => by
    have hzX : f z ∈ X := hfX (mem_image_of_mem f z.2.1)
    have hzf : f z ∉ f '' (B \ frontier B) := fun ⟨w, hw, he⟩ =>
      hw.2 (hinj hw.1 z.2.1 he ▸ hz)
    have hzQ : (z : Fin 3 → ℝ) ∉ Q := fun hq =>
      z.2.2 ((hA' z z.2.1).1 ((hout _ hzX hzf).1 ((hA z z.2.1).2 hq)))
    have := hfix ⟨z, z.2.1, hzQ⟩ hz
    have hφz : φ ⟨z, z.2.1, hzQ⟩ = z := Subtype.ext this
    rw [← congrArg φ.symm hφz, φ.symm_apply_apply]
  obtain ⟨Ψ, hΨ, hΨid, hΨin⟩ := side hA' hA (fun x hx h => (hout x hx h).symm) φ.symm
    φ.symm.continuous hfix'
  have inverse : ∀ {A A' : Set E} {Q Q' : Set (Fin 3 → ℝ)} (Φ : ↥(X \ A) → ↥(X \ A'))
      (Ψ : ↥(X \ A') → ↥(X \ A)) (φ : ↥(B \ Q) → ↥(B \ Q')) (ψ : ↥(B \ Q') → ↥(B \ Q)),
      (∀ z ∈ B, z ∈ Q → f z ∈ A) → (∀ z, ψ (φ z) = z) →
      (∀ x : ↥(X \ A), (x : E) ∉ f '' (B \ frontier B) → (Φ x : E) = x) →
      (∀ x : ↥(X \ A'), (x : E) ∉ f '' (B \ frontier B) → (Ψ x : E) = x) →
      (∀ (x : ↥(X \ A)) (z : ↥(B \ Q)), f z = x → (Φ x : E) = f (φ z)) →
      (∀ (x : ↥(X \ A')) (z : ↥(B \ Q')), f z = x → (Ψ x : E) = f (ψ z)) →
      ∀ x, Ψ (Φ x) = x := by
    intro A A' Q Q' Φ Ψ φ ψ hQA hψφ h1 h2 h3 h4 x
    refine Subtype.ext ?_
    by_cases h : (x : E) ∈ f '' (B \ frontier B)
    · obtain ⟨z, hz, hzx⟩ := h
      let zz : ↥(B \ Q) := ⟨z, hz.1, fun hq => x.2.2 (hzx ▸ hQA z hz.1 hq)⟩
      rw [h4 (Φ x) (φ zz) (h3 x zz hzx).symm, hψφ, hzx]
    · rw [h2 (Φ x) (by rwa [h1 x h]), h1 x h]
  exact ⟨{
    toFun := Φ
    invFun := Ψ
    left_inv := inverse Φ Ψ φ φ.symm (fun z hz => (hA z hz).2) φ.symm_apply_apply hΦid hΨid
      hΦin hΨin
    right_inv := inverse Ψ Φ φ.symm φ (fun z hz => (hA' z hz).2) φ.apply_symm_apply hΨid hΦid
      hΨin hΦin
    continuous_toFun := hΦ
    continuous_invFun := hΨ }⟩

/-- A spine of `X` that meets an embedded bipyramid in the dual spine of two tetrahedra becomes,
by exchanging the piece for the dual spine of three, the result of a 2–3 move and again a spine of
`X`. -/
theorem isSpineRelBoundary_move {X D : Set E} {P P' R : Geometry.SimplicialComplex ℝ E}
    {f : (Fin 3 → ℝ) → E} (hinj : InjOn f model.solid) (hcont : ContinuousOn f model.solid)
    (htwo : IsPLEmbeddingOn model.dualTwo f) (hthree : IsPLEmbeddingOn model.dualThree f)
    (hfX : f '' model.solid ⊆ X \ D)
    (hopen : IsOpen ((↑) ⁻¹' (f '' (model.solid \ frontier model.solid)) : Set X))
    (hmeet : f '' model.solid ∩ P.space = f '' model.dualTwo)
    (hR : R.faces.Finite) (hRs : R.space = P.space \ f '' (model.dualTwo \ frontier model.solid))
    (hP' : P'.faces.Finite) (hP's : P'.space = f '' model.dualThree ∪ R.space)
    (hP : IsSpineRelBoundary X D P.space) :
    IsSpineMoveTwoThree P P' ∧ IsSpineRelBoundary X D P'.space := by
  obtain ⟨hsub2, hsub3⟩ := duals_subset_solid
  obtain ⟨-, hPX, ⟨collar⟩⟩ := hP
  have hrim : model.dualTwo ∩ frontier model.solid = model.dualThree ∩ frontier model.solid := by
    rw [dualTwo_inter_frontier, dualThree_inter_frontier]
  have hA : ∀ z ∈ model.solid, f z ∈ P.space ↔ z ∈ model.dualTwo := fun z hz => by
    refine ⟨fun h => ?_, fun h => (hmeet.symm.subset (mem_image_of_mem f h)).2⟩
    obtain ⟨w, hw, he⟩ := hmeet.subset ⟨mem_image_of_mem f hz, h⟩
    exact hinj (hsub2 hw) hz he ▸ hw
  have hA' : ∀ z ∈ model.solid, f z ∈ P'.space ↔ z ∈ model.dualThree := fun z hz => by
    refine ⟨fun h => ?_, fun h => hP's ▸ Or.inl (mem_image_of_mem f h)⟩
    rcases hP's ▸ h with ⟨w, hw, he⟩ | h
    · exact hinj (hsub3 hw) hz he ▸ hw
    · rw [hRs] at h
      have hzQ := (hA z hz).1 h.1
      have hzf : z ∈ frontier model.solid :=
        by_contra fun hn => h.2 (mem_image_of_mem f ⟨hzQ, hn⟩)
      exact (hrim.subset ⟨hzQ, hzf⟩).1
  have hout : ∀ x ∈ X, x ∉ f '' (model.solid \ frontier model.solid) →
      (x ∈ P.space ↔ x ∈ P'.space) := fun x _ hx => by
    rw [hP's, hRs]
    constructor
    · exact fun h => Or.inr ⟨h, fun ⟨w, hw, he⟩ => hx ⟨w, ⟨hsub2 hw.1, hw.2⟩, he⟩⟩
    · rintro (⟨w, hw, rfl⟩ | h)
      · have hwf : w ∈ frontier model.solid :=
          by_contra fun hn => hx ⟨w, ⟨hsub3 hw, hn⟩, rfl⟩
        exact (hA w (hsub3 hw)).2 (hrim.symm.subset ⟨hw, hwf⟩).1
      · exact h.1
  have hBc : IsCompact model.solid :=
    (toFinite ({model.a, model.c, model.d, model.p, model.q} : Set _)).isCompact_convexHull ℝ
  obtain ⟨φ, hφ⟩ := exists_homeomorph_complements
  obtain ⟨Φ⟩ := nonempty_homeomorph_complements hBc hinj hcont (hfX.trans sdiff_subset) hopen
    hA hA' hout φ hφ
  have hidR : id '' R.space = R.space := image_id _
  refine ⟨⟨model, f, f, id, htwo, fun y hy => ?_, ?_, hthree, ?_, ?_, ?_, fun x _ => rfl⟩,
    ⟨P', hP', rfl⟩, ?_, ⟨Φ.symm.trans collar⟩⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    exact (hA z (hsub2 hz)).2 hz
  · convert hopen.preimage
      (continuous_subtype_val.subtype_mk fun x : P.space => (hPX x.2).1) using 1
    ext x
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, ⟨hsub2 hw.1, hw.2⟩, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, ⟨(hA w hw.1).1 (he ▸ x.2), hw.2⟩, he⟩
  · rw [← hRs]; exact isPLEmbeddingOn_id_space R hR
  · rw [← hRs, hidR, hP's]
  · rw [← hRs, hidR]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hwR⟩
      rw [hRs] at hwR
      refine ⟨w, ⟨hw, by_contra fun hn => hwR.2 ⟨w, ⟨(hA w (hsub3 hw)).1 hwR.1, hn⟩, rfl⟩⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨mem_image_of_mem f hw.1, hRs ▸ ⟨(hA w (hsub3 hw.1)).2 (hrim.symm.subset hw).1, ?_⟩⟩
      rintro ⟨u, hu, he⟩
      exact hu.2 (hinj (hsub2 hu.1) (hsub3 hw.1) he ▸ hw.2)
  · intro y hy
    rw [hP's] at hy
    rcases hy with hy | hy
    · exact hfX (image_mono hsub3 hy)
    · exact hPX (hRs.subset hy).1

end BipyramidSpines

end
