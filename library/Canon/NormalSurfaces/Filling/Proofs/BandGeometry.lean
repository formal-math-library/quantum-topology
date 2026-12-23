/-
The strips of a band on the boundaries of the tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.Lemmas.NormalSurface.Skeleton.Trace
import Canon.NormalSurfaces.Filling.Proofs.BandFace

/-!
# The geometry of a band

A band changes the division of the boundaries in a face and in the face glued to it by a strip
each.  Homeomorphisms of the tetrahedra which keep the faces and agree on glued faces carry the
divisions so changed onto the divisions of the state after the band.

* `NormalSurfaces.IsStrip.image`: an embedding carries a strip along.
* `NormalSurfaces.IsStrip.of_inter`: a strip in a piece is a strip in the whole.
* `NormalSurfaces.State.IsBandAt.exists_geometry`: the strips and the homeomorphisms.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology NormalSurface BallCut

namespace NormalSurfaces

namespace IsStrip

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {side side' : Bool → Set X}
  {δ G G' H H' : Set X}

/-- An embedding of a piece that holds both divisions carries a strip along. -/
theorem image (h : IsStrip side side' δ G G' H H') {B : Set X} {e : X → Y}
    (he : IsEmbedding fun x : B => e x) (hs : ∀ c, side c ⊆ B) (hs' : ∀ c, side' c ⊆ B) :
    IsStrip (fun c => e '' side c) (fun c => e '' side' c) (e '' δ) (e '' G) (e '' G') (e '' H)
      (e '' H') := by
  have hinj : InjOn e B := fun x hx y hy hxy =>
    congrArg Subtype.val (@he.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  have hδ : δ ⊆ B := h.subset.trans (hs false)
  have hrim := h.rim_subset.trans hδ
  simp only [union_subset_iff] at hrim
  obtain ⟨⟨⟨hG, hG'⟩, hH⟩, hH'⟩ := hrim
  have ball : ∀ {E : Type} [NormedAddCommGroup E] {A T : Set X}, IsBallPair E A T → A ⊆ B →
      T ⊆ B → IsBallPair E (e '' A) (e '' T) := by
    intro E _ A T hA hAB hTB
    obtain ⟨a, ha⟩ := hA
    have hi : IsEmbedding fun x : A => e x :=
      he.comp (IsEmbedding.inclusion hAB)
    let u : A ≃ₜ (e '' A : Set Y) :=
      hi.toHomeomorph.trans (Homeomorph.setCongr (by rw [image_eq_range]))
    refine ⟨u.symm.trans a, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := u.surjective y
    have hx : u.symm (u x) = x := u.symm_apply_apply x
    show (u x : Y) ∈ e '' T ↔ ‖(a (u.symm (u x)) : E)‖ = 1
    rw [hx, show (u x : Y) = e x from rfl, hinj.mem_image_iff hTB (hAB x.2), ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, image_mono h.subset, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, ← image_union, ← image_union]
    exact ball h.isBallPair hδ (h.rim_subset.trans hδ)
  · rw [← image_union, ← image_union, ← image_union]
    exact image_mono h.rim_subset
  · rw [← image_union]
    rintro A (rfl | rfl)
    · exact ball (h.isBallPair_end G (mem_insert _ _)) hG (union_subset hH hH')
    · exact ball (h.isBallPair_end G' (mem_insert_of_mem _ rfl)) hG' (union_subset hH hH')
  · rw [← image_union]
    rintro A (rfl | rfl)
    · exact ball (h.isBallPair_side H (mem_insert _ _)) hH (union_subset hG hG')
    · exact ball (h.isBallPair_side H' (mem_insert_of_mem _ rfl)) hH' (union_subset hG hG')
  · rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter hG hG', h.disjoint_ends.inter_eq,
      image_empty]
  · rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter hH hH', h.disjoint_sides.inter_eq,
      image_empty]
  · rw [← hinj.image_inter hδ (hs true), h.inter_true, image_union]
  · rw [← hinj.image_inter hδ (hs' false), h.inter_false, image_union]
  · rw [h.true_eq, image_union]
  · rw [← image_union, h.false_eq]

/-- A strip in a piece is a strip in the whole, when nothing changes outside the piece. -/
theorem of_inter {F : Set X}
    (h : IsStrip (fun c => side c ∩ F) (fun c => side' c ∩ F) δ G G' H H')
    (hout : ∀ c, side' c \ F = side c \ F) : IsStrip side side' δ G G' H H' := by
  have hδ : δ ⊆ F := h.subset.trans inter_subset_right
  have hmem : ∀ c x, x ∉ F → (x ∈ side' c ↔ x ∈ side c) := fun c x hx => by
    have := Set.ext_iff.1 (hout c) x
    simpa only [Set.mem_sdiff, hx, not_false_iff, and_true] using this
  refine ⟨h.isBallPair, h.rim_subset, h.isBallPair_end, h.isBallPair_side, h.disjoint_ends,
    h.disjoint_sides, h.subset.trans inter_subset_left, ?_, ?_, ?_, ?_⟩
  · rw [← h.inter_true, ← inter_assoc, inter_eq_self_of_subset_left (inter_subset_left.trans hδ)]
  · rw [← h.inter_false, ← inter_assoc, inter_eq_self_of_subset_left (inter_subset_left.trans hδ)]
  · ext x
    by_cases hx : x ∈ F
    · have := Set.ext_iff.1 h.true_eq x
      simpa only [mem_union, mem_inter_iff, hx, and_true] using this
    · rw [mem_union, hmem true x hx]
      exact ⟨.inl, fun o => o.resolve_right fun hd => hx (hδ hd)⟩
  · ext x
    by_cases hx : x ∈ F
    · have := Set.ext_iff.1 h.false_eq x
      simpa only [mem_union, mem_inter_iff, hx, and_true] using this
    · rw [mem_union, hmem false x hx]
      exact ⟨fun o => o.resolve_right fun hd => hx (hδ hd), .inl⟩

/-- Of two strips made one after the other in two pieces, the second is a strip from the division
between them. -/
theorem of_inter_second {F F' δ' A A' B B' : Set X}
    (h : IsStrip (fun c => side c ∩ F) (fun c => side' c ∩ F) δ G G' H H')
    (h' : IsStrip (fun c => side c ∩ F') (fun c => side' c ∩ F') δ' A A' B B')
    (hdis : Disjoint δ F') (hout : ∀ c x, x ∉ F → x ∉ F' → (x ∈ side' c ↔ x ∈ side c)) :
    IsStrip (fun c => side c \ F ∪ side' c ∩ F) side' δ' A A' B B' := by
  have hedge : ∀ c, side c ∩ F' = (side c \ F ∪ side' c ∩ F) ∩ F' := by
    intro c
    ext z
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    refine and_congr_left fun hz => ?_
    by_cases hza : z ∈ F
    · have h1 := Set.ext_iff.1 h.true_eq z
      have h2 := Set.ext_iff.1 h.false_eq z
      have hnδ : z ∉ δ := fun hd => disjoint_left.1 hdis hd hz
      simp only [mem_union, mem_inter_iff, hza, hnδ, and_true, or_false] at h1 h2
      simp only [hza, not_true_eq_false, and_false, and_true, false_or]
      cases c
      exacts [h2.symm, h1.symm]
    · simp [hza]
  rw [funext hedge] at h'
  refine h'.of_inter fun c => ?_
  ext z
  simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
  refine and_congr_left fun hz => ?_
  by_cases hza : z ∈ F
  · simp [hza]
  · simp only [hza, not_false_eq_true, and_true, and_false, or_false]
    exact hout c z hza hz

end IsStrip

/-- Maps of the faces that fix the edges extend to a homeomorphism of the tetrahedron. -/
theorem exists_homeomorph_faces {Φ : Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hΦ : ∀ a, IsFaceMap a (Φ a)) (hid : ∀ a, EqOn (Φ a) id (faceBoundary a)) :
    ∃ H : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      IsFacePreserving H ∧ ∀ a, EqOn H (Φ a) (faceSet a) := by
  obtain ⟨b, hbΦ, hbbij, hbz⟩ := exists_boundaryFamily (K := Unit) (e := fun _ => id)
    (Φ := fun a _ => Φ a) fun a => ⟨fun _ => hΦ a,
      (hΦ a).continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2, fun _ => hid a⟩
  obtain ⟨H, hH, -⟩ := exists_homeomorph_extend (ι := Empty)
    (D := fun i => i.elim) (D' := fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (g := fun y => b ((), y))
    ((b.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) (hbbij ())
    fun i => i.elim
  refine ⟨H, fun y i => ?_, fun a y hy => (hH ⟨a, hy⟩).trans (hbΦ a () y hy)⟩
  by_cases hy : y ∈ simplexBoundary
  · rw [hH hy]
    exact hbz () y hy i
  · refine ⟨fun h0 => absurd ?_ hy, fun h0 => absurd ⟨i, h0⟩ hy⟩
    obtain ⟨z, hz, hzy⟩ := (hbbij ()).surjOn (show H y ∈ simplexBoundary from ⟨i, h0⟩)
    exact H.injective ((hH hz).trans hzy) ▸ hz

/-- A face map moved to another face by a relabelling. -/
theorem isFaceMap_transport {a : Fin 4} {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hψ : IsFaceMap a ψ) (hid : EqOn ψ id (faceBoundary a)) (σ : Equiv.Perm (Fin 4)) :
    IsFaceMap (σ a) (fun y => permPoint σ (ψ ((permPoint σ).symm y))) ∧
      EqOn (fun y => permPoint σ (ψ ((permPoint σ).symm y))) id (faceBoundary (σ a)) := by
  have h : IsFaceFamily a (fun _ : Unit => id) fun _ => ψ :=
    ⟨fun _ => hψ, hψ.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2, fun _ => hid⟩
  have := h.transport (e' := fun _ : Unit => id) σ fun _ _ _ => rfl
  exact ⟨this.isFaceMap (), this.eqOn ()⟩

/-- A homeomorphism of the disc fixed on the circle, read in a face. -/
theorem exists_faceMap_of_disc (a : Fin 4) (e : E₂ ≃ₜ E₂)
    (he : ∀ z, e z ≠ z → z ∈ ball (0 : E₂) 1) :
    ∃ (ι : E₂ → stdSimplex ℝ (Fin 4)) (ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)),
      (IsEmbedding fun z : closedBall (0 : E₂) 1 => ι z) ∧
      (∀ x ∈ faceSet a, ι (faceCoord a x) = x) ∧
      (∀ z ∈ closedBall (0 : E₂) 1, ι z ∈ faceSet a ∧ faceCoord a (ι z) = z) ∧
      IsFaceMap a ψ ∧ EqOn ψ id (faceBoundary a) ∧
      ∀ z ∈ closedBall (0 : E₂) 1, ψ (ι (e z)) = ι z := by
  classical
  let ι : E₂ → stdSimplex ℝ (Fin 4) := fun z =>
    if hz : z ∈ closedBall (0 : E₂) 1 then ((faceHomeomorph a).symm ⟨z, hz⟩ : _)
    else faceRimPoint 0 a 0
  have hι : ∀ z : closedBall (0 : E₂) 1, ι z = ((faceHomeomorph a).symm z : _) := fun z =>
    dif_pos z.2
  have hemb : IsEmbedding fun z : closedBall (0 : E₂) 1 => ι z := by
    rw [funext hι]
    exact IsEmbedding.subtypeVal.comp (faceHomeomorph a).symm.isEmbedding
  have hin : ∀ z ∈ closedBall (0 : E₂) 1, ι z ∈ faceSet a ∧ faceCoord a (ι z) = z := by
    intro z hz
    rw [hι ⟨z, hz⟩]
    exact ⟨Subtype.coe_prop _, by rw [← coe_faceHomeomorph, Homeomorph.apply_symm_apply]⟩
  have hback : ∀ x ∈ faceSet a, ι (faceCoord a x) = x := fun x hx => by
    have hz : faceCoord a x ∈ closedBall (0 : E₂) 1 :=
      (image_faceCoord a).subset (mem_image_of_mem _ hx)
    exact injOn_faceCoord a (hin _ hz).1 hx (hin _ hz).2
  have heB : e '' closedBall 0 1 = closedBall 0 1 :=
    image_bend_eq_self fun z hz => ball_subset_closedBall (he z hz)
  have hsymm : ∀ z ∈ closedBall (0 : E₂) 1, e.symm z ∈ closedBall (0 : E₂) 1 := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := heB.superset hz
    rwa [e.symm_apply_apply]
  have hrim : ∀ z, ‖z‖ = 1 → e.symm z = z := fun z hz => by
    have : e z = z := by_contra fun hne => by
      have := mem_ball_zero_iff.1 (he z hne)
      linarith
    conv_lhs => rw [← this]
    exact e.symm_apply_apply z
  set ψ := fun x => ι (e.symm (faceCoord a x))
  have hφ : ∀ {x}, x ∈ faceSet a → faceCoord a x ∈ closedBall (0 : E₂) 1 := fun hx =>
    (image_faceCoord a).subset (mem_image_of_mem _ hx)
  have hψF : ∀ {x}, x ∈ faceSet a → ψ x ∈ faceSet a ∧
      faceCoord a (ψ x) = e.symm (faceCoord a x) := fun hx => hin _ (hsymm _ (hφ hx))
  have hψid : EqOn ψ id (faceBoundary a) := fun x hx => by
    show ι (e.symm (faceCoord a x)) = x
    rw [hrim _ ((norm_faceCoord_eq_one_iff hx.1).2 hx), hback x hx.1]
  refine ⟨ι, ψ, hemb, hback, hin, ⟨?_, ⟨fun x hx => (hψF hx).1, fun x hx y hy hxy => ?_,
    fun y hy => ?_⟩, fun x hx i => ?_⟩, hψid, fun z hz => ?_⟩
  · exact ((continuousOn_iff_continuous_domRestrict (f := ι)
      (s := closedBall (0 : E₂) 1)).2 hemb.continuous).comp
      (e.symm.continuous.comp_continuousOn ((continuous_faceCoord a).mono subset_rfl))
      fun x hx => hsymm _ (hφ hx)
  · refine injOn_faceCoord a hx hy (e.symm.injective ?_)
    rw [← (hψF hx).2, ← (hψF hy).2, hxy]
  · have hz : e (faceCoord a y) ∈ closedBall (0 : E₂) 1 := heB.subset (mem_image_of_mem _ (hφ hy))
    refine ⟨ι (e (faceCoord a y)), (hin _ hz).1, ?_⟩
    show ι (e.symm (faceCoord a (ι _))) = y
    rw [(hin _ hz).2, e.symm_apply_apply, hback y hy]
  · rcases eq_or_ne i a with rfl | hi
    · exact iff_of_true (hψF hx).1 hx
    constructor
    · intro h0
      have h1 := (norm_faceCoord_eq_one_iff (hψF hx).1).2 ⟨(hψF hx).1, i, hi, h0⟩
      rw [(hψF hx).2] at h1
      have hfix : faceCoord a x = e.symm (faceCoord a x) := e.symm.injective (hrim _ h1).symm
      rw [← hfix] at h1
      have hxb := (norm_faceCoord_eq_one_iff hx).1 h1
      rwa [hψid hxb] at h0
    · intro h0
      rwa [hψid (show x ∈ faceBoundary a from ⟨hx, i, hi, h0⟩)]
  · show ι (e.symm (faceCoord a (ι (e z)))) = ι z
    rw [(hin _ (heB.subset (mem_image_of_mem _ hz))).2, e.symm_apply_apply]

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q Q' : State g N}

/-- A face away from a band is divided as before. -/
theorem IsBandAt.faceSides_inter_faceSet_eq {f : τ × Fin 4} {p r : Point N}
    (h : IsBandAt Q Q' f p r) {t : τ} {a : Fin 4} (h1 : (t, a) ≠ f) (h2 : (t, a) ≠ g.partner f)
    (c : Bool) : Q'.faceSides t c ∩ faceSet a = Q.faceSides t c ∩ faceSet a := by
  rw [faceSides_inter_faceSet, faceSides_inter_faceSet]
  refine iUnion_congr fun q => ?_
  cases c
  · have hd : Q'.dual.rel (t, a) = Q.dual.rel (t, a) := by
      show Q'.dualRel (t, a) = Q.dualRel (t, a)
      unfold dualRel
      rw [h.pts_eq, h.rel_eq _ h1 h2]
    show Q'.dual.faceRegion (t, a) q = Q.dual.faceRegion (t, a) q
    rw [faceRegion, faceRegion, hd]
  · show Q'.faceRegion (t, a) q = Q.faceRegion (t, a) q
    rw [faceRegion, faceRegion, h.rel_eq _ h1 h2]

/-- A map of a face that fixes its edges, and its copy in the glued face, extend to homeomorphisms
of the tetrahedra which keep the faces and agree on glued faces. -/
private theorem exists_homeomorphs {t : τ} {a : Fin 4}
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hψ : IsFaceMap a ψ)
    (hψid : EqOn ψ id (faceBoundary a)) :
    ∃ e : τ → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), (∀ u, IsFacePreserving (e u)) ∧
      (∀ u b (x : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) b = 0 →
        e (g.partner (u, b)).1 (permPoint (g.vertexMap (u, b)) x) =
          permPoint (g.vertexMap (u, b)) (e u x)) ∧
      EqOn (e t) ψ (faceSet a) ∧
      ∀ u b, (u, b) ≠ (t, a) → (u, b) ≠ g.partner (t, a) → EqOn (e u) id (faceSet b) := by
  classical
  set σ := g.vertexMap (t, a)
  set f' := g.partner (t, a)
  have hσa : σ a = f'.2 := g.vertexMap_self (t, a)
  obtain ⟨hψ', hψ'id⟩ := isFaceMap_transport hψ hψid σ
  rw [hσa] at hψ' hψ'id
  set ψ' := fun z => permPoint σ (ψ ((permPoint σ).symm z))
  -- the maps of all faces
  let Φ : τ × Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun k =>
    if k = (t, a) then ψ else if k = f' then ψ' else id
  have hne : f' ≠ (t, a) := g.partner_ne _
  have hΦ : ∀ k : τ × Fin 4, IsFaceMap k.2 (Φ k) ∧ EqOn (Φ k) id (faceBoundary k.2) := by
    intro k
    by_cases h1 : k = (t, a)
    · subst h1
      simp only [Φ, if_true]
      exact ⟨hψ, hψid⟩
    by_cases h2 : k = f'
    · subst h2
      simp only [Φ, if_neg h1, if_true]
      exact ⟨hψ', hψ'id⟩
    simp only [Φ, if_neg h1, if_neg h2]
    exact ⟨⟨continuousOn_id, bijOn_id _, fun _ _ _ => Iff.rfl⟩, fun _ _ => rfl⟩
  choose e hef heq using fun u => exists_homeomorph_faces (Φ := fun b => Φ (u, b))
    (fun b => (hΦ (u, b)).1) (fun b => (hΦ (u, b)).2)
  have het : EqOn (e t) ψ (faceSet a) := fun z hz => (heq t a hz).trans (by simp [Φ])
  have hfix : ∀ u b, (u, b) ≠ (t, a) → (u, b) ≠ f' → EqOn (e u) id (faceSet b) := fun u b h1 h2 =>
    fun z hz => (heq u b hz).trans (by simp [Φ, h1, h2])
  have hglue : ∀ u b (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) b = 0 →
      e (g.partner (u, b)).1 (permPoint (g.vertexMap (u, b)) z) =
        permPoint (g.vertexMap (u, b)) (e u z) := by
    intro u b z hz
    have hz' : permPoint (g.vertexMap (u, b)) z ∈ faceSet (g.partner (u, b)).2 := by
      rw [← g.vertexMap_self (u, b), permPoint_mem_faceSet_iff]
      exact hz
    rw [heq _ _ hz', heq u b hz]
    show Φ (g.partner (u, b)) _ = permPoint _ (Φ (u, b) z)
    by_cases h1 : (u, b) = (t, a)
    · rw [h1]
      simp [Φ, ψ', σ, f', hne]
    by_cases h2 : (u, b) = f'
    · rw [h2, g.partner_partner, g.vertexMap_partner]
      simp only [Φ, if_true, if_neg hne, ψ', permPoint_inv, σ, Homeomorph.symm_apply_apply]
    have h1' : g.partner (u, b) ≠ (t, a) := fun e' => h2 (by
      show (u, b) = g.partner (t, a)
      rw [← e', g.partner_partner])
    have h2' : g.partner (u, b) ≠ f' := fun e' => h1 (by
      rw [← g.partner_partner (u, b), e', g.partner_partner])
    simp [Φ, h1, h2, h1', h2']
  exact ⟨e, hef, hglue, het, hfix⟩

/-- Away from the two faces of a band, homeomorphisms fixed there carry the division onto the
division after the band. -/
private theorem IsBandAt.mem_symm_image_iff {t : τ} {a : Fin 4} {p r : Point N}
    (h : IsBandAt Q Q' (t, a) p r) {e : τ → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hef : ∀ u, IsFacePreserving (e u))
    (hfix : ∀ u b, (u, b) ≠ (t, a) → (u, b) ≠ g.partner (t, a) → EqOn (e u) id (faceSet b))
    (u : τ) (c : Bool) (z : stdSimplex ℝ (Fin 4))
    (hz : ∀ b, (u, b) = (t, a) ∨ (u, b) = g.partner (t, a) → z ∉ faceSet b) :
    z ∈ (e u).symm '' Q'.faceSides u c ↔ z ∈ Q.faceSides u c := by
  have hQ : ∀ (R : State g N) w, w ∈ R.faceSides u c → w ∈ simplexBoundary := fun R w hw =>
    (R.faceSides_union u).subset (by cases c; exacts [.inr hw, .inl hw])
  have hmem : z ∈ (e u).symm '' Q'.faceSides u c ↔ e u z ∈ Q'.faceSides u c := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [Homeomorph.apply_symm_apply]
    · exact fun hw => ⟨_, hw, (e u).symm_apply_apply z⟩
  rw [hmem]
  by_cases hb : z ∈ simplexBoundary
  · obtain ⟨b, hb⟩ := hb
    have h1 : (u, b) ≠ (t, a) := fun e' => hz b (.inl e') hb
    have h2 : (u, b) ≠ g.partner (t, a) := fun e' => hz b (.inr e') hb
    have := Set.ext_iff.1 (h.faceSides_inter_faceSet_eq h1 h2 c) z
    rw [hfix u b h1 h2 hb]
    simpa [show z ∈ faceSet b from hb] using this
  · refine iff_of_false (fun hh => hb ?_) fun hh => hb (hQ Q z hh)
    obtain ⟨b, hb'⟩ := hQ Q' _ hh
    exact ⟨b, (hef u z b).1 hb'⟩

/-- A section of the coordinates of a face carries the regions of a state onto its sides there. -/
private theorem faceSides_inter_eq_image {t : τ} {a : Fin 4} {ι : E₂ → stdSimplex ℝ (Fin 4)}
    (hback : ∀ x ∈ faceSet a, ι (faceCoord a x) = x) (R : State g N) (c : Bool) :
    R.faceSides t c ∩ faceSet a = ι '' ⋃ q, (bif c then R else R.dual).discRegion (t, a) q := by
  rw [← image_faceCoord_faceSides R (t, a) c]
  refine Subset.antisymm (fun z hz => ⟨_, mem_image_of_mem _ hz, hback z hz.2⟩) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hback z hz.2]
  exact hz

/-- A section of the coordinates of a face carries a region into the region of the face. -/
private theorem image_subset_faceRegion {t : τ} {a : Fin 4} {ι : E₂ → stdSimplex ℝ (Fin 4)}
    (hback : ∀ x ∈ faceSet a, ι (faceCoord a x) = x) (R : State g N) (q : Point N) {S : Set E₂}
    (hS : S ⊆ R.discRegion (t, a) q) : ι '' S ⊆ R.faceRegion (t, a) q := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hz
  rwa [hback w (R.faceRegion_subset (t, a) q hw)]

/-- What is in the open disc is, in a face, off the edges. -/
private theorem mem_faceSet_open {a : Fin 4} {ι : E₂ → stdSimplex ℝ (Fin 4)}
    (hin : ∀ z ∈ closedBall (0 : E₂) 1, ι z ∈ faceSet a ∧ faceCoord a (ι z) = z) {δ : Set E₂}
    (hδ : δ ⊆ ball 0 1) :
    ∀ z ∈ ι '' δ, (z : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (z : Fin 4 → ℝ) c ≠ 0 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := hin z (ball_subset_closedBall (hδ hz))
  refine ⟨h1, fun c hc h0 => ?_⟩
  have := (norm_faceCoord_eq_one_iff h1).2 ⟨h1, c, hc, h0⟩
  rw [h2] at this
  linarith [mem_ball_zero_iff.1 (hδ hz)]

/-- **The strips of a band and the homeomorphisms onto the state after it.** -/
theorem IsBandAt.exists_geometry {t : τ} {a : Fin 4} {p r : Point N}
    (h : IsBandAt Q Q' (t, a) p r) :
    ∃ (δ G G' H H' : Set (stdSimplex ℝ (Fin 4)))
      (e : τ → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
      (side : τ → Bool → Set (stdSimplex ℝ (Fin 4))) (mid : Bool → Set (stdSimplex ℝ (Fin 4))),
      (∀ x ∈ δ, (x : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0) ∧
      (∀ u, IsFacePreserving (e u)) ∧
      (∀ u b (x : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) b = 0 →
        e (g.partner (u, b)).1 (permPoint (g.vertexMap (u, b)) x) =
          permPoint (g.vertexMap (u, b)) (e u x)) ∧
      (∀ u c, e u '' side u c = Q'.faceSides u c) ∧
      (∀ u, u ≠ t → u ≠ (g.partner (t, a)).1 → side u = Q.faceSides u) ∧
      IsStrip (Q.faceSides t) mid δ G G' H H' ∧
      ((g.partner (t, a)).1 ≠ t → mid = side t ∧
        IsStrip (Q.faceSides (g.partner (t, a)).1) (side (g.partner (t, a)).1)
          (permPoint (g.vertexMap (t, a)) '' δ) (permPoint (g.vertexMap (t, a)) '' G)
          (permPoint (g.vertexMap (t, a)) '' G') (permPoint (g.vertexMap (t, a)) '' H)
          (permPoint (g.vertexMap (t, a)) '' H')) ∧
      ((g.partner (t, a)).1 = t → IsStrip mid (side t)
          (permPoint (g.vertexMap (t, a)) '' δ) (permPoint (g.vertexMap (t, a)) '' G)
          (permPoint (g.vertexMap (t, a)) '' G') (permPoint (g.vertexMap (t, a)) '' H)
          (permPoint (g.vertexMap (t, a)) '' H')) ∧
      G ⊆ Q.faceRegion (t, a) p ∧ G' ⊆ Q.faceRegion (t, a) r ∧
      ∃ x y, Q.dual.rel (t, a) x y ∧ ¬ Q'.dual.rel (t, a) x y ∧
        e t '' H ⊆ Q'.dual.faceRegion (t, a) x ∧ e t '' H' ⊆ Q'.dual.faceRegion (t, a) y := by
  obtain ⟨d, δ, G, G', H, H', x, y, hd, hδ, hstrip, hG, hG', hxy, hxy', hH, hH'⟩ :=
    h.exists_strip_disc
  obtain ⟨ι, ψ, hemb, hback, hin, hψ, hψid, hψι⟩ := exists_faceMap_of_disc a d hd
  set σ := g.vertexMap (t, a)
  set f' := g.partner (t, a)
  obtain ⟨e, hef, hglue, het, hfix⟩ := exists_homeomorphs (g := g) (t := t) hψ hψid
  have hne : f' ≠ (t, a) := g.partner_ne _
  set side : τ → Bool → Set (stdSimplex ℝ (Fin 4)) := fun u c => (e u).symm '' Q'.faceSides u c
  have hside : ∀ u c, e u '' side u c = Q'.faceSides u c := fun u c => by
    rw [← image_comp, (e u).self_comp_symm, image_id]
  have hsideF : ∀ u b c, e u '' (side u c ∩ faceSet b) = Q'.faceSides u c ∩ faceSet b := by
    intro u b c
    rw [← IsFacePreserving.image_inter_faceSet (hef u), hside]
  have hsubB := faceSides_inter_eq_image (g := g) (N := N) (t := t) hback
  have hBd : ∀ (R : State g N) c,
      (⋃ q, (bif c then R else R.dual).discRegion (t, a) q) ⊆ closedBall (0 : E₂) 1 :=
    fun R c => iUnion_subset fun q => discRegion_subset _ _ q
  have hdB : ∀ {S : Set E₂}, S ⊆ closedBall 0 1 → d '' S ⊆ closedBall 0 1 := fun hS =>
    (image_mono hS).trans
      (image_bend_eq_self fun z hz => ball_subset_closedBall (hd z hz)).subset
  have hlift : ∀ {S : Set E₂}, S ⊆ closedBall 0 1 → e t '' (ι '' (d '' S)) = ι '' S := fun hS => by
    rw [image_image, image_image]
    refine image_congr fun z hz => ?_
    rw [het (hin _ (hdB hS (mem_image_of_mem _ hz))).1, hψι z (hS hz)]
  -- the strip in the face
  have hsidet : ∀ c, side t c ∩ faceSet a =
      ι '' (d '' ⋃ q, (bif c then Q' else Q'.dual).discRegion (t, a) q) := fun c => by
    refine (image_eq_image (e t).injective).1 ?_
    rw [hsideF, hlift (hBd Q' c), hsubB]
  have hstrip' : IsStrip (fun c => Q.faceSides t c ∩ faceSet a) (fun c => side t c ∩ faceSet a)
      (ι '' δ) (ι '' G) (ι '' G') (ι '' H) (ι '' H') := by
    rw [funext (hsubB Q), funext hsidet]
    exact hstrip.image hemb (hBd Q) fun c => hdB (hBd Q' c)
  set mid : Bool → Set (stdSimplex ℝ (Fin 4)) := fun c =>
    (Q.faceSides t c \ faceSet a) ∪ (side t c ∩ faceSet a)
  have hmidF : ∀ c, mid c ∩ faceSet a = side t c ∩ faceSet a := fun c => by
    ext z; simp [mid]; tauto
  have hmidO : ∀ c, mid c \ faceSet a = Q.faceSides t c \ faceSet a := fun c => by
    ext z; simp [mid]; tauto
  have hfirst : IsStrip (Q.faceSides t) mid (ι '' δ) (ι '' G) (ι '' G') (ι '' H) (ι '' H') :=
    IsStrip.of_inter (by rwa [funext hmidF]) hmidO
  have hδopen := mem_faceSet_open hin hδ
  have hmemO := fun u c z => h.mem_symm_image_iff hef hfix u c z
  -- the strip in the glued face
  have himg : ∀ (c : Bool), permPoint σ '' (side t c ∩ faceSet a) = side f'.1 c ∩ faceSet f'.2 := by
    intro c
    refine (image_eq_image (e f'.1).injective).1 ?_
    rw [hsideF, ← image_permPoint_faceSides Q' (t, a) c, ← hsideF, image_image, image_image]
    exact image_congr fun z hz => hglue t a z hz.2
  have hsecond : IsStrip (fun c => Q.faceSides f'.1 c ∩ faceSet f'.2)
      (fun c => side f'.1 c ∩ faceSet f'.2) (permPoint σ '' (ι '' δ)) (permPoint σ '' (ι '' G))
      (permPoint σ '' (ι '' G')) (permPoint σ '' (ι '' H)) (permPoint σ '' (ι '' H')) := by
    rw [funext fun c => (image_permPoint_faceSides Q (t, a) c).symm, funext fun c => (himg c).symm]
    exact hstrip'.image (B := univ) ((permPoint σ).isEmbedding.comp IsEmbedding.subtypeVal)
      (fun _ => subset_univ _) fun _ => subset_univ _
  refine ⟨_, _, _, _, _, e, side, mid, hδopen, hef, hglue, hside, fun u h1 h2 => ?_, hfirst,
    fun htt => ⟨?_, hsecond.of_inter fun c => ?_⟩, fun htt => ?_,
    ?_, ?_, x, y, hxy, hxy', ?_, ?_⟩
  · funext c
    ext z
    exact hmemO u c z fun b hb => by
      rcases hb with hb | hb
      exacts [absurd (congrArg Prod.fst hb) h1, absurd (congrArg Prod.fst hb) h2]
  · funext c
    ext z
    by_cases hz : z ∈ faceSet a
    · simp [mid, hz]
    · refine Iff.trans ?_ (hmemO t c z fun b hb => ?_).symm
      · simp [mid, hz]
      · rcases hb with hb | hb
        · rw [(Prod.mk.inj hb).2]; exact hz
        · exact absurd (congrArg Prod.fst hb).symm htt
  · ext z
    simp only [Set.mem_sdiff]
    refine and_congr_left fun hz => hmemO _ c z fun b hb => ?_
    rcases hb with hb | hb
    · exact absurd (congrArg Prod.fst hb) htt
    · rw [show b = f'.2 from congrArg Prod.snd hb]; exact hz
  · have hane : f'.2 ≠ a := fun e' => hne (Prod.ext htt e')
    rw [htt] at hsecond
    exact hstrip'.of_inter_second hsecond (disjoint_left.2 fun z hz => (hδopen z hz).2 f'.2 hane)
      fun c z hza hz => hmemO t c z fun b hb => by
        rcases hb with hb | hb
        · rw [(Prod.mk.inj hb).2]; exact hza
        · rw [show b = f'.2 from congrArg Prod.snd hb]; exact hz
  · exact image_subset_faceRegion hback Q p hG
  · exact image_subset_faceRegion hback Q r hG'
  · refine (image_mono (image_mono hH)).trans ((hlift (discRegion_subset _ _ _)).subset.trans ?_)
    exact image_subset_faceRegion hback Q'.dual x subset_rfl
  · refine (image_mono (image_mono hH')).trans ((hlift (discRegion_subset _ _ _)).subset.trans ?_)
    exact image_subset_faceRegion hback Q'.dual y subset_rfl

end State

end NormalSurfaces
