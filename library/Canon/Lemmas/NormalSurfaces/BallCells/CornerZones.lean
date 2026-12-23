/-
The boundaries of the zones at the corners.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ZoneShrink

/-!
# The zones at the corners, drawn on the boundary

The boundary of the standard ball at a corner is carried onto the part of the other side there by
maps that keep the faces and agree on glued faces: the stretching of the sides is extended over the
faces one pair of glued faces at a time.

## Main results

* `NormalSurfaces.State.HasCornerZones.exists_boundaryMaps`: the maps of the boundaries.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface BallCut

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q : State g N} {t : τ} {a b c : Fin 4}

/-- A map of the standard disc in one face at a corner onto the region there that stretches its
sides onto the gaps and keeps the floor. -/
private def IsZoneFaceMap (Q : State g N) (f : τ × Fin 4) (a : Fin 4)
    (Φ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop :=
  ContinuousOn Φ (cornerBody a ∩ faceSet f.2) ∧
    BijOn Φ (cornerBody a ∩ faceSet f.2) (Q.dual.faceRegion f (Point.corner N a)) ∧
    EqOn Φ (Q.zoneShrink f.1 a) (cornerBody a ∩ faceBoundary f.2) ∧
    ∀ y ∈ cornerBody a ∩ faceSet f.2, Φ y ∈ Q.faceSides f.1 true ↔ y ∈ cornerFloor a

/-- The standard discs at a corner in glued faces are carried onto each other. -/
private theorem permPoint_mem_cornerFace_iff (f : τ × Fin 4) (a : Fin 4)
    (y : stdSimplex ℝ (Fin 4)) :
    permPoint (g.vertexMap f) y ∈ cornerBody (g.vertexMap f a) ∩ faceSet (g.partner f).2 ↔
      y ∈ cornerBody a ∩ faceSet f.2 := by
  rw [← g.vertexMap_self f]
  refine and_congr ?_ (permPoint_mem_faceSet_iff _ _ _)
  show (3 : ℝ) / 4 ≤ (permPoint _ y : Fin 4 → ℝ) _ ↔ _
  rw [permPoint_apply]
  rfl

/-- The map of one face, carried to the glued face, is a map of that face. -/
private theorem IsZoneFaceMap.transport {f : τ × Fin 4}
    {Φ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (h : Q.IsZoneFaceMap f a Φ) :
    Q.IsZoneFaceMap (g.partner f) (g.vertexMap f a)
      (fun y => permPoint (g.vertexMap f) (Φ ((permPoint (g.vertexMap f)).symm y))) := by
  obtain ⟨hc, hb, he, hs⟩ := h
  set p := permPoint (g.vertexMap f)
  have hback : ∀ y ∈ cornerBody (g.vertexMap f a) ∩ faceSet (g.partner f).2,
      p.symm y ∈ cornerBody a ∩ faceSet f.2 := fun y hy =>
    (permPoint_mem_cornerFace_iff f a _).1 ((p.apply_symm_apply y).symm ▸ hy)
  have himage := Q.dual.image_permPoint_faceRegion f (Point.corner N a)
  rw [Point.map_corner] at himage
  refine ⟨?_, ⟨fun y hy => himage.subset (mem_image_of_mem p (hb.mapsTo (hback y hy))),
    fun y hy z hz' e => p.symm.injective (hb.injOn (hback y hy) (hback z hz') (p.injective e)),
    fun w hw => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · exact p.continuous.comp_continuousOn (hc.comp p.symm.continuous.continuousOn hback)
  · obtain ⟨v, hv, rfl⟩ := himage.superset hw
    obtain ⟨z, hz', rfl⟩ := hb.surjOn hv
    exact ⟨p z, (permPoint_mem_cornerFace_iff f a z).2 hz',
      by simp only [p, Homeomorph.symm_apply_apply]⟩
  · obtain ⟨z, rfl⟩ := p.surjective y
    have hz' : z ∈ cornerBody a ∩ faceBoundary f.2 := by
      refine ⟨((permPoint_mem_cornerFace_iff f a z).1 ⟨hy.1, hy.2.1⟩).1, ?_⟩
      rw [← permPoint_mem_faceBoundary_iff (g.vertexMap f), g.vertexMap_self]
      exact hy.2
    show p (Φ (p.symm (p z))) = _
    simp only [Homeomorph.symm_apply_apply]
    rw [he hz']
    exact (permPoint_zoneShrink hz').symm
  · obtain ⟨z, rfl⟩ := p.surjective y
    have hz' := (permPoint_mem_cornerFace_iff f a z).1 hy
    have hface : (Φ z : Fin 4 → ℝ) f.2 = 0 := Q.dual.faceRegion_subset _ _ (hb.mapsTo hz')
    show p (Φ (p.symm (p z))) ∈ _ ↔ p z ∈ _
    simp only [Homeomorph.symm_apply_apply]
    refine Iff.trans ?_ ((hs z hz').trans ?_)
    · have h := Q.image_permPoint_faceSides f true
      refine ⟨fun hm => ?_, fun hm => (h.subset ⟨Φ z, ⟨hm, hface⟩, rfl⟩).1⟩
      obtain ⟨v, hv, e⟩ := h.superset ⟨hm, by
        rw [← g.vertexMap_self f]
        exact (permPoint_mem_faceSet_iff _ _ _).2 hface⟩
      exact p.injective e ▸ hv.1
    · show (z : Fin 4 → ℝ) a = 3 / 4 ↔ (p z : Fin 4 → ℝ) (g.vertexMap f a) = 3 / 4
      rw [permPoint_apply]

/-- A map of one face keeps the faces. -/
private theorem HasCornerZones.faceMap_eq_zero_iff (hz : Q.HasCornerZones)
    (ha : Point.corner N a ∉ Q.pts t) (hca : c ≠ a)
    {Φ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hΦ : Q.IsZoneFaceMap (t, c) a Φ)
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ cornerBody a ∩ faceSet c) (d : Fin 4) :
    (Φ y : Fin 4 → ℝ) d = 0 ↔ (y : Fin 4 → ℝ) d = 0 := by
  obtain ⟨-, hb, he, -⟩ := hΦ
  have hm := hb.mapsTo hy
  have hyc : (y : Fin 4 → ℝ) c = 0 := hy.2
  have hcm : (Φ y : Fin 4 → ℝ) c = 0 := Q.dual.faceRegion_subset _ _ hm
  by_cases hdc : d = c
  · subst hdc
    simp [hyc, hcm]
  constructor
  · intro h0
    obtain ⟨y', hy', e⟩ := (hz.image_zoneShrink ha hca).superset ⟨hm, hcm, d, hdc, h0⟩
    obtain rfl := hb.injOn ⟨hy'.1, hy'.2.1⟩ hy ((he hy').trans e)
    exact (hz.zoneShrink_eq_zero_iff ha hy' d).1 (he hy' ▸ h0)
  · intro h0
    have hy' : y ∈ cornerBody a ∩ faceBoundary c := ⟨hy.1, hy.2, d, hdc, h0⟩
    rw [he hy']
    exact (hz.zoneShrink_eq_zero_iff ha hy' d).2 h0

/-- Maps of the three faces at a corner that agree with one map make it a map of the boundary. -/
private theorem HasCornerZones.boundaryMap_of_faceMaps (hz : Q.HasCornerZones)
    (ha : Point.corner N a ∉ Q.pts t) {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hψ : ∀ c, c ≠ a → ∃ Φ, Q.IsZoneFaceMap (t, c) a Φ ∧ EqOn ψ Φ (cornerBody a ∩ faceSet c)) :
    ContinuousOn ψ (cornerBody a ∩ simplexBoundary) ∧
      BijOn ψ (cornerBody a ∩ simplexBoundary) (Q.dual.boundaryPart t (Point.corner N a)) ∧
      (∀ y ∈ cornerBody a ∩ simplexBoundary, ∀ d,
        (ψ y : Fin 4 → ℝ) d = 0 ↔ (y : Fin 4 → ℝ) d = 0) ∧
      ∀ y ∈ cornerBody a ∩ simplexBoundary, ψ y ∈ Q.faceSides t true ↔ y ∈ cornerFloor a := by
  choose Φ hΦ heq using hψ
  set D : Fin 4 → Set (stdSimplex ℝ (Fin 4)) := fun c => cornerBody a ∩ faceSet c
  have hne : ∀ {c y}, y ∈ D c → c ≠ a := fun hy => ne_of_mem_cornerBody_faceSet hy.1 hy.2
  have hzero : ∀ {c y}, y ∈ D c → ∀ d,
      (ψ y : Fin 4 → ℝ) d = 0 ↔ (y : Fin 4 → ℝ) d = 0 := fun hy d => by
    rw [heq _ (hne hy) hy]
    exact hz.faceMap_eq_zero_iff ha (hne hy) (hΦ _ _) hy d
  have hD : ∀ {y}, y ∈ cornerBody a ∩ simplexBoundary → ∃ c, y ∈ D c :=
    fun ⟨hy, c, hc⟩ => ⟨c, hy, hc⟩
  have hsplit : cornerBody a ∩ simplexBoundary = ⋃ c, D c := by
    ext y
    simp only [mem_inter_iff, mem_iUnion, D]
    exact ⟨fun ⟨h, c, hc⟩ => ⟨c, h, hc⟩, fun ⟨c, h, hc⟩ => ⟨h, c, hc⟩⟩
  refine ⟨?_, ⟨?_, ?_, ?_⟩, fun y hy => (hD hy).elim fun c hc => hzero hc, fun y hy => ?_⟩
  · rw [hsplit]
    refine (locallyFinite_of_finite D).continuousOn_iUnion (fun c => ?_) fun c => ?_
    · exact (isClosed_le continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
        (isClosed_eq ((continuous_apply c).comp continuous_subtype_val) continuous_const)
    by_cases hc : c = a
    · exact fun y hy => absurd hc (hne hy)
    · exact (hΦ c hc).1.congr (heq c hc)
  · intro y hy
    obtain ⟨c, hc⟩ := hD hy
    rw [heq c (hne hc) hc, hz.boundaryPart_corner ha]
    exact mem_biUnion (hne hc) ((hΦ c _).2.1.mapsTo hc)
  · intro y hy z hz' e
    obtain ⟨c, hyc⟩ := hD hy
    obtain ⟨d, hzd⟩ := hD hz'
    have hzc : z ∈ D c := ⟨hz'.1, (hzero hzd c).1 (e ▸ (hzero hyc c).2 hyc.2)⟩
    rw [heq c (hne hyc) hyc, heq c (hne hyc) hzc] at e
    exact (hΦ c _).2.1.injOn hyc hzc e
  · intro w hw
    rw [hz.boundaryPart_corner ha] at hw
    obtain ⟨c, hc, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨y, hy, rfl⟩ := (hΦ c hc).2.1.surjOn hw
    exact ⟨y, ⟨hy.1, c, hy.2⟩, heq c hc hy⟩
  · obtain ⟨c, hc⟩ := hD hy
    rw [heq c (hne hc) hc]
    exact (hΦ c _).2.2.2 y hc

/-- **Maps of the boundaries of the standard balls onto the parts at the corners**, keeping the
faces and agreeing on glued faces. -/
theorem HasCornerZones.exists_boundaryMaps (hz : Q.HasCornerZones) :
    ∃ ψ : τ → Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ∀ t a, Point.corner N a ∉ Q.pts t →
        ContinuousOn (ψ t a) (cornerBody a ∩ simplexBoundary) ∧
        BijOn (ψ t a) (cornerBody a ∩ simplexBoundary)
          (Q.dual.boundaryPart t (Point.corner N a)) ∧
        (∀ y ∈ cornerBody a ∩ simplexBoundary, ∀ d,
          (ψ t a y : Fin 4 → ℝ) d = 0 ↔ (y : Fin 4 → ℝ) d = 0) ∧
        (∀ y ∈ cornerBody a ∩ simplexBoundary, ψ t a y ∈ Q.faceSides t true ↔ y ∈ cornerFloor a) ∧
        ∀ c, c ≠ a → ∀ y ∈ cornerBody a ∩ faceSet c,
          ψ (g.partner (t, c)).1 (g.vertexMap (t, c) a) (permPoint (g.vertexMap (t, c)) y) =
            permPoint (g.vertexMap (t, c)) (ψ t a y) := by
  classical
  let F := {x : (τ × Fin 4) × Fin 4 // x.2 ≠ x.1.2 ∧ Point.corner N x.2 ∉ Q.pts x.1.1}
  let next : F → F := fun x => ⟨(g.partner x.1.1, g.vertexMap x.1.1 x.1.2), by
    rw [← g.vertexMap_self x.1.1]
    exact (g.vertexMap x.1.1).injective.ne x.2.1, corner_notMem_map x.2.1 x.2.2⟩
  let dom : F → Set (stdSimplex ℝ (Fin 4)) := fun x => cornerBody x.1.2 ∩ faceSet x.1.1.2
  obtain ⟨Φ, hΦ⟩ := exists_paired next
    (fun x => Subtype.ext (Prod.ext (g.partner_partner _) (by
      show g.vertexMap (g.partner x.1.1) (g.vertexMap x.1.1 x.1.2) = x.1.2
      rw [g.vertexMap_partner]
      simp)))
    (fun x e => g.partner_ne x.1.1 (congrArg (fun z : F => z.1.1) e))
    (P := fun x Φ => Q.IsZoneFaceMap x.1.1 x.1.2 Φ)
    (C := fun x Φ Φ' => ∀ y ∈ dom x,
      Φ' (permPoint (g.vertexMap x.1.1) y) = permPoint (g.vertexMap x.1.1) (Φ y))
    (fun x => hz.exists_zoneFaceMap x.2.2 x.2.1.symm)
    (fun x Φ h => ⟨_, h.transport, fun y _ => by simp only [Homeomorph.symm_apply_apply]⟩)
    (fun x Φ Φ' h y hy => by
      obtain ⟨z, rfl⟩ := (permPoint (g.vertexMap x.1.1)).surjective y
      show Φ (permPoint (g.vertexMap (g.partner x.1.1)) _) =
        permPoint (g.vertexMap (g.partner x.1.1)) (Φ' _)
      simp only [g.vertexMap_partner, permPoint_inv, Homeomorph.symm_apply_apply]
      rw [h z ((permPoint_mem_cornerFace_iff _ _ _).1 hy), Homeomorph.symm_apply_apply])
  let ψ : τ → Fin 4 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun t a y =>
    if h : ∃ c, y ∈ faceSet c ∧ a ≠ c ∧ Point.corner N a ∉ Q.pts t then
      Φ ⟨((t, h.choose), a), h.choose_spec.2⟩ y
    else y
  have hψ : ∀ (x : F) y, y ∈ dom x → ψ x.1.1.1 x.1.2 y = Φ x y := by
    rintro ⟨⟨⟨t, c⟩, a⟩, hac, ha⟩ y hy
    have h : ∃ c, y ∈ faceSet c ∧ a ≠ c ∧ Point.corner N a ∉ Q.pts t := ⟨c, hy.2, hac, ha⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    by_cases hcc : h.choose = c
    · have e : (⟨((t, h.choose), a), h.choose_spec.2⟩ : F) = ⟨((t, c), a), hac, ha⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl hcc) rfl)
      rw [e]
    · rw [(hΦ ⟨((t, h.choose), a), h.choose_spec.2⟩).1.2.2.1
          ⟨hy.1, h.choose_spec.1, c, Ne.symm hcc, hy.2⟩,
        (hΦ ⟨((t, c), a), hac, ha⟩).1.2.2.1 ⟨hy.1, hy.2, _, hcc, h.choose_spec.1⟩]
  refine ⟨ψ, fun t a ha => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz.boundaryMap_of_faceMaps ha (ψ := ψ t a) fun c hc =>
    ⟨_, (hΦ ⟨((t, c), a), hc.symm, ha⟩).1, fun y hy => hψ ⟨((t, c), a), hc.symm, ha⟩ y hy⟩
  refine ⟨h₁, h₂, h₃, h₄, fun c hc y hy => ?_⟩
  let x : F := ⟨((t, c), a), hc.symm, ha⟩
  rw [hψ x y hy]
  exact (hψ (next x) _ ((permPoint_mem_cornerFace_iff x.1.1 x.1.2 y).2 hy)).trans ((hΦ x).2 y hy)

end State

end NormalSurfaces
