import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Map
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Circle
import Canon.Other.Proofs.Lemmas.Manifold.SquareAlexander

/-!
# Homeomorphisms that keep every face and side are isotopic to the identity

A homeomorphism of a triangulated surface which lifts to every face, each side going to itself, is
isotopic to the identity relative to the marked points: along each edge the parameter is moved
linearly, and the isotopy extends over the faces by the Alexander trick.

## Main results

* `Canon.exists_isotopy_stdTriangle`: an isotopy on the boundary of the triangle extends.
* `Canon.IdealTriangulation.isIsotopicToId_of_faceLifts`.
* `Canon.IdealTriangulation.isIsotopicToId_of_image_edge`: on a connected surface with boundary an
  isomorphism that is isotopic to one keeping every edge is isotopic to the identity.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold unitInterval

namespace Canon

/-- The boundary of the standard triangle is met once by the half-open sides. -/
lemma existsUnique_sidePath {z : EuclideanPlane} (hz : z ∈ stdTriangle \ stdTriangleInterior) :
    ∃! p : Fin 3 × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ sidePath p.1 p.2 = z := by
  obtain ⟨k, s, hs, rfl⟩ : ∃ k, ∃ s ∈ Ico (0 : ℝ) 1, sidePath k s = z := by
    rcases mem_stdTriangle_cases hz.1 with h | ⟨k, hk⟩ | ⟨k, rfl⟩
    · exact absurd h hz.2
    · obtain ⟨s, hs, rfl⟩ := (sidePath_image k).superset hk
      exact ⟨k, s, Ioo_subset_Ico_self hs, rfl⟩
    · exact ⟨k, 0, left_mem_Ico.2 one_pos, by simp [sidePath]⟩
  refine ⟨(k, s), ⟨hs, rfl⟩, ?_⟩
  rintro ⟨l, u⟩ ⟨hu, e⟩
  have h : ∀ j, (if j = l then 1 - u else if j = l + 1 then u else 0) =
      (if j = k then 1 - s else if j = k + 1 then s else 0) := fun j => by
    rw [← stdTriangleCoord_sidePath, ← stdTriangleCoord_sidePath]
    exact congrArg _ e
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hs0, hs1⟩ := hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases l <;> fin_cases k <;>
    simp [Fin.add_def, Fin.ext_iff] at h0 h1 h2 ⊢ <;> linarith

/-- A homeomorphism of the closed disc with the standard triangle, circle to boundary. -/
lemma exists_homeomorph_smoothDisc_stdTriangle : ∃ e : SmoothDisc ≃ₜ stdTriangle,
    ∀ z, (e z : EuclideanPlane) ∈ stdTriangle \ stdTriangleInterior ↔ ‖z.val‖ = 1 := by
  obtain ⟨H, -, hcl, hsph⟩ := exists_homeomorph_complexTriangle
  have hd : planeToComplex.toHomeomorph '' stdTriangle = complexTriangle := rfl
  let e₁ : closedBall (0 : ℂ) 1 ≃ₜ stdTriangle :=
    ((H.image (closedBall 0 1)).trans (Homeomorph.setCongr (hcl.trans hd.symm))).trans
      (planeToComplex.toHomeomorph.image stdTriangle).symm
  refine ⟨SmoothDisc.toClosedBall.trans e₁, fun z => ?_⟩
  have he : planeToComplex (SmoothDisc.toClosedBall.trans e₁ z : stdTriangle) =
      H (SmoothDisc.toClosedBall z : ℂ) :=
    congrArg Subtype.val ((planeToComplex.toHomeomorph.image stdTriangle).apply_symm_apply _)
  rw [← planeToComplex.injective.mem_set_image, image_sdiff planeToComplex.injective, he,
    show planeToComplex '' stdTriangle = complexTriangle from rfl,
    show planeToComplex '' stdTriangleInterior = complexTriangleInterior from rfl, ← hsph,
    H.injective.mem_set_image, mem_sphere_zero_iff_norm]
  exact Eq.congr_left (LinearIsometryEquiv.norm_map _ _)

/-- An isotopy on the boundary of the triangle from the identity to the restriction of a
homeomorphism of the triangle extends to one of the triangle from the identity to the
homeomorphism. -/
theorem exists_isotopy_stdTriangle {ψ : EuclideanPlane → EuclideanPlane}
    (hψc : ContinuousOn ψ stdTriangle) (hψ : BijOn ψ stdTriangle stdTriangle)
    (β : I → EuclideanPlane → EuclideanPlane)
    (hβc : ContinuousOn (fun p : I × EuclideanPlane => β p.1 p.2)
      (univ ×ˢ (stdTriangle \ stdTriangleInterior)))
    (hβ : ∀ t, BijOn (β t) (stdTriangle \ stdTriangleInterior) (stdTriangle \ stdTriangleInterior))
    (h0 : ∀ z ∈ stdTriangle \ stdTriangleInterior, β 0 z = z)
    (h1 : ∀ z ∈ stdTriangle \ stdTriangleInterior, β 1 z = ψ z) :
    ∃ Φ : I → EuclideanPlane → EuclideanPlane,
      ContinuousOn (fun p : I × EuclideanPlane => Φ p.1 p.2) (univ ×ˢ stdTriangle) ∧
      (∀ t, BijOn (Φ t) stdTriangle stdTriangle) ∧ (∀ z ∈ stdTriangle, Φ 0 z = z) ∧
      (∀ z ∈ stdTriangle, Φ 1 z = ψ z) ∧
      ∀ t, ∀ z ∈ stdTriangle \ stdTriangleInterior, Φ t z = β t z := by
  classical
  obtain ⟨e, he⟩ := exists_homeomorph_smoothDisc_stdTriangle
  let β' : I → SmoothDisc → SmoothDisc := fun t z =>
    if h : β t (e z) ∈ stdTriangle then e.symm ⟨β t (e z), h⟩ else z
  have hval : ∀ t z, ‖z.val‖ = 1 → (e (β' t z) : EuclideanPlane) = β t (e z) := fun t z hz => by
    have h := ((hβ t).mapsTo ((he z).2 hz)).1
    simp only [β', dif_pos h, e.apply_symm_apply]
  have hβ'c : ContinuousOn (fun p : I × SmoothDisc => β' p.1 p.2) {p | ‖p.2.val‖ = 1} := by
    rw [continuousOn_iff_continuous_domRestrict, ← e.comp_continuous_iff,
      IsInducing.subtypeVal.continuous_iff]
    refine (hβc.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (e.continuous.comp
        (continuous_snd.comp continuous_subtype_val))))
      fun p => ⟨trivial, (he p.1.2).2 p.2⟩).congr fun p => ?_
    exact (hval p.1.1 p.1.2 p.2).symm
  have hβ' : ∀ t, BijOn (β' t) {z | ‖z.val‖ = 1} {z | ‖z.val‖ = 1} := fun t => by
    refine ⟨fun z hz => (he _).1 (hval t z hz ▸ (hβ t).mapsTo ((he z).2 hz)),
      fun z hz w hw h => e.injective (Subtype.ext ((hβ t).injOn ((he z).2 hz) ((he w).2 hw)
        (by rw [← hval t z hz, ← hval t w hw, h]))), fun w hw => ?_⟩
    obtain ⟨x, hx, hxw⟩ := (hβ t).surjOn ((he w).2 hw)
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx.1⟩
    have hz1 : ‖z.val‖ = 1 := (he z).1 (by rw [hz]; exact hx)
    exact ⟨z, hz1, e.injective (Subtype.ext ((hval t z hz1).trans (by rw [hz]; exact hxw)))⟩
  have hψ'b : Bijective fun z => e.symm ⟨ψ (e z), hψ.mapsTo (e z).2⟩ := by
    refine ⟨fun z w h => e.injective (Subtype.ext (hψ.injOn (e z).2 (e w).2
      (congrArg Subtype.val (e.symm.injective h)))), fun w => ?_⟩
    obtain ⟨x, hx, hxw⟩ := hψ.surjOn (e w).2
    exact ⟨e.symm ⟨x, hx⟩, e.symm_apply_eq.2 (Subtype.ext (by simpa using hxw))⟩
  let ψ' : SmoothDisc ≃ₜ SmoothDisc := (show Continuous (Equiv.ofBijective _ hψ'b) from
    e.symm.continuous.comp ((hψc.comp_continuous (continuous_subtype_val.comp e.continuous)
      fun z => (e z).2).subtype_mk _)).homeoOfEquivCompactToT2
  have hψ' : ∀ z, (e (ψ' z) : EuclideanPlane) = ψ (e z) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨ψ (e z), hψ.mapsTo (e z).2⟩)
  obtain ⟨Φ, hΦc, hΦb, hΦ0, hΦ1, hΦβ⟩ := SmoothDisc.exists_isotopy_of_circle hβ'c hβ'
    (fun z hz => e.injective (Subtype.ext ((hval 0 z hz).trans (h0 _ ((he z).2 hz)))))
    (ψ := ψ') fun z hz => e.injective (Subtype.ext
      ((hval 1 z hz).trans ((h1 _ ((he z).2 hz)).trans (hψ' z).symm)))
  let Ψ : I → EuclideanPlane → EuclideanPlane := fun t x =>
    if h : x ∈ stdTriangle then (e (Φ t (e.symm ⟨x, h⟩)) : EuclideanPlane) else x
  have hΨ : ∀ t z, Ψ t (e z) = e (Φ t z) := fun t z => by
    simp only [Ψ, dif_pos (e z).2, Subtype.coe_eta, e.symm_apply_apply]
  have hmem : ∀ x ∈ stdTriangle, ∃ z, (e z : EuclideanPlane) = x := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by rw [e.apply_symm_apply]⟩
  refine ⟨Ψ, ?_, fun t => ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun t x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (e.continuous.comp (hΦc.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (e.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)))))).congr
      fun p => ?_
    exact (dif_pos (c := p.1.2 ∈ stdTriangle)
      (t := fun h => (e (Φ p.1.1 (e.symm ⟨p.1.2, h⟩)) : EuclideanPlane))
      (e := fun _ => p.1.2) p.2.2).symm
  · obtain ⟨z, rfl⟩ := hmem x hx
    rw [hΨ]
    exact (e _).2
  · obtain ⟨z, rfl⟩ := hmem x hx
    obtain ⟨w, rfl⟩ := hmem y hy
    rw [hΨ, hΨ] at h
    rw [(hΦb t).1 (e.injective (Subtype.ext h))]
  · obtain ⟨w, rfl⟩ := hmem y hy
    obtain ⟨z, rfl⟩ := (hΦb t).2 w
    exact ⟨e z, (e z).2, hΨ t z⟩
  · obtain ⟨z, rfl⟩ := hmem x hx
    rw [hΨ, hΦ0]
  · obtain ⟨z, rfl⟩ := hmem x hx
    rw [hΨ, hΦ1, hψ']
  · obtain ⟨z, rfl⟩ := hmem x hx.1
    rw [hΨ, hΦβ t z ((he z).1 hx), hval t z ((he z).1 hx)]

namespace IdealTriangulation

private lemma add_one_ne (k : Fin 3) : k + 1 ≠ k := by revert k; decide

variable {S : MarkedSurface} {T : IdealTriangulation S} {g : Fin T.numFaces} {k : Fin 3}
  {ψ : EuclideanPlane → EuclideanPlane}

/-- A map of the triangle that keeps two neighbouring sides fixes their common corner. -/
lemma apply_vertex_of_mapsTo_sides (hc : ContinuousOn ψ stdTriangle)
    (hs : ∀ k, MapsTo ψ (stdTriangleSide k) (stdTriangleSide k)) (k : Fin 3) :
    ψ (stdTriangleVertex k) = stdTriangleVertex k := by
  have hseg : ∀ k, MapsTo ψ (sidePath k '' Icc 0 1) (sidePath k '' Icc 0 1) := fun k => by
    have hcl : closure (stdTriangleSide k) = sidePath k '' Icc 0 1 := by
      rw [← sidePath_image, ← closure_Ioo zero_ne_one,
        image_closure_of_isCompact (by rw [closure_Ioo zero_ne_one]; exact isCompact_Icc)
          (continuous_sidePath k).continuousOn]
    have := (hs k).closure_of_continuousOn (hc.mono (by
      rw [hcl]
      rintro _ ⟨s, hs', rfl⟩
      exact sidePath_mem_stdTriangle k hs'))
    rwa [hcl] at this
  obtain ⟨u, -, hue⟩ := hseg k (x := stdTriangleVertex k)
    ⟨0, left_mem_Icc.2 zero_le_one, by simp [sidePath]⟩
  obtain ⟨v, -, hve⟩ := hseg (k + 2) (x := stdTriangleVertex k) ⟨1, right_mem_Icc.2 zero_le_one,
    by simp [sidePath, (show ∀ k : Fin 3, k + 2 + 1 = k by decide) k]⟩
  have h : stdTriangleCoord (k + 1) (sidePath k u) =
      stdTriangleCoord (k + 1) (sidePath (k + 2) v) := by rw [hue, hve]
  rw [stdTriangleCoord_sidePath, stdTriangleCoord_sidePath] at h
  fin_cases k <;> simp [Fin.add_def, Fin.ext_iff] at h <;> subst h <;> rw [← hue] <;>
    simp [sidePath]

/-- The motion of a side that is linear in the parameter of its edge. -/
theorem exists_sideMotion (T : IdealTriangulation S) (g : Fin T.numFaces) (k : Fin 3)
    (hc : ContinuousOn ψ stdTriangle) (hi : InjOn ψ stdTriangle)
    (hs : ∀ k, MapsTo ψ (stdTriangleSide k) (stdTriangleSide k)) :
    ∃ b : I → ℝ → ℝ, ContinuousOn (fun p : I × ℝ => b p.1 p.2) (univ ×ˢ Icc 0 1) ∧
      (∀ t, b t 0 = 0 ∧ b t 1 = 1 ∧ BijOn (b t) (Ico 0 1) (Ico 0 1) ∧
        BijOn (b t) (Ioo 0 1) (Ioo 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, b 0 s = s ∧ ψ (sidePath k s) = sidePath k (b 1 s)) ∧
      ∀ t : I, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        T.edge (T.side g k) u = T.face g (sidePath k s) →
        T.edge (T.side g k) v = T.face g (ψ (sidePath k s)) →
        T.edge (T.side g k) ((1 - t) * u + t * v) = T.face g (sidePath k (b t s)) := by
  obtain ⟨P, hPc, hPm, hPe, hPs, hPd⟩ := T.exists_side_parameter_monotone g k
  have hv : ∀ n, ψ (stdTriangleVertex n) = stdTriangleVertex n := apply_vertex_of_mapsTo_sides hc hs
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1, sidePath k τ = ψ (sidePath k s) := by
    intro s hs'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [sidePath, hv]⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [sidePath, hv]⟩
    · obtain ⟨τ, hτ, e⟩ := (sidePath_image k).superset
        (hs k ((sidePath_image k).subset ⟨s, h, rfl⟩))
      exact ⟨τ, Ioo_subset_Icc_self hτ, e⟩
  choose! τ hτm hτe using hmap
  have hτc : ContinuousOn τ (Icc 0 1) := by
    refine ((continuous_stdTriangleCoord (k + 1)).comp_continuousOn (hc.comp
      (continuous_sidePath k).continuousOn fun s hs' => sidePath_mem_stdTriangle k hs')).congr ?_
    intro s hs'
    show τ s = stdTriangleCoord (k + 1) (ψ (sidePath k s))
    rw [← hτe s hs', stdTriangleCoord_sidePath, if_neg (add_one_ne k), if_pos rfl]
  have hτ0 : τ 0 = 0 := sidePath_injective k ((hτe 0 (left_mem_Icc.2 zero_le_one)).trans
    (by simp [sidePath, hv]))
  have hτ1 : τ 1 = 1 := sidePath_injective k ((hτe 1 (right_mem_Icc.2 zero_le_one)).trans
    (by simp [sidePath, hv]))
  have hτi : InjOn τ (Icc 0 1) := fun a ha b hb h => sidePath_injective k
    (hi (sidePath_mem_stdTriangle k ha) (sidePath_mem_stdTriangle k hb)
      (by rw [← hτe a ha, ← hτe b hb, h]))
  have hτs : StrictMonoOn τ (Icc 0 1) :=
    hτc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hτ0, hτ1]; exact zero_le_one) hτi
  have hPI : MapsTo P (Icc 0 1) (Icc 0 1) := fun s hs' => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | h
    · rcases hPd with ⟨-, h0, -⟩ | ⟨-, h0, -⟩ <;> simp [h0]
    · rcases hPd with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ <;> simp [h1]
    · exact Ioo_subset_Icc_self (hPm h)
  have hPi : InjOn P (Icc 0 1) := by
    intro a ha c hc' h
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ha with rfl | rfl | ha' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc' with rfl | rfl | hc'' <;>
      rcases hPd with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩ <;>
      (try simp only [h0, h1] at h) <;>
      first
        | rfl
        | linarith
        | linarith [(hPm ha').1, (hPm ha').2]
        | linarith [(hPm hc'').1, (hPm hc'').2]
        | exact hm.injOn ha' hc'' h
  have hPsurj : SurjOn P (Icc 0 1) (Icc 0 1) := fun w hw => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hw with rfl | rfl | h
    · rcases hPd with ⟨-, h0, -⟩ | ⟨-, -, h1⟩
      exacts [⟨0, left_mem_Icc.2 zero_le_one, h0⟩, ⟨1, right_mem_Icc.2 zero_le_one, h1⟩]
    · rcases hPd with ⟨-, -, h1⟩ | ⟨-, h0, -⟩
      exacts [⟨1, right_mem_Icc.2 zero_le_one, h1⟩, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩]
    · exact image_mono Ioo_subset_Icc_self (hPs h)
  let Q : ℝ → ℝ := invFunOn P (Icc 0 1)
  have hQ : ∀ w ∈ Icc (0 : ℝ) 1, Q w ∈ Icc (0 : ℝ) 1 ∧ P (Q w) = w := fun w hw =>
    ⟨invFunOn_mem (hPsurj hw), invFunOn_eq (hPsurj hw)⟩
  have hQc : ContinuousOn Q (Icc 0 1) :=
    (continuousOn_invFunOn isCompact_Icc hPc hPi).mono hPsurj
  let M : I → ℝ → ℝ := fun t s => (1 - (t : ℝ)) * P s + t * P (τ s)
  have hM : ∀ (t : I), ∀ s ∈ Icc (0 : ℝ) 1, M t s ∈ Icc (0 : ℝ) 1 := fun t s hs' =>
    convex_Icc (0 : ℝ) 1 (hPI hs') (hPI (hτm s hs')) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  let b : I → ℝ → ℝ := fun t s => Q (M t s)
  have hbP : ∀ (t : I), ∀ s ∈ Icc (0 : ℝ) 1, b t s ∈ Icc (0 : ℝ) 1 ∧ P (b t s) = M t s :=
    fun t s hs' => hQ _ (hM t s hs')
  have hb0 : ∀ t, b t 0 = 0 := fun t => hPi (hbP t 0 (left_mem_Icc.2 zero_le_one)).1
    (left_mem_Icc.2 zero_le_one) (by
      rw [(hbP t 0 (left_mem_Icc.2 zero_le_one)).2];
      simp [M, hτ0]; ring)
  have hb1 : ∀ t, b t 1 = 1 := fun t => hPi (hbP t 1 (right_mem_Icc.2 zero_le_one)).1
    (right_mem_Icc.2 zero_le_one) (by
      rw [(hbP t 1 (right_mem_Icc.2 zero_le_one)).2];
      simp [M, hτ1]; ring)
  have hbi : ∀ t : I, InjOn (b t) (Icc 0 1) := fun t a ha c hc' h => by
    have hMac : M t a = M t c := by rw [← (hbP t a ha).2, ← (hbP t c hc').2, h]
    by_contra hne
    wlog hlt : a < c generalizing a c
    · exact this c hc' a ha h.symm hMac.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hτlt := hτs ha hc' hlt
    have key : (P a < P c ∧ P (τ a) < P (τ c)) ∨ (P c < P a ∧ P (τ c) < P (τ a)) := by
      rcases hPd with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩
      · have hmono : StrictMonoOn P (Icc 0 1) :=
          hPc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one) hPi
        exact .inl ⟨hmono ha hc' hlt, hmono (hτm a ha) (hτm c hc') hτlt⟩
      · have hanti : StrictAntiOn P (Icc 0 1) :=
          hPc.strictAntiOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one) hPi
        exact .inr ⟨hanti ha hc' hlt, hanti (hτm a ha) (hτm c hc') hτlt⟩
    simp only [M] at hMac
    have ht := t.2
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases ht.1.eq_or_lt with h' | h'
    · rw [← h'] at hMac; linarith
    · nlinarith [mul_pos h' (sub_pos.2 k2), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 k1).le]
    · rw [← h'] at hMac; linarith
    · nlinarith [mul_pos h' (sub_pos.2 k2), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 k1).le]
  have hbc : ContinuousOn (fun p : I × ℝ => b p.1 p.2) (univ ×ˢ Icc 0 1) := by
    refine hQc.comp ?_ fun p hp => hM p.1 p.2 hp.2
    exact ((continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn).mul
      (hPc.comp continuousOn_snd fun p hp => hp.2)).add
      ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
        (hPc.comp (hτc.comp continuousOn_snd fun p hp => hp.2) fun p hp => hτm _ hp.2))
  have hbt : ∀ t, ContinuousOn (b t) (Icc 0 1) := fun t =>
    hbc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs' => ⟨trivial, hs'⟩
  have hbs : ∀ t, StrictMonoOn (b t) (Icc 0 1) := fun t =>
    (hbt t).strictMonoOn_of_injOn_Icc zero_le_one (by rw [hb0, hb1]; exact zero_le_one) (hbi t)
  refine ⟨b, hbc, fun t => ⟨hb0 t, hb1 t, ?_, ?_⟩, fun s hs' => ⟨?_, ?_⟩,
    fun t s hs' u hu v hv' eu ev => ?_⟩
  · refine ⟨fun s hs' => ⟨(hbP t s (Ico_subset_Icc_self hs')).1.1, ?_⟩,
      (hbi t).mono Ico_subset_Icc_self, ?_⟩
    · exact hb1 t ▸ hbs t (Ico_subset_Icc_self hs') (right_mem_Icc.2 zero_le_one) hs'.2
    · have := intermediate_value_Ico zero_le_one (hbt t)
      rwa [hb0, hb1] at this
  · refine ⟨fun s hs' => ⟨?_, ?_⟩, (hbi t).mono Ioo_subset_Icc_self, ?_⟩
    · exact hb0 t ▸ hbs t (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs') hs'.1
    · exact hb1 t ▸ hbs t (Ioo_subset_Icc_self hs') (right_mem_Icc.2 zero_le_one) hs'.2
    · have := intermediate_value_Ioo zero_le_one (hbt t)
      rwa [hb0, hb1] at this
  · refine hPi (hbP 0 s hs').1 hs' ?_
    rw [(hbP 0 s hs').2]
    simp [M]
  · rw [← hτe s hs']
    refine congrArg (sidePath k) (hPi (hτm s hs') (hbP 1 s hs').1 ?_)
    rw [(hbP 1 s hs').2]
    simp [M]
  · have hs'' := Ioo_subset_Icc_self hs'
    have hτ' : τ s ∈ Ioo (0 : ℝ) 1 :=
      ⟨hτ0 ▸ hτs (left_mem_Icc.2 zero_le_one) hs'' hs'.1,
        hτ1 ▸ hτs hs'' (right_mem_Icc.2 zero_le_one) hs'.2⟩
    obtain rfl : u = P s := (T.edge _).injOn hu (hPm hs') (eu.trans (hPe s hs'').symm)
    obtain rfl : v = P (τ s) := (T.edge _).injOn hv' (hPm hτ')
      (ev.trans (by rw [hPe _ (hτm s hs''), hτe s hs'']))
    rw [← hPe _ (hbP t s hs'').1, (hbP t s hs'').2]

/-- The motion of a face: linear in the parameter of the edge along each side, and extended over
the triangle by the Alexander trick. -/
theorem exists_faceMotion (T : IdealTriangulation S) (g : Fin T.numFaces)
    (hc : ContinuousOn ψ stdTriangle) (hb : BijOn ψ stdTriangle stdTriangle)
    (hs : ∀ k, MapsTo ψ (stdTriangleSide k) (stdTriangleSide k)) :
    ∃ Φ : I → EuclideanPlane → EuclideanPlane,
      ContinuousOn (fun p : I × EuclideanPlane => Φ p.1 p.2) (univ ×ˢ stdTriangle) ∧
      (∀ t, BijOn (Φ t) stdTriangle stdTriangle) ∧ (∀ z ∈ stdTriangle, Φ 0 z = z) ∧
      (∀ z ∈ stdTriangle, Φ 1 z = ψ z) ∧ (∀ t n, Φ t (stdTriangleVertex n) = stdTriangleVertex n) ∧
      (∀ t k, BijOn (Φ t) (stdTriangleSide k) (stdTriangleSide k)) ∧
      ∀ (t : I) k, ∀ z ∈ stdTriangleSide k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        T.edge (T.side g k) u = T.face g z → T.edge (T.side g k) v = T.face g (ψ z) →
        T.face g (Φ t z) = T.edge (T.side g k) ((1 - t) * u + t * v) := by
  classical
  choose b hbc hb' hbψ hbe using fun k => T.exists_sideMotion g k hc hb.injOn hs
  let B := stdTriangle \ stdTriangleInterior
  let β : I → EuclideanPlane → EuclideanPlane := fun t z =>
    if stdTriangleCoord 2 z = 0 then sidePath 0 (b 0 t (stdTriangleCoord 1 z))
    else if stdTriangleCoord 0 z = 0 then sidePath 1 (b 1 t (stdTriangleCoord 2 z))
    else sidePath 2 (b 2 t (stdTriangleCoord 0 z))
  have hβk : ∀ t k, ∀ s ∈ Icc (0 : ℝ) 1, β t (sidePath k s) = sidePath k (b k t s) := by
    intro t k s hs'
    obtain ⟨h0, h1, -, -⟩ := hb' k t
    simp only [β, stdTriangleCoord_sidePath]
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl | rfl | rfl
    · simp [Fin.ext_iff]
    · rcases eq_or_ne s 0 with rfl | hs0
      · simp [Fin.ext_iff, h0, (hb' 0 t).2.1, sidePath]
      · simp [Fin.ext_iff, hs0]
    · rcases eq_or_ne s 0 with rfl | hs0
      · simp [Fin.ext_iff, h0, (hb' 1 t).2.1, sidePath]
      · rcases eq_or_ne s 1 with rfl | hs1
        · simp [Fin.ext_iff, h1, (hb' 0 t).1, sidePath]
        · simp [Fin.ext_iff, hs0, sub_eq_zero, Ne.symm hs1]
  have hrep : ∀ z ∈ B, ∃ k, ∃ s ∈ Ico (0 : ℝ) 1, sidePath k s = z := fun z hz => by
    obtain ⟨⟨k, s⟩, ⟨hks, e⟩, -⟩ := existsUnique_sidePath hz
    exact ⟨k, s, hks, e⟩
  have hBmem : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, sidePath k s ∈ B := fun k s hs' => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | h'
    · simpa [B, sidePath] using stdTriangleVertex_mem_boundary k
    · simpa [B, sidePath] using stdTriangleVertex_mem_boundary (k + 1)
    · exact stdTriangleSide_subset_boundary k ((sidePath_image k).subset ⟨s, h', rfl⟩)
  have hbI : ∀ k t, ∀ s ∈ Icc (0 : ℝ) 1, b k t s ∈ Icc (0 : ℝ) 1 := fun k t s hs' => by
    rcases hs'.2.lt_or_eq with h' | rfl
    · exact Ico_subset_Icc_self ((hb' k t).2.2.1.mapsTo ⟨hs'.1, h'⟩)
    · simp [(hb' k t).2.1]
  have hβc : ContinuousOn (fun p : I × EuclideanPlane => β p.1 p.2) (univ ×ˢ B) := by
    have hcov : B = ⋃ k, sidePath k '' Icc 0 1 := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun k => ?_)
      · obtain ⟨k, s, hs', rfl⟩ := hrep z hz
        exact mem_iUnion.2 ⟨k, s, Ico_subset_Icc_self hs', rfl⟩
      · rintro _ ⟨s, hs', rfl⟩
        exact hBmem k s hs'
    rw [hcov, prod_iUnion]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun k =>
      isClosed_univ.prod (isCompact_Icc.image (continuous_sidePath k)).isClosed) fun k => ?_
    refine ((continuous_sidePath k).comp_continuousOn ((hbc k).comp
      (continuous_fst.prodMk ((continuous_stdTriangleCoord (k + 1)).comp
        continuous_snd)).continuousOn fun p hp => ?_)).congr fun p hp => ?_
    · obtain ⟨-, s, hs', e⟩ := hp
      refine ⟨trivial, ?_⟩
      show stdTriangleCoord (k + 1) p.2 ∈ _
      rw [← e, stdTriangleCoord_sidePath, if_neg (add_one_ne k), if_pos rfl]
      exact hs'
    · obtain ⟨-, s, hs', e⟩ := hp
      show β p.1 p.2 = sidePath k (b k p.1 (stdTriangleCoord (k + 1) p.2))
      rw [← e, hβk p.1 k s hs', stdTriangleCoord_sidePath, if_neg (add_one_ne k),
        if_pos rfl]
  have hβb : ∀ t, BijOn (β t) B B := fun t => by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
    · obtain ⟨k, s, hs', rfl⟩ := hrep z hz
      rw [hβk t k s (Ico_subset_Icc_self hs')]
      exact hBmem k _ (hbI k t s (Ico_subset_Icc_self hs'))
    · obtain ⟨k, s, hs', rfl⟩ := hrep z hz
      obtain ⟨l, u, hu, rfl⟩ := hrep w hw
      rw [hβk t k s (Ico_subset_Icc_self hs'), hβk t l u (Ico_subset_Icc_self hu)] at e
      have hks := (hb' k t).2.2.1.mapsTo hs'
      obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 ((existsUnique_sidePath (hBmem k _
        (Ico_subset_Icc_self hks))).unique (y₁ := (k, b k t s))
          (y₂ := (l, b l t u)) ⟨hks, rfl⟩ ⟨(hb' l t).2.2.1.mapsTo hu, e.symm⟩)
      rw [(hb' k t).2.2.1.injOn hs' hu e']
    · obtain ⟨k, u, hu, rfl⟩ := hrep w hw
      obtain ⟨s, hs', rfl⟩ := (hb' k t).2.2.1.surjOn hu
      exact ⟨_, hBmem k s (Ico_subset_Icc_self hs'), hβk t k s (Ico_subset_Icc_self hs')⟩
  obtain ⟨Φ, hΦc, hΦb, hΦ0, hΦ1, hΦβ⟩ := exists_isotopy_stdTriangle hc hb β hβc hβb
    (fun z hz => by
      obtain ⟨k, s, hs', rfl⟩ := hrep z hz
      rw [hβk 0 k s (Ico_subset_Icc_self hs'), (hbψ k s (Ico_subset_Icc_self hs')).1])
    fun z hz => by
      obtain ⟨k, s, hs', rfl⟩ := hrep z hz
      rw [hβk 1 k s (Ico_subset_Icc_self hs'), (hbψ k s (Ico_subset_Icc_self hs')).2]
  have hΦs : ∀ t k, ∀ s ∈ Icc (0 : ℝ) 1, Φ t (sidePath k s) = sidePath k (b k t s) :=
    fun t k s hs' => by rw [hΦβ t _ (hBmem k s hs'), hβk t k s hs']
  refine ⟨Φ, hΦc, hΦb, hΦ0, hΦ1, fun t n => ?_, fun t k => ⟨fun z hz => ?_,
    (hΦb t).injOn.mono (stdTriangleSide_subset k), fun z hz => ?_⟩,
    fun t k z hz u hu v hv eu ev => ?_⟩
  · have e : sidePath n 0 = stdTriangleVertex n := by simp [sidePath]
    rw [← e, hΦs t n 0 (left_mem_Icc.2 zero_le_one), (hb' n t).1]
  · obtain ⟨s, hs', rfl⟩ := (sidePath_image k).superset hz
    rw [hΦs t k s (Ioo_subset_Icc_self hs')]
    exact (sidePath_image k).subset ⟨_, (hb' k t).2.2.2.mapsTo hs', rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (sidePath_image k).superset hz
    obtain ⟨s, hs', rfl⟩ := (hb' k t).2.2.2.surjOn hu
    exact ⟨_, (sidePath_image k).subset ⟨s, hs', rfl⟩, hΦs t k s (Ioo_subset_Icc_self hs')⟩
  · obtain ⟨s, hs', rfl⟩ := (sidePath_image k).superset hz
    rw [hΦs t k s (Ioo_subset_Icc_self hs'), hbe k t s hs' u hu v hv eu ev]

/-- **Straightening**: a homeomorphism with a lift to each face that keeps the sides is isotopic to
the identity relative to the marked points. -/
theorem isIsotopicToId_of_faceLifts {h : S.carrier ≃ₜ S.carrier}
    (ψ : Fin T.numFaces → EuclideanPlane → EuclideanPlane)
    (hc : ∀ g, ContinuousOn (ψ g) stdTriangle) (hb : ∀ g, BijOn (ψ g) stdTriangle stdTriangle)
    (hs : ∀ g k, MapsTo (ψ g) (stdTriangleSide k) (stdTriangleSide k))
    (hf : ∀ g, ∀ z ∈ stdTriangle, T.face g (ψ g z) = h (T.face g z)) :
    MarkedSurface.IsIsotopicToId h := by
  choose Φ hΦc hΦb hΦ0 hΦ1 hvert hΦs hΦe using
    fun g => T.exists_faceMotion g (hc g) (hb g) (hs g)
  -- a point of an edge moves linearly in the parameter
  have hedge : ∀ g, ∀ z ∈ stdTriangle, ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, T.edge i u = T.face g z →
      ∃ v ∈ Ioo (0 : ℝ) 1, T.edge i v = h (T.edge i u) ∧
        ∀ t : I, T.face g (Φ g t z) = T.edge i ((1 - t) * u + t * v) := by
    intro g z hz i u hu e
    obtain ⟨k, hk, rfl⟩ := T.exists_side_of_face_mem_inner hz
      (show T.face g z ∈ (T.edge i).inner from ⟨u, hu, e⟩)
    obtain ⟨v, hv, ev⟩ := (T.face_side g k).mapsTo (hs g k hk)
    change T.edge (T.side g k) v = _ at ev
    exact ⟨v, hv, by rw [ev, hf g _ hz, e], fun t => hΦe g t k z hk u hu v hv e ev⟩
  have hwd : ∀ t g z f w, z ∈ stdTriangle → w ∈ stdTriangle → T.face g z = T.face f w →
      T.face g (Φ g t z) = T.face f (Φ f t w) := by
    intro t g z f w hz hw e
    rcases mem_stdTriangle_cases hz with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
    · obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior hw hi e.symm
      rfl
    · obtain ⟨u, hu, eu⟩ := (T.face_side g k).mapsTo hk
      change T.edge (T.side g k) u = _ at eu
      obtain ⟨v, hv, ev, hgt⟩ := hedge g z hz _ u hu eu
      obtain ⟨v', hv', ev', hft⟩ := hedge f w hw _ u hu (eu.trans e)
      rw [hgt t, hft t, (T.edge _).injOn hv hv' (ev.trans ev'.symm)]
    · obtain ⟨m, rfl⟩ := (T.face_mem_marked_iff hw).1 (e ▸ T.face_vertex_mem_marked g n)
      rw [hvert, hvert, e]
  have hsurj : ∀ x, ∃ p : Σ _ : Fin T.numFaces, stdTriangle, T.face p.1 p.2 = x := fun x =>
    let ⟨g, z, hz, e⟩ := T.exists_face_eq x
    ⟨⟨g, z, hz⟩, e⟩
  choose rep hrep' using hsurj
  let G : I → S.carrier → S.carrier := fun t x => T.face (rep x).1 (Φ (rep x).1 t (rep x).2)
  have hG : ∀ t g z, z ∈ stdTriangle → G t (T.face g z) = T.face g (Φ g t z) := fun t g z hz =>
    hwd t _ _ g z (rep _).2.2 hz (hrep' _)
  have hGc : Continuous fun p : I × S.carrier => G p.1 p.2 := by
    let π : (Σ _ : Fin T.numFaces, I × stdTriangle) → I × S.carrier := fun p =>
      (p.2.1, T.face p.1 p.2.2)
    have hπc : Continuous π := continuous_sigma fun g => continuous_fst.prodMk
      ((T.face_continuousOn g).comp_continuous (continuous_subtype_val.comp continuous_snd)
        fun p => p.2.2)
    have := isCompact_iff_compactSpace.1 isCompact_stdTriangle
    have hq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc fun p => by
      obtain ⟨⟨g, z⟩, e⟩ : ∃ q : Σ _ : Fin T.numFaces, stdTriangle, T.face q.1 q.2 = p.2 :=
        ⟨rep p.2, hrep' p.2⟩
      exact ⟨⟨g, p.1, z⟩, Prod.ext rfl e⟩
    rw [hq.continuous_iff]
    refine continuous_sigma fun g => ?_
    refine ((T.face_continuousOn g).comp_continuous ((hΦc g).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨trivial, p.2.2⟩) fun p => (hΦb g p.1).mapsTo p.2.2).congr fun p => ?_
    exact (hG p.1 g p.2 p.2.2).symm
  refine MarkedSurface.isIsotopicToId_of_bijective G hGc (fun t => ⟨fun x y e => ?_, fun y => ?_⟩)
    (fun x => ?_) (fun x => ?_) fun t p hp => ?_
  · obtain ⟨g, z, hz, rfl⟩ := T.exists_face_eq x
    obtain ⟨f, w, hw, rfl⟩ := T.exists_face_eq y
    have e₀ := e
    rw [hG t g z hz, hG t f w hw] at e
    rcases mem_stdTriangle_cases ((hΦb g t).mapsTo hz) with hi | ⟨k, hk⟩ | ⟨n, hn⟩
    · obtain ⟨rfl, e'⟩ := T.eq_of_face_eq_interior ((hΦb f t).mapsTo hw) hi e.symm
      rw [(hΦb f t).injOn hz hw e'.symm]
    · obtain ⟨z₀, hz₀, ez⟩ := (hΦs g t k).surjOn hk
      obtain rfl : z₀ = z := (hΦb g t).injOn (stdTriangleSide_subset k hz₀) hz ez
      obtain ⟨l, hl, el⟩ := T.exists_side_of_face_mem_inner ((hΦb f t).mapsTo hw)
        (e ▸ (T.face_side g k).mapsTo hk)
      obtain ⟨w₀, hw₀, ew⟩ := (hΦs f t l).surjOn hl
      obtain rfl : w₀ = w :=
        (hΦb f t).injOn (stdTriangleSide_subset l hw₀) hw ew
      obtain ⟨z', hz', ez'⟩ := (T.face_side g k).surjOn (el ▸ (T.face_side f l).mapsTo hw₀)
      rw [← ez', hG t g z₀ hz, hG t g z' (stdTriangleSide_subset k hz')] at e₀
      rw [(hΦs g t k).injOn hz₀ hz' ((T.face_side g k).injOn hk ((hΦs g t k).mapsTo hz') e₀),
        ez']
    · obtain rfl : z = stdTriangleVertex n :=
        (hΦb g t).injOn hz (stdTriangleVertex_mem n) (hn.trans (hvert g t n).symm)
      rw [hvert] at e
      obtain ⟨m, hm⟩ := (T.face_mem_marked_iff ((hΦb f t).mapsTo hw)).1
        (e ▸ T.face_vertex_mem_marked g n)
      obtain rfl : w = stdTriangleVertex m :=
        (hΦb f t).injOn hw (stdTriangleVertex_mem m) (hm.symm.trans (hvert f t m).symm)
      rw [e, hvert]
  · obtain ⟨g, w, hw, rfl⟩ := T.exists_face_eq y
    obtain ⟨z, hz, rfl⟩ := (hΦb g t).surjOn hw
    exact ⟨T.face g z, hG t g z hz⟩
  · obtain ⟨g, z, hz, rfl⟩ := T.exists_face_eq x
    rw [hG 0 g z hz, hΦ0 g z hz]
  · obtain ⟨g, z, hz, rfl⟩ := T.exists_face_eq x
    rw [hG 1 g z hz, hΦ1 g z hz, hf g z hz]
  · obtain ⟨g, z, hz, rfl⟩ := T.exists_face_eq p
    obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hz).1 hp
    rw [hG t g _ hz, hvert]

/-- On a connected surface with a boundary edge an isomorphism that some isotopy carries to one
keeping every edge is isotopic to the identity. -/
theorem isIsotopicToId_of_image_edge [ConnectedSpace S.carrier] (T : IdealTriangulation S)
    (e : S.Iso S) (hb : ∃ i, (T.edge i).IsBoundary) {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ)
    (he : ∀ i, φ '' (e.toDiffeomorph '' (T.edge i).inner) = (T.edge i).inner) :
    MarkedSurface.IsIsotopicToId e.toDiffeomorph.toHomeomorph := by
  let T' := T.map e
  have he' : ∀ i, φ '' (T'.edge i).inner = (T.edge ((Equiv.refl (Fin T.numEdges)) i)).inner :=
    fun i => (congrArg (φ '' ·) (IdealArc.inner_map e (T.edge i))).trans (he i)
  choose π hπ using T.exists_image_openFace_eq (image_skeleton_eq hφ _ he')
  choose d ψ hψc hψb hψI hψ hψs using fun g => exists_rotation_faceLift hφ (hπ g)
  have hinj : Injective π := fun a b hab => by
    by_contra hne
    obtain ⟨y, hy⟩ := T'.openFace_nonempty a
    have : φ y ∈ φ '' T'.openFace b := by rw [hπ b, ← hab, ← hπ a]; exact mem_image_of_mem φ hy
    exact (T'.face_disjoint hne).notMem_of_mem_left hy (φ.injective.mem_set_image.1 this)
  have hside : ∀ g k, T.side (π g) (k + d g) = T.side g k := fun g k => by
    refine (eq_of_inner_subset ?_).symm
    show (T.edge (Equiv.refl (Fin T.numEdges) (T'.side g k))).inner ⊆ _
    rw [← he', ← (T'.face_side g k).image_eq, image_image]
    rintro _ ⟨z, hz, rfl⟩
    show φ (T'.face g z) ∈ _
    rw [← hψ g z (stdTriangleSide_subset k hz)]
    exact (T.face_side (π g) (k + d g)).mapsTo (hψs g k hz)
  -- the faces kept with their sides are closed under gluing
  let F : Set (Fin T.numFaces) := {g | π g = g ∧ d g = 0}
  have hF : ∀ p q : Fin T.numFaces × Fin 3,
      T.side p.1 p.2 = T.side q.1 q.2 → p.1 ∈ F → q.1 ∈ F := by
    rintro ⟨g, k⟩ ⟨g', k'⟩ h ⟨hg, hd⟩
    rcases eq_or_ne (g, k) (g', k') with e₀ | hne
    · exact (congrArg Prod.fst e₀).symm ▸ ⟨hg, hd⟩
    have hc : {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = T.side g k}.ncard ≤ 2 := by
      rcases T.gluing.ncard_incidences (T.side g k) with h₁ | h₂
      exacts [(h₁.trans_le one_le_two), h₂.le]
    have key : (π g', k' + d g') = (g', k') := by
      by_contra hne'
      refine not_lt.2 hc ((two_lt_ncard_iff (toFinite _)).2
        ⟨(g, k), (g', k'), (π g', k' + d g'), rfl, h.symm, (hside g' k').trans h.symm, hne,
          fun e₁ => hne ?_, fun e₁ => hne' e₁.symm⟩)
      obtain rfl : g = g' := hinj (hg.trans (congrArg Prod.fst e₁))
      have h₂ : k = k' + d g := congrArg Prod.snd e₁
      rw [hd, add_zero] at h₂
      rw [h₂]
    exact ⟨(Prod.mk.inj key).1, add_eq_left.1 (Prod.mk.inj key).2⟩
  obtain ⟨i, hi⟩ := hb
  obtain ⟨⟨g₀, k₀⟩, hp⟩ := ncard_eq_one.1 (T.ncard_boundary i hi)
  have hgk : T.side g₀ k₀ = i := hp.superset rfl
  have hg₀ : g₀ ∈ F := by
    have hr : (π g₀, k₀ + d g₀) = (g₀, k₀) := hp.subset ((hside g₀ k₀).trans hgk)
    exact ⟨(Prod.mk.inj hr).1, add_eq_left.1 (Prod.mk.inj hr).2⟩
  have hne : (⋃ f ∈ F, T.face f '' stdTriangle).Nonempty :=
    ⟨_, mem_biUnion hg₀ (mem_image_of_mem _ (stdTriangleVertex_mem 0))⟩
  have hall : ∀ g, g ∈ F := fun g => by
    obtain ⟨-, z, hz, rfl⟩ := T.openFace_nonempty g
    obtain ⟨f, hf, w, hw, e₁⟩ := mem_iUnion₂.1
      (((T.isClopen_faces hF).eq_univ hne).superset (mem_univ (T.face g z)))
    exact (T.eq_of_face_eq_interior hw hz e₁).1 ▸ hf
  have key : MarkedSurface.IsIsotopicToId (e.toDiffeomorph.toHomeomorph.trans φ) :=
    isIsotopicToId_of_faceLifts (T := T) ψ hψc hψb (fun g k => by simpa [(hall g).2] using hψs g k)
      fun g z hz => (congrArg (fun f => T.face f (ψ g z)) (hall g).1).symm.trans (hψ g z hz)
  convert key.trans hφ.symm using 1
  ext x
  exact (φ.symm_apply_apply _).symm

end IdealTriangulation

end Canon

end
