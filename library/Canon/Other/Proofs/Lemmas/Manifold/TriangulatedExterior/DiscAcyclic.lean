import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscArcs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The pattern of a simply connected cut is acyclic

A cycle of arcs is a mod 2 cycle of segments. On a simply connected part of the zero set every
cocycle of the cells is a coboundary, so the cycle bounds cells, and those in one tetrahedron
bound a cycle of arcs on it.

## Main results

* `Canon.Triangulation.IsDiscCut.isAcyclic_pattern`
-/

open Set Topology Geometry

noncomputable section

namespace Canon

namespace Triangulation

namespace IsDiscCut

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}
  {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)
  {a τ t : Finset (Fin T.numVertices → ℝ)} {F : Finset (Fin T.numVertices)}

include C

open scoped Classical in
/-- A value on the segments that vanishes off the triangles, added up at a point triangle by
triangle. -/
theorem sum_segmentsAt (ha : a ∈ C.piece.faces) {g : Finset (Fin T.numVertices → ℝ) → ZMod 2}
    (hg : ∀ τ ∈ C.piece.faces, τ.card = 3 → (T.carrier τ).card ≠ 3 → g τ = 0) :
    ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, g τ =
      ∑ F ∈ T.tetraComplex.trianglesAt (T.carrier a),
        ∑ τ ∈ (C.links F).filter (a ⊆ ·), g τ := by
  rw [← Finset.sum_filter_of_ne (s := C.piece.faces.filter fun τ ↦ τ.card = 3 ∧ a ⊆ τ)
    (p := fun τ ↦ (T.carrier τ).card = 3) fun τ hτ hne ↦ by_contra fun hc ↦
      hne (hg τ (Finset.mem_filter.1 hτ).1 (Finset.mem_filter.1 hτ).2.1 hc),
    ← Finset.sum_fiberwise_of_maps_to (g := T.carrier)
      (t := T.tetraComplex.trianglesAt (T.carrier a))]
  · refine Finset.sum_congr rfl fun F hF ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hF₃ := ((mem_triangles_iff C.manifold).1 (Finset.mem_filter.1 hF).1).2
    ext τ
    simp only [Finset.mem_filter, C.mem_links]
    constructor
    · rintro ⟨⟨⟨hτ, hτ₃, haτ⟩, -⟩, rfl⟩
      exact ⟨⟨hτ, hτ₃, rfl⟩, haτ⟩
    · rintro ⟨⟨hτ, hτ₃, rfl⟩, haτ⟩
      exact ⟨⟨⟨hτ, hτ₃, haτ⟩, hF₃⟩, rfl⟩
  · intro τ hτ
    obtain ⟨⟨hτ, -, haτ⟩, hc⟩ := by simpa only [Finset.mem_filter] using hτ
    obtain ⟨hτK, -, -⟩ := C.piece.mem_faces.1 hτ
    exact Finset.mem_filter.2
      ⟨(mem_triangles_iff C.manifold).2 ⟨(C.carrier_spec hτK).1, hc⟩,
        C.carrier_mono (C.piece.mem_faces.1 ha).1 hτK haτ⟩

open scoped Classical in
/-- A crossed edge of a tetrahedron is in two crossed triangles of it. -/
theorem card_triangles_between (ha : a ∈ C.piece.faces) (ha₂ : a.card = 2)
    (ht : t ∈ C.piece.faces) (ht₄ : t.card = 4) (hat : a ⊆ t) :
    (C.piece.faces.filter fun τ ↦ τ.card = 3 ∧ a ⊆ τ ∧ τ ⊆ t).card = 2 := by
  have hac := (C.piece.mem_faces.1 ha).2.1
  rw [← show (t \ a).card = 2 by rw [Finset.card_sdiff_of_subset hat]; omega]
  symm
  refine Finset.card_bij (fun v _ ↦ t.erase v) (fun v hv ↦ ?_) (fun v hv w hw he ↦ ?_)
    fun τ hτ ↦ ?_
  · obtain ⟨hvt, hva⟩ := Finset.mem_sdiff.1 hv
    have hsub : a ⊆ t.erase v := Finset.subset_erase.2 ⟨hat, hva⟩
    exact Finset.mem_filter.2 ⟨C.piece.mem_faces_of_subset ht (Finset.erase_subset _ _)
      (hac.mono hsub), by rw [Finset.card_erase_of_mem hvt]; omega, hsub, Finset.erase_subset _ _⟩
  · exact Finset.erase_injOn t (Finset.mem_coe.2 (Finset.mem_sdiff.1 hv).1)
      (Finset.mem_coe.2 (Finset.mem_sdiff.1 hw).1) he
  · obtain ⟨-, hτ₃, haτ, hτt⟩ := Finset.mem_filter.1 hτ
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (t \ τ).card = 1 by
      rw [Finset.card_sdiff_of_subset hτt]; omega)
    obtain ⟨hvt, hvτ⟩ := Finset.mem_sdiff.1 (hv.symm.subset (Finset.mem_singleton_self v))
    exact ⟨v, Finset.mem_sdiff.2 ⟨hvt, fun hva ↦ hvτ (haτ hva)⟩, (Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.2 ⟨hτt, hvτ⟩) (by rw [Finset.card_erase_of_mem hvt]; omega)).symm⟩

open scoped Classical in
/-- A value on the triangles which is orthogonal to all coboundaries bounds, when the part is
simply connected. -/
theorem exists_bounding [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (c : Finset (Fin T.numVertices → ℝ) → ZMod 2)
    (hc : ∀ a ∈ C.piece.faces, a.card = 2 →
      ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, c τ = 0) :
    ∃ B : Finset (Fin T.numVertices → ℝ) → ZMod 2, ∀ τ ∈ C.piece.faces, τ.card = 3 →
      ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t, B t = c τ := by
  set Ts := C.piece.faces.filter fun τ ↦ τ.card = 3 with hTs
  have hmem : ∀ {τ}, τ ∈ Ts ↔ τ ∈ C.piece.faces ∧ τ.card = 3 := fun {τ} ↦ by simp [hTs]
  let δ : (Finset (Fin T.numVertices → ℝ) → ZMod 2) →ₗ[ZMod 2] (Ts → ZMod 2) :=
    { toFun := fun B τ ↦ ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ.1 ⊆ t, B t
      map_add' := fun B B' ↦ funext fun τ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r B ↦ funext fun τ ↦ by simp [Finset.mul_sum] }
  suffices hrange : (fun τ : Ts ↦ c τ.1) ∈ LinearMap.range δ by
    obtain ⟨B, hB⟩ := hrange
    exact ⟨B, fun τ hτ hτ₃ ↦ congrFun hB ⟨τ, hmem.2 ⟨hτ, hτ₃⟩⟩⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range δ) _).1
    fun φ hφ ↦ ?_
  let p : Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun τ ↦
    if hτ : τ ∈ Ts then φ (Pi.single ⟨τ, hτ⟩ 1) else 0
  have hφp : ∀ g : Finset (Fin T.numVertices → ℝ) → ZMod 2,
      φ (fun τ : Ts ↦ g τ.1) = ∑ τ ∈ Ts, p τ * g τ := fun g ↦ by
    rw [show (fun τ : Ts ↦ g τ.1) = ∑ τ : Ts, g τ.1 • (Pi.single τ 1 : Ts → ZMod 2) from
      funext fun τ ↦ by simp [Finset.sum_apply, Pi.single_apply],
      map_sum, ← Finset.sum_coe_sort Ts fun τ ↦ p τ * g τ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp only [p, dif_pos τ.2]
  have hcocycle : ∀ t ∈ C.piece.faces, t.card = 4 →
      ∑ v ∈ t, (if IsCrossed h (t.erase v) then p (t.erase v) else 0) = 0 := by
    intro t ht ht₄
    have hann := (Submodule.mem_dualAnnihilator φ).1 hφ _
      ⟨fun u ↦ if u = t then 1 else 0, rfl⟩
    have hδ : δ (fun u ↦ if u = t then 1 else 0) =
        fun τ : Ts ↦ if τ.1 ⊆ t then 1 else 0 := by
      funext τ
      show ∑ u ∈ C.piece.faces with u.card = 4 ∧ τ.1 ⊆ u, (if u = t then (1 : ZMod 2) else 0) = _
      rw [Finset.sum_ite_eq']
      simp [ht, ht₄]
    rw [hδ, hφp fun τ ↦ if τ ⊆ t then 1 else 0] at hann
    simp only [mul_ite, mul_one, mul_zero] at hann
    rw [← Finset.sum_filter] at hann
    refine Eq.trans ?_ hann
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ ↦ t.erase v) (fun v hv ↦ ?_) (fun v hv w hw he ↦ ?_)
      (fun τ hτ ↦ ?_) fun _ _ ↦ rfl
    · obtain ⟨hv, hvc⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨hmem.2 ⟨C.piece.mem_faces_of_subset ht (Finset.erase_subset _ _)
        hvc, by rw [Finset.card_erase_of_mem hv]; omega⟩, Finset.erase_subset _ _⟩
    · exact Finset.erase_injOn t (Finset.mem_coe.2 (Finset.mem_filter.1 hv).1)
        (Finset.mem_coe.2 (Finset.mem_filter.1 hw).1) he
    · obtain ⟨hτ, hτt⟩ := Finset.mem_filter.1 hτ
      obtain ⟨hτP, hτ₃⟩ := hmem.1 hτ
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (t \ τ).card = 1 by
        rw [Finset.card_sdiff_of_subset hτt]; omega)
      obtain ⟨hvt, hvτ⟩ := Finset.mem_sdiff.1 (hv.symm.subset (Finset.mem_singleton_self v))
      have he : τ = t.erase v := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.2 ⟨hτt, hvτ⟩) (by rw [Finset.card_erase_of_mem hvt]; omega)
      exact ⟨v, Finset.mem_filter.2 ⟨hvt, he ▸ (C.piece.mem_faces.1 hτP).2.1⟩, he.symm⟩
  obtain ⟨f, hf⟩ := C.piece.exists_potential p hcocycle
  rw [hφp]
  calc ∑ τ ∈ Ts, p τ * c τ
      = ∑ τ ∈ Ts, ∑ a ∈ C.piece.faces with a.card = 2,
          (if a ⊆ τ then f a * c τ else 0) := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        obtain ⟨hτP, hτ₃⟩ := hmem.1 hτ
        rw [hf τ hτP hτ₃, Finset.sum_mul, ← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext a
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨haτ, ha₂⟩, hac⟩ ↦ ⟨C.piece.mem_faces_of_subset hτP haτ hac, ha₂, haτ⟩,
          fun ⟨haP, ha₂, haτ⟩ ↦ ⟨⟨haτ, ha₂⟩, (C.piece.mem_faces.1 haP).2.1⟩⟩
    _ = ∑ a ∈ C.piece.faces with a.card = 2, f a *
          ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, c τ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        rw [hTs, Finset.filter_filter]
    _ = 0 := Finset.sum_eq_zero fun a ha ↦ by
        rw [hc a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2, mul_zero]

open scoped Classical in
/-- The pattern of a simply connected cut is acyclic. -/
theorem isAcyclic_pattern [SimplyConnectedSpace D] [LocallyPathConnectedSpace D] :
    C.pattern.IsAcyclic := by
  intro c hc
  obtain ⟨⟨hc₀, hcp⟩, hcb⟩ := hc
  have hinc : ∀ {F a}, F ∈ T.tetraComplex.triangles → a ∈ C.nodes F → T.carrier a ≠ F →
      C.pattern.IsIncidence F (C.pointOf a) := fun {F a} hF ha hne ↦
    ⟨hF, C.pointOf_mem_edgePoints hF ha hne, (C.mem_nodes.1 ha).2.2⟩
  -- the value of the cycle on each component of segments in a triangle
  let val : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun F a ↦
    if ∃ r, C.Joined F a r ∧ T.carrier r ≠ F ∧ c F (C.pointOf r) = 1 then 1 else 0
  have hval₁ : ∀ {F a b}, C.Joined F a b → val F a = val F b := fun {F a b} hab ↦
    if_congr (exists_congr fun r ↦ and_congr_left fun _ ↦
      ⟨fun hr ↦ C.joined_trans (C.joined_symm hab) hr, fun hr ↦ C.joined_trans hab hr⟩) rfl rfl
  have hval₂ : ∀ {F a}, F ∈ T.tetraComplex.triangles → a ∈ C.nodes F → T.carrier a ≠ F →
      val F a = c F (C.pointOf a) := by
    intro F a hF ha hne
    have hi := hinc hF ha hne
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (c F (C.pointOf a)) with e | e <;> rw [e]
    · refine if_neg fun ⟨r, hr, hrF, hr₁⟩ ↦ ?_
      rcases C.eq_or_eq_endAt hF hne hrF hr with rfl | rfl
      · exact zero_ne_one (e.symm.trans hr₁)
      · have := hcp F _ hi
        rw [show C.pattern.partner F (C.pointOf a) = C.pointOf (C.endAt F a) by
          show C.pointOf (C.endAt F (C.cellOf (C.pointOf a))) = _
          rw [C.cellOf_pointOf (C.mem_nodes.1 ha).1 (C.mem_nodes.1 ha).2.1
            (C.card_carrier_of_rim hF ha hne)], hr₁, e] at this
        exact one_ne_zero this
    · exact if_pos ⟨a, C.joined_refl ha, hne, e⟩
  -- the cycle on the segments
  let edgeIn : Finset (Fin T.numVertices → ℝ) → Finset (Fin T.numVertices → ℝ) := fun τ ↦
    if he : ∃ a ⊆ τ, a.card = 2 ∧ IsCrossed h a then he.choose else ∅
  let seg : Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun τ ↦
    if (T.carrier τ).card = 3 then val (T.carrier τ) (edgeIn τ) else 0
  have hseg : ∀ {F τ a}, F ∈ T.tetraComplex.triangles → τ ∈ C.links F → a ∈ C.nodes F → a ⊆ τ →
      seg τ = val F a := by
    intro F τ a hF hτ ha haτ
    obtain ⟨hτP, -, rfl⟩ := C.mem_links.1 hτ
    have he := (C.piece.mem_faces.1 hτP).2.1.exists_edge
    simp only [seg, edgeIn, if_pos ((mem_triangles_iff C.manifold).1 hF).2, dif_pos he]
    obtain ⟨h₁, h₂, h₃⟩ := he.choose_spec
    exact hval₁ (C.joined_of_link hτ h₁ haτ (C.mem_nodes_of_link hτ h₁ h₂ h₃) ha)
  have hcard : ∀ {e : Finset (Fin T.numVertices)}, e.card = 3 →
      ∀ F ∈ T.tetraComplex.trianglesAt e, F = e := fun {e} he F hF ↦
    (Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hF).2
      (by rw [he, ((mem_triangles_iff C.manifold).1 (Finset.mem_filter.1 hF).1).2])).symm
  have hbdry : ∀ a ∈ C.piece.faces, a.card = 2 →
      ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, seg τ = 0 := by
    intro a ha ha₂
    rw [C.sum_segmentsAt ha fun τ _ _ hne ↦ if_neg hne]
    have hnode : ∀ F ∈ T.tetraComplex.trianglesAt (T.carrier a), a ∈ C.nodes F :=
      fun F hF ↦ C.mem_nodes.2 ⟨ha, ha₂, (Finset.mem_filter.1 hF).2⟩
    have hinner : ∀ F ∈ T.tetraComplex.trianglesAt (T.carrier a),
        ∑ τ ∈ (C.links F).filter (a ⊆ ·), seg τ =
          if T.carrier a = F then 0 else c F (C.pointOf a) := by
      intro F hF
      have hFt := (Finset.mem_filter.1 hF).1
      rw [Finset.sum_congr rfl fun τ hτ ↦ hseg hFt (Finset.mem_filter.1 hτ).1 (hnode F hF)
        (Finset.mem_filter.1 hτ).2, Finset.sum_const, C.card_linksAt hFt (hnode F hF)]
      split_ifs with hne
      · rw [two_nsmul, CharTwo.add_self_eq_zero]
      · rw [one_nsmul, hval₂ hFt (hnode F hF) hne]
    rw [Finset.sum_congr rfl hinner]
    by_cases h₂ : (T.carrier a).card = 2
    · refine Eq.trans (Finset.sum_congr rfl fun F hF ↦ if_neg fun e ↦ ?_)
        (congrFun (LinearMap.mem_ker.1 hcb) (C.pointOf a))
      have := ((mem_triangles_iff C.manifold).1 (Finset.mem_filter.1 hF).1).2
      rw [e] at h₂
      omega
    · refine Finset.sum_eq_zero fun F hF ↦ if_pos ?_
      have h₁ := (C.card_carrier (C.piece.mem_faces.1 ha).1).1
      have hle := Finset.card_le_card (Finset.mem_filter.1 hF).2
      rw [((mem_triangles_iff C.manifold).1 (Finset.mem_filter.1 hF).1).2] at hle
      exact (hcard (by omega) F hF).symm
  obtain ⟨B, hB⟩ := C.exists_bounding seg hbdry
  -- the part in one tetrahedron
  let part : Finset (Fin T.numVertices) → Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun s τ ↦
    ∑ t ∈ C.piece.faces with t.card = 4 ∧ τ ⊆ t ∧ T.carrier t = s, B t
  have hpart₄ : ∀ s ∈ T.tetraComplex.tets, ∀ τ ∈ C.piece.faces, τ.card = 3 →
      (T.carrier τ).card ≠ 3 → part s τ = 0 := by
    intro s hs τ hτ hτ₃ hne
    obtain ⟨hτK, -, -⟩ := C.piece.mem_faces.1 hτ
    have hup : ∀ t ∈ C.piece.faces, τ ⊆ t → T.carrier t = T.carrier τ := fun t ht hτt ↦ by
      have h₁ := C.card_carrier hτK
      have h₂ := C.card_carrier (C.piece.mem_faces.1 ht).1
      exact (Finset.eq_of_subset_of_card_le (C.carrier_mono hτK (C.piece.mem_faces.1 ht).1 hτt)
        (by omega)).symm
    by_cases hsτ : T.carrier τ = s
    · refine Eq.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl) ((hB τ hτ hτ₃).trans (if_neg hne))
      exact Finset.filter_congr fun t ht ↦
        ⟨fun hh ↦ ⟨hh.1, hh.2.1⟩, fun hh ↦ ⟨hh.1, hh.2, (hup t ht hh.2).trans hsτ⟩⟩
    · refine Finset.sum_eq_zero fun t ht ↦ absurd ?_ hsτ
      obtain ⟨htP, -, hτt, hts⟩ := Finset.mem_filter.1 ht
      rw [← hup t htP hτt, hts]
  have hpartb : ∀ s a, a ∈ C.piece.faces → a.card = 2 →
      ∑ τ ∈ C.piece.faces with τ.card = 3 ∧ a ⊆ τ, part s τ = 0 := by
    intro s a ha ha₂
    simp only [part]
    rw [Finset.sum_comm' (t' := C.piece.faces.filter
      fun t ↦ t.card = 4 ∧ a ⊆ t ∧ T.carrier t = s)
      (s' := fun t ↦ C.piece.faces.filter fun τ ↦ τ.card = 3 ∧ a ⊆ τ ∧ τ ⊆ t)]
    · refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨htP, ht₄, hat, -⟩ := Finset.mem_filter.1 ht
      rw [Finset.sum_const, C.card_triangles_between ha ha₂ htP ht₄ hat, two_nsmul,
        CharTwo.add_self_eq_zero]
    · intro τ t
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hτ, hτ₃, haτ⟩, ht, ht₄, hτt, hts⟩ ↦
          ⟨⟨hτ, hτ₃, haτ, hτt⟩, ht, ht₄, haτ.trans hτt, hts⟩,
        fun ⟨⟨hτ, hτ₃, haτ, hτt⟩, ht, ht₄, _, hts⟩ ↦ ⟨⟨hτ, hτ₃, haτ⟩, ht, ht₄, hτt, hts⟩⟩
  let d : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) →
      Finset (Fin T.numVertices) × ℤ → ZMod 2 := fun s F x ↦
    if C.pattern.IsIncidence F x then ∑ τ ∈ (C.links F).filter (C.cellOf x ⊆ ·), part s τ else 0
  have hd : ∀ s ∈ T.tetraComplex.tets, d s ∈ C.pattern.cyclesIn s := by
    intro s hs
    refine ⟨⟨⟨fun F x hi ↦ if_neg hi, fun F x hi ↦ ?_⟩, LinearMap.mem_ker.2 (funext fun x ↦ ?_)⟩,
      fun F x hFs ↦ ?_⟩
    · simp only [d, if_pos hi, if_pos hi.partner]
      obtain ⟨a, ha, hne, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hi.1 hi.2.1 hi.2.2
      obtain ⟨-, hne', hj⟩ := C.endAt_spec hi.1 ha hne
      rw [hcell, show C.cellOf (C.pattern.partner F (C.pointOf a)) = C.endAt F a by
        show C.cellOf (C.pointOf (C.endAt F (C.cellOf (C.pointOf a)))) = _
        rw [hcell, C.cellOf_pointOf (C.mem_nodes.1 hj.2.1).1 (C.mem_nodes.1 hj.2.1).2.1
          (C.card_carrier_of_rim hi.1 hj.2.1 hne')]]
      -- the segments at a point inside have one value
      let g : Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun b ↦
        if hb : ((C.links F).filter (b ⊆ ·)).Nonempty then part s hb.choose else 0
      have hg : ∀ b ∈ C.nodes F, ∀ τ ∈ (C.links F).filter (b ⊆ ·), g b = part s τ := by
        intro b hb τ hτ
        have hbne : ((C.links F).filter (b ⊆ ·)).Nonempty := ⟨τ, hτ⟩
        simp only [g, dif_pos hbne]
        obtain ⟨hbP, hb₂, -⟩ := C.mem_nodes.1 hb
        have hn := C.card_linksAt hi.1 hb
        by_cases he : hbne.choose = τ
        · rw [he]
        have hpair : (C.links F).filter (b ⊆ ·) = {hbne.choose, τ} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hbne.choose_spec
            (Finset.singleton_subset_iff.2 hτ)) (by
              rw [hn, Finset.card_pair he]; split_ifs <;> omega)).symm
        have hbF : T.carrier b = F := by
          by_contra hbF
          rw [hpair, Finset.card_pair he, if_neg hbF] at hn
          omega
        have hsum := hpartb s b hbP hb₂
        rw [C.sum_segmentsAt hbP (hpart₄ s hs), hbF,
          Finset.sum_eq_single_of_mem (s := T.tetraComplex.trianglesAt F) F
            (Finset.mem_filter.2 ⟨hi.1, subset_rfl⟩)
            fun G hG hGF ↦ absurd (hcard ((mem_triangles_iff C.manifold).1 hi.1).2 G hG) hGF,
          hpair, Finset.sum_pair he] at hsum
        exact CharTwo.add_eq_zero.1 hsum
      have hrim : ∀ b ∈ C.nodes F, T.carrier b ≠ F →
          ∑ τ ∈ (C.links F).filter (b ⊆ ·), part s τ = g b := fun b hb hbF ↦ by
        obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 ((C.card_linksAt hi.1 hb).trans (if_neg hbF))
        rw [hτ, Finset.sum_singleton, hg b hb τ (hτ.symm ▸ Finset.mem_singleton_self τ)]
      rw [hrim a ha hne, hrim _ hj.2.1 hne']
      exact (C.eq_of_joined (fun τ hτ b hb b' hb' hbτ hb'τ ↦
        (hg b hb τ (Finset.mem_filter.2 ⟨hτ, hbτ⟩)).trans
          (hg b' hb' τ (Finset.mem_filter.2 ⟨hτ, hb'τ⟩)).symm) hj).symm
    · show ∑ F ∈ T.tetraComplex.trianglesAt x.1, d s F x = 0
      by_cases hx : x ∈ C.pattern.pts
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨haP, ha₂, hae⟩ := Finset.mem_filter.1 ha
        rw [← hpartb s a haP ha₂, C.sum_segmentsAt haP (hpart₄ s hs)]
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        rw [show d s F (C.pointOf a) = _ from
          if_pos (TetraComplex.Pattern.isIncidence_of_mem_trianglesAt hx hF),
          C.cellOf_pointOf haP ha₂ hae]
      · exact Finset.sum_eq_zero fun F _ ↦ if_neg fun hi ↦ hx hi.2.1
    · simp only [d]
      split_ifs
      · refine Finset.sum_eq_zero fun τ hτ ↦ Finset.sum_eq_zero fun t ht ↦ absurd ?_ hFs
        obtain ⟨htP, -, hτt, rfl⟩ := Finset.mem_filter.1 ht
        obtain ⟨hτP, -, rfl⟩ := C.mem_links.1 (Finset.mem_filter.1 hτ).1
        exact C.carrier_mono (C.piece.mem_faces.1 hτP).1 (C.piece.mem_faces.1 htP).1 hτt
      · rfl
  have hsum : c = ∑ s ∈ T.tetraComplex.tets, d s := by
    funext F x
    simp only [Finset.sum_apply, d]
    by_cases hi : C.pattern.IsIncidence F x
    · simp only [if_pos hi]
      obtain ⟨a, ha, hne, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hi.1 hi.2.1 hi.2.2
      obtain ⟨τ, hτ⟩ := Finset.card_eq_one.1 ((C.card_linksAt hi.1 ha).trans (if_neg hne))
      have hτ' : τ ∈ (C.links F).filter (a ⊆ ·) := hτ.symm ▸ Finset.mem_singleton_self τ
      obtain ⟨hτl, haτ⟩ := Finset.mem_filter.1 hτ'
      rw [hcell]
      simp only [hτ, Finset.sum_singleton, part]
      rw [← hval₂ hi.1 ha hne, ← hseg hi.1 hτl ha haτ,
        ← hB τ (C.mem_links.1 hτl).1 (C.mem_links.1 hτl).2.1,
        ← Finset.sum_fiberwise_of_maps_to (g := T.carrier) (t := T.tetraComplex.tets)]
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun t _ ↦ and_assoc
      · intro t ht
        obtain ⟨htP, ht₄, -⟩ := Finset.mem_filter.1 ht
        have := C.card_carrier (C.piece.mem_faces.1 htP).1
        exact T.mem_tets.2 ⟨(C.carrier_spec (C.piece.mem_faces.1 htP).1).1, by omega⟩
    · simp [if_neg hi, hc₀ F x hi]
  rw [hsum]
  exact Submodule.sum_mem _ fun s hs ↦ Submodule.mem_iSup_of_mem s
    (Submodule.mem_iSup_of_mem hs (hd s hs))

end IsDiscCut

end Triangulation

end Canon
