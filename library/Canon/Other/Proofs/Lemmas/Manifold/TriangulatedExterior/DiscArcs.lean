import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.RimPotential
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscCut

/-!
# The pattern of a disc cut by a triangulation

Segments joined in a triangle have a side function on the vertices of the subdivision there,
since the triangle is simply connected. Along the rim it changes only at their two ends, so two
families of joined segments do not interleave and the numbered points make a pattern.

## Main definitions

* `Canon.Triangulation.IsDiscCut.pattern`: the pattern.

## Main results

* `Canon.Triangulation.IsDiscCut.exists_faceLabel`: the side function in a triangle.
* `Canon.Triangulation.IsDiscCut.before_add_eq_zero`: arcs do not interleave.
-/

open Set Topology Geometry

noncomputable section

namespace Canon

namespace Triangulation

namespace IsDiscCut

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}
  {K' : SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)
  {a b c σ : Finset (Fin T.numVertices → ℝ)} {F e : Finset (Fin T.numVertices)}
  {S : Finset (Finset (Fin T.numVertices → ℝ))}

include C

open scoped Classical in
/-- A set of points of a triangle closed along its segments has a side function: on the edges of
the subdivision there it changes exactly at the points of the set. -/
theorem exists_faceLabel (hF : F ∈ T.tetraComplex.triangles) (hS : S ⊆ C.nodes F)
    (hlink : ∀ τ ∈ C.links F, ∀ a ∈ C.nodes F, ∀ b ∈ C.nodes F, a ⊆ τ → b ⊆ τ →
      a ∈ S → b ∈ S) :
    ∃ ψ : (Fin T.numVertices → ℝ) → ZMod 2, ∀ σ ∈ K'.faces, T.carrier σ ⊆ F →
      ∀ u w, u ≠ w → σ = {u, w} → ψ u + ψ w = if σ ∈ S then 1 else 0 := by
  obtain ⟨hFf, hF₃⟩ := (mem_triangles_iff C.manifold).1 hF
  set Tf := C.piece.finite.toFinset.filter fun σ ↦ T.carrier σ ⊆ F with hTf
  have hmem : ∀ {σ}, σ ∈ Tf ↔ σ ∈ K'.faces ∧ T.carrier σ ⊆ F := fun {σ} ↦ by simp [hTf]
  let P : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) → ZMod 2 :=
    fun u w ↦ if ({u, w} : Finset _) ∈ S then 1 else 0
  have hnot : ∀ u : Fin T.numVertices → ℝ, ({u} : Finset _) ∉ S := fun u hu ↦ by
    simpa using (C.mem_nodes.1 (hS hu)).2.1
  have hself : ∀ u, P u u = 0 := fun u ↦ by simp [P, hnot]
  have two : ∀ p : ZMod 2, p + p = 0 := fun p ↦ CharTwo.add_self_eq_zero p
  have hP : ∀ σ : Tf, ∀ u v z, u ∈ σ.1 → v ∈ σ.1 → z ∈ σ.1 → P u v + P v z = P u z := by
    rintro ⟨σ, hσ⟩ u v z hu hv hz
    obtain ⟨hσK, hσF⟩ := hmem.1 hσ
    simp only at hu hv hz
    by_cases huv : u = v
    · subst huv; simp [P, hnot]
    by_cases hvz : v = z
    · subst hvz; simp [P, hnot]
    by_cases huz : u = z
    · subst huz
      simp [P, Finset.pair_comm v u, two, hnot]
    have h₃ : ({u, v, z} : Finset _).card = 3 := by simp [huv, hvz, huz]
    have hle : σ.card ≤ 3 := (C.card_carrier hσK).1.trans (hF₃ ▸ Finset.card_le_card hσF)
    obtain rfl : ({u, v, z} : Finset _) = σ := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hu, hv, hz]) (by omega)
    have hσeq : T.carrier {u, v, z} = F := Finset.eq_of_subset_of_card_le hσF
      (by have := (C.card_carrier hσK).1; omega)
    by_cases hl : ({u, v, z} : Finset _) ∈ C.links F
    · obtain ⟨hσP, -, -⟩ := C.mem_links.1 hl
      obtain ⟨p, q, hpq, hp, hq, hp₂, hq₂, hpc, hqc, hall⟩ :=
        (C.piece.mem_faces.1 hσP).2.1.exists_pair C.piece.ne_zero h₃
      have hpair : ({u, v, z} : Finset _).powersetCard 2 = {{u, v}, {v, z}, {u, z}} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · simp [Finset.insert_subset_iff, Finset.mem_powersetCard, huv, hvz, huz]
        · rw [Finset.card_powersetCard, h₃, show Nat.choose 3 2 = 3 from rfl,
            Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩]
          all_goals
            intro e
            have := congrArg (fun s : Finset _ ↦ (u ∈ s, v ∈ s, z ∈ s)) e
            simp [huv, hvz, huz, Ne.symm huv, Ne.symm hvz, Ne.symm huz] at this
      have hsum : ∑ x ∈ ({u, v, z} : Finset _).powersetCard 2,
          (if x ∈ S then (1 : ZMod 2) else 0) = 0 := by
        rw [← Finset.sum_subset (s₁ := {p, q})
          (by simp [Finset.insert_subset_iff, Finset.mem_powersetCard, hp, hp₂, hq, hq₂])
          fun x hx hx' ↦ if_neg fun hxS ↦ hx' ?_, Finset.sum_pair hpq]
        · have hpn := C.mem_nodes_of_link hl hp hp₂ hpc
          have hqn := C.mem_nodes_of_link hl hq hq₂ hqc
          rw [show (if p ∈ S then (1 : ZMod 2) else 0) = if q ∈ S then 1 else 0 from
            if_congr ⟨hlink _ hl p hpn q hqn hp hq, hlink _ hl q hqn p hpn hq hp⟩ rfl rfl, two]
        · obtain ⟨hxs, hx₂⟩ := Finset.mem_powersetCard.1 hx
          simpa using hall x hxs hx₂ (C.piece.mem_faces.1 (C.mem_nodes.1 (hS hxS)).1).2.1
      have hne : ({u, v} : Finset _) ∉ ({{v, z}, {u, z}} : Finset (Finset _)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> intro e <;>
          have := congrArg (fun s : Finset _ ↦ (u ∈ s, v ∈ s)) e <;>
          simp [huv, hvz, huz, Ne.symm huv] at this
      have hne' : ({v, z} : Finset _) ≠ {u, z} := fun e ↦ by
        have := congrArg (v ∈ ·) e
        simp [hvz, Ne.symm huv] at this
      rw [hpair, Finset.sum_insert hne, Finset.sum_pair hne'] at hsum
      simp only [P]
      revert hsum
      generalize (if ({u, v} : Finset _) ∈ S then (1 : ZMod 2) else 0) = i,
        (if ({v, z} : Finset _) ∈ S then (1 : ZMod 2) else 0) = j,
        (if ({u, z} : Finset _) ∈ S then (1 : ZMod 2) else 0) = k
      revert i j k
      decide
    · have hzero : ∀ x ⊆ ({u, v, z} : Finset _), x ∉ S := fun x hx hxS ↦ by
        obtain ⟨hxP, -, -⟩ := C.mem_nodes.1 (hS hxS)
        obtain ⟨hxK, hxc, -⟩ := C.piece.mem_faces.1 hxP
        exact hl (C.mem_links.2 ⟨(C.piece.mem_faces_iff_of_subset hxK hxc hσK hx).1 hxP, h₃,
          hσeq⟩)
      simp [P, hzero, Finset.insert_subset_iff]
  -- the closed simplices of the subdivision in the triangle as tiles
  have hconv : Convex ℝ (closedSimplex F) := convexHull_map_unitVertex F ▸ convex_convexHull ℝ _
  have : ContractibleSpace (closedSimplex F) := hconv.contractibleSpace <| by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
    exact ⟨unitVertex v, convexHull_map_unitVertex F ▸
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))⟩
  have : LocallyPathConnectedSpace (closedSimplex F) := hconv.locallyPathConnectedSpace
  have hcar : ∀ x : closedSimplex F, ∃ s, s ∈ Tf ∧ (x : Fin T.numVertices → ℝ) ∈ openFace s := by
    intro x
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K'
      (x := (x : Fin T.numVertices → ℝ)) (by
        rw [C.isSubdivision.space_eq]
        exact T.geometricComplex.convexHull_subset_space (T.map_mem_faces_geometricComplex.2 hFf)
          (by rw [convexHull_map_unitVertex]; exact x.2))
    exact ⟨s, hmem.2 ⟨hs, C.carrier_subset_of_mem hs hFf hxs x.2⟩, hxs⟩
  choose cx hcx hxc using hcar
  have hne : ∀ σ : Tf, ∃ v, v ∈ σ.1 := fun σ ↦ K'.nonempty_of_mem_faces (hmem.1 σ.2).1
  choose m hm using hne
  have hcx' : ∀ (σ : Tf) (x : closedSimplex F),
      (x : Fin T.numVertices → ℝ) ∈ convexHull ℝ (σ.1 : Set (Fin T.numVertices → ℝ)) →
      m ⟨cx x, hcx x⟩ ∈ σ.1 := fun σ x hx ↦
    face_subset_of_mem (hmem.1 (hcx x)).1 (hmem.1 σ.2).1 (hxc x) hx (hm _)
  obtain ⟨f, hf⟩ := exists_potential_of_closed_tiles
    (A := fun σ : Tf ↦ ((↑) : closedSimplex F → Fin T.numVertices → ℝ) ⁻¹'
      convexHull ℝ (σ.1 : Set (Fin T.numVertices → ℝ)))
    (fun σ ↦ (σ.1.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val)
    (fun x ↦ ⟨⟨cx x, hcx x⟩, openFace_subset_convexHull _ (hxc x)⟩)
    (fun σ ↦ IsInducing.subtypeVal.isPreconnected_image.1 <| by
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (C.convexHull_subset_of_carrier_subset (hmem.1 σ.2).1 (hmem.1 σ.2).2)]
      exact (convex_convexHull ℝ _).isPreconnected)
    (fun u σ ↦ u ∈ σ.1) hm hcx' hP
  refine ⟨fun u ↦ if hu : ({u} : Finset _) ∈ Tf then f ⟨{u}, hu⟩ else 0,
    fun σ hσ hσF u w huw hσe ↦ ?_⟩
  subst hσe
  have hσT : ({u, w} : Finset _) ∈ Tf := hmem.2 ⟨hσ, hσF⟩
  have hsingle : ∀ v ∈ ({u, w} : Finset (Fin T.numVertices → ℝ)),
      ∃ hv : ({v} : Finset _) ∈ Tf,
        f ⟨{v}, hv⟩ + f ⟨{u, w}, hσT⟩ = P v v + P (m ⟨{u, w}, hσT⟩) v := by
    intro v hv
    have hvK := K'.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hvT : ({v} : Finset _) ∈ Tf :=
      hmem.2 ⟨hvK, (C.carrier_mono hvK hσ (Finset.singleton_subset_iff.2 hv)).trans hσF⟩
    have hvF : v ∈ closedSimplex F :=
      C.convexHull_subset_of_carrier_subset hσ hσF (subset_convexHull ℝ _ hv)
    refine ⟨hvT, ?_⟩
    have h₁ := hf ⟨v, hvF⟩ ⟨{v}, hvT⟩ ⟨{u, w}, hσT⟩ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ hv)
    have hm₁ : m ⟨{v}, hvT⟩ = v := Finset.mem_singleton.1 (hm ⟨{v}, hvT⟩)
    have hm₂ : m ⟨cx ⟨v, hvF⟩, hcx _⟩ = v :=
      Finset.mem_singleton.1 (hcx' ⟨{v}, hvT⟩ ⟨v, hvF⟩ (subset_convexHull ℝ _ (by simp)))
    rwa [hm₁, hm₂] at h₁
  obtain ⟨hu, hu'⟩ := hsingle u (by simp)
  obtain ⟨hw, hw'⟩ := hsingle w (by simp)
  simp only [dif_pos hu, dif_pos hw]
  have h₃ := hP ⟨{u, w}, hσT⟩ (m ⟨{u, w}, hσT⟩) u w (hm ⟨{u, w}, hσT⟩) (by simp) (by simp)
  rw [hself, zero_add] at hu'
  rw [hself, zero_add] at hw'
  show f ⟨{u}, hu⟩ + f ⟨{w}, hw⟩ = P u w
  revert hu' hw' h₃
  generalize f ⟨{u}, hu⟩ = i, f ⟨{w}, hw⟩ = j, f ⟨{u, w}, hσT⟩ = k,
    P (m ⟨{u, w}, hσT⟩) u = p, P (m ⟨{u, w}, hσT⟩) w = q, P u w = r
  revert i j k p q r
  decide

/-- The zero on an edge of the subdivision separates its two ends along the edge of the
triangulation; any other is on the same side of both and of it. -/
theorem place_lt_iff (hc : c ∈ C.nodesOn e) (he : e.card = 2) (hσ : σ ∈ K'.faces)
    (hσe : T.carrier σ = e) {u w : Fin T.numVertices → ℝ} (huw : u ≠ w) (hσp : σ = {u, w}) :
    (c = σ → (T.place e (zeroPoint K' h c) < T.place e u ↔
        ¬ T.place e (zeroPoint K' h c) < T.place e w)) ∧
      (c ≠ σ → (T.place e (zeroPoint K' h c) < T.place e u ↔
          T.place e (zeroPoint K' h c) < T.place e w) ∧
        ∀ y ∈ openFace σ, (T.place e (zeroPoint K' h c) < T.place e u ↔
          T.place e (zeroPoint K' h c) < T.place e y)) := by
  obtain ⟨hcP, hc₂, hce⟩ := C.mem_nodesOn.1 hc
  obtain ⟨hcK, -, -⟩ := C.piece.mem_faces.1 hcP
  have hlin : ∀ (r s : ℝ) (x y : Fin T.numVertices → ℝ),
      T.place e (r • x + s • y) = r * T.place e x + s * T.place e y := fun r s x y ↦ by
    simp [place, Finset.sum_add_distrib, Finset.mul_sum]
  have hsub := C.convexHull_subset_of_carrier_subset hσ hσe.subset
  have hcsub := C.convexHull_subset_of_carrier_subset hcK hce.subset
  subst hσp
  have hu : u ∈ closedSimplex e := hsub (subset_convexHull ℝ _ (by simp))
  have hw : w ∈ closedSimplex e := hsub (subset_convexHull ℝ _ (by simp))
  have hne : T.place e u ≠ T.place e w := fun h ↦ huw (eq_of_place_eq he hu hw h)
  have hopen : ∀ y ∈ openFace ({u, w} : Finset _), ∃ r s : ℝ,
      0 < r ∧ 0 < s ∧ r + s = 1 ∧ T.place e y = r * T.place e u + s * T.place e w := by
    rintro y ⟨g, hg, hg₁, rfl⟩
    rw [Finset.sum_pair huw] at hg₁ ⊢
    exact ⟨g u, g w, hg u (by simp), hg w (by simp), hg₁, hlin _ _ _ _⟩
  constructor
  · rintro rfl
    obtain ⟨r, s, hr, hs, hrs, hy⟩ := hopen _ (C.zeroPoint_spec hcP).1
    obtain rfl : r = 1 - s := by linarith
    rw [hy]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · constructor <;> intro h' <;> nlinarith
    · constructor <;> intro h' <;> nlinarith
  · intro hcσ
    have hout : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s = 1 →
        T.place e (zeroPoint K' h c) ≠ r * T.place e u + s * T.place e w := by
      intro r s hr hs hrs heq
      have hz : r • u + s • w ∈
          convexHull ℝ (({u, w} : Finset _) : Set (Fin T.numVertices → ℝ)) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          hr hs hrs
      have := eq_of_place_eq he (hcsub (openFace_subset_convexHull c (C.zeroPoint_spec hcP).1))
        (hsub hz) (heq.trans (hlin r s u w).symm)
      refine hcσ (Finset.eq_of_subset_of_card_le
        (face_subset_of_mem hcK hσ (C.zeroPoint_spec hcP).1 (this ▸ hz)) ?_)
      rw [Finset.card_pair huw, hc₂]
    set p := T.place e (zeroPoint K' h c)
    set pu := T.place e u
    set pw := T.place e w
    have hbetween : ¬ (min pu pw ≤ p ∧ p ≤ max pu pw) := by
      rintro ⟨h₁, h₂⟩
      have hd : pu - pw ≠ 0 := sub_ne_zero.2 hne
      refine hout ((p - pw) / (pu - pw)) ((pu - p) / (pu - pw)) ?_ ?_
        (by field_simp; ring) (by field_simp; ring)
      all_goals
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le] at h₁
          rw [max_eq_right hlt.le] at h₂
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · rw [min_eq_right hgt.le] at h₁
          rw [max_eq_left hgt.le] at h₂
          exact div_nonneg (by linarith) (by linarith)
    have hside : (p < pu ∧ p < pw) ∨ (pu < p ∧ pw < p) := by
      by_cases h₁ : min pu pw ≤ p
      · exact .inr (max_lt_iff.1 (lt_of_not_ge fun h₂ ↦ hbetween ⟨h₁, h₂⟩))
      · exact .inl (lt_min_iff.1 (lt_of_not_ge h₁))
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> intro h' <;>
        first | assumption | linarith
    · obtain ⟨r, s, hr, hs, hrs, hy⟩ := hopen y hy
      obtain rfl : r = 1 - s := by linarith
      rw [hy]
      rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> intro h' <;> nlinarith

open scoped Classical in
/-- Along an edge a side function counts the points of its set. -/
theorem label_along_edge (hF : F ∈ T.tetraComplex.triangles) (heF : e ⊆ F) (he : e.card = 2)
    (hS : S ⊆ C.nodes F) {ψ : (Fin T.numVertices → ℝ) → ZMod 2}
    (hψ : ∀ σ ∈ K'.faces, T.carrier σ ⊆ F → ∀ u w, u ≠ w → σ = {u, w} →
      ψ u + ψ w = if σ ∈ S then 1 else 0)
    {p q : Fin T.numVertices} (hpq : p < q) (hepq : e = {p, q}) :
    (∀ u, {u} ∈ K'.faces → T.carrier {u} ⊆ e → ψ u + ψ (unitVertex p) =
        (({c ∈ S | T.carrier c = e ∧
          T.place e (zeroPoint K' h c) < T.place e u}).card : ZMod 2)) ∧
      ψ (unitVertex q) + ψ (unitVertex p) = (({c ∈ S | T.carrier c = e}).card : ZMod 2) := by
  have hnodes : ∀ c ∈ S, T.carrier c = e → c ∈ C.nodesOn e := fun c hc hce ↦
    C.mem_nodesOn.2 ⟨(C.mem_nodes.1 (hS hc)).1, (C.mem_nodes.1 (hS hc)).2.1, hce⟩
  let L : (Fin T.numVertices → ℝ) → ZMod 2 := fun u ↦
    (({c ∈ S | T.carrier c = e ∧ T.place e (zeroPoint K' h c) < T.place e u}).card : ZMod 2)
  let g : (Fin T.numVertices → ℝ) → ZMod 2 := fun u ↦ ψ u + L u
  have hff : e ∈ T.complex.faces := (T.complex.isRelLowerSet_faces
    ((mem_triangles_iff C.manifold).1 hF).1).2 heF (Finset.card_pos.1 (by omega))
  have hedge : ∀ σ ∈ K'.faces, T.carrier σ ⊆ e → ∀ u ∈ σ, ∀ w ∈ σ, g u = g w := by
    intro σ hσ hσe u hu w hw
    by_cases huw : u = w
    · rw [huw]
    obtain rfl : σ = {u, w} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hu, hw]) (by
        rw [Finset.card_pair huw]
        exact (C.card_carrier hσ).1.trans ((Finset.card_le_card hσe).trans he.le))).symm
    have hce : T.carrier {u, w} = e := Finset.eq_of_subset_of_card_le hσe
      (by have := (C.card_carrier hσ).1; rw [Finset.card_pair huw] at this; omega)
    have hL : L u + L w = if ({u, w} : Finset _) ∈ S then 1 else 0 := by
      simp only [L, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
      rw [← Finset.sum_ite_eq' S ({u, w} : Finset _) fun _ ↦ (1 : ZMod 2)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      by_cases hc' : T.carrier c = e
      · obtain ⟨h₁, h₂⟩ := C.place_lt_iff (hnodes c hc hc') he hσ hce huw rfl
        by_cases hcσ : c = {u, w}
        · have := h₁ hcσ
          simp only [hc', true_and, if_pos hcσ]
          by_cases hw' : T.place e (zeroPoint K' h c) < T.place e w
          · rw [if_neg (fun hh ↦ this.1 hh hw'), if_pos hw', zero_add]
          · rw [if_pos (this.2 hw'), if_neg hw', add_zero]
        · simp only [hc', true_and, if_neg hcσ, if_congr (h₂ hcσ).1 rfl rfl]
          exact CharTwo.add_self_eq_zero _
      · rw [if_neg fun hh : c = ({u, w} : Finset _) ↦ hc' (hh ▸ hce)]
        simp [hc']
    have h₁ := hψ _ hσ (hσe.trans heF) u w huw rfl
    simp only [g]
    revert h₁ hL
    generalize ψ u = i, ψ w = j, L u = k, L w = l,
      (if ({u, w} : Finset _) ∈ S then (1 : ZMod 2) else 0) = m
    revert i j k l m
    decide
  -- so it is constant on the closed edge
  set Te := C.piece.finite.toFinset.filter fun σ ↦ T.carrier σ ⊆ e with hTe
  let A : ZMod 2 → Set (Fin T.numVertices → ℝ) := fun i ↦
    ⋃ σ ∈ Te.filter (fun σ ↦ ∀ v ∈ σ, g v = i), convexHull ℝ (σ : Set (Fin T.numVertices → ℝ))
  have hAcl : ∀ i, IsClosed (A i) := fun i ↦
    isClosed_biUnion_finset fun σ _ ↦ σ.finite_toSet.isClosed_convexHull ℝ
  have hmemA : ∀ u, ({u} : Finset _) ∈ K'.faces → T.carrier {u} ⊆ e → u ∈ A (g u) :=
    fun u hu hue ↦ mem_iUnion₂.2 ⟨{u}, by simp [hTe, hu, hue], by simp⟩
  have hcover : closedSimplex e ⊆ A 0 ∪ A 1 := fun y hy ↦ by
    obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openFace K' (x := y) (by
      rw [C.isSubdivision.space_eq]
      exact T.geometricComplex.convexHull_subset_space (T.map_mem_faces_geometricComplex.2 hff)
        (convexHull_map_unitVertex e ▸ hy))
    have hσe := C.carrier_subset_of_mem hσ hff hyσ hy
    obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hσ
    have hall : ∀ w ∈ σ, g w = g v := fun w hw ↦ hedge σ hσ hσe w hw v hv
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (g v) with e' | e'
    · exact .inl (mem_iUnion₂.2 ⟨σ, Finset.mem_filter.2
        ⟨by simp [hTe, hσ, hσe], fun w hw ↦ (hall w hw).trans e'⟩,
        openFace_subset_convexHull σ hyσ⟩)
    · exact .inr (mem_iUnion₂.2 ⟨σ, Finset.mem_filter.2
        ⟨by simp [hTe, hσ, hσe], fun w hw ↦ (hall w hw).trans e'⟩,
        openFace_subset_convexHull σ hyσ⟩)
  have hp : p ∈ e := by simp [hepq]
  have hq : q ∈ e := by simp [hepq]
  have hunit : ∀ v ∈ e, ({unitVertex v} : Finset _) ∈ K'.faces ∧
      T.carrier {unitVertex v} ⊆ e := fun v hv ↦ by
    obtain ⟨h₁, h₂⟩ := C.carrier_singleton ((T.complex.isRelLowerSet_faces hff).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    exact ⟨h₁, h₂ ▸ Finset.singleton_subset_iff.2 hv⟩
  have hconst : ∀ u, ({u} : Finset _) ∈ K'.faces → T.carrier {u} ⊆ e →
      g u = g (unitVertex p) := by
    intro u hu hue
    by_contra hne
    have hmem : ∀ i, (g u = i ∨ g (unitVertex p) = i) → (closedSimplex e ∩ A i).Nonempty := by
      rintro i (rfl | rfl)
      · exact ⟨u, C.convexHull_subset_of_carrier_subset hu hue (subset_convexHull ℝ _ (by simp)),
          hmemA u hu hue⟩
      · exact ⟨_, C.convexHull_subset_of_carrier_subset (hunit p hp).1 (hunit p hp).2
          (subset_convexHull ℝ _ (by simp)), hmemA _ (hunit p hp).1 (hunit p hp).2⟩
    have hboth : ∀ i, g u = i ∨ g (unitVertex p) = i := by
      revert hne
      generalize g u = i, g (unitVertex p) = j
      revert i j
      decide
    obtain ⟨y, -, h₀, h₁⟩ := isPreconnected_closed_iff.1
      (convexHull_map_unitVertex e ▸ (convex_convexHull ℝ _).isPreconnected) _ _ (hAcl 0) (hAcl 1)
      hcover (hmem 0 (hboth 0)) (hmem 1 (hboth 1))
    obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 h₀
    obtain ⟨σ', hσ', hyσ'⟩ := mem_iUnion₂.1 h₁
    simp only [hTe, Finset.mem_filter, Set.Finite.mem_toFinset] at hσ hσ'
    obtain ⟨ρ, hρ, -, hyρ⟩ := exists_mem_openFace hyσ
    have hρK := K'.down_closed hσ.1.1 hρ
      (Finset.nonempty_iff_ne_empty.2 fun e' ↦ by subst e'; simp [openFace] at hyρ)
    obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hρK
    have e₀ := hσ.2 v (hρ hv)
    have e₁ := hσ'.2 v (face_subset_of_mem hρK hσ'.1.1 hyρ hyσ' hv)
    rw [e₀] at e₁
    exact zero_ne_one e₁
  have hplace : ∀ x ∈ closedSimplex e, 0 ≤ T.place e x ∧ T.place e x ≤ 1 := fun x hx ↦ by
    rw [hepq, place_eq hpq]
    exact ⟨hx.1.1 q, (Finset.single_le_sum (fun v _ ↦ hx.1.1 v) (Finset.mem_univ q)).trans_eq
      hx.1.2⟩
  have hzero : ∀ c ∈ S, T.carrier c = e → zeroPoint K' h c ∈ closedSimplex e := fun c hc hce ↦ by
    have hcP := (C.mem_nodes.1 (hS hc)).1
    exact C.convexHull_subset_of_carrier_subset (C.piece.mem_faces.1 hcP).1 hce.subset
      (openFace_subset_convexHull c (C.zeroPoint_spec hcP).1)
  have hLp : L (unitVertex p) = 0 := by
    suffices hnone : {c ∈ S | T.carrier c = e ∧
        T.place e (zeroPoint K' h c) < T.place e (unitVertex p)} = ∅ by simp [L, hnone]
    refine Finset.filter_eq_empty_iff.2 fun c hc ⟨hce, hlt⟩ ↦ ?_
    have := (hplace _ (hzero c hc hce)).1
    rw [hepq, place_eq hpq, place_eq hpq, unitVertex_apply, if_neg hpq.ne'] at hlt
    rw [hepq, place_eq hpq] at this
    linarith
  have hLq : L (unitVertex q) = (({c ∈ S | T.carrier c = e}).card : ZMod 2) := by
    simp only [L]
    congr 2
    refine Finset.filter_congr fun c hc ↦ and_iff_left_of_imp fun hce ↦ ?_
    have hq₁ : T.place e (unitVertex q) = 1 := by
      rw [hepq, place_eq hpq, unitVertex_apply, if_pos rfl]
    rw [hq₁]
    refine lt_of_le_of_ne (hplace _ (hzero c hc hce)).2 fun heq ↦ ?_
    have hcP := (C.mem_nodes.1 (hS hc)).1
    have hqc := eq_of_place_eq he (hzero c hc hce)
      (C.convexHull_subset_of_carrier_subset (hunit q hq).1 (hunit q hq).2
        (subset_convexHull ℝ _ (by simp))) (heq.trans hq₁.symm)
    have := congrArg Finset.card (face_eq_of_mem_openFace (C.piece.mem_faces.1 hcP).1
      (hunit q hq).1 (C.zeroPoint_spec hcP).1 (by rw [hqc, openFace_singleton]; rfl))
    rw [(C.mem_nodes.1 (hS hc)).2.1, Finset.card_singleton] at this
    omega
  have hfin : ∀ i j k : ZMod 2, i + k = j → i + j = k := by decide
  refine ⟨fun u hu hue ↦ hfin _ _ _ ?_, hfin _ _ _ ?_⟩
  · have := hconst u hu hue
    simp only [g, hLp, add_zero] at this
    exact this
  · have := hconst _ (hunit q hq).1 (hunit q hq).2
    simp only [g, hLp, add_zero, hLq] at this
    exact this

/-- The other end of the arc at a point on the rim of a triangle. -/
def endAt (F : Finset (Fin T.numVertices)) (a : Finset (Fin T.numVertices → ℝ)) :
    Finset (Fin T.numVertices → ℝ) := by
  classical
  exact if hb : ∃ b, b ≠ a ∧ T.carrier b ≠ F ∧ C.Joined F a b then hb.choose else a

/-- The other end is a different point on the rim, joined to the first. -/
theorem endAt_spec (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) :
    C.endAt F a ≠ a ∧ T.carrier (C.endAt F a) ≠ F ∧ C.Joined F a (C.endAt F a) := by
  have hex := (C.existsUnique_end hF ha hne).exists
  simp only [endAt, dif_pos hex]
  exact hex.choose_spec

/-- A point on the rim joined to another is it or its other end. -/
theorem eq_or_eq_endAt (hF : F ∈ T.tetraComplex.triangles) (hne : T.carrier a ≠ F)
    (hne' : T.carrier b ≠ F) (hab : C.Joined F a b) : b = a ∨ b = C.endAt F a := by
  by_cases hba : b = a
  · exact .inl hba
  · have ha := hab.1
    exact .inr ((C.existsUnique_end hF ha hne).unique ⟨hba, hne', hab⟩ (C.endAt_spec hF ha hne))

/-- A point on the rim of a triangle is on an edge. -/
theorem card_carrier_of_rim (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) : (T.carrier a).card = 2 := by
  obtain ⟨haP, ha₂, haF⟩ := C.mem_nodes.1 ha
  have h₁ := (C.card_carrier (C.piece.mem_faces.1 haP).1).1
  have h₂ := Finset.card_lt_card (haF.ssubset_of_ne hne)
  rw [((mem_triangles_iff C.manifold).1 hF).2] at h₂
  omega

open scoped Classical in
/-- Two arcs of a triangle do not interleave on its rim. -/
theorem before_add_eq_zero (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (haF : T.carrier a ≠ F) (hb : b ∈ C.nodes F) (hbF : T.carrier b ≠ F) (hba : b ≠ a)
    (hbe : b ≠ C.endAt F a) :
    TetraComplex.before F (C.pointOf a) (C.pointOf b) +
      TetraComplex.before F (C.pointOf (C.endAt F a)) (C.pointOf b) +
      TetraComplex.before F (C.pointOf a) (C.pointOf (C.endAt F b)) +
      TetraComplex.before F (C.pointOf (C.endAt F a)) (C.pointOf (C.endAt F b)) = 0 := by
  obtain ⟨hF', hF₃⟩ := (mem_triangles_iff C.manifold).1 hF
  obtain ⟨hea, heaF, hja⟩ := C.endAt_spec hF ha haF
  obtain ⟨heb, hebF, hjb⟩ := C.endAt_spec hF hb hbF
  set S := (C.nodes F).filter fun c ↦ C.Joined F a c with hSdef
  have hSn : S ⊆ C.nodes F := Finset.filter_subset _ _
  have hmemS : ∀ {c}, c ∈ S ↔ C.Joined F a c := fun {c} ↦ by
    simp only [hSdef, Finset.mem_filter]
    exact ⟨fun hc ↦ hc.2, fun hc ↦ ⟨hc.2.1, hc⟩⟩
  obtain ⟨ψ, hψ⟩ := C.exists_faceLabel hF hSn fun τ hτ c hc d hd hcτ hdτ hcS ↦
    hmemS.2 (C.joined_trans (hmemS.1 hcS) (C.joined_of_link hτ hcτ hdτ hc hd))
  -- off the first arc the two ends of an edge, and all those along the second, are on one side
  have hends : ∀ c ∈ C.nodes F, c ∉ S → ∀ u ∈ c, ∀ w ∈ c, ψ u = ψ w := by
    intro c hc hcS u hu w hw
    by_cases huw : u = w
    · rw [huw]
    obtain ⟨hcP, hc₂, hcF⟩ := C.mem_nodes.1 hc
    have := hψ c (C.piece.mem_faces.1 hcP).1 hcF u w huw (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hu, hw]) (by rw [hc₂, Finset.card_pair huw])).symm
    rw [if_neg hcS] at this
    exact CharTwo.add_eq_zero.1 this
  have hval : ∀ c, ∃ i, c ∈ C.nodes F → c ∉ S → ∀ u ∈ c, ψ u = i := fun c ↦ by
    by_cases hc : c ∈ C.nodes F ∧ c ∉ S
    · obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces
        (C.piece.mem_faces.1 (C.mem_nodes.1 hc.1).1).1
      exact ⟨ψ v, fun _ _ u hu ↦ hends c hc.1 hc.2 u hu v hv⟩
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hc⟩
  choose side hside using hval
  have hbS : b ∉ S := fun hS ↦ (C.eq_or_eq_endAt hF haF hbF (hmemS.1 hS)).elim hba hbe
  have hconst : ∀ c, C.Joined F b c → c ∉ S := fun c hc hcS ↦
    hbS (hmemS.2 (C.joined_trans (hmemS.1 hcS) (C.joined_symm hc)))
  have hsame : side b = side (C.endAt F b) := by
    have key : ∀ τ ∈ C.links F, ∀ c ∈ C.nodes F, ∀ d ∈ C.nodes F, c ⊆ τ → d ⊆ τ →
        (if C.Joined F b c then side c else 0) = if C.Joined F b d then side d else 0 := by
      intro τ hτ c hc d hd hcτ hdτ
      have hcd := C.joined_of_link hτ hcτ hdτ hc hd
      by_cases hbc : C.Joined F b c
      · have hbd := C.joined_trans hbc hcd
        rw [if_pos hbc, if_pos hbd]
        obtain ⟨z, hz⟩ : (c ∩ d).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_union_add_card_inter c d
          have := Finset.card_le_card (Finset.union_subset hcτ hdτ)
          rw [(C.mem_links.1 hτ).2.1] at this
          have := (C.mem_nodes.1 hc).2.1
          have := (C.mem_nodes.1 hd).2.1
          omega
        rw [Finset.mem_inter] at hz
        rw [← hside c hc (hconst c hbc) z hz.1, ← hside d hd (hconst d hbd) z hz.2]
      · rw [if_neg hbc, if_neg fun hbd ↦ hbc (C.joined_trans hbd (C.joined_symm hcd))]
    have := C.eq_of_joined key hjb
    rwa [if_pos (C.joined_refl hb), if_pos hjb] at this
  -- the points of the set on the rim
  have hcount : ∀ (e : Finset (Fin T.numVertices)) (Q : Finset (Fin T.numVertices → ℝ) → Prop),
      e.card = 2 → (({c ∈ S | T.carrier c = e ∧ Q c}).card : ZMod 2) =
        (if T.carrier a = e ∧ Q a then 1 else 0) +
          if T.carrier (C.endAt F a) = e ∧ Q (C.endAt F a) then 1 else 0 := by
    intro e Q he
    rw [← Finset.sum_pair (f := fun c ↦ if T.carrier c = e ∧ Q c then (1 : ZMod 2) else 0) hea.symm,
      Finset.sum_boole]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hc, hce, hQ⟩ ↦ ⟨C.eq_or_eq_endAt hF haF
      (fun e' ↦ by rw [hce] at e'; rw [e', hF₃] at he; omega) (hmemS.1 hc), hce, hQ⟩, ?_⟩
    rintro ⟨rfl | rfl, hrest⟩
    exacts [⟨hmemS.2 (C.joined_refl ha), hrest⟩, ⟨hmemS.2 hja, hrest⟩]
  have hrank : ∀ {c d}, c ∈ C.nodes F → d ∈ C.nodes F → T.carrier c = T.carrier d →
      (C.rank c < C.rank d ↔ T.place (T.carrier d) (zeroPoint K' h c) <
        T.place (T.carrier d) (zeroPoint K' h d)) := fun {c d} hc hd he ↦
    C.rank_lt_iff (C.mem_nodesOn.2 ⟨(C.mem_nodes.1 hc).1, (C.mem_nodes.1 hc).2.1, he⟩)
      (C.mem_nodesOn.2 ⟨(C.mem_nodes.1 hd).1, (C.mem_nodes.1 hd).2.1, rfl⟩)
  have hpt : ∀ {c d}, c ∈ C.nodes F → d ∈ C.nodes F → T.carrier d ≠ F → c ≠ d →
      C.pointOf c ≠ C.pointOf d := fun {c d} hc hd hdF hne he ↦
    hne (C.eq_of_pointOf_eq (C.mem_nodes.1 hc).1 (C.mem_nodes.1 hd).1 (C.mem_nodes.1 hc).2.1
      (C.mem_nodes.1 hd).2.1 ((congrArg (fun x ↦ x.1.card) he).trans
        (C.card_carrier_of_rim hF hd hdF)) he)
  have key : ∀ d, d ∈ C.nodes F → T.carrier d ≠ F → d ∉ S → d ≠ a → d ≠ C.endAt F a →
      TetraComplex.before F (C.pointOf a) (C.pointOf d) +
        TetraComplex.before F (C.pointOf (C.endAt F a)) (C.pointOf d) =
      side d + ψ (unitVertex (F.min' (Finset.card_pos.1 (by omega)))) := by
    intro d hd hdF hdS hda hde
    refine TetraComplex.before_add_before_eq (x := C.pointOf a)
      (x' := C.pointOf (C.endAt F a)) (z := C.pointOf d) hF₃ (C.mem_nodes.1 ha).2.2
      (C.card_carrier_of_rim hF ha haF) (C.mem_nodes.1 hja.2.1).2.2
      (C.card_carrier_of_rim hF hja.2.1 heaF) (C.mem_nodes.1 hd).2.2
      (C.card_carrier_of_rim hF hd hdF) (hpt hd ha haF hda) (hpt hd hja.2.1 heaF hde)
      (fun v ↦ ψ (unitVertex v)) (side d) (fun p hp q hq hpq ↦ ?_) (fun p hp q hq hpq hz ↦ ?_)
    · have h₁ := (C.label_along_edge hF (e := {p, q}) (by simp [Finset.insert_subset_iff, hp, hq])
        (Finset.card_pair hpq.ne) hSn hψ hpq rfl).2
      have h₂ := hcount {p, q} (fun _ ↦ True) (Finset.card_pair hpq.ne)
      simp only [and_true] at h₂
      rw [h₂] at h₁
      simp only [pointOf]
      have solve : ∀ i j k : ZMod 2, i + j = k → i = j + k := by decide
      exact solve _ _ _ h₁
    · obtain ⟨hdP, hd₂, -⟩ := C.mem_nodes.1 hd
      obtain ⟨hdK, -, -⟩ := C.piece.mem_faces.1 hdP
      simp only [pointOf] at hz ⊢
      obtain ⟨u, w, huw, hduw⟩ := Finset.card_eq_two.1 hd₂
      have hu : u ∈ d := by simp [hduw]
      have huK := K'.down_closed hdK (Finset.singleton_subset_iff.2 hu)
        (Finset.singleton_nonempty u)
      have h₁ := (C.label_along_edge hF (e := {p, q}) (by simp [Finset.insert_subset_iff, hp, hq])
        (Finset.card_pair hpq.ne) hSn hψ hpq rfl).1 u huK
        (hz ▸ C.carrier_mono huK hdK (Finset.singleton_subset_iff.2 hu))
      rw [hcount {p, q} _ (Finset.card_pair hpq.ne), hside d hd hdS u hu] at h₁
      have hflip : ∀ c ∈ S, ((T.carrier c = T.carrier d ∧ C.rank c < C.rank d) ↔
          (T.carrier c = {p, q} ∧
            T.place {p, q} (zeroPoint K' h c) < T.place {p, q} u)) := by
        intro c hc
        rw [← hz]
        refine and_congr_right fun hce ↦ ?_
        rw [hrank (hSn hc) hd hce]
        exact (((C.place_lt_iff (C.mem_nodesOn.2 ⟨(C.mem_nodes.1 (hSn hc)).1,
          (C.mem_nodes.1 (hSn hc)).2.1, hce⟩) (C.card_carrier_of_rim hF hd hdF) hdK rfl huw
          hduw).2 fun e' ↦ hdS (e' ▸ hc)).2 _ (C.zeroPoint_spec hdP).1).symm
      refine Eq.trans (?_ : side d = _) (congrArg₂ _ rfl (congrArg₂ _
        (if_congr (hflip a (hmemS.2 (C.joined_refl ha))) rfl rfl).symm
        (if_congr (hflip _ (hmemS.2 hja)) rfl rfl).symm))
      have solve : ∀ i j k : ZMod 2, i + j = k → i = j + k := by decide
      exact solve _ _ _ h₁
  have h₁ := key b hb hbF hbS hba hbe
  have h₂ := key _ hjb.2.1 hebF (hconst _ hjb)
    (fun e ↦ hbS (hmemS.2 (C.joined_symm (e ▸ hjb))))
    (fun e ↦ hbS (hmemS.2 (C.joined_trans hja (C.joined_symm (e ▸ hjb)))))
  rw [add_assoc (TetraComplex.before F (C.pointOf a) (C.pointOf b) + _), h₁, h₂, hsame]
  exact CharTwo.add_self_eq_zero _

open scoped Classical in
/-- The cell of a numbered point. -/
def cellOf (x : Finset (Fin T.numVertices) × ℤ) : Finset (Fin T.numVertices → ℝ) :=
  if hex : ∃ a ∈ C.piece.faces.filter (fun a ↦ a.card = 2 ∧ (T.carrier a).card = 2),
      C.pointOf a = x then hex.choose else ∅

/-- The cell of the numbered point of a cell on an edge. -/
theorem cellOf_pointOf (ha : a ∈ C.piece.faces) (ha₂ : a.card = 2)
    (hae : (T.carrier a).card = 2) : C.cellOf (C.pointOf a) = a := by
  classical
  have hex : ∃ b ∈ C.piece.faces.filter (fun b ↦ b.card = 2 ∧ (T.carrier b).card = 2),
      C.pointOf b = C.pointOf a := ⟨a, by simp [ha, ha₂, hae], rfl⟩
  simp only [cellOf, dif_pos hex]
  generalize hb' : hex.choose = b
  obtain ⟨hb, he⟩ := hb' ▸ hex.choose_spec
  obtain ⟨hbP, hb₂, hbe⟩ := Finset.mem_filter.1 hb
  exact C.eq_of_pointOf_eq hbP ha hb₂ ha₂ hbe he

/-- The points on the edges. -/
def edgePoints : Finset (Finset (Fin T.numVertices) × ℤ) :=
  (C.piece.faces.filter fun a ↦ a.card = 2 ∧ (T.carrier a).card = 2).image C.pointOf

/-- A numbered point on the rim of a triangle comes from a point on that rim. -/
theorem exists_rim_of_mem_edgePoints (hF : F ∈ T.tetraComplex.triangles)
    {x : Finset (Fin T.numVertices) × ℤ} (hx : x ∈ C.edgePoints) (hxF : x.1 ⊆ F) :
    ∃ a, a ∈ C.nodes F ∧ T.carrier a ≠ F ∧ C.pointOf a = x ∧ C.cellOf x = a := by
  classical
  simp only [edgePoints, Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨a, ⟨ha, ha₂, hae⟩, rfl⟩ := hx
  refine ⟨a, C.mem_nodes.2 ⟨ha, ha₂, hxF⟩, fun e ↦ ?_, rfl, C.cellOf_pointOf ha ha₂ hae⟩
  rw [e, ((mem_triangles_iff C.manifold).1 hF).2] at hae
  omega

/-- A point on the rim of a triangle gives a numbered point. -/
theorem pointOf_mem_edgePoints (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) : C.pointOf a ∈ C.edgePoints := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
    ⟨(C.mem_nodes.1 ha).1, (C.mem_nodes.1 ha).2.1, C.card_carrier_of_rim hF ha hne⟩)

/-- The pattern of a disc cut by a triangulation. -/
def pattern : T.tetraComplex.Pattern where
  pts := C.edgePoints
  partner F x := C.pointOf (C.endAt F (C.cellOf x))
  mem_edges x hx := by
    classical
    simp only [edgePoints, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨a, ⟨ha, -, hae⟩, rfl⟩ := hx
    exact (mem_edges_iff C.manifold).2 ⟨(C.carrier_spec (C.piece.mem_faces.1 ha).1).1, hae⟩
  partner_mem F hF x hx hxF := by
    obtain ⟨a, ha, haF, -, hcell⟩ := C.exists_rim_of_mem_edgePoints hF hx hxF
    obtain ⟨-, h₂, h₃⟩ := C.endAt_spec hF ha haF
    rw [hcell]
    exact C.pointOf_mem_edgePoints hF h₃.2.1 h₂
  partner_subset F hF x hx hxF := by
    obtain ⟨a, ha, haF, -, hcell⟩ := C.exists_rim_of_mem_edgePoints hF hx hxF
    rw [hcell]
    exact (C.mem_nodes.1 (C.endAt_spec hF ha haF).2.2.2.1).2.2
  partner_partner F hF x hx hxF := by
    obtain ⟨a, ha, haF, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hF hx hxF
    obtain ⟨h₁, h₂, h₃⟩ := C.endAt_spec hF ha haF
    obtain ⟨hP, hc, -⟩ := C.mem_nodes.1 h₃.2.1
    rw [hcell, C.cellOf_pointOf hP hc (C.card_carrier_of_rim hF h₃.2.1 h₂)]
    exact congrArg C.pointOf
      ((C.eq_or_eq_endAt hF h₂ haF (C.joined_symm h₃)).resolve_left (Ne.symm h₁)).symm
  partner_ne F hF x hx hxF := by
    obtain ⟨a, ha, haF, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hF hx hxF
    obtain ⟨h₁, h₂, h₃⟩ := C.endAt_spec hF ha haF
    rw [hcell]
    intro he
    obtain ⟨hP, hc, -⟩ := C.mem_nodes.1 h₃.2.1
    exact h₁ (C.eq_of_pointOf_eq hP (C.mem_nodes.1 ha).1 hc (C.mem_nodes.1 ha).2.1
      (C.card_carrier_of_rim hF h₃.2.1 h₂) he)
  noncrossing F hF x hx hxF z hz hzF hzx hzp := by
    obtain ⟨a, ha, haF, rfl, hcell⟩ := C.exists_rim_of_mem_edgePoints hF hx hxF
    obtain ⟨b, hb, hbF, rfl, hcell'⟩ := C.exists_rim_of_mem_edgePoints hF hz hzF
    rw [hcell] at hzp ⊢
    rw [hcell']
    exact C.before_add_eq_zero hF ha haF hb hbF (fun e ↦ hzx (e ▸ rfl)) fun e ↦ hzp (e ▸ rfl)

end IsDiscCut

end Triangulation

end Canon
