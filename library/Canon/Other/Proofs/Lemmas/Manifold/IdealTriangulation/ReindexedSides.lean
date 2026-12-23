import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideOrder
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleInverse
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TurnFaces

/-!
# The sides of re-indexed isotopic triangulations

A homeomorphism isotopic to the identity that matches the edges of two triangulations matches,
after turning the faces of one of them, the sides of the faces, keeping the order along each side.
It keeps each boundary edge and the order along it.

## Main results

* `Canon.IdealTriangulation.exists_sideMaps`: the sides and the order along them.
* `Canon.IdealTriangulation.lt_of_isIsotopicToId_of_isBoundary`: the order along boundary edges.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

/-- An injective continuous self map of a surface takes interior points to interior points. -/
lemma MarkedSurface.mapsTo_interior_of_injective {S : MarkedSurface} {f : S.carrier → S.carrier}
    (hc : Continuous f) (hi : Injective f) : MapsTo f S.interior S.interior := fun x hx => by
  set e := extChartAt (𝓡∂ 2) x
  have hxt : e x ∈ _root_.interior e.target := ModelWithCorners.isInteriorPoint_iff.1 hx
  have h := isInteriorPoint_of_plane_injOn (γ := f ∘ e.symm) isOpen_interior
    (hc.comp_continuousOn ((continuousOn_extChartAt_symm x).mono interior_subset))
    (hi.comp_injOn (e.symm.injOn.mono interior_subset)) hxt
  rwa [comp_apply, e.left_inv (mem_extChartAt_source x)] at h

namespace IdealTriangulation

variable {S : MarkedSurface} {T T' : IdealTriangulation S}

/-- **The sides of re-indexed isotopic triangulations.** After turning the faces of the one, a
homeomorphism isotopic to the identity that matches the edges takes each side to the matched side,
forwards. -/
theorem exists_sideMaps {τ : Fin T'.numEdges ≃ Fin T.numEdges} {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ)
    (he : ∀ i, φ '' (T'.edge i).inner = (T.edge (τ i)).inner) :
    ∃ (d : Fin T.numFaces → Fin 3) (π : Fin T'.numFaces ≃ Fin T.numFaces),
      (∀ g k, τ (T'.side g k) = (T.turnFaces d).side (π g) k) ∧
      (∀ g k, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        φ (T'.face g (sidePath k s)) = (T.turnFaces d).face (π g) (sidePath k t)) ∧
      ∀ g k, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
        φ (T'.face g (sidePath k s)) = (T.turnFaces d).face (π g) (sidePath k t) →
        φ (T'.face g (sidePath k s')) = (T.turnFaces d).face (π g) (sidePath k t') →
        s < s' → t < t' := by
  have hsk := image_skeleton_eq hφ τ he
  choose π₀ hπ₀ using T.exists_image_openFace_eq hsk
  choose d₀ ψ hψc hψT hψI hψ hψs using fun g => exists_rotation_faceLift hφ (hπ₀ g)
  have hinj : Injective π₀ := fun a b hab => by
    by_contra hne
    obtain ⟨y, hy⟩ := T'.openFace_nonempty a
    have : φ y ∈ φ '' T'.openFace b := by rw [hπ₀ b, ← hab, ← hπ₀ a]; exact mem_image_of_mem φ hy
    exact (T'.face_disjoint hne).notMem_of_mem_left hy (φ.injective.mem_set_image.1 this)
  obtain ⟨e, -⟩ := IsReindexing.exists_faces ⟨φ, hφ, he⟩
  let π : Fin T'.numFaces ≃ Fin T.numFaces := Equiv.ofBijective π₀
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, Fintype.card_congr e⟩)
  refine ⟨fun f => d₀ (π.symm f), π, ?_⟩
  have hd : ∀ g, d₀ (π.symm (π g)) = d₀ g := fun g => by rw [π.symm_apply_apply]
  have hside : ∀ g k, MapsTo (ψ g) (stdTriangleSide k) (stdTriangleSide (k + d₀ g)) := hψs
  have hmem : ∀ (k : Fin 3) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → sidePath k s ∈ stdTriangleSide k :=
    fun k s hs => sidePath_image k ▸ mem_image_of_mem _ hs
  have hturn : ∀ g k t, (T.turnFaces fun f => d₀ (π.symm f)).face (π g) (sidePath k t) =
      T.face (π g) (sidePath (k + d₀ g) t) := fun g k t => by
    show T.face (π g) (triangleTurn (d₀ (π.symm (π g))) (sidePath k t)) = _
    rw [hd, triangleTurn_sidePath]
  have hpath : ∀ g k, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      ψ g (sidePath k s) = sidePath (k + d₀ g) t := fun g k s hs => by
    obtain ⟨t, ht, e⟩ := (sidePath_image _).superset (hside g k (hmem k hs))
    exact ⟨t, ht, e.symm⟩
  have hval : ∀ g k, ∀ s ∈ Ioo (0 : ℝ) 1, T.face (π g) (ψ g (sidePath k s)) =
      φ (T'.face g (sidePath k s)) := fun g k s hs =>
    hψ g _ (stdTriangleSide_subset k (hmem k hs))
  refine ⟨fun g k => ?_, fun g k s hs => ?_, fun g k s hs s' hs' t ht t' ht' e₁ e₂ hlt => ?_⟩
  · show τ (T'.side g k) = T.side (π g) (k + d₀ (π.symm (π g)))
    rw [hd]
    refine eq_of_inner_subset ?_
    rw [← he, ← (T'.face_side g k).image_eq, image_image]
    rintro _ ⟨z, hz, rfl⟩
    show φ (T'.face g z) ∈ _
    rw [← hψ g z (stdTriangleSide_subset k hz)]
    exact (T.face_side (π g) (k + d₀ g)).mapsTo (hside g k hz)
  · obtain ⟨t, ht, e⟩ := hpath g k s hs
    exact ⟨t, ht, by rw [hturn, ← hval g k s hs, e]⟩
  · have key : ∀ {s t}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → φ (T'.face g (sidePath k s)) =
        (T.turnFaces fun f => d₀ (π.symm f)).face (π g) (sidePath k t) →
        ψ g (sidePath k s) = sidePath (k + d₀ g) t := fun {s t} hs ht e => by
      rw [hturn, ← hval g k s hs] at e
      exact (T.face_side (π g) (k + d₀ g)).injOn (hside g k (hmem k hs)) (hmem _ ht) e
    -- the map of the triangle is one to one
    have hz : ∀ z ∈ truncatedTriangle, z ∈ stdTriangleInterior ∨
        ∃ l, z ∈ stdTriangleSide l := fun z hz => mem_interior_or_side hz
    have hψinj : InjOn (ψ g) truncatedTriangle := by
      intro z hz₁ w hw₁ e
      have hzw : T'.face g z = T'.face g w := φ.injective
        (by rw [← hψ g z hz₁.1, ← hψ g w hw₁.1, e])
      rcases hz z hz₁ with hzi | ⟨l, hl⟩ <;> rcases hz w hw₁ with hwi | ⟨m, hm⟩
      · exact T'.face_injOn g hzi hwi hzw
      · exact absurd (e ▸ hψI g hzi) fun h =>
          (stdTriangleSide_subset_boundary _ (hside g m hm)).2 h
      · exact absurd (e.symm ▸ hψI g hwi) fun h =>
          (stdTriangleSide_subset_boundary _ (hside g l hl)).2 h
      · obtain rfl : l = m := by
          by_contra hne
          exact (disjoint_stdTriangleSide (fun h => hne (add_right_cancel h))).notMem_of_mem_left
            (hside g l hl) (e ▸ hside g m hm)
        exact (T'.face_side g l).injOn hl hm hzw
    exact lt_of_mapsTo_sides ((hψc g).mono fun z hz => hz.1) hψinj (hψI g) (hside g) hs hs' ht ht'
      (key hs ht e₁) (key hs' ht' e₂) hlt

/-- A path in the boundary that avoids the marked points stays on its boundary edge. -/
lemma mapsTo_inner_of_isPreconnected {i : Fin T.numEdges} {C : Set S.carrier}
    (hC : IsPreconnected C) (hb : C ⊆ S.boundary) (hm : ∀ x ∈ C, x ∉ S.marked)
    {x : S.carrier} (hxC : x ∈ C) (hx : x ∈ (T.edge i).inner) : C ⊆ (T.edge i).inner := by
  have himg : ∀ j y, y ∈ (T.edge j).image → y ∈ C → y ∈ (T.edge j).inner := by
    rintro j y ⟨t, ht, rfl⟩ hy
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (T.edge j).zero_mem (hm _ hy)
    · exact absurd (T.edge j).one_mem (hm _ hy)
    · exact ⟨t, h, rfl⟩
  have hclosed : ∀ j, IsClosed (T.edge j).image := fun j =>
    (isCompact_Icc.image_of_continuousOn (T.edge j).continuousOn).isClosed
  have hcov : C ⊆ (T.edge i).image ∪ ⋃ j ∈ ({i}ᶜ : Set _), (T.edge j).image := by
    intro y hy
    rcases T.cover y with h | ⟨j, t, ht, rfl⟩ | ⟨f, z, hz, rfl⟩
    · exact absurd h (hm y hy)
    · by_cases h : j = i
      · exact .inl ⟨t, Ioo_subset_Icc_self ht, h ▸ rfl⟩
      · exact .inr (mem_biUnion h ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    · exact absurd (hb hy)
        ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (T.face_mem_interior f hz))
  refine fun y hy => himg i y ?_ hy
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _ (hclosed i)
    ((toFinite _).isClosed_biUnion fun j _ => hclosed j) hcov ?_).resolve_right (fun h => ?_) hy
  · refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, h₁, h₂⟩ => ?_
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h₂
    exact (T.edge_disjoint hj).notMem_of_mem_left (himg j z hzj hz) (himg i z h₁ hz)
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h hxC)
    exact (T.edge_disjoint hj).notMem_of_mem_left (himg j x hxj hxC) hx

/-- **A homeomorphism isotopic to the identity keeps each boundary edge and the order along it.** -/
theorem lt_of_isIsotopicToId_of_isBoundary {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) :
    (∀ x ∈ (T.edge i).inner, φ x ∈ (T.edge i).inner) ∧
      ∀ {t u t' u' : ℝ}, t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
        u' ∈ Ioo (0 : ℝ) 1 → φ (T.edge i t) = T.edge i t' → φ (T.edge i u) = T.edge i u' →
        t < u → t' < u' := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hφ
  let P : I → S.carrier → S.carrier := fun τ x => (F (τ, x)).2
  have hPc : Continuous fun q : I × S.carrier => P q.1 q.2 := continuous_snd.comp F.continuous
  have hPF : ∀ τ x, F (τ, x) = (τ, P τ x) := fun τ x => Prod.ext (hF (τ, x)) rfl
  have hPi : ∀ τ, Injective (P τ) := fun τ x y h =>
    (Prod.mk.inj (F.injective (Prod.ext ((hF (τ, x)).trans (hF (τ, y)).symm) h))).2
  have hPb : ∀ τ, ∀ x ∈ S.boundary, P τ x ∈ S.boundary := fun τ x hx => by
    by_contra hn
    have hy : P τ x ∈ S.interior := by
      show P τ x ∈ (𝓡∂ 2).interior S.carrier
      rw [← ModelWithCorners.compl_boundary]
      exact hn
    have hs : ∀ y, F.symm (τ, y) = (τ, (F.symm (τ, y)).2) := fun y => Prod.ext (by
      have h := hF (F.symm (τ, y))
      rw [F.apply_symm_apply] at h
      exact h.symm) rfl
    have := MarkedSurface.mapsTo_interior_of_injective (f := fun y => (F.symm (τ, y)).2)
      (continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right τ)))
      (fun y z h => congrArg Prod.snd
        (show (τ, y) = (τ, z) from F.symm.injective (by
          rw [hs y, hs z]
          exact Prod.ext rfl h))) hy
    simp only [show (F.symm (τ, P τ x)).2 = x by rw [← hPF, F.symm_apply_apply]] at this
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this hx
  have hPm : ∀ τ, ∀ x, x ∉ S.marked → P τ x ∉ S.marked := fun τ x hx h => by
    have e' := congrArg Prod.snd (hFm τ (P τ x) h)
    have e : P τ (P τ x) = P τ x := e'
    exact hx (hPi τ e ▸ h)
  have hP0 : ∀ x, P 0 x = x := fun x => congrArg Prod.snd (hF₀ x)
  have hP1 : ∀ x, P 1 x = φ x := fun x => congrArg Prod.snd (hF₁ x)
  have hin : ∀ x ∈ (T.edge i).inner, ∀ τ, P τ x ∈ (T.edge i).inner := fun x hx τ =>
    mapsTo_inner_of_isPreconnected
      (isPreconnected_range (hPc.comp (continuous_id.prodMk continuous_const)))
      (range_subset_iff.2 fun τ => hPb τ x (hi hx))
      (forall_mem_range.2 fun τ => hPm τ x (by
        obtain ⟨t, ht, rfl⟩ := hx
        exact (T.edge i).notMem_marked t ht))
      ⟨0, hP0 x⟩ hx ⟨τ, rfl⟩
  refine ⟨fun x hx => hP1 x ▸ hin x hx 1, fun {t u t' u'} ht hu ht' hu' et eu hlt => ?_⟩
  -- the parameters move continuously and stay apart
  have hparam : ∀ {t}, t ∈ Ioo (0 : ℝ) 1 → ∃ p : I → ℝ, Continuous p ∧
      ∀ τ, p τ ∈ Ioo (0 : ℝ) 1 ∧ T.edge i (p τ) = P τ (T.edge i t) := fun {t} ht => by
    set γ : I → S.carrier := fun τ => P τ (T.edge i t)
    have hγ : Continuous γ := hPc.comp (continuous_id.prodMk continuous_const)
    set C := Icc (0 : ℝ) 1 ∩ (T.edge i).toFun ⁻¹' range γ
    have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset
      ((T.edge i).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (isCompact_range hγ).isClosed) inter_subset_left
    have hCI : C ⊆ Ioo 0 1 := fun s ⟨hs, hsr⟩ => by
      obtain ⟨τ, hτ⟩ := hsr
      have hmem := hin _ ⟨t, ht, rfl⟩ τ
      rw [show P τ (T.edge i t) = T.edge i s from hτ] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · exact absurd (hve ▸ (T.edge i).zero_mem) ((T.edge i).notMem_marked v hv)
      · exact absurd (hve ▸ (T.edge i).one_mem) ((T.edge i).notMem_marked v hv)
      · exact h
    have hex : ∀ τ, γ τ ∈ (T.edge i).toFun '' C := fun τ => by
      obtain ⟨v, hv, hve⟩ := hin _ ⟨t, ht, rfl⟩ τ
      exact ⟨v, ⟨Ioo_subset_Icc_self hv, τ, hve.symm⟩, hve⟩
    refine ⟨fun τ => invFunOn (T.edge i).toFun C (γ τ),
      (continuousOn_invFunOn hCc ((T.edge i).continuousOn.mono inter_subset_left)
        ((T.edge i).injOn.mono hCI)).comp_continuous hγ hex, fun τ => ?_⟩
    exact ⟨hCI (invFunOn_mem (hex τ)), invFunOn_eq (hex τ)⟩
  obtain ⟨p, hp, hpe⟩ := hparam ht
  obtain ⟨q, hq, hqe⟩ := hparam hu
  have hne : ∀ τ, p τ ≠ q τ := fun τ e => hlt.ne ((T.edge i).injOn ht hu
    (hPi τ (by rw [← (hpe τ).2, ← (hqe τ).2, e])))
  have h0 : ∀ {v} {g : I → ℝ}, v ∈ Ioo (0 : ℝ) 1 →
      (∀ τ, g τ ∈ Ioo (0 : ℝ) 1 ∧ T.edge i (g τ) = P τ (T.edge i v)) → g 0 = v := fun hv hg =>
    (T.edge i).injOn (hg 0).1 hv ((hg 0).2.trans (hP0 _))
  have h1 : ∀ {v w} {g : I → ℝ}, w ∈ Ioo (0 : ℝ) 1 → φ (T.edge i v) = T.edge i w →
      (∀ τ, g τ ∈ Ioo (0 : ℝ) 1 ∧ T.edge i (g τ) = P τ (T.edge i v)) → g 1 = w := fun hw e hg =>
    (T.edge i).injOn (hg 1).1 hw ((hg 1).2.trans ((hP1 _).trans e))
  rw [← h1 ht' et hpe, ← h1 hu' eu hqe]
  refine lt_of_not_ge fun hle => ?_
  have h₀ : p 0 ≤ q 0 := by rw [h0 ht hpe, h0 hu hqe]; exact hlt.le
  obtain ⟨τ, -, hτ⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (0 : I)) (mem_univ 1)
    hp.continuousOn hq.continuousOn h₀ hle
  exact hne τ hτ

end IdealTriangulation

end Canon

end
