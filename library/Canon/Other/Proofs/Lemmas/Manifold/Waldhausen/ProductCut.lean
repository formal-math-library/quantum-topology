import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SideSigns
import Canon.Other.Proofs.Lemmas.Topology.BandInjective
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Cuts whose copies carry the group of the cut space

When an end of an edge in the tree of a connected collared set has no more symmetry than the edge
and no vertex is fixed, the vertices form one orbit. So the cut space is path connected, and for a
π₁-injective set each of the two copies of the set carries its group.

## Main definitions

* `Canon.SurfaceBand.copy`: a copy of the middle in the core.

## Main results

* `Canon.TwoSidedCut.exists_smul_minus_eq`
* `Canon.SurfaceBand.pathConnectedSpace_core`
* `Canon.SurfaceBand.bijective_map_copy`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))

include hloc in
/-- When no vertex is fixed and an end of an edge has no more symmetry than the edge, the vertices
of the tree of a connected collared set form one orbit. -/
theorem TwoSidedCut.exists_smul_minus_eq (C : TwoSidedCut M) [PathConnectedSpace C.surface]
    (hfix : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
    (hstab : ∀ (e : Piece x₀ C.surface) (g : FundamentalGroup M x₀),
      g • C.minus e = C.minus e ∨ g • C.plus e = C.plus e → g • e = e)
    (e : Piece x₀ C.surface) (v : Piece x₀ C.surfaceᶜ) :
    ∃ g : FundamentalGroup M x₀, g • C.minus e = v := by
  have hT := C.isTree_graph (x₀ := x₀) hloc
  by_cases hg : ∃ g : FundamentalGroup M x₀, g • C.plus e = C.minus e
  · obtain ⟨g, hg⟩ := hg
    have : Nontrivial (Piece x₀ C.surfaceᶜ) := ⟨_, _, C.minus_ne_plus_self hloc e⟩
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    rcases (C.graph_adj_iff hloc).1 hw with ⟨e', h1, -⟩ | ⟨e', -, h2⟩
    · obtain ⟨k, rfl⟩ := C.exists_smul_eq_of_connected e e'
      exact ⟨k, by rw [← C.minus_smul, h1]⟩
    · obtain ⟨k, rfl⟩ := C.exists_smul_eq_of_connected e e'
      refine ⟨k * g⁻¹, ?_⟩
      rw [mul_smul, ← hg, inv_smul_smul, ← C.plus_smul, h2]
  · -- otherwise the tree is one edge
    push Not at hg
    have key : ∀ u w, (C.graph x₀).Adj u w → u = C.minus e ∨ u = C.plus e →
        w = C.minus e ∨ w = C.plus e := by
      intro u w huw hu
      rcases (C.graph_adj_iff hloc).1 huw with ⟨e', rfl, rfl⟩ | ⟨e', rfl, rfl⟩
      all_goals obtain ⟨k, rfl⟩ := C.exists_smul_eq_of_connected e e'
      · rcases hu with hu | hu
        · rw [hstab e k (.inl (by rwa [← C.minus_smul]))]
          exact .inr rfl
        · exact absurd (show k⁻¹ • C.plus e = C.minus e by
            rw [← hu, C.minus_smul, inv_smul_smul]) (hg _)
      · rcases hu with hu | hu
        · exact absurd (by rwa [← C.plus_smul]) (hg k)
        · rw [hstab e k (.inr (by rwa [← C.plus_smul]))]
          exact .inl rfl
    have hall : ∀ {u w}, (C.graph x₀).Walk u w → u = C.minus e ∨ u = C.plus e →
        w = C.minus e ∨ w = C.plus e := by
      intro u w W
      induction W with
      | nil => exact id
      | cons hadj _ ih => exact fun hu => ih (key _ _ hadj hu)
    have hall' : ∀ w, w = C.minus e ∨ w = C.plus e := fun w =>
      (hT.connected.preconnected (C.minus e) w).elim fun W => hall W (.inl rfl)
    obtain ⟨k, hk⟩ := hfix (C.minus e)
    have hk' := (hall' (k • C.minus e)).resolve_left hk
    exact absurd (by rw [← hk', inv_smul_smul]) (hg k⁻¹)

namespace SurfaceBand

variable {S : Set M} (u : SurfaceBand (∅ : Set M) S)

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- The copy of the middle at a height of size one. -/
def copy (a : Icc (-2 : ℝ) 2) (ha : |(a : ℝ)| = 1) : C(S, u.core) :=
  ⟨fun x => ⟨u.band (x, a), (u.band_mem_core_iff _).2 ha.ge⟩,
    (u.isClosedEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

variable (hS : IsCompact S) (hinj : IsPi1Injective S)
  (hnice : ∀ x : M, ∀ O ∈ 𝓝 x, ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
  [PathConnectedSpace S]
  (hfix : ∀ v : Piece x₀ Sᶜ, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
  (hstab : ∀ (e : Piece x₀ (u.twoSidedCut hS).surface) (g : FundamentalGroup M x₀),
    g • (u.twoSidedCut hS).minus e = (u.twoSidedCut hS).minus e ∨
      g • (u.twoSidedCut hS).plus e = (u.twoSidedCut hS).plus e → g • e = e)

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] [PathConnectedSpace S] in
/-- The path out to a copy leads to an end of the edge. -/
private theorem of_copy_eq (s : S) (a : Icc (-2 : ℝ) 2) (ha : |(a : ℝ)| = 1)
    (P : Quotient x₀ (s : M)) :
    ∃ b : ℝ, ∃ hb : b ≠ 0, (b = 1 ∨ b = -1) ∧
      Piece.of (W := Sᶜ) (u.core_subset_compl (u.copy a ha s).2)
        (P.trans (qmk (u.outPath (s, a)))) = (u.twoSidedCut hS).side hb (Piece.of s.2 P) := by
  have ha0 : (a : ℝ) ≠ 0 := fun h => by simp [h] at ha
  obtain ⟨r, hr, hr0⟩ := u.exists_collar_eq_band hS s (t := a) (ha.trans_lt one_lt_two)
  have hr1 := left_ne_zero_of_mul (hr0 ha0).ne'
  have hrange : ∀ t, u.outPath (s, a) t ∈ range (u.twoSidedCut hS).collar := fun t => by
    obtain ⟨r', hr', -⟩ := u.exists_collar_eq_band hS s
      (t := ⟨(t : ℝ) * a, (convex_Icc (-2 : ℝ) 2).smul_mem_of_zero_mem (by norm_num) a.2 t.2⟩) (by
        show |(t : ℝ) * a| < 2
        rw [abs_mul, ha, mul_one, abs_of_nonneg t.2.1]
        linarith [t.2.2])
    exact ⟨_, hr'⟩
  have key : ∀ {y : M} (hy : y ∈ (u.twoSidedCut hS).surfaceᶜ) (η : Path (s : M) y)
      {b : ℝ} (hb : b ≠ 0), (∀ t, η t ∈ range (u.twoSidedCut hS).collar) →
      (u.twoSidedCut hS).collar (s, r) = y → 0 < b * r →
      Piece.of hy (P.trans (qmk η)) = (u.twoSidedCut hS).side hb (Piece.of s.2 P) := by
    intro y hy η b hb hη hy' hbr
    subst hy'
    exact (u.twoSidedCut hS).of_trans_collar s.2 hb hr1 hbr η hη P
  rcases hr1.lt_or_gt with h | h
  · exact ⟨-1, neg_ne_zero.2 one_ne_zero, .inr rfl, key _ _ _ hrange hr (by linarith)⟩
  · exact ⟨1, one_ne_zero, .inl rfl, key _ _ _ hrange hr (by linarith)⟩

include hloc hfix hstab in
/-- The cut space is path connected. -/
theorem pathConnectedSpace_core : PathConnectedSpace u.core := by
  set C := u.twoSidedCut hS
  have : PathConnectedSpace C.surface := ‹PathConnectedSpace S›
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (s : M)
  let a : Icc (-2 : ℝ) 2 := ⟨-1, by norm_num⟩
  have ha : |(a : ℝ)| = 1 := by simp [a]
  obtain ⟨b, hb, hb', hV⟩ := u.of_copy_eq hS s a ha (qmk γ)
  refine ⟨⟨u.copy a ha s⟩, ?_⟩
  suffices ∀ y : u.core, Joined (u.copy a ha s) y from fun y z => (this y).symm.trans (this z)
  intro y
  obtain ⟨q⟩ := PathConnectedSpace.joined x₀ (y : M)
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup M x₀, g • C.side hb (Piece.of s.2 (qmk γ)) =
      Piece.of (W := Sᶜ) (u.core_subset_compl y.2) (qmk q) := by
    obtain ⟨g₁, h₁⟩ := C.exists_smul_minus_eq hloc hfix hstab (Piece.of s.2 (qmk γ))
      (Piece.of (W := Sᶜ) (u.core_subset_compl y.2) (qmk q))
    obtain ⟨g₂, h₂⟩ := C.exists_smul_minus_eq hloc hfix hstab (Piece.of s.2 (qmk γ))
      (C.side hb (Piece.of s.2 (qmk γ)))
    exact ⟨g₁ * g₂⁻¹, by rw [mul_smul, ← h₂, inv_smul_smul, h₁]⟩
  rw [← hV] at hg
  erw [Piece.smul_of, Piece.of_eq_of_iff] at hg
  obtain ⟨η, hη, -⟩ := hg
  obtain ⟨η', hη', -⟩ := u.exists_path_core (u.copy a ha s).2 y.2 η hη
  exact ⟨⟨fun t => ⟨η' t, hη' t⟩, η'.continuous.subtype_mk _⟩, Subtype.ext η'.source,
    Subtype.ext η'.target⟩

omit [T2Space M] [LocallyPathConnectedSpace M] [PathConnectedSpace S] in
include hS hinj hnice hstab in
/-- A copy carries the group of the cut space. -/
theorem bijective_map_copy (a : Icc (-2 : ℝ) 2) (ha : |(a : ℝ)| = 1) (s : S) :
    Bijective (FundamentalGroup.map (u.copy a ha) s) := by
  set C := u.twoSidedCut hS
  let ι : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let κ : C(u.core, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let o : Quotient (s : M) (u.band (s, a)) := qmk (u.outPath (s, a))
  -- a loop of the middle runs in the copy up to the path out
  have hcomm : ∀ β : Quotient s s,
      o.trans ((β.map (u.copy a ha)).map κ) = (β.map ι).trans o := fun β => by
    induction β using Path.Homotopic.Quotient.ind with | mk l => ?_
    let F : ContinuousMap.Homotopy ι (κ.comp (u.copy a ha)) :=
      { toFun := fun p => u.band (p.2, ⟨(p.1 : ℝ) * a,
          (convex_Icc (-2 : ℝ) 2).smul_mem_of_zero_mem (by norm_num) a.2 p.1.2⟩)
        continuous_toFun := u.isClosedEmbedding.continuous.comp
          (continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop) _))
        map_zero_left := fun z => Eq.trans (congrArg (fun r => u.band (z, r))
          (Subtype.ext (by simp))) (u.band_zero z)
        map_one_left := fun z => congrArg u.band (Prod.ext rfl (Subtype.ext (one_mul _))) }
    have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F l)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h
    have hF : (qmk (F.evalAt s) : Quotient (s : M) (u.band (s, a))) = o :=
      congrArg qmk (Path.ext rfl)
    exact (congrArg (fun r => Path.Homotopic.Quotient.trans r _) hF).symm.trans
      (h.symm.trans (congrArg (fun r => (qmk (l.map ι.continuous)).trans r) hF))
  refine ⟨fun β β' h => hinj s ?_, fun l => ?_⟩
  · have h' : (Path.Homotopic.Quotient.map β (u.copy a ha)).map κ =
        (Path.Homotopic.Quotient.map β' (u.copy a ha)).map κ :=
      congrArg (fun r => Path.Homotopic.Quotient.map r κ) h
    have e := (hcomm β).symm.trans ((congrArg o.trans h').trans (hcomm β'))
    have e' : Path.Homotopic.Quotient.map β ι = Path.Homotopic.Quotient.map β' ι := by
      simpa [Path.Homotopic.Quotient.trans_assoc] using
        congrArg (fun r => Path.Homotopic.Quotient.trans r o.symm) e
    exact e'
  · obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (s : M)
    let P : Quotient x₀ (s : M) := qmk γ
    obtain ⟨b, hb, hb', hV⟩ := u.of_copy_eq hS s a ha P
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    let L : Quotient (u.band (s, a)) (u.band (s, a)) := qmk (l.map κ.continuous)
    let h : Quotient x₀ x₀ := (((P.trans o).trans L).trans o.symm).trans P.symm
    let g : FundamentalGroup M x₀ := (FundamentalGroup.fromPath h)⁻¹
    have hgV : g • C.side hb (Piece.of s.2 P) = C.side hb (Piece.of s.2 P) := by
      rw [← hV]
      erw [Piece.smul_of]
      simp only [g, inv_inv]
      show Piece.of _ (h.trans (P.trans o)) = _
      refine (congrArg _ ?_).trans
        (Piece.of_trans _ _ (P.trans o) (l.map κ.continuous) fun t => u.core_subset_compl (l t).2)
      simp only [h, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc P.symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
      rfl
    have hge : g • (Piece.of s.2 P : Piece x₀ C.surface) = Piece.of s.2 P := by
      refine hstab _ g ?_
      rcases hb' with rfl | rfl
      exacts [.inr hgV, .inl hgV]
    erw [Piece.smul_of] at hge
    obtain ⟨η, hη, hη'⟩ := Piece.of_eq_of_iff.1 hge.symm
    let β : Path s s := ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    refine ⟨qmk β, u.injective_map_core hnice hinj _ _ ?_⟩
    show ((qmk β).map (u.copy a ha)).map κ = L
    have hloop : (qmk β).map ι = (o.trans L).trans o.symm := by
      have hβ : (qmk β).map ι = qmk η := congrArg qmk (Path.ext rfl)
      simp only [g, inv_inv] at hη'
      change h.trans P = P.trans (qmk η) at hη'
      simp only [h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl] at hη'
      have := congrArg (fun r => P.symm.trans r) hη'
      simp only [← Path.Homotopic.Quotient.trans_assoc P.symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at this
      rw [hβ, ← this, Path.Homotopic.Quotient.trans_assoc]
    have e := congrArg o.symm.trans (hcomm (qmk β))
    rw [hloop] at e
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at e
    have cancel : ∀ X : Quotient (u.band (s, a)) (u.band (s, a)), o.symm.trans (o.trans X) = X :=
      fun X => by rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    exact (cancel _).symm.trans (e.trans (cancel L))

end SurfaceBand

end Canon

end
