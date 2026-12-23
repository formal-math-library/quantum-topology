/-
Pieces as stages of a nested chain of compact sides.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.ExcludedSurfaces
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Step
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# Pieces as stages

In the interior, seen as a manifold without boundary, the edge of a piece off the boundary has no
component a sphere, and its loops that die in the interior die in it.  If the loops at one side of
a band about the new torus of a step are carried along a path of the piece to loops of the edge of
the piece, then the torus is parallel to a component of the boundary of the piece, which a step
forbids.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_disc_in_edge`
* `NormalSurfaces.TorusUniqueness.BandFamily.not_sphere_edge`
* `NormalSurfaces.TorusUniqueness.BandFamily.Step.false_of_carried`
-/

noncomputable section

open Set Function Topology Metric FundamentalGroup
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] (S : BandFamily M)

variable {N : Type} [TopologicalSpace N] {κ : N → M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] in
theorem ends_subset_cut : S.ends ⊆ S.cut := by
  intro z hz
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
  exact S.band_mem_cut (by rcases hp with e | e <;> simp [e])

variable (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
    Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
  (hn : 0 < S.n) (hκo : IsOpenEmbedding κ) (hκr : range κ = (𝓡∂ 3).interior M)
  {x : M} (hP : S.piece x ⊆ (𝓡∂ 3).interior M)

include hirr hbd hn hκo hκr hP in
/-- A loop of the edge that dies in the interior dies in the edge. -/
theorem exists_disc_in_edge {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfs : MapsTo f (sphere 0 1) (κ ⁻¹' (S.piece x ∩ S.ends))) :
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
      MapsTo f' (closedBall 0 1) (κ ⁻¹' (S.piece x ∩ S.ends)) ∧ (sphere 0 1).EqOn f' f := by
  classical
  obtain ⟨c, hc, h0, hint, hcut, hends, -⟩ := S.exists_collar
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hA : Canon.IsPi1Injective (S.ends ∪ (𝓡∂ 3).boundary M) := hends ▸
    isPi1Injective_ends_union_boundary S.finite_tori S.pairwiseDisjoint_tori
      (fun _ hT => S.isIncompressibleTorus hT) hc h0 hint (hirr.toOther (.ofOther hMt)) hbd
      (S.tori_nonempty hn)
  obtain ⟨g, hg, hgA, hgs⟩ := Manifold3.IsPi1Injective.exists_extension (S := _) hA
    (fun z => κ (f z)) (hκo.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hf))
    fun z hz => .inl (hfs (mem_sphere_zero_iff_norm.2 hz)).2
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hcutA : S.ends ∪ (𝓡∂ 3).boundary M ⊆ S.cut := by
    rw [← hcut, ← hends]
    exact ends_union_boundary_subset hc hint
  have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ⟨⟨0, by simp⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
  have hgP : ∀ z, g z ∈ S.piece x ∩ S.ends := fun z => by
    let o : closedBall (0 : ℂ) 1 := ⟨1, sphere_subset_closedBall h1⟩
    have hgo : g o ∈ S.piece x := by
      rw [hgs o (mem_sphere_zero_iff_norm.1 h1)]
      exact (hfs h1).1
    have hz : g z ∈ S.piece x := by
      rw [S.piece_eq hgo]
      exact (isPreconnected_range hg).subset_connectedComponentIn ⟨o, rfl⟩ (hgA.trans hcutA)
        ⟨z, rfl⟩
    refine ⟨hz, (hgA ⟨z, rfl⟩).resolve_right fun hb => ?_⟩
    have := hP hz
    rw [← ModelWithCorners.compl_boundary] at this
    exact this hb
  let e := hκo.isEmbedding.toHomeomorph
  let g' : closedBall (0 : ℂ) 1 → N := fun z => e.symm ⟨g z, hκr ▸ hP (hgP z).1⟩
  have hκg : ∀ z, κ (g' z) = g z := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  have hg' : Continuous g' := e.symm.continuous.comp (hg.subtype_mk _)
  refine ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then g' ⟨z, h⟩ else f z, ?_, ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      (hg'.congr fun z => by
        simp only [domRestrict_apply]
        split_ifs with h
        · rfl
        · exact absurd z.2 h)
  · intro z hz
    simp only [dif_pos hz, mem_preimage, hκg]
    exact hgP _
  · intro z hz
    simp only [dif_pos (sphere_subset_closedBall hz)]
    exact hκo.injective ((hκg _).trans (hgs _ (mem_sphere_zero_iff_norm.1 hz)))

include hM hirr hbd hn hκo hκr hP in
/-- No component of the edge is a sphere. -/
theorem not_sphere_edge (hx : x ∈ S.cut) {z : N} (hz : κ z ∈ S.piece x ∩ S.ends) :
    IsEmpty (connectedComponentIn (κ ⁻¹' (S.piece x ∩ S.ends)) z ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set P := S.piece x
  have hsub : P ∩ S.ends ⊆ range κ := hκr ▸ inter_subset_left.trans hP
  have hbP : Canon.manifoldBoundary 3 ↥P = Subtype.val ⁻¹' (P ∩ S.ends) := by
    rw [S.manifoldBoundary_piece hx]
    ext w
    refine ⟨fun h => ⟨w.2, h.resolve_right fun hb => ?_⟩, fun h => .inl h.2⟩
    have := hP w.2
    rw [← ModelWithCorners.compl_boundary] at this
    exact this hb
  let w : P := ⟨κ z, hz.1⟩
  have hw : w ∈ Canon.manifoldBoundary 3 ↥P := hbP.symm ▸ hz
  obtain ⟨t⟩ := (S.isToralPiece hM hirr hbd hn hx).nonempty_torus w hw
  have hzz : z ∈ κ ⁻¹' (P ∩ S.ends) := hz
  have h1 : κ '' connectedComponentIn (κ ⁻¹' (P ∩ S.ends)) z =
      connectedComponentIn (P ∩ S.ends) (κ z) := by
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding hκo.isEmbedding hzz,
      image_preimage_eq_of_subset hsub]
  have h2 : Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 ↥P) w =
      connectedComponentIn (P ∩ S.ends) (κ z) := by
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hw, hbP,
      Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_left]
  let e : connectedComponentIn (κ ⁻¹' (P ∩ S.ends)) z ≃ₜ (Circle × Circle) :=
    ((hκo.isEmbedding.homeomorphImage _).trans
      ((Homeomorph.setCongr (h1.trans h2.symm)).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm)).trans t
  exact not_nonempty_iff.1 (Manifold3.not_nonempty_homeomorph_sphere_of_homeomorph_torus ⟨e⟩)

omit hM hirr hbd hn hκo hκr hP in
include hM hirr hbd in
/-- **The contradiction of a carried torus.** A band about the torus of a step has no side whose
loops are carried along a path of the piece to loops of the edge of the piece. -/
theorem Step.false_of_carried {S : BandFamily M} (s : S.Step) (hn : 0 < S.n)
    (hκo : IsOpenEmbedding κ) (hκr : range κ = (𝓡∂ 3).interior M) {b : (Circle × Circle) × ℝ → M}
    (hb : Continuous b) (hbr : range b ⊆ range s.e) (hb0 : ∀ k, b (k, 0) = s.e (k, 0))
        (k₀ : (Circle × Circle))
    {σ : ℝ} {x y : N} (hxb : κ x = b (k₀, σ)) (hy : κ y ∈ S.piece s.x ∩ S.ends) (p : Path x y)
    (hp : ∀ t, κ (p t) ∈ S.piece s.x)
    (hcarry : ∀ γ : Path x x, (∀ t, κ (γ t) ∈ range fun k => b (k, σ)) → ∃ δ : Path y y,
      (∀ t, κ (δ t) ∈ S.piece s.x ∩ S.ends) ∧ γ.Homotopic (p.trans (δ.trans p.symm))) : False := by
  set P := S.piece s.x
  have hX := S.isToralPiece hM hirr hbd hn s.mem_cut
  have hbP : ∀ u, b u ∈ P := fun u => s.range_subset_piece (hbr ⟨u, rfl⟩)
  have hbd' := S.manifoldBoundary_piece s.mem_cut
  let mid : C((Circle × Circle), P) :=
      ⟨fun k => ⟨b (k, 0), hbP _⟩, (hb.comp (by fun_prop)).subtype_mk _⟩
  let side : C((Circle × Circle), P) :=
      ⟨fun k => ⟨b (k, σ), hbP _⟩, (hb.comp (by fun_prop)).subtype_mk _⟩
  let H : mid.Homotopy side :=
    { toFun := fun u => ⟨b (u.2, (u.1 : ℝ) * σ), hbP _⟩
      continuous_toFun := (hb.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun k => Subtype.ext (by simp [mid])
      map_one_left := fun k => Subtype.ext (by simp [side]) }
  -- the paths in the piece
  let pX : Path (side k₀) (⟨κ y, hy.1⟩ : P) :=
    { toFun := fun t => ⟨κ (p t), hp t⟩
      continuous_toFun := (hκo.continuous.comp p.continuous).subtype_mk _
      source' := Subtype.ext (by simp [side, hxb])
      target' := Subtype.ext (by simp) }
  let a : Canon.manifoldBoundary 3 ↥P := ⟨⟨κ y, hy.1⟩, hbd'.symm ▸ Or.inl hy.2⟩
  set F : Set P := Subtype.val ⁻¹' range (fun k => s.e (k, 0))
  let u₀ : F := ⟨mid k₀, k₀, (hb0 k₀).symm⟩
  let w : Path (u₀ : P) a := (H.evalAt k₀).trans pX
  suffices hcomm : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, P)) u₀).range,
      ∀ h ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 ↥P, P)) a).range,
      Commute (fundamentalGroupMulEquivOfPath w g) h by
    obtain ⟨W, hW⟩ := exists_isParallelBy_of_commute hX s.isInnerTorus u₀ a w hcomm
    exact s.not_isParallelBy a a.2 W hW
  intro g hg h hh
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨v, rfl⟩ := hh
  -- the torus as a parameter of the middle
  let φ : (Circle × Circle) ≃ₜ F := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun k => (⟨mid k, k, (hb0 k).symm⟩ : F))
      ⟨fun k k' h => by
        have h' : s.e (k, 0) = s.e (k', 0) := by
          rw [← hb0, ← hb0]
          exact congrArg (fun z : F => ((z : P) : M)) h
        exact congrArg Prod.fst (s.isOpenEmbedding.injective h'),
      fun z => z.2.elim fun k hk => ⟨k, Subtype.ext (Subtype.ext ((hb0 k).trans hk))⟩⟩)
    (mid.continuous.subtype_mk _)
  let φc : C((Circle × Circle), F) := φ
  obtain ⟨l, rfl⟩ := (map_homeomorph_bijective φ k₀).2 u
  let ιF : C(F, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιB : C(Canon.manifoldBoundary 3 ↥P, P) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  -- the loop of the side, seen in the interior
  let e := hκo.isEmbedding.toHomeomorph
  let lift : C((Circle × Circle), N) := ⟨fun k => e.symm ⟨b (k, σ), hκr ▸
      s.range_subset_interior (hbr ⟨(k, σ), rfl⟩)⟩,
    e.symm.continuous.comp ((hb.comp (by fun_prop)).subtype_mk _)⟩
  have hlift : ∀ k, κ (lift k) = b (k, σ) := fun k => congrArg Subtype.val (e.apply_symm_apply _)
  have hx0 : x = lift k₀ := hκo.injective (hxb.trans (hlift k₀).symm)
  obtain ⟨δ, hδ, hhom⟩ := hcarry ((l.map lift.continuous).cast hx0 hx0)
    fun t => ⟨l t, (hlift (l t)).symm⟩
  let δB : Path a a :=
    { toFun := fun t => ⟨⟨κ (δ t), (hδ t).1⟩, hbd'.symm ▸ Or.inl (hδ t).2⟩
      continuous_toFun := ((hκo.continuous.comp δ.continuous).subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext (by simp [a]))
      target' := Subtype.ext (Subtype.ext (by simp [a])) }
  let δX : Path (a : P) a := δB.map ιB.continuous
  have hside : map side k₀ (fromPath (Path.Homotopic.Quotient.mk l)) =
      fundamentalGroupMulEquivOfPath pX.symm (fromPath (Path.Homotopic.Quotient.mk δX)) := by
    rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
    refine S.isPi1Injective_piece s.x (side k₀) ?_
    refine Path.Homotopic.Quotient.eq.2 ?_
    show ((l.map side.continuous).map continuous_subtype_val).Homotopic
      ((pX.trans (δX.trans pX.symm)).map continuous_subtype_val)
    have h1 : (l.map side.continuous).map continuous_subtype_val =
        ((((l.map lift.continuous).cast hx0 hx0).map hκo.continuous)).cast hxb.symm hxb.symm :=
      Path.ext (funext fun t => (hlift (l t)).symm)
    have h2 : (pX.trans (δX.trans pX.symm)).map continuous_subtype_val =
        ((p.trans (δ.trans p.symm)).map hκo.continuous).cast hxb.symm hxb.symm :=
      Path.ext (funext fun t => by
        simp only [Path.map_coe, comp_apply, Path.cast_coe, Path.trans_apply]
        split_ifs <;> rfl)
    rw [h1, h2]
    exact (hhom.map ⟨κ, hκo.continuous⟩).pathCast hxb.symm hxb.symm
  have hg : fundamentalGroupMulEquivOfPath w
      (map ιF u₀ (map φc k₀ (fromPath (Path.Homotopic.Quotient.mk l)))) =
      map ιB a (fromPath (Path.Homotopic.Quotient.mk δB)) := by
    refine (congrArg (fundamentalGroupMulEquivOfPath w)
      (map_comp_apply ιF φc k₀ _).symm).trans ?_
    refine (fundamentalGroupMulEquivOfPath_trans (H.evalAt k₀) pX _).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath pX)
      ((map_eq_mulEquivOfPath_evalAt H k₀ _).symm.trans hside)).trans ?_
    have := fundamentalGroupMulEquivOfPath_symm_apply pX.symm
      (fromPath (Path.Homotopic.Quotient.mk δX))
    rwa [Path.symm_symm] at this
  refine (congrArg (fun q => Commute q _) hg).mpr ?_
  obtain ⟨E⟩ := hX.nonempty_mulEquiv a
  exact Commute.map (E.injective (by rw [map_mul, map_mul, mul_comm]) :
    Commute (fromPath (Path.Homotopic.Quotient.mk δB)) v) _

end NormalSurfaces.TorusUniqueness.BandFamily

end
