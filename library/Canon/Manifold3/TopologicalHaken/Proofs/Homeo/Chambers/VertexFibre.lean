/-
The fibre at a vertex of the tree of a torus decomposition.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSlope

/-!
# Fibres at the vertices of the tree of a decomposition

Choose a fibration of each subset that has one.  An element is a fibre at a vertex when it is the
image of an orbit class of the chosen fibration of the piece at some name of the vertex.  It is
unique up to inversion and moves by conjugation.  In a minimal decomposition the fibres at the
two ends of an edge have no powers in common with an element that fixes the edge, but one.

## Main results

* `LowDimensionalTopology.Chambers.IsVertexFibre.eq_or_inv`, `LowDimensionalTopology.Chambers.IsVertexFibre.smul`
* `LowDimensionalTopology.Chambers.IsVertexFibre.false_of_adj`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] {x₀ : M}

/-- A choice of a fibration of each subset that has one. -/
abbrev FibrationChoice (M : Type) [TopologicalSpace M] :=
  ∀ P : Set M, Nonempty (Manifold3.SeifertFibration ↥P) → Manifold3.SeifertFibration ↥P

/-- A fibre at a vertex: the image of an orbit class of the chosen fibration of the piece at a
name of the vertex. -/
def IsVertexFibre (C : TwoSidedCut M) (F : FibrationChoice M)
    (v : Piece x₀ C.surfaceᶜ) (t : FundamentalGroup M x₀) : Prop :=
  ∃ (x : M) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x)
    (hP : Nonempty (Manifold3.SeifertFibration ↥(piece C x)))
    (u : FundamentalGroup ↥(piece C x) (pieceBase hx)),
    v = Piece.of (cutSet_subset_compl C hx) (qmk γ) ∧
      NormalSurfaces.TorusFamily.IsOrbitClass (F _ hP) u ∧ t = pieceHom hx γ u

/-- The inclusion of a subset. -/
abbrev subVal (P : Set M) : C(↥P, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Orbit classes of one fibration have one image along a path in its space, up to inversion. -/
theorem map_orbitClass_eq_or_inv (F : FibrationChoice M) {P P' : Set M} (e : P = P')
    (hP : Nonempty (Manifold3.SeifertFibration ↥P))
    (hP' : Nonempty (Manifold3.SeifertFibration ↥P'))
    [T2Space ↥P] [LocallyPathConnectedSpace ↥P] {x x' : M} (hxP : x ∈ P) (hxP' : x' ∈ P')
    (η : Path x x') (hη : ∀ t, η t ∈ P) {u : FundamentalGroup ↥P ⟨x, hxP⟩}
    {u' : FundamentalGroup ↥P' ⟨x', hxP'⟩}
    (hu : NormalSurfaces.TorusFamily.IsOrbitClass (F P hP) u)
    (hu' : NormalSurfaces.TorusFamily.IsOrbitClass (F P' hP') u') :
    FundamentalGroup.map (subVal P') ⟨x', hxP'⟩ u' =
        fundamentalGroupMulEquivOfPath η (FundamentalGroup.map (subVal P) ⟨x, hxP⟩ u) ∨
      FundamentalGroup.map (subVal P') ⟨x', hxP'⟩ u' =
        (fundamentalGroupMulEquivOfPath η (FundamentalGroup.map (subVal P) ⟨x, hxP⟩ u))⁻¹ := by
  subst e
  let η' : Path (⟨x, hxP⟩ : ↥P) ⟨x', hxP'⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  have hmap : fundamentalGroupMulEquivOfPath η (FundamentalGroup.map (subVal P) ⟨x, hxP⟩ u) =
      FundamentalGroup.map (subVal P) ⟨x', hxP'⟩ (fundamentalGroupMulEquivOfPath η' u) :=
    map_mulEquivOfPath_eq (subVal P) (l := η') (a := u) rfl
  rw [hmap]
  refine (eq_or_inv_of_isOrbitClass (hu.mulEquivOfPath η') hu').imp (fun h => by rw [h]) fun h => ?_
  rw [h, map_inv]

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  {C : TwoSidedCut M} {F : FibrationChoice M}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- Every vertex has a name off the band. -/
theorem exists_rep (v : Piece x₀ C.surfaceᶜ) :
    ∃ (x : M) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x),
      v = Piece.of (cutSet_subset_compl C hx) (qmk γ) := by
  obtain ⟨z, hz, p, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  by_cases hzc : z ∈ cutSet C.collar
  · exact ⟨z, hzc, γ, rfl⟩
  obtain ⟨⟨s, t⟩, ht, rfl⟩ := not_notMem.1 hzc
  have ht0 : t ≠ 0 := fun h0 => hz (C.collar_mem_surface_iff.2 h0)
  obtain ⟨a, ha, hat⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 < a * t := by
    rcases lt_or_gt_of_ne ht0 with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  refine ⟨_, mem_cutSet_end C.isOpenEmbedding s ha, γ.trans (C.fibrePath s t a), ?_⟩
  rw [Path.Homotopic.Quotient.mk_trans]
  refine Eq.symm ?_
  refine Piece.of_trans _ _ _ _ fun u hu => ?_
  rw [TwoSidedCut.fibrePath_apply, C.collar_mem_surface_iff, AffineMap.lineMap_apply_ring'] at hu
  obtain ⟨h0, h1⟩ := u.2
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hat with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · nlinarith [mul_nonneg h0 h2.le, mul_nonneg (sub_nonneg.2 h1) h3.le]
  · nlinarith [mul_nonneg h0 (neg_nonneg.2 h2.le),
      mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h3.le)]

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- Two names of one vertex are joined in the piece. -/
theorem exists_link {x x' : M} (hx : x ∈ cutSet C.collar) (hx' : x' ∈ cutSet C.collar)
    {γ : Path x₀ x} {γ' : Path x₀ x'}
    (e : Piece.of (cutSet_subset_compl C hx) (qmk γ) =
      Piece.of (cutSet_subset_compl C hx') (qmk γ')) :
    piece C x = piece C x' ∧
      ∃ η : Path x x', (∀ t, η t ∈ piece C x) ∧ γ'.Homotopic (γ.trans η) := by
  obtain ⟨η, hη, hq⟩ := Piece.of_eq_of_iff.1 e
  obtain ⟨η', hη', hh⟩ := exists_pushed C η hη hx hx'
  have hP := mem_piece_of_path (mem_connectedComponentIn hx) η' hη'
  refine ⟨connectedComponentIn_eq (η'.target ▸ hP 1), η', hP, ?_⟩
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [hq, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hh]

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- The fibres move by conjugation. -/
theorem IsVertexFibre.smul {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) (g : FundamentalGroup M x₀) :
    IsVertexFibre C F (g • v) (g * t * g⁻¹) := by
  obtain ⟨x, hx, γ, hP, u, rfl, hu, rfl⟩ := ht
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective g⁻¹.toPath
  refine ⟨x, hx, l.trans γ, hP, u, ?_, hu, ?_⟩
  · rw [Piece.smul_of, ← hl, ← Path.Homotopic.Quotient.mk_trans]
  show g * pieceHom hx γ u * g⁻¹ = (fundamentalGroupMulEquivOfPath (l.trans γ)).symm
    (FundamentalGroup.map (subVal _) (pieceBase hx) u)
  rw [MulEquiv.eq_symm_apply]
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply,
    show (FundamentalGroup.fromPath (qmk l) : FundamentalGroup M x₀) = g⁻¹ from
      congrArg FundamentalGroup.fromPath hl]
  rw [show g⁻¹ * (g * pieceHom hx γ u * g⁻¹) * g⁻¹⁻¹ = pieceHom hx γ u by group]
  exact (fundamentalGroupMulEquivOfPath γ).apply_symm_apply _

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A fibre stays one for a choice with the same fibration of its piece. -/
theorem IsVertexFibre.congr {F' : FibrationChoice M} {v : Piece x₀ C.surfaceᶜ}
    {t : FundamentalGroup M x₀} (ht : IsVertexFibre C F v t)
    (hF : ∀ (x : M) (hx : x ∈ cutSet C.collar) (γ : Path x₀ x),
      v = Piece.of (cutSet_subset_compl C hx) (qmk γ) → ∀ hP, F' (piece C x) hP = F _ hP) :
    IsVertexFibre C F' v t := by
  obtain ⟨x, hx, γ, hP, u, hv, hu, rfl⟩ := ht
  exact ⟨x, hx, γ, hP, u, hv, by rwa [hF x hx γ hv], rfl⟩

variable (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
include hM hirr hbdM h hne hC

/-- **A fibre at a vertex is unique up to inversion.** -/
theorem IsVertexFibre.eq_or_inv {v : Piece x₀ C.surfaceᶜ} {t t' : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) (ht' : IsVertexFibre C F v t') : t' = t ∨ t' = t⁻¹ := by
  obtain ⟨x, hx, γ, hP, u, rfl, hu, rfl⟩ := ht
  obtain ⟨x', hx', γ', hP', u', hv, hu', rfl⟩ := ht'
  obtain ⟨e, η, hη, hh⟩ := exists_link hx hx' hv
  obtain ⟨hX, -, -, -, -⟩ := piece_facts hM hirr hbdM h hne hC hx
  have : T2Space ↥(piece C x) := inferInstance
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have key : fundamentalGroupMulEquivOfPath γ' (pieceHom hx γ u) =
      fundamentalGroupMulEquivOfPath η (FundamentalGroup.map (subVal _) (pieceBase hx) u) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hh,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact congrArg _ ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _)
  refine (map_orbitClass_eq_or_inv F e hP hP' _ _ η hη hu hu').imp (fun h1 => ?_) fun h1 => ?_
  all_goals
    show (fundamentalGroupMulEquivOfPath γ').symm
      (FundamentalGroup.map (subVal _) (pieceBase hx') u') = _
  · exact (MulEquiv.symm_apply_eq _).2 (h1.trans key.symm)
  · refine (MulEquiv.symm_apply_eq _).2 (h1.trans ?_)
    rw [map_inv, key]

omit hM hirr hbdM h hne hC [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] in
/-- The class of a loop of the set pushed to the height `s` is that loop moved out along the
fibre. -/
theorem map_pushMap (y : C.surface) (s : ℝ) (a : FundamentalGroup C.surface y) :
    fundamentalGroupMulEquivOfPath ((C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl)
        (FundamentalGroup.map (subVal C.surface) y a) =
      FundamentalGroup.map (pushMap C s) y a := by
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  have key := C.out_trans_collar (l.prod (Path.refl s))
  rw [show (l.prod (Path.refl s)).map continuous_fst = l from Path.ext rfl, TwoSidedCut.out_eq]
    at key
  set o := qmk ((C.fibrePath y 0 s).cast (C.collar_zero y).symm rfl)
  show o.symm.trans ((qmk (l.map continuous_subtype_val)).trans o) =
    qmk ((l.prod (Path.refl s)).map C.isOpenEmbedding.continuous)
  rw [← key, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- **Fibres at the ends of an edge.**  No element other than one that fixes an edge of a minimal
decomposition has powers that are powers of the fibres at both ends. -/
theorem IsVertexFibre.false_of_adj (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮)
    [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    {v w : Piece x₀ C.surfaceᶜ} (hvw : (C.graph x₀).Adj v w) {g : FundamentalGroup M x₀}
    (hg : g ≠ 1) (hgv : g • v = v) (hgw : g • w = w) {t t' : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) (ht' : IsVertexFibre C F w t') {j k j' k' : ℤ} (hj : j ≠ 0)
    (hk : k ≠ 0) (hj' : j' ≠ 0) (hk' : k' ≠ 0) (e : t ^ k = g ^ j) (e' : t' ^ k' = g ^ j') :
    False := by
  obtain ⟨d, hd⟩ : ∃ d, C.minus d = v ∧ C.plus d = w ∨ C.minus d = w ∧ C.plus d = v := by
    rcases (C.graph_adj_iff hloc).1 hvw with ⟨d, hd⟩ | ⟨d, hd⟩
    exacts [⟨d, .inl hd⟩, ⟨d, .inr hd⟩]
  have hgd : g • d = d := by
    refine C.ends_injective hloc ?_ ?_ <;>
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [C.minus_smul, C.plus_smul, h1, h2, hgv, hgw]
  -- the fibre at each end
  have hends : ∀ (s : ℝ) (hs : s ≠ 0), s = 1 ∨ s = -1 → ∃ (τ : FundamentalGroup M x₀) (m n : ℤ),
      IsVertexFibre C F (C.side hs d) τ ∧ m ≠ 0 ∧ n ≠ 0 ∧ τ ^ m = g ^ n := fun s hs h1 => by
    rcases h1 with rfl | rfl <;> rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨t', k', j', (congrArg (IsVertexFibre C F · t') h2).mpr ht', hk', hj', e'⟩,
      ⟨t, k, j, (congrArg (IsVertexFibre C F · t) h2).mpr ht, hk, hj, e⟩,
      ⟨t, k, j, (congrArg (IsVertexFibre C F · t) h1).mpr ht, hk, hj, e⟩,
      ⟨t', k', j', (congrArg (IsVertexFibre C F · t') h1).mpr ht', hk', hj', e'⟩]
  obtain ⟨y, hy, p, rfl⟩ := d.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨a, rfl⟩ := (Piece.smul_mk_eq_iff g hy q).1 hgd
  -- names of the ends
  let o : ∀ s : ℝ, Path y (C.collar (⟨y, hy⟩, s)) :=
    fun s => (C.fibrePath ⟨y, hy⟩ 0 s).cast (C.collar_zero ⟨y, hy⟩).symm rfl
  have hrep : ∀ {s : ℝ} (hs : s ≠ 0) (h1 : s = 1 ∨ s = -1),
      C.side hs (Piece.of hy (qmk q)) = Piece.of (cutSet_subset_compl C
        (mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ h1)) (qmk (q.trans (o s))) := fun {s} hs h1 => by
    rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans]
  refine false_of_common_fibre hM hirr hbdM h hne hC hleast (y := ⟨y, hy⟩) (a := a)
    (fun ha => hg (by rw [ha, map_one])) fun s h1 => ?_
  have hs : s ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
  obtain ⟨τ, m, n, hτ, hm, hn, hτg⟩ := hends s hs h1
  obtain ⟨x, hx, γ, hP, u, hv, hu, hτu⟩ := hτ
  rw [hrep hs h1] at hv
  obtain ⟨eP, -⟩ := exists_link (mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ h1) hx hv
  have hP₀ : Nonempty (Manifold3.SeifertFibration ↥(piece C (C.collar (⟨y, hy⟩, s)))) :=
    eP ▸ hP
  refine ⟨F _ hP₀, fun s' h1' hm' => ?_⟩
  have hs' : s' ≠ 0 := by rcases h1' with rfl | rfl <;> norm_num
  obtain ⟨τ', m', n', hτ', hm₀, hn₀, hτg'⟩ := hends s' hs' h1'
  obtain ⟨u', hu'⟩ := exists_isOrbitClass (F _ hP₀) ⟨C.collar (⟨y, hy⟩, s'), hm'⟩
  -- the same class at the name of the second end
  set z := C.collar (⟨y, hy⟩, s') with hz
  have hzc : z ∈ cutSet C.collar := mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ h1'
  have hfib : ∀ {P : Set M} (_ : P = piece C z) (hQ : Nonempty (Manifold3.SeifertFibration ↥P))
      (hzP : z ∈ P) (r : FundamentalGroup ↥P ⟨z, hzP⟩),
      NormalSurfaces.TorusFamily.IsOrbitClass (F P hQ) r →
        IsVertexFibre C F (C.side hs' (Piece.of hy (qmk q)))
          ((fundamentalGroupMulEquivOfPath (q.trans (o s'))).symm
            (FundamentalGroup.map (subVal P) ⟨z, hzP⟩ r)) := by
    rintro P rfl hQ hzP r hr
    exact ⟨z, hzc, q.trans (o s'), hQ, r, hrep hs' h1', hr, rfl⟩
  have hu₀ := hfib (connectedComponentIn_eq hm') hP₀ hm' u' hu'
  set R := FundamentalGroup.map (subVal (piece C (C.collar (⟨y, hy⟩, s)))) ⟨z, hm'⟩ u' with hR
  refine ⟨u', ?_⟩
  rcases (hτ'.eq_or_inv hM hirr hbdM h hne hC hu₀) with e₀ | e₀
  · refine ⟨m', n', hu', hm₀, hn₀, ?_⟩
    have := congrArg (fundamentalGroupMulEquivOfPath (q.trans (o s'))) hτg'
    rw [← e₀, map_zpow, MulEquiv.apply_symm_apply, map_zpow,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans] at this
    refine this.trans (congrArg (fun b => b ^ n') ?_)
    refine (congrArg _ ((fundamentalGroupMulEquivOfPath q).apply_symm_apply _)).trans ?_
    exact map_pushMap ⟨y, hy⟩ s' a
  · refine ⟨-m', n', hu', neg_ne_zero.2 hm₀, hn₀, ?_⟩
    have := congrArg (fundamentalGroupMulEquivOfPath (q.trans (o s'))) hτg'
    rw [← inv_inv τ', ← e₀, map_zpow, map_inv, MulEquiv.apply_symm_apply, inv_zpow', map_zpow,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans] at this
    refine this.trans (congrArg (fun b => b ^ n') ?_)
    refine (congrArg _ ((fundamentalGroupMulEquivOfPath q).apply_symm_apply _)).trans ?_
    exact map_pushMap ⟨y, hy⟩ s' a

end LowDimensionalTopology.Chambers

end
