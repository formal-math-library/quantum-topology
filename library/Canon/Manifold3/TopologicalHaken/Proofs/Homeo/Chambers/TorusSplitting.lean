/-
A minimal torus decomposition gives a rigid splitting.
-/
import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.KleinSlope
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex

/-!
# The splitting of a minimal torus decomposition

Let a closed irreducible manifold have a minimal decomposition along tori in which no vertex
group is commutative and no two small vertices are adjacent.  Then the tree of the cut is a rigid
splitting of its group with the fibres of the Seifert pieces.  Two neighbouring fibres have no
common power: beside a small vertex such a power spans a normal subgroup of the small group, so
it is a fibre of some fibration of the small piece, and a torus could be left out.

## Main results

* `LowDimensionalTopology.Chambers.exists_isRigidSplitting`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary cutSet mem_cutSet_end)
open LowDimensionalTopology.Splitting (NoncyclicPair IsRigid IsRigidSplitting)

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
  (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
include hM hirr hbdM h hne hC

/-- The elements fixing an edge contain an independent pair. -/
theorem noncyclicPair_of_adj {a b : Piece x₀ C.surfaceᶜ} (hab : (C.graph x₀).Adj a b) :
    NoncyclicPair (⊤ : Subgroup (FundamentalGroup M x₀)) a b := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep a
  obtain ⟨f, -, -, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  obtain ⟨w, rfl⟩ := hsurj b hab
  obtain ⟨e⟩ := TorusTheorem.nonempty_stabilizer_equiv
    (piece_facts hM hirr hbdM h hne hC hx).1 w
  set p := e.symm (.ofAdd (1, 0))
  set q := e.symm (.ofAdd (0, 1))
  refine ⟨pieceHom hx γ p, Subgroup.mem_top _, pieceHom hx γ q, Subgroup.mem_top _,
    pieceHom_smul hx γ _, (hequiv _ w).symm.trans (congrArg f p.2), pieceHom_smul hx γ _,
    (hequiv _ w).symm.trans (congrArg f q.2), fun m n hmn => ?_⟩
  rw [← map_zpow, ← map_zpow] at hmn
  have h1 : p ^ m = q ^ n :=
    Subtype.ext (by simpa using pieceHom_injective hM hirr hbdM h hne hC hx γ hmn)
  have h2 := congrArg (fun g => (e g).toAdd) h1
  simp only [map_zpow, toAdd_zpow, p, q, e.apply_symm_apply, toAdd_ofAdd] at h2
  exact ⟨by simpa using congrArg Prod.fst h2, by simpa [eq_comm] using congrArg Prod.snd h2⟩

/-- The group of the manifold is torsion free. -/
theorem eq_one_of_isOfFinOrder {g : FundamentalGroup M x₀} (hg : IsOfFinOrder g) : g = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨T, hT⟩ := hne
  obtain ⟨e⟩ := NormalSurfaces.TorusFamily.nonempty_homeomorph
    (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hy : (e ((1 : Circle), (1 : Circle)) : M) ∈ C.surface :=
    hC ▸ ⟨T, hT, (e ((1 : Circle), (1 : Circle))).2⟩
  obtain ⟨x, -, y, -, -, -, -, -, hxy⟩ := noncyclicPair_of_adj hM hirr hbdM h ⟨T, hT⟩ hC
    (C.adj_ends exists_nhds_loops_null
      (Piece.of hy (qmk (PathConnectedSpace.somePath x₀ (e ((1 : Circle), (1 : Circle)) : M)))))
  have : Infinite (FundamentalGroup M x₀) := Infinite.of_injective (fun n : ℤ => x ^ n)
    fun m n hmn => by
      have := hxy (m - n) 0 (by rw [zpow_sub, zpow_zero, mul_inv_eq_one]; exact hmn)
      omega
  exact Manifold3.eq_one_of_isOfFinOrder_of_irreducible hM hirr hg

/-- **A normal cyclic subgroup of a small vertex that fixes its edges is spanned by a fibre**, up
to powers, for a choice of fibrations that differs only at its piece. -/
theorem exists_fibre_of_normal_small (F : FibrationChoice M)
    (hnc : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    {s a : Piece x₀ C.surfaceᶜ} (hs : s ∈ smallVertices C x₀) (hsa : (C.graph x₀).Adj s a)
    {A : FundamentalGroup M x₀} (hA : A ≠ 1) (hAs : A • s = s)
    (hfix : ∀ z, (C.graph x₀).Adj s z → A • z = z)
    (hn : ∀ g, g • s = s → g * A * g⁻¹ = A ∨ g * A * g⁻¹ = A⁻¹) :
    ∃ (F' : FibrationChoice M) (τ : FundamentalGroup M x₀) (i j : ℤ),
      IsVertexFibre C F' s τ ∧ i ≠ 0 ∧ j ≠ 0 ∧ τ ^ j = A ^ i ∧
        ∀ (y : M) (hy : y ∈ cutSet C.collar) (δ : Path x₀ y),
          Piece.of (cutSet_subset_compl C hy) (qmk δ) ∉ smallVertices C x₀ →
            ∀ hP, F' (piece C y) hP = F _ hP := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨d, r, hr, hr0, rfl⟩ : ∃ (d : Piece x₀ C.surface) (r : ℝ) (_ : r = 1 ∨ r = -1)
      (hr0 : r ≠ 0), C.side hr0 d = s := by
    rcases (C.graph_adj_iff exists_nhds_loops_null).1 hsa with ⟨d, hd, -⟩ | ⟨d, -, hd⟩
    exacts [⟨d, -1, .inr rfl, by norm_num, hd⟩, ⟨d, 1, .inl rfl, one_ne_zero, hd⟩]
  obtain ⟨y, hy, p, rfl⟩ := d.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set z := C.collar (⟨y, hy⟩, r) with hz
  have hzc : z ∈ cutSet C.collar := mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ hr
  set γ : Path x₀ z :=
    q.trans ((C.fibrePath ⟨y, hy⟩ 0 r).cast (C.collar_zero ⟨y, hy⟩).symm rfl)
  have hrep : C.side hr0 (Piece.of hy (qmk q)) =
      Piece.of (cutSet_subset_compl C hzc) (qmk γ) := by
    rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans]
  rw [hrep] at hs hsa hAs hfix hn ⊢
  obtain ⟨hX, hor, -, hbd, -⟩ := piece_facts hM hirr hbdM h hne hC hzc
  have hvb := (mem_smallVertices_iff hM hirr hbdM h hne hC hnc hzc γ).1 hs
  obtain ⟨g, k, hg, hk, hgk⟩ := hnc (Piece.of (cutSet_subset_compl C hzc) (qmk γ))
  obtain ⟨g, rfl⟩ := exists_pieceHom_eq hzc hg
  obtain ⟨k, rfl⟩ := exists_pieceHom_eq hzc hk
  obtain ⟨A, rfl⟩ := exists_pieceHom_eq hzc hAs
  have hinj := pieceHom_injective hM hirr hbdM h hne hC hzc γ
  have hb : pieceBase hzc ∈ manifoldBoundary 3 ↥(piece C z) := by
    rw [hbd]
    exact ⟨(⟨y, hy⟩, r), hr, rfl⟩
  obtain ⟨f, hfadj, hfinj, -, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hzc γ
  let w := Piece.of hb (qmk (Path.refl (pieceBase hzc)))
  have hAw : A • w = w := hfinj (by rw [hequiv, hfix _ (hfadj w)])
  rw [Piece.smul_mk_eq_iff] at hAw
  obtain ⟨α, hα⟩ := hAw
  have hAmem : A ∈ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 ↥(piece C z), ↥(piece C z))) ⟨pieceBase hzc, hb⟩).range := by
    refine ⟨α, ?_⟩
    rw [← hα, MonoidHom.comp_apply]
    exact ((MulEquiv.symm_apply_eq _).2
      (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm).symm
  obtain ⟨S, u, i, j, hu, hi, hj, hrel⟩ := exists_seifertFibration_of_normal_plane hX hor hvb
    ⟨pieceBase hzc, hb⟩ ⟨g, k, fun hc => hgk (hc.map (pieceHom hzc γ))⟩
    (a := A) (fun hf => hA (eq_one_of_isOfFinOrder hM hirr hbdM h hne hC
      ((pieceHom hzc γ).isOfFinOrder hf))) hAmem
    (fun g => (hn _ (pieceHom_smul hzc γ g)).imp (fun e =>
        hinj (by rw [map_mul, map_mul, map_inv]; exact e))
      fun e => hinj (by rw [map_mul, map_mul, map_inv, map_inv]; exact e))
  let F' : FibrationChoice M := fun P hP => if e : piece C z = P then e ▸ S else F P hP
  refine ⟨F', pieceHom hzc γ u, i, j, ⟨z, hzc, γ, ⟨S⟩, u, rfl, ?_, rfl⟩, hi, hj,
    by rw [← map_zpow, hrel, map_zpow], fun y' hy' δ hδ hP => ?_⟩
  · simp only [F', dif_pos]
    exact hu
  · refine dif_neg fun e => hδ ((mem_smallVertices_iff hM hirr hbdM h hne hC hnc hy' δ).2 ?_)
    exact e ▸ hvb

omit [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  hM hirr hbdM hne in
/-- Two elements that fix one edge commute. -/
theorem commute_of_fix_adj [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    {a b : Piece x₀ C.surfaceᶜ} (hab : (C.graph x₀).Adj a b) {g k : FundamentalGroup M x₀}
    (h1 : g • a = a) (h2 : g • b = b) (h3 : k • a = a) (h4 : k • b = b) : Commute g k := by
  refine C.commute_of_fix_edge exists_nhds_loops_null ?_ hab h1 h2 h3 h4
  rw [hC]
  exact Canon.commute_fundamentalGroup_sUnion (NormalSurfaces.TorusFamily.finite h)
    (fun T hT => (NormalSurfaces.TorusFamily.isCompact
      (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT)).isClosed)
    (NormalSurfaces.TorusFamily.pairwiseDisjoint h) fun T hT =>
      Canon.commute_fundamentalGroup_of_homeomorph_torus
        (NormalSurfaces.TorusFamily.nonempty_homeomorph
          (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT)).some.symm

/-- **The fibres of two neighbours have no common power but one.** -/
theorem zpow_eq_one_of_neighbours
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) (F : FibrationChoice M)
    (hnc : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    {v w : Piece x₀ C.surfaceᶜ} {t t' : FundamentalGroup M x₀} (ht : IsVertexFibre C F v t)
    (ht' : IsVertexFibre C F w t') (hv : v ∉ smallVertices C x₀)
    (hvw : (C.graph x₀).Adj v w ∨ v ≠ w ∧ ∃ s ∈ smallVertices C x₀,
      (C.graph x₀).Adj s v ∧ (C.graph x₀).Adj s w)
    {m n : ℤ} (e : t ^ m = t' ^ n) : t ^ m = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  by_contra hne1
  have hm : m ≠ 0 := by
    rintro rfl
    exact hne1 (zpow_zero t)
  have hn : n ≠ 0 := by
    rintro rfl
    exact hne1 (e.trans (zpow_zero t'))
  have hpow : ∀ {l : ℤ}, t ^ l = 1 → l = 0 := fun hl => ht.zpow_eq_one hM hirr hbdM h hne hC hl
  have htv : ∀ l : ℤ, t ^ l • v = v := fun l => mem_stabilizer_iff.1
    (zpow_mem (mem_stabilizer_iff.2 (ht.smul_self hM hirr hbdM h hne hC)) l)
  rcases hvw with hadj | ⟨hne', s, hs, hsv, hsw⟩
  · obtain ⟨k, hk, hkw⟩ := ht.exists_zpow_fix hM hirr hbdM h hne hC hadj
    refine IsVertexFibre.false_of_adj hM hirr hbdM h hne hC hleast exists_nhds_loops_null hadj
      (g := t ^ (k * m)) (fun h1 => mul_ne_zero hk hm (hpow h1)) (htv _)
      (by rw [zpow_mul]; exact mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hkw) m))
      ht ht' (k := k * m) (k' := n * k) (j := 1) (j' := 1) one_ne_zero (mul_ne_zero hk hm)
      one_ne_zero (mul_ne_zero hn hk) (zpow_one _).symm ?_
    rw [zpow_one, zpow_mul t', ← e, ← zpow_mul, mul_comm]
  -- the two planes of the small piece
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep s
  obtain ⟨g₁, k₁, hg₁, hk₁, hgk⟩ := hnc (Piece.of (cutSet_subset_compl C hx) (qmk γ))
  obtain ⟨g₁, rfl⟩ := exists_pieceHom_eq hx hg₁
  obtain ⟨k₁, rfl⟩ := exists_pieceHom_eq hx hk₁
  obtain ⟨u₀, w₀, -, htwo, ⟨g₀, hg₀⟩, -⟩ := exists_two_planes
    (piece_facts hM hirr hbdM h hne hC hx).1
    ((mem_smallVertices_iff hM hirr hbdM h hne hC hnc hx γ).1 hs)
    ⟨g₁, k₁, fun hc => hgk (hc.map (pieceHom hx γ))⟩
  obtain ⟨f, -, -, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  obtain ⟨a, rfl⟩ := hsurj v hsv
  obtain ⟨b, rfl⟩ := hsurj w hsw
  set s := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  obtain ⟨g, hgs, hgab⟩ : ∃ g, g • s = s ∧ g • f a = f b := by
    rcases htwo a with rfl | rfl <;> rcases htwo b with rfl | rfl
    · exact absurd rfl hne'
    · exact ⟨pieceHom hx γ g₀, pieceHom_smul hx γ g₀, by rw [← hequiv, hg₀]⟩
    · exact ⟨pieceHom hx γ g₀⁻¹, pieceHom_smul hx γ _,
        by rw [← hequiv, ← hg₀, inv_smul_smul]⟩
    · exact absurd rfl hne'
  have honly : ∀ z, (C.graph x₀).Adj s z → z = f a ∨ z = f b := fun z hz => by
    obtain ⟨c, rfl⟩ := hsurj z hz
    rcases htwo a with rfl | rfl <;> rcases htwo b with rfl | rfl <;>
      rcases htwo c with rfl | rfl <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd rfl hne'
  have hadjsmul : ∀ {k : FundamentalGroup M x₀}, k • s = s → ∀ z, (C.graph x₀).Adj s z →
      (C.graph x₀).Adj s (k • z) := fun {k} hk z hz => by
    have := C.preservesAdj k hz
    rwa [hk] at this
  have hfixb : ∀ {k : FundamentalGroup M x₀}, k • s = s → k • f a = f a → k • f b = f b :=
    fun {k} hks hka => (honly _ (hadjsmul hks _ hsw)).resolve_left fun hkb =>
      hne' (smul_left_cancel k (hka.trans hkb.symm))
  have hgba : g • f b = f a := (honly _ (hadjsmul hgs _ hsw)).resolve_right fun hgb =>
    hne' (smul_left_cancel g (hgab.trans hgb.symm))
  -- the fibre beyond is the conjugate
  obtain ⟨n', hn', hrel⟩ : ∃ n' : ℤ, n' ≠ 0 ∧ t ^ m = g * t ^ n' * g⁻¹ := by
    rcases (hgab ▸ ht.smul g).eq_or_inv hM hirr hbdM h hne hC ht' with e' | e'
    · exact ⟨n, hn, by rw [e, e', conj_zpow]⟩
    · exact ⟨-n, neg_ne_zero.2 hn, by rw [e, e', inv_zpow', conj_zpow]⟩
  obtain ⟨k, hk, hks⟩ := ht.exists_zpow_fix hM hirr hbdM h hne hC hsv.symm
  set u := t ^ k with hu
  set u' := g * u * g⁻¹ with hu'
  have hua : u • f a = f a := htv k
  have hu's : u' • s = s := by
    rw [hu', mul_smul, mul_smul, inv_smul_eq_iff.2 hgs.symm, hks, hgs]
  have hu'b : u' • f b = f b := by
    rw [hu', mul_smul, mul_smul, inv_smul_eq_iff.2 hgab.symm, hua, hgab]
  have hgg : Commute (g * g) u := commute_of_fix_adj h hC hsv
    (by rw [mul_smul, hgs, hgs]) (by rw [mul_smul, hgab, hgba]) hks hua
  have hum : u ^ m = u' ^ n' := by
    rw [hu', conj_zpow, hu, ← zpow_mul, mul_comm k, zpow_mul, hrel, conj_zpow, ← zpow_mul,
      ← zpow_mul, mul_comm n']
  have hback : g * u' * g⁻¹ = u := by
    rw [hu', show g * (g * u * g⁻¹) * g⁻¹ = g * g * u * (g * g)⁻¹ by group, hgg.eq]
    group
  have hu'm : u' ^ m = u ^ n' := by
    rw [hu', conj_zpow, hum, ← conj_zpow, hback]
  have hsq : n' = m ∨ n' = -m := by
    have h1 : u ^ (m * m) = u ^ (n' * n') := by
      rw [zpow_mul, hum, ← zpow_mul, mul_comm n', zpow_mul, hu'm, ← zpow_mul]
    have h2 : k * (m * m - n' * n') = 0 := hpow (by
      rw [zpow_mul, ← hu, zpow_sub, h1, mul_inv_cancel])
    exact mul_self_eq_mul_self_iff.1 (sub_eq_zero.1
      ((mul_eq_zero.1 h2).resolve_left hk)).symm
  set A := u ^ m with hA
  have hgA : g * A * g⁻¹ = A ∨ g * A * g⁻¹ = A⁻¹ := by
    rw [hA, ← conj_zpow, ← hu', hu'm]
    rcases hsq with e' | e' <;> simp [e']
  have hAfix : A • s = s ∧ A • f a = f a := by
    rw [hA]
    exact ⟨mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hks) m),
      mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hua) m)⟩
  have hA1 : A ≠ 1 := fun h1 => mul_ne_zero hk hm (hpow (by rw [zpow_mul, ← hu, ← hA, h1]))
  obtain ⟨F', τ, i, j, hτ, hi, hj, hτA, hoff⟩ := exists_fibre_of_normal_small hM hirr hbdM h hne
    hC F hnc hs hsv hA1 hAfix.1
    (fun z hz => (honly z hz).elim (fun e' => e'.symm ▸ hAfix.2)
      fun e' => e'.symm ▸ hfixb hAfix.1 hAfix.2)
    fun l hl => by
      rcases honly _ (hadjsmul hl _ hsv) with hla | hlb
      · exact .inl (by
          rw [(commute_of_fix_adj h hC hsv hl hla hAfix.1 hAfix.2).eq, mul_inv_cancel_right])
      · have hc : Commute (g⁻¹ * l) A := commute_of_fix_adj h hC hsv
          (by rw [mul_smul, hl, inv_smul_eq_iff.2 hgs.symm])
          (by rw [mul_smul, hlb, inv_smul_eq_iff.2 hgab.symm]) hAfix.1 hAfix.2
        rwa [show l * A * l⁻¹ = g * ((g⁻¹ * l) * A * (g⁻¹ * l)⁻¹) * g⁻¹ by group, hc.eq,
          mul_inv_cancel_right]
  refine IsVertexFibre.false_of_adj hM hirr hbdM h hne hC hleast exists_nhds_loops_null
    hsv.symm (g := A ^ i)
    (fun h1 => mul_ne_zero (mul_ne_zero hk hm) hi
      (hpow (by rw [zpow_mul, zpow_mul, ← hu, ← hA, h1])))
    (mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hAfix.2) i))
    (mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hAfix.1) i))
    (ht.congr fun y hy δ hyv => hoff y hy δ (hyv ▸ hv)) hτ (k := k * m * i) (k' := j) (j := 1)
    (j' := 1) one_ne_zero (mul_ne_zero (mul_ne_zero hk hm) hi) one_ne_zero hj ?_
    (by rw [zpow_one, hτA])
  rw [zpow_one, zpow_mul, zpow_mul]

/-- **The splitting of a minimal torus decomposition.** -/
theorem exists_isRigidSplitting
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) (F : FibrationChoice M)
    (hnc : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g k : FundamentalGroup M x₀,
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    (hadj : ∀ v w, (C.graph x₀).Adj v w → v ∈ smallVertices C x₀ → w ∉ smallVertices C x₀) :
    ∃ fibre : Piece x₀ C.surfaceᶜ → FundamentalGroup M x₀,
      IsRigidSplitting (⊤ : Subgroup (FundamentalGroup M x₀)) (C.graph x₀)
          (smallVertices C x₀) fibre ∧
        ∀ v, IsVertexFibre C F v (fibre v) ∨ fibre v = 1 ∧ ∀ t, ¬ IsVertexFibre C F v t := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let fibre : Piece x₀ C.surfaceᶜ → FundamentalGroup M x₀ :=
    fun v => if hv : ∃ t, IsVertexFibre C F v t then hv.choose else 1
  have hfib : ∀ v, IsVertexFibre C F v (fibre v) ∨
      fibre v = 1 ∧ ∀ t, ¬ IsVertexFibre C F v t := fun v => by
    by_cases hv : ∃ t, IsVertexFibre C F v t
    · exact .inl (by simp only [fibre, dif_pos hv]; exact hv.choose_spec)
    · exact .inr ⟨dif_neg hv, not_exists.1 hv⟩
  refine ⟨fibre, ?_, hfib⟩
  exact
  { isTree := C.isTree_graph exists_nhds_loops_null
    preservesAdj := C.preservesAdj
    noInversion := C.noInversion exists_nhds_loops_null
    torsionFree := fun g _ n hn hgn =>
      eq_one_of_isOfFinOrder hM hirr hbdM h hne hC (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hgn⟩)
    commute := fun a b hab g _ k _ h1 h2 h3 h4 => commute_of_fix_adj h hC hab h1 h2 h3 h4
    noncyclic := fun a b hab => noncyclicPair_of_adj hM hirr hbdM h hne hC hab
    star := fun v hv a b ha hb hne' g _ hga hgv hgb => by
      obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
      have hvb : ¬ IsVirtuallyBoundary ↥(piece C x) := fun hvb =>
        hv ((mem_smallVertices_iff hM hirr hbdM h hne hC hnc hx γ).2 hvb)
      have hX := (piece_facts hM hirr hbdM h hne hC hx).1
      obtain ⟨g, rfl⟩ := exists_pieceHom_eq hx hgv
      obtain ⟨f, -, hfinj, hsurj, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
      obtain ⟨p, rfl⟩ := hsurj a ha
      obtain ⟨q, rfl⟩ := hsurj b hb
      have hgp : g • p = p := hfinj (by rw [hequiv, hga])
      have hgq : g • q = q := hfinj (by rw [hequiv, hgb])
      have hpq : p ≠ q := fun e => hne' (congrArg f e)
      rcases hfib (Piece.of (cutSet_subset_compl C hx) (qmk γ)) with ht | ⟨h1, hnone⟩
      · obtain ⟨u, hu, hut⟩ := ht.exists_isFibreElement hM hirr hbdM h hne hC hx
        obtain ⟨n, hn, j, e⟩ := exists_pow_eq_of_two_planes hX hvb hu hpq hgp hgq
        exact ⟨n, hn, j, by rw [← hut, ← map_pow, e, map_zpow]⟩
      · rcases exists_hyperbolic_or_fibre hM hirr hbdM h hne hC (F := F) hx γ with
          ⟨t, ht⟩ | ⟨-, H, hH⟩
        · exact absurd ht (hnone t)
        · exact ⟨1, one_pos, 0, by
            rw [smul_eq_one_of_two_planes hX hvb H hH hpq hgp hgq, map_one, one_pow, zpow_zero]⟩
    fibre_ne := fun v w hvw m n e => by
      rcases hfib v with ht | ⟨h1, -⟩
      · rcases hfib w with ht' | ⟨h1', -⟩
        · exact zpow_eq_one_of_neighbours hM hirr hbdM h hne hC hleast F hnc ht ht' hvw.1
            hvw.2.2 e
        · rw [e, h1', one_zpow]
      · rw [h1, one_zpow]
    small_nbrs := fun s hs => by
      obtain ⟨x, hx, γ, rfl⟩ := exists_rep s
      obtain ⟨g, k, hg, hk, hgk⟩ := hnc (Piece.of (cutSet_subset_compl C hx) (qmk γ))
      obtain ⟨g, rfl⟩ := exists_pieceHom_eq hx hg
      obtain ⟨k, rfl⟩ := exists_pieceHom_eq hx hk
      obtain ⟨p, q, hpq, htwo, ⟨g₀, hg₀⟩, -⟩ := exists_two_planes
        (piece_facts hM hirr hbdM h hne hC hx).1
        ((mem_smallVertices_iff hM hirr hbdM h hne hC hnc hx γ).1 hs)
        ⟨g, k, fun hc => hgk (hc.map (pieceHom hx γ))⟩
      obtain ⟨f, hfadj, hfinj, hsurj, hequiv⟩ :=
        exists_planes_of_rep hM hirr hbdM h hne hC hx γ
      refine ⟨f p, f q, hadj _ _ (hfadj p) hs, hadj _ _ (hfadj q) hs,
        fun e => hpq (hfinj e), fun z => ⟨fun hz => ?_, ?_⟩,
        pieceHom hx γ g₀, pieceHom_smul hx γ g₀, by rw [← hequiv, hg₀]⟩
      · obtain ⟨c, rfl⟩ := hsurj z hz
        exact (htwo c).imp (congrArg f) (congrArg f)
      · rintro (rfl | rfl)
        exacts [hfadj p, hfadj q]
    small_squares := fun s hs g _ k _ => hs g k
    rigid := fun v hv => by
      obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
      have hvb : ¬ IsVirtuallyBoundary ↥(piece C x) := fun hvb =>
        hv ((mem_smallVertices_iff hM hirr hbdM h hne hC hnc hx γ).2 hvb)
      have hX := (piece_facts hM hirr hbdM h hne hC hx).1
      refine IsRigid.congr ?_ ((MonoidHom.ofInjective
        (pieceHom_injective hM hirr hbdM h hne hC hx γ)).trans
          (MulEquiv.subgroupCongr ((range_pieceHom hx γ).trans (inf_top_eq _).symm)))
      rcases exists_hyperbolic_or_fibre hM hirr hbdM h hne hC (F := F) hx γ with
        ⟨t, ht⟩ | ⟨-, H, hH⟩
      · obtain ⟨u, hu, -⟩ := ht.exists_isFibreElement hM hirr hbdM h hne hC hx
        refine Splitting.isRigid_of_normal_cyclic u (fun m hm => ?_) hu.conj_eq
          (exists_not_commute_sq_piece hM hirr hbdM h hne hC hx hvb)
        by_contra h0
        exact hu.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, h0, hm⟩)
      · exact isRigid_toralPiece hX H hH _ }

end LowDimensionalTopology.Chambers

end
