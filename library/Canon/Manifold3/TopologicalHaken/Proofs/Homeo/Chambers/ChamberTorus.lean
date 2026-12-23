/-
A boundary torus of a vertical chamber.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.BoundaryTori
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.OffSeamTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SeamTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.WallMatch

/-!
# A boundary torus of a vertical chamber

A boundary torus of a chamber with a normal core lies off the seam, in it, or is a chain of
annuli.  In each case it gives a number of regions, their groups read along a path to the base
point, the ends of walls it is made of and what fixes the neighbours behind them.

## Main results

* `LowDimensionalTopology.Chambers.TorusData`: what a boundary torus gives to the model of a chamber.
* `LowDimensionalTopology.Chambers.ChamberTree.nonempty_torusData`: every boundary torus gives it.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- The conjugates of a generator of infinite order of a normal subgroup are it and its inverse. -/
theorem conj_eq_or_inv_of_normal {G : Type*} [Group G] {c : G} (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal) (g : G) : g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨k, hk⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) g
  obtain ⟨l, hl⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) g⁻¹
  simp only [inv_inv] at hk hl
  have h1 : c ^ (k * l) = c ^ (1 : ℤ) := by
    rw [zpow_mul, hk, conj_zpow, hl, zpow_one]
    group
  rcases Int.eq_one_or_neg_one_of_mul_eq_one
    ((injective_zpow_iff_not_isOfFinOrder.2 hinf) h1) with rfl | rfl
  · exact .inl (by rw [← hk, zpow_one])
  · exact .inr (by rw [← hk, zpow_neg_one])

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]
  {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}

/-- The end of a component of the surface on a side. -/
abbrev ChamberTree.endSet (R : ChamberTree D a₀ T) (u : R.cut.surface) (s : ℝ) : Set X :=
  R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = s}

variable (R : ChamberTree D a₀ T) {x : X} (hx : x ∈ cutSet R.cut.collar)
  (γ : Path (a₀ : X) x) {ι : Type} (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
  (δ : ∀ r, Path (a r : ↥(piece R.cut x)) (pieceBase hx))
  (c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx))

/-- **What a boundary torus gives to the model of a chamber.** -/
structure TorusData (φ : C(Circle × Circle, ↥(piece R.cut x))) where
  /-- The base point on the torus. -/
  point : Circle × Circle
  /-- The path to the base point of the chamber. -/
  path : Path (φ point) (pieceBase hx)
  /-- Whether the torus lies in the seam. -/
  full : Bool
  /-- The number of regions. -/
  len : ℕ
  /-- A torus of the seam is one region. -/
  len_full : full = true → len = 1
  /-- The regions in turn. -/
  region : 0 < len → ℤ → ι
  /-- They repeat. -/
  region_eq_iff : ∀ h i i', region h i = region h i' ↔ (len : ℤ) ∣ i - i'
  /-- They are the regions on the torus. -/
  region_mem_iff : ∀ r, (a r : ↥(piece R.cut x)) ∈ range φ ↔ ∃ h i, region h i = r
  /-- The core. -/
  core : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)
  /-- The translation along the chain. -/
  shift : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)
  /-- The classes that carry the groups of the regions to the torus. -/
  conj : ℤ → FundamentalGroup ↥(piece R.cut x) (pieceBase hx)
  /-- In a chain the core and the translation generate, and the core meets the fibre. -/
  chain : 0 < len → full = false →
    Subgroup.closure {core, shift} = (FundamentalGroup.map φ point).range.map
        (fundamentalGroupMulEquivOfPath path).toMonoidHom ∧
      (∃ m : ℤ, m ≠ 0 ∧ (core ^ m = c ∨ core ^ m = c⁻¹)) ∧
      ∀ i, conj (i + len) = shift * conj i
  /-- The group of a region of a chain. -/
  mem_chain_iff : ∀ h, full = false → ∀ i z,
    z ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a (region h i)) (δ (region h i)) ↔
      conj i * z * (conj i)⁻¹ ∈ Subgroup.zpowers core
  /-- The group of a torus of the seam. -/
  mem_full_iff : ∀ h, full = true → ∀ i z,
    z ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a (region h i)) (δ (region h i)) ↔
      conj 0 * z * (conj 0)⁻¹ ∈ (FundamentalGroup.map φ point).range.map
        (fundamentalGroupMulEquivOfPath path).toMonoidHom
  /-- The components of the walls. -/
  wall : ℤ → R.cut.surface
  /-- Their sides. -/
  sign : ℤ → ℝ
  /-- A side is one or minus one. -/
  sign_eq : ∀ i, sign i = 1 ∨ sign i = -1
  /-- The paths to the walls. -/
  wallPath : ∀ i, Path x (R.cut.collar (wall i, sign i))
  /-- They stay in the chamber. -/
  wallPath_mem : ∀ i t, wallPath i t ∈ piece R.cut x
  /-- The ends of the walls lie on the torus. -/
  end_subset : (len = 0 ∨ full = false) → ∀ i,
    R.endSet (wall i) (sign i) ⊆ Subtype.val '' range φ
  /-- The walls repeat. -/
  wall_eq_iff : (len = 0 ∨ full = false) → ∀ i i',
    (sign i = sign i' ∧ (wall i' : X) ∈ connectedComponentIn R.cut.surface (wall i) ↔
      len = 0 ∨ (len : ℤ) ∣ i - i')
  /-- They cover the torus off the seam. -/
  exists_end : ∀ q, (φ q : X) ∉ D.seam →
    (len = 0 ∨ full = false) ∧ ∃ i, (φ q : X) ∈ R.endSet (wall i) (sign i)
  /-- What fixes the neighbour behind a torus off the seam. -/
  torus_wall : len = 0 →
    T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
      (R.wallNeighbour (sign_eq 0) (wall 0) (γ.trans (wallPath 0))) ∧
    ∀ z, chamberMap hx γ a δ z • R.wallNeighbour (sign_eq 0) (wall 0) (γ.trans (wallPath 0)) =
        R.wallNeighbour (sign_eq 0) (wall 0) (γ.trans (wallPath 0)) ↔
      ∃ g ∈ (FundamentalGroup.map φ point).range.map
        (fundamentalGroupMulEquivOfPath path).toMonoidHom, z = MirrorGroup.incl _ g
  /-- What fixes a neighbour behind a chain. -/
  pair_wall : ∀ h, full = false → ∀ i,
    T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
      (R.wallNeighbour (sign_eq i) (wall i) (γ.trans (wallPath i))) ∧
    ∀ z, chamberMap hx γ a δ z • R.wallNeighbour (sign_eq i) (wall i) (γ.trans (wallPath i)) =
        R.wallNeighbour (sign_eq i) (wall i) (γ.trans (wallPath i)) ↔
      z ∈ Subgroup.closure {MirrorGroup.incl _ core,
        MirrorGroup.incl _ (conj i) * MirrorGroup.mirror _ (region h i) *
          (MirrorGroup.incl _ (conj i))⁻¹,
        MirrorGroup.incl _ (conj (i + 1)) * MirrorGroup.mirror _ (region h (i + 1)) *
          (MirrorGroup.incl _ (conj (i + 1)))⁻¹}

variable {c}

/-- **Every boundary torus of a vertical chamber gives its data.** -/
theorem ChamberTree.nonempty_torusData {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hor : Canon.IsOrientableManifold 3 X) (hinj : Injective (chamberMap hx γ a δ))
    (hfix : ∀ z, chamberMap hx γ a δ z • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))))
    (ha : ∀ s, ∃! r, Joined (a r) s) (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hmemc : ∀ r, c ∈ peripheralSubgroupB _ (a r) (δ r))
    (hreg : ∀ s : ↥(Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
      ∃ d : Path (s : ↥(piece R.cut x)) (pieceBase hx),
        c ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) s d)
    {φ : C(Circle × Circle, ↥(piece R.cut x))} (hφ : IsEmbedding φ)
    (hφb : range φ ⊆ manifoldBoundary 3 ↥(piece R.cut x))
    (hclopen : ∀ A : Set ↥(piece R.cut x), IsPreconnected A →
      A ⊆ manifoldBoundary 3 ↥(piece R.cut x) → (A ∩ range φ).Nonempty → A ⊆ range φ)
    {u₀ : R.cut.surface} {s₀ : ℝ} (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hu₀ : R.cut.collar (u₀, s₀) ∈ piece R.cut x) :
    Nonempty (TorusData R hx γ a δ c φ) := by
  classical
  have hSb : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)) ⊆
      manifoldBoundary 3 ↥(piece R.cut x) := fun z hz =>
    (R.manifoldBoundary_chamber hseam hx).symm ▸ Or.inr hz
  have hstay : ∀ {u v : ↥(piece R.cut x)} (l : Path u v),
      (∀ t, l t ∈ (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x))) → u ∈ range φ →
        ∀ t, l t ∈ range φ := fun l hl hu t =>
    hclopen (range l) (isPreconnected_range l.continuous)
      (range_subset_iff.2 fun t => hSb (hl t)) ⟨_, ⟨0, l.source⟩, hu⟩ ⟨t, rfl⟩
  rcases R.boundaryTorus_cases hseam hor hbinj hx hinf hn hreg hφ hφb with
    hoff | hin | ⟨κ, _, kind, j, hj, hcover, ⟨C⟩, hmem, hdisj, hwall⟩
  · -- off the seam
    obtain ⟨p⟩ : Nonempty (Path (φ (1, 1)) (pieceBase hx)) := joined_pieceBase hx _
    obtain ⟨u, sg, hsg, π, hπ, him, hadj, hiff⟩ := R.exists_offSeamTorus hC₀ hseam hx γ a δ hinj
      hfix φ hφ hφb hclopen hoff p
    refine ⟨⟨(1, 1), p, false, 0, fun h => absurd h Bool.false_ne_true,
      fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun r => ?_, 1, 1,
      fun _ => 1, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0),
      fun h => absurd h (lt_irrefl 0), fun _ => u, fun _ => sg, fun _ => hsg, fun _ => π,
      fun _ => hπ, fun _ _ => him.ge, fun _ _ _ => ⟨fun _ => .inl rfl, fun _ => ⟨rfl,
        mem_connectedComponentIn u.2⟩⟩, fun q _ => ⟨.inl rfl, 0, him.le ⟨_, ⟨q, rfl⟩, rfl⟩⟩,
      fun _ => ⟨hadj, hiff⟩, fun h => absurd h (lt_irrefl 0)⟩⟩
    exact iff_of_false (fun ⟨q, hq⟩ => hoff q (hq ▸ (a r).2)) fun ⟨h, _⟩ => lt_irrefl 0 h
  · -- in the seam
    obtain ⟨p⟩ : Nonempty (Path (φ (1, 1)) (pieceBase hx)) := joined_pieceBase hx _
    obtain ⟨r₀, h₀, hr₀, hgrp⟩ := exists_seamTorus a δ ha φ hφ
      (range_subset_iff.2 hin) hstay p
    obtain ⟨π₀⟩ : Nonempty (Path (⟨_, hu₀⟩ : ↥(piece R.cut x)) (pieceBase hx)) :=
      joined_pieceBase hx _
    refine ⟨⟨(1, 1), p, true, 1, fun _ => rfl, fun _ _ => r₀, fun _ i i' => ?_, fun r => ?_, 1, 1,
      fun _ => h₀, fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h,
      fun _ _ _ z => hgrp z, fun _ => u₀, fun _ => s₀, fun _ => hs₀,
      fun _ => (π₀.symm.map continuous_subtype_val), fun _ t => (π₀.symm t).2,
      fun h => h.elim (fun e => absurd e one_ne_zero) Bool.noConfusion,
      fun h => h.elim (fun e => absurd e one_ne_zero) Bool.noConfusion,
      fun q hq => absurd (hin q) hq, fun h => absurd h one_ne_zero,
      fun _ h => Bool.noConfusion h⟩⟩
    · exact iff_of_true rfl (by simp)
    · exact (hr₀ r).trans ⟨fun h => ⟨one_pos, 0, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  · -- a chain
    obtain ⟨p⟩ : Nonempty (Path (φ (C.curve 0)) (pieceBase hx)) := joined_pieceBase hx _
    obtain ⟨core, τ, ρ, h, hgen, -, -, hper, hρ, hρs, hgrp, hd, hseg⟩ :=
      C.exists_regionData a δ ha hj hcover φ hφ hstay hmem
        (fun k k' hk hk' => hdisj k k' (hk.trans hk'.symm)) p
    choose u sg hsg π hπ him hadj hiff using fun i => R.exists_chainWall hC₀ hx γ a δ hinj hfix hφ
      C hj hmem hwall p (fun i => (hd i).imp fun d hd => ⟨fun t => (hd.1 t).1, hd.2⟩) hseg i
    have hkind : ∀ i : ℤ, kind (C.index (2 * i + 1)) = false := fun i =>
      Bool.eq_false_iff.2 fun h' => (Int.not_even_iff_odd.2 ⟨i, rfl⟩) ((C.kind_iff _).1 h')
    have hself : ∀ i, R.cut.collar (u i, sg i) ∈ R.endSet (u i) (sg i) := fun i =>
      ⟨(u i, sg i), ⟨mem_connectedComponentIn (u i).2, rfl⟩, rfl⟩
    refine ⟨⟨C.curve 0, p, false, C.len, fun h => absurd h Bool.false_ne_true, fun _ => ρ,
      fun _ => hρ, fun r => (hρs r).trans ⟨fun e => ⟨C.len_pos, e⟩, fun ⟨_, e⟩ => e⟩,
      core, τ, h, fun _ _ => ⟨hgen, ?_, hper⟩, fun _ _ => hgrp,
      fun _ h => absurd h Bool.false_ne_true, u, sg, hsg, π, hπ, fun _ i => ?_,
      fun _ i i' => ?_, fun q hq => ⟨.inr rfl, ?_⟩, fun h => absurd h C.len_pos.ne',
      fun _ _ i => ⟨hadj i, hiff i⟩⟩⟩
    · have hc : h 0 * c * (h 0)⁻¹ ∈ Subgroup.zpowers core := (hgrp 0 c).1 (hmemc _)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hc
      refine ⟨m, fun hm0 => hinf ?_, ?_⟩
      · rw [hm0, zpow_zero, eq_comm, conj_eq_one_iff] at hm
        exact hm ▸ IsOfFinOrder.one
      · rw [hm]
        exact conj_eq_or_inv_of_normal hinf hn _
    · rw [ChamberTree.endSet, ← him i]
      rintro _ ⟨q, -, rfl⟩
      exact ⟨φ q, ⟨q, rfl⟩, rfl⟩
    · have hinjφ : Injective fun q => (φ q : X) := Subtype.val_injective.comp hφ.injective
      constructor
      · rintro ⟨hs, hmemu⟩
        have hE : R.endSet (u i) (sg i) = R.endSet (u i') (sg i') := by
          simp only [ChamberTree.endSet, hs, connectedComponentIn_eq hmemu]
        rw [ChamberTree.endSet, ChamberTree.endSet, ← him i, ← him i'] at hE
        have hr := (image_injective.2 hinjφ) hE
        have hk : C.index (2 * i + 1) = C.index (2 * i' + 1) := by
          by_contra hne
          obtain ⟨q', hq'⟩ := hr.le ⟨((1 : Circle), ⟨1 / 2, by norm_num, by norm_num⟩), rfl⟩
          rcases C.isRim_of_eq hj hne hq'.symm with e | e <;>
            simp [Subtype.ext_iff] at e
        obtain ⟨d, hd⟩ := (C.index_eq_iff _ _).1 hk
        exact .inr ⟨d, by push_cast at hd; linarith⟩
      · rintro (e | ⟨d, hd⟩)
        · exact absurd e C.len_pos.ne'
        have hk : C.index (2 * i + 1) = C.index (2 * i' + 1) :=
          (C.index_eq_iff _ _).2 ⟨d, by push_cast; linarith⟩
        have hmem' := hself i'
        rw [ChamberTree.endSet, ← him i', ← hk, him i] at hmem'
        obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hmem'
        obtain rfl := R.cut.isOpenEmbedding.injective hq
        exact ⟨hq2.symm, hq1⟩
    · obtain ⟨k, q', hq'⟩ := hcover q
      have hk : kind k = false := Bool.eq_false_iff.2 fun hk =>
        hq ((hmem q).2 ⟨k, hk, q', hq'⟩)
      obtain ⟨n, rfl⟩ := C.surjective k
      obtain ⟨i, rfl⟩ : Odd n :=
        Int.not_even_iff_odd.1 fun he => Bool.false_ne_true (hk ▸ (C.kind_iff n).2 he)
      exact ⟨i, (him i).le ⟨q, ⟨q', hq'⟩, rfl⟩⟩

end LowDimensionalTopology.Chambers

end
