/-
Vertical models at the fibred vertices of a tree of chambers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberData
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberPeripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.WallFacts
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalChamber
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.VerticalShape

/-!
# Vertical models at the fibred vertices of a tree of chambers

Where the fibre of a vertex lies in every region group of its chamber and no reflection inverts
it, the boundary tori of the chamber give a bordered group, regions along chains and walls, and
so a vertical model of the vertex.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.exists_verticalKindModel`: the vertical model.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet isClosed_piece)
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Fibred LowDimensionalTopology.Refuter
open LowDimensionalTopology.Splitting (IsRigidSplitting)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- A conjugate lies in the powers of the fibre exactly when the element does. -/
theorem conj_mem_zpowers_fibre_iff {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (y z : BorderedGroup ε g n α β) :
    y⁻¹ * z * y ∈ Subgroup.zpowers fibre ↔ z ∈ Subgroup.zpowers fibre := by
  have hn : (Subgroup.zpowers (fibre : BorderedGroup ε g n α β)).Normal :=
    normal_zpowers_fibre_bordered
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [mul_assoc] using hn.conj_mem _ h y
  · simpa using hn.conj_mem _ h y⁻¹

variable {X M : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam}

namespace ChamberTree

variable {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)
  {x : X} (hx : x ∈ cutSet R.cut.collar)

/-- A component of the surface has a point off the seam. -/
theorem exists_off_seam (u : R.cut.surface) :
    ∃ v : R.cut.surface, (v : X) ∈ connectedComponentIn R.cut.surface u ∧ (v : X) ∉ D.seam := by
  rcases R.annulus_or_torus u u.2 with ⟨j, -, hr, hrims⟩ | ⟨hd, -⟩
  · refine ⟨⟨j (1, ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩, hr.le ⟨_, rfl⟩, fun h => ?_⟩
    · exact connectedComponentIn_subset _ _ (hr.le ⟨_, rfl⟩)
    · rcases (hrims _).1 h with e | e <;> simp [Subtype.ext_iff] at e
  · exact ⟨u, mem_connectedComponentIn u.2, disjoint_left.1 hd (mem_connectedComponentIn u.2)⟩

variable [T2Space X] [PathConnectedSpace X]

include hx in
/-- A chamber has an end of a wall. -/
theorem exists_end_mem_piece :
    ∃ (u : R.cut.surface) (s : ℝ), (s = 1 ∨ s = -1) ∧ R.cut.collar (u, s) ∈ piece R.cut x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  by_contra hno
  have hclopen : IsClopen (piece R.cut x) := ⟨isClosed_piece R.cut.isOpenEmbedding hx,
    isOpen_iff_mem_nhds.2 fun z hz => mem_interior_iff_mem_nhds.1
      (mem_interior_piece hx hz fun ⟨⟨u, s⟩, hs, e⟩ => hno ⟨u, s, hs, e ▸ hz⟩)⟩
  obtain ⟨y, hy⟩ := R.surface_nonempty
  exact cutSet_subset_compl R.cut (connectedComponentIn_subset _ _
    ((hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩).ge (mem_univ y))) hy

variable [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]

/-- **A vertical model at a vertex whose fibre lies in all region groups of its chamber.** -/
theorem exists_verticalKindModel {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hor : Canon.IsOrientableManifold 3 X) (hirr : Canon.IsIrreducible X) {small : Set W}
    {fib : W → D.FlipGroup a₀}
    (hW : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range T small fib)
    {w : W} (hw : w ∉ small) (γ : Path (a₀ : X) x) (k : D.FlipGroup a₀) (J : Type)
    (a : J → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
    (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
    (e : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ≃*
      stabilizer (D.FlipGroup a₀) w)
    (c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx))
    (hk : k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
      Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w)
    (ha : ∀ s, ∃! j, Joined (a j) s)
    (hpar : ∀ z, SemidirectProduct.rightHom (e z : D.FlipGroup a₀) = MirrorGroup.parity _ z)
    (hincl : ∀ g, (e (MirrorGroup.incl _ g) : D.FlipGroup a₀) = k * SemidirectProduct.inl
      (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g)) * k⁻¹)
    (hmir : ∀ j, (e (MirrorGroup.mirror _ j) : D.FlipGroup a₀) =
      k * (SemidirectProduct.inl (D.crossing a₀ (a := seamPoint a j)
        (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map (D.copy false))) *
          D.flipElem a₀) * k⁻¹)
    (hc : (e (MirrorGroup.incl _ c) : D.FlipGroup a₀) = fib w) (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal) (hmemc : ∀ j, c ∈ peripheralSubgroupB _ (a j) (δ j))
    (hreg : ∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
      ∃ d : Path (s : ↥(piece R.cut x)) (pieceBase hx), c ∈ peripheralSubgroupB _ s d)
    (hnb : ∀ b, T.Adj w b → fib w • b = b) :
    ∃ N : VertexModel T
        (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)) w,
      IsVerticalKindModel N ∧
      ∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm := by
  classical
  -- the map of the chamber
  have hval : ∀ z, (e z : D.FlipGroup a₀) = k * chamberMap hx γ a δ z * k⁻¹ := fun z =>
    DFunLike.congr_fun (MirrorGroup.hom_ext
      (f := (stabilizer (D.FlipGroup a₀) w).subtype.comp e.toMonoidHom)
      (g := (MulAut.conj k).toMonoidHom.comp (chamberMap hx γ a δ))
      (MonoidHom.ext fun g => by simp [hincl, chamberMap_incl, MulAut.conj_apply])
      fun j => by simp [hmir, chamberMap_mirror, MulAut.conj_apply]) z
  have hinj : Injective (chamberMap hx γ a δ) := fun p q hpq =>
    e.injective (Subtype.ext (by rw [hval, hval, hpq]))
  have hsmul : ∀ z (v v' : W), (e z : D.FlipGroup a₀) • k • v = k • v' ↔
      chamberMap hx γ a δ z • v = v' := fun z v v' => by
    rw [hval, ← mul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff]
  have hfix : ∀ z, chamberMap hx γ a δ z • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))) := fun z =>
    (hsmul z _ _).1 (by rw [hk]; exact (e z).2)
  -- the chamber and its boundary tori
  obtain ⟨hcpt, hconn, horQ, hirrQ⟩ := R.chamber_facts hirr hor hx
  have hbd := R.manifoldBoundary_chamber hseam hx
  have hnb' : ∀ v, T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx)
      (qmk γ)) : Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ))) v →
      chamberMap hx γ a δ (MirrorGroup.incl _ c) • v = v := fun v hv =>
    (hsmul _ _ _).1 (by rw [hc]; exact hnb _ (hk ▸ R.adj_smul hC₀ k hv))
  obtain ⟨n, φ, hn0, hφ, hd, hcov, hdata⟩ := exists_chamberBorderedData horQ hirrQ
    (R.manifoldBoundary_chamber_nonempty hseam hx)
    (fun y hy => R.nonempty_homeomorph_boundaryComponent hseam hx hbinj hor hirr hinf hn hreg hy)
    c hinf hn (R.exists_mem_boundaryGroups hC₀ hseam hbinj hor hirr hx γ a δ hinj hfix hinf hn
      hreg hnb')
  have hφb : ∀ i, range (φ i) ⊆ manifoldBoundary 3 ↥(piece R.cut x) := fun i =>
    hcov ▸ subset_iUnion (fun i => range (φ i)) i
  obtain ⟨u₀, s₀, hs₀, hu₀⟩ := R.exists_end_mem_piece hx
  have hdatum : ∀ i, Nonempty (TorusData R hx γ a δ c (φ i)) := fun i =>
    R.nonempty_torusData hx γ a δ hC₀ hseam hbinj hor hinj hfix ha hinf hn hmemc hreg
      (hφ i).isEmbedding (hφb i)
      (fun A hA hsub hne => subset_range_of_isPreconnected φ hd hA (hcov ▸ hsub) hne) hs₀ hu₀
  let d : ∀ i, TorusData R hx γ a δ c (φ i) := fun i => (hdatum i).some
  -- the bordered group
  obtain ⟨ε, g, r, α, β, ψ, y, hg, hα, hco, himg, hch⟩ := hdata (fun i => (d i).point)
    (fun i => (d i).path) (fun i => 0 < (d i).len ∧ (d i).full = false) (fun i => (d i).core)
    (fun i => (d i).shift)
    fun i hi => ⟨((d i).chain hi.1 hi.2).1, ((d i).chain hi.1 hi.2).2.1⟩
  let full : Fin n → Bool := fun i => (d i).full
  let len : Fin n → ℕ := fun i => (d i).len
  let τ : Fin n → FundamentalGroup ↥(piece R.cut x) (pieceBase hx) := fun i =>
    if full i then ψ.symm (y i * periph i * (y i)⁻¹) else (d i).shift
  let h : Fin n → ℤ → FundamentalGroup ↥(piece R.cut x) (pieceBase hx) := fun i m =>
    if full i then τ i ^ m * (d i).conj 0 else (d i).conj m
  have hτf : ∀ i, full i = true → ψ (τ i) = y i * periph i * (y i)⁻¹ := fun i hf => by
    rw [show τ i = ψ.symm (y i * periph i * (y i)⁻¹) from if_pos hf, ψ.apply_symm_apply]
  have hτ : ∀ i, ∃ a : ℤˣ, 0 < len i → ∃ b : ℤ,
      ψ (τ i) = y i * (periph i ^ (a : ℤ) * fibre ^ b) * (y i)⁻¹ := fun i => by
    by_cases hf : full i = true
    · exact ⟨1, fun _ => ⟨0, by
        rw [hτf i hf, Units.val_one, zpow_one, zpow_zero, mul_one]⟩⟩
    by_cases hl : 0 < len i
    · obtain ⟨a, b, hab⟩ := (hch i ⟨hl, by simpa [full] using hf⟩).2
      exact ⟨a, fun _ => ⟨b, by simpa [τ, hf] using hab⟩⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose sgn hτ using hτ
  have hh : ∀ i m, 0 < len i → h i (m + len i) = τ i * h i m := fun i m hl => by
    by_cases hf : full i = true
    · simp only [h, hf, if_true, show len i = 1 from (d i).len_full hf, Nat.cast_one,
        zpow_add_one, ← mul_assoc, (Commute.self_zpow (τ i) m).eq]
    · simp only [h, τ, hf, Bool.false_eq_true, if_false]
      exact ((d i).chain hl (by simpa [full] using hf)).2.2 m
  let ρ : ∀ i, 0 < len i → ℤ → J := fun i => (d i).region
  have hρmem : ∀ i hl m, (a (ρ i hl m) : ↥(piece R.cut x)) ∈ range (φ i) := fun i hl m =>
    ((d i).region_mem_iff _).2 ⟨hl, m, rfl⟩
  have hρ : ∀ i hl i' hl' m m', ρ i hl m = ρ i' hl' m' ↔ i = i' ∧ (len i : ℤ) ∣ m - m' := by
    intro i hl i' hl' m m'
    refine ⟨fun e' => ?_, ?_⟩
    · obtain rfl : i = i' := by_contra fun hne =>
        disjoint_left.1 (hd hne) (hρmem i hl m) (e' ▸ hρmem i' hl' m')
      exact ⟨rfl, ((d i).region_eq_iff hl m m').1 e'⟩
    · rintro ⟨rfl, hdvd⟩
      exact ((d i).region_eq_iff hl m m').2 hdvd
  have hρs : ∀ j, ∃ i hl m, ρ i hl m = j := fun j => by
    have hj : (a j : ↥(piece R.cut x)) ∈ ⋃ i, range (φ i) := by
      rw [hcov, hbd]
      exact .inr (a j).2
    obtain ⟨i, hi⟩ := mem_iUnion.1 hj
    exact ⟨i, ((d i).region_mem_iff j).1 hi⟩
  have hψmem : ∀ i g, g ∈ (FundamentalGroup.map (φ i) (d i).point).range.map
        (fundamentalGroupMulEquivOfPath (d i).path).toMonoidHom ↔
      ψ g ∈ (peripheralSubgroup i).map (MulAut.conj (y i)).toMonoidHom := fun i g => by
    rw [← himg i, ← Subgroup.map_map]
    exact (Subgroup.mem_map_iff_mem ψ.injective).symm
  have hH : ∀ i hl m z, z ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a (ρ i hl m))
        (δ (ρ i hl m)) ↔ (y i)⁻¹ * ψ (h i m * z * (h i m)⁻¹) * y i ∈
      reflectionSubgroup ε g α β full len ⟨i, chainIndex hl m⟩ := fun i hl m z => by
    by_cases hf : full i = true
    · rw [(d i).mem_full_iff hl hf m z, hψmem, reflectionSubgroup, if_pos hf,
        Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
        show h i m * z * (h i m)⁻¹ =
          τ i ^ m * ((d i).conj 0 * z * ((d i).conj 0)⁻¹) * (τ i ^ m)⁻¹ by
            simp only [h, hf, if_true]; group,
        map_mul ψ (τ i ^ m * _), map_mul ψ (τ i ^ m), map_inv, map_zpow, hτf i hf, conj_zpow]
      have hp : (periph i ^ m : BorderedGroup ε g n α β) ∈ peripheralSubgroup i :=
        Subgroup.zpow_mem _ (Subgroup.subset_closure (.inl rfl)) m
      rw [show ∀ b : BorderedGroup ε g n α β, (y i)⁻¹ * (y i * periph i ^ m * (y i)⁻¹ * b *
          (y i * periph i ^ m * (y i)⁻¹)⁻¹) * y i =
            periph i ^ m * ((y i)⁻¹ * b * y i) * (periph i ^ m)⁻¹ from fun b => by group,
        (peripheralSubgroup i).mul_mem_cancel_right (inv_mem hp),
        (peripheralSubgroup i).mul_mem_cancel_left hp]
    · have hf' : (d i).full = false := by simpa [full] using hf
      rw [(d i).mem_chain_iff hl hf' m z, reflectionSubgroup, if_neg hf,
        conj_mem_zpowers_fibre_iff, show h i m = (d i).conj m by simp [h, hf],
        ← Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective, MonoidHom.map_zpowers]
      rcases (hch i ⟨hl, hf'⟩).1 with e' | e' <;> simp [e']
  -- the shape
  obtain ⟨Ψ, -, -, hΨp⟩ := exists_verticalIso_of_regions (full := full)
    (H := fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ψ y sgn τ h hτ hh ρ
    hρ hρs hH
  have hshape : IsVerticalShape ε g α β full len := by
    refine isVerticalShape_of_not_commute hn0 hα hco hg (fun i hi => (d i).len_full hi) ?_
    obtain ⟨p, q, hpq⟩ := (hW.rigid w hw).1
    have hev : ∀ p : ↥(stabilizer (D.FlipGroup a₀) w ⊓
        (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range),
        MirrorGroup.parity _ (Ψ (e.symm ⟨p, p.2.1⟩)) = 1 := fun p => by
      obtain ⟨p', hp'⟩ := p.2.2
      rw [hΨp, ← hpar, e.apply_symm_apply]
      show SemidirectProduct.rightHom (p : D.FlipGroup a₀) = 1
      rw [← hp', SemidirectProduct.rightHom_inl]
    refine ⟨_, _, hev p, hev q, fun hcm => hpq ?_⟩
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at hcm
    have h1 := (hcm.map Ψ.symm).map e
    simp only [Ψ.symm_apply_apply, e.apply_symm_apply] at h1
    exact Subtype.ext (congrArg Subtype.val h1.eq :)
  -- the walls
  have hsame : ∀ i i' m m', (len i = 0 ∨ full i = false) → (len i' = 0 ∨ full i' = false) →
      ((d i).sign m = (d i').sign m' ∧
          ((d i').wall m' : X) ∈ connectedComponentIn R.cut.surface ((d i).wall m) ↔
        i = i' ∧ (len i = 0 ∨ (len i : ℤ) ∣ m - m')) := by
    intro i i' m m' hi hi'
    refine ⟨fun ⟨hs, hmem⟩ => ?_, ?_⟩
    · obtain ⟨q, hq, hq'⟩ := (d i).end_subset hi m ⟨((d i').wall m', (d i).sign m), ⟨hmem, rfl⟩,
        rfl⟩
      obtain ⟨q', hq'', hqq⟩ := (d i').end_subset hi' m' ⟨((d i').wall m', (d i).sign m),
        ⟨mem_connectedComponentIn ((d i').wall m').2, hs⟩, rfl⟩
      obtain rfl : q = q' := Subtype.val_injective (hq'.trans hqq.symm)
      obtain rfl : i = i' := by_contra fun hne => disjoint_left.1 (hd hne) hq hq''
      exact ⟨rfl, ((d i).wall_eq_iff hi m m').1 ⟨hs, hmem⟩⟩
    · rintro ⟨rfl, h'⟩
      exact ((d i).wall_eq_iff hi m m').2 h'
  have hall : ∀ (u : R.cut.surface) (s : ℝ), s = 1 ∨ s = -1 →
      R.cut.collar (u, s) ∈ piece R.cut x → ∃ i m, (len i = 0 ∨ full i = false) ∧
        (d i).sign m = s ∧ (u : X) ∈ connectedComponentIn R.cut.surface ((d i).wall m) := by
    intro u s hs hu
    obtain ⟨v, hv, hvs⟩ := R.exists_off_seam u
    obtain ⟨q, hq, hqe⟩ := R.connectedComponentIn_end_subset hx hs hu
      ⟨(v, s), ⟨hv, rfl⟩, rfl⟩
    obtain ⟨i, q', rfl⟩ := mem_iUnion.1 (hcov.ge hq)
    obtain ⟨hwall, m, hm⟩ := (d i).exists_end q'
      (by rw [hqe, R.collar_mem_seam]; exact hvs)
    obtain ⟨⟨v', s'⟩, ⟨hv', hs'⟩, hve⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (R.cut.isOpenEmbedding.injective (hve.trans hqe))
    refine ⟨i, m, hwall, hs'.symm, ?_⟩
    rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn u.2
  obtain ⟨hinjT, hinjP, hne, hper, hcover⟩ := R.walls_facts hC₀ hx γ k hk e full len
    (fun i => (d i).wall) (fun i => (d i).sign) (fun i => (d i).sign_eq)
    (fun i => (d i).wallPath) (fun i => (d i).wallPath_mem) hsame hall
  obtain ⟨N, hN, -, hstd⟩ := exists_vertexModel_vertical_chamber (T := T)
    (χ := SemidirectProduct.rightHom) e hpar ψ full len hshape y sgn τ h hτ hh ρ hρ hρs hH
    (fun i => k • R.wallNeighbour ((d i).sign_eq 0) ((d i).wall 0) (γ.trans ((d i).wallPath 0)))
    (fun i m => k • R.wallNeighbour ((d i).sign_eq m) ((d i).wall m) (γ.trans ((d i).wallPath m)))
    (fun i hl => ⟨hk ▸ R.adj_smul hC₀ k ((d i).torus_wall hl).1, fun z =>
      (hsmul z _ _).trans ((((d i).torus_wall hl).2 z).trans (by simp only [hψmem]))⟩)
    (fun i hl hf m => ⟨hk ▸ R.adj_smul hC₀ k ((d i).pair_wall hl hf m).1, fun z =>
      (hsmul z _ _).trans ((((d i).pair_wall hl hf m).2 z).trans (by
        have hh' : ∀ m, h i m = (d i).conj m := fun m =>
          if_neg (by simp [show full i = false from hf])
        rw [hh', hh']
        rcases (hch i ⟨hl, hf⟩).1 with e' | e'
        · rw [show ψ.symm fibre = (d i).core from ψ.symm_apply_eq.2 e'.symm]
        · rw [show ψ.symm fibre = ((d i).core)⁻¹ from
            ψ.symm_apply_eq.2 (by rw [map_inv, e', inv_inv]), map_inv, closure_insert_inv]))⟩)
    hper hinjT hinjP hne hcover
  exact ⟨N, hN, hstd⟩

end ChamberTree

end LowDimensionalTopology.Chambers

end
