/-
The two kinds of chambers with a fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberStabiliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.HorizontalVertex

/-!
# The cases of a fibred chamber

A reflection permutes the neighbours of a fibred vertex, so it carries the boundary subgroups of
the even part to their conjugates and keeps or inverts the fibre.  If one inverts it the vertex has
a horizontal model; otherwise the fibre is a loop of the piece in the group of every region.

## Main results

* `LowDimensionalTopology.Chambers.exists_inverted_or_mem`: the two cases in a mirror group.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_horizontal_or_vertical`: at a vertex of a chamber tree.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {O : Type} [Group O] {W : Type} [MulAction O W] {T : SimpleGraph W} {small : Set W}
  {fib : W → O} {χ : O →* Multiplicative (ZMod 2)}

/-- **A mirror keeps or inverts the fibre; if all keep it, it is in all their subgroups.** -/
theorem exists_inverted_or_mem (h : IsRigidSplitting χ.ker T small fib) {w : W} (hw : w ∉ small)
    {G J : Type} [Group G] {H : J → Subgroup G} (Φ : MirrorGroup H ≃* stabilizer O w)
    (hΦ : ∀ a, χ (Φ a : O) = MirrorGroup.parity H a) {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ} (hn : 0 < n) (hα : ∀ i, 2 ≤ α i) (hg : ε = false → g ≠ 0)
    (e : ↥(MirrorGroup.parity H).ker ≃* BorderedGroup ε g n α β) (y : Fin n → W)
    (hadj : ∀ j, T.Adj w (y j))
    (hfix : ∀ (j : Fin n) (a : ↥(MirrorGroup.parity H).ker),
      (Φ (a : MirrorGroup H) : O) • y j = y j ↔ e a ∈ peripheralSubgroup j)
    (hcov : ∀ z, T.Adj w z →
      ∃ j, ∃ a : ↥(MirrorGroup.parity H).ker, (Φ (a : MirrorGroup H) : O) • y j = z) :
    (∃ j, MirrorGroup.mirror H j * (e.symm fibre : MirrorGroup H) * MirrorGroup.mirror H j =
        (e.symm fibre : MirrorGroup H)⁻¹) ∨
      ∃ c : G, MirrorGroup.incl H c = (e.symm fibre : MirrorGroup H) ∧ ¬ IsOfFinOrder c ∧
        (Subgroup.zpowers c).Normal ∧ ∀ j, c ∈ H j := by
  -- the base is large
  have hL : IsLarge ε g n α := by
    refine (isLarge_or_commute_sq (β := β) hn hα hg).resolve_right fun hall => ?_
    obtain ⟨⟨a, b, hab⟩, -⟩ := h.rigid w hw
    let i : ↥(stabilizer O w ⊓ χ.ker) → ↥(MirrorGroup.parity H).ker := fun c =>
      ⟨Φ.symm ⟨c, c.2.1⟩, by rw [MonoidHom.mem_ker, ← hΦ, Φ.apply_symm_apply]; exact c.2.2⟩
    have hi : ∀ c, (Φ (i c : MirrorGroup H) : O) = c := fun c =>
      congrArg Subtype.val (Φ.apply_symm_apply _)
    refine hab (Subtype.ext ?_)
    have h1 := ((hall (e (i a)) (e (i b))).map e.symm.toMonoidHom).map
      ((stabilizer O w).subtype.comp (Φ.toMonoidHom.comp (MirrorGroup.parity H).ker.subtype))
    simpa [hi] using h1.eq
  set t : MirrorGroup H := ((e.symm fibre : ↥(MirrorGroup.parity H).ker) : MirrorGroup H) with ht
  -- a mirror keeps or inverts it
  have hmirror : ∀ j, MirrorGroup.mirror H j * t * MirrorGroup.mirror H j = t ∨
      MirrorGroup.mirror H j * t * MirrorGroup.mirror H j = t⁻¹ := fun j => by
    set m := MirrorGroup.mirror H j with hm
    have hmm : m * m = 1 := MirrorGroup.mirror_mul_self H j
    let cm : ↥(MirrorGroup.parity H).ker ≃* ↥(MirrorGroup.parity H).ker := MulAut.conjNormal m
    have hcm : ∀ k, (cm k : MirrorGroup H) = m * k * m := fun k => by
      rw [show (cm k : MirrorGroup H) = m * k * m⁻¹ from MulAut.conjNormal_apply m k, hm,
        MirrorGroup.inv_mirror]
    let φ := e.symm.trans (cm.trans e)
    have hz : ∀ i, ∃ i', ∃ b : ↥(MirrorGroup.parity H).ker,
        (Φ (b : MirrorGroup H) : O) • y i' = (Φ m : O) • y i := fun i => hcov _ (by
      have := h.preservesAdj (Φ m : O) (hadj i)
      rwa [mem_stabilizer_iff.1 (Φ m).2] at this)
    choose σ b hb using hz
    obtain ⟨k, hk⟩ := exists_map_fibre hL hn φ (σ := σ) (y := fun i => e (b i)) fun i x hx => by
      have hx' : (Φ (e.symm x : MirrorGroup H) : O) • y i = y i :=
        (hfix i _).2 (by rwa [e.apply_symm_apply])
      have : (e (b i))⁻¹ * φ x * e (b i) = e ((b i)⁻¹ * cm (e.symm x) * b i) := by simp [φ]
      rw [this]
      refine (hfix _ _).1 ?_
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hcm, map_mul, map_inv, mul_smul, hb]
      rw [inv_smul_eq_iff, hb, ← mul_smul (Φ m : O) (Φ m : O), ← Subgroup.coe_mul, ← map_mul,
        hmm, map_one, OneMemClass.coe_one, one_smul, hx']
    have hinv : φ (φ fibre) = fibre := by
      have : ∀ z, cm (cm z) = z := fun z => Subtype.ext (by
        rw [hcm, hcm]; simp only [← mul_assoc, hmm, one_mul]; rw [mul_assoc, hmm, mul_one])
      simp [φ, this]
    rw [hk, map_zpow, hk, ← zpow_mul] at hinv
    have hk2 : k * k = 1 := by
      have := hL.fibre_zpow_eq_one (β := β) (m := k * k - 1)
        (by rw [zpow_sub_one, hinv, mul_inv_cancel])
      omega
    have hval : m * t * m = (e.symm (φ fibre) : MirrorGroup H) := by simp [φ, hcm, ht]
    rw [hval, hk, map_zpow, SubgroupClass.coe_zpow]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk2 with rfl | rfl
    exacts [.inl (zpow_one _), .inr (zpow_neg_one _)]
  by_cases hinv : ∃ j, MirrorGroup.mirror H j * t * MirrorGroup.mirror H j = t⁻¹
  · exact .inl hinv
  push Not at hinv
  refine .inr ?_
  have hcomm : ∀ j, Commute t (MirrorGroup.mirror H j) := fun j => by
    have h1 := (hmirror j).resolve_right (hinv j)
    show t * MirrorGroup.mirror H j = MirrorGroup.mirror H j * t
    conv_lhs => rw [← h1]
    rw [mul_assoc, MirrorGroup.mirror_mul_self, mul_one]
  have htev : MirrorGroup.parity H t = 1 := (e.symm fibre).2
  have hinf : ¬ IsOfFinOrder t := fun hf => by
    obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    have h1 : (e.symm fibre) ^ N = 1 := Subtype.ext (by simpa [ht] using hN1)
    have := congrArg e h1
    rw [map_pow, map_one, e.apply_symm_apply, ← zpow_natCast] at this
    have := hL.fibre_zpow_eq_one this
    omega
  obtain ⟨c, hc, hmem⟩ : ∃ c, MirrorGroup.incl H c = t ∧ ∀ j, c ∈ H j := by
    rcases isEmpty_or_nonempty J with hJ | ⟨⟨j⟩⟩
    · have htop := MirrorGroup.closure_range_union H
      rw [range_eq_empty (MirrorGroup.mirror H), union_empty, ← MonoidHom.coe_range,
        Subgroup.closure_eq] at htop
      obtain ⟨c, hc⟩ : t ∈ (MirrorGroup.incl H).range := htop ▸ Subgroup.mem_top t
      exact ⟨c, hc, fun j => isEmptyElim j⟩
    · obtain ⟨c, -, hc⟩ := MirrorGroup.commute_and_parity_iff.1 ⟨hcomm j, htev⟩
      refine ⟨c, hc, fun i => ?_⟩
      obtain ⟨c', hc', hce⟩ := MirrorGroup.commute_and_parity_iff.1 ⟨hcomm i, htev⟩
      rwa [MirrorGroup.injective_incl H (hc.trans hce.symm)]
  refine ⟨c, hc, fun hf => hinf (hc ▸ (MirrorGroup.incl H).isOfFinOrder hf),
    ⟨fun x hx a => ?_⟩, hmem⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hk := conj_fibre_bordered (e ⟨MirrorGroup.incl H a, MirrorGroup.parity_incl H a⟩)
  have h2 := congrArg (fun z => ((e.symm z : ↥(MirrorGroup.parity H).ker) : MirrorGroup H)) hk
  simp only [map_mul, map_inv, map_zpow, e.symm_apply_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    SubgroupClass.coe_zpow, ← ht, ← hc] at h2
  rw [← map_inv, ← map_mul, ← map_mul, ← map_zpow] at h2
  rw [← conj_zpow, MirrorGroup.injective_incl H h2, ← zpow_mul]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers c) _

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {D : Doubling X M} {a₀ : D.seam}

/-- **A fibred vertex of a tree of chambers has a horizontal model or a vertical fibre.** -/
theorem ChamberTree.exists_horizontal_or_vertical {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) {CM : TwoSidedCut M}
    (hCM : CM.surface = ⋃₀ 𝒯) {F : FibrationChoice M} {v : Piece (D.base a₀) CM.surfaceᶜ}
    {t : FundamentalGroup M (D.base a₀)} (ht : IsVertexFibre CM F v t)
    {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
    {fib : W → D.FlipGroup a₀}
    (hsplit : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range T small fib)
    {ι : Piece (D.base a₀) CM.surfaceᶜ → W}
    (hstab : ∀ g, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v)
    (hv : ι v ∉ small) (hfibv : fib (ι v) = SemidirectProduct.inl t)
    {ν : Piece (D.base a₀) CM.surfaceᶜ → W}
    (hν : ∀ a, (CM.graph (D.base a₀)).Adj v a → T.Adj (ι v) (ν a))
    (hνinj : ∀ a b, (CM.graph (D.base a₀)).Adj v a → (CM.graph (D.base a₀)).Adj v b → ν a = ν b →
      a = b)
    (hνsurj : ∀ z, T.Adj (ι v) z → ∃ a, (CM.graph (D.base a₀)).Adj v a ∧ ν a = z)
    (hνsmul : ∀ g a, g • v = v → (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a))
    (R : ChamberTree D a₀ T) :
    (∃ N : Refuter.VertexModel T
        (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)) (ι v),
      Refuter.IsHorizontalKindModel N ∧
      (∀ sm : Prop, ¬ sm →
        Refuter.IsStandardVertex { N.vertex with ends := N.glued } sm) ∧
      ∃ i k : ℤ, i ≠ 0 ∧ k ≠ 0 ∧ N.fibreVal ^ i = fib (ι v) ^ k) ∨
    ∃ (x : X) (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) (k : D.FlipGroup a₀)
      (J : Type) (a : J → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
      (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
      (e : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ≃*
        stabilizer (D.FlipGroup a₀) (ι v)) (c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)),
      k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = ι v ∧
      (∀ s, ∃! j, Joined (a j) s) ∧
      (∀ z, SemidirectProduct.rightHom (e z : D.FlipGroup a₀) = MirrorGroup.parity _ z) ∧
      (∀ g, (e (MirrorGroup.incl _ g) : D.FlipGroup a₀) = k * SemidirectProduct.inl
        (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g)) * k⁻¹) ∧
      (∀ j, (e (MirrorGroup.mirror _ j) : D.FlipGroup a₀) =
        k * (SemidirectProduct.inl (D.crossing a₀ (a := seamPoint a j)
          (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map (D.copy false))) *
            D.flipElem a₀) * k⁻¹) ∧
      (e (MirrorGroup.incl _ c) : D.FlipGroup a₀) = fib (ι v) ∧ ¬ IsOfFinOrder c ∧
      (Subgroup.zpowers c).Normal ∧
      (∀ j, c ∈ peripheralSubgroupB _ (a j) (δ j)) ∧
      ∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
        ∃ d : Path (s : ↥(piece R.cut x)) (pieceBase hx), c ∈ peripheralSubgroupB _ s d := by
  obtain ⟨x, hx, γ, k, J, a, δ, E, hk, ha, hpar, hincl, hmir⟩ :=
    R.exists_chamber_at hC₀ hseam hbinj (ι v)
  obtain ⟨ε, g, r, n, α, β, e, pts, hn, hg, hα, -, htv, hte, hadj, hfix, hinj, hcov⟩ :=
    exists_fibredVertex hM hirr hbdM h hne hCM ht
  have hker := SemidirectProduct.range_inl_eq_ker_rightHom (φ := D.flipAction a₀)
  obtain ⟨e', y, hfib, hadj', hfix', -, hcov'⟩ := exists_evenVertex
    (χ := SemidirectProduct.rightHom) SemidirectProduct.inl_injective hker
    (S := CM.graph (D.base a₀)) hstab hν hνinj hνsurj hνsmul
    (fun p b hp hb => by
      have := CM.preservesAdj p hb
      rwa [hp] at this)
    E hpar e hte htv pts hadj hfix hinj hcov
  have hsplit' := hsplit
  rw [hker] at hsplit'
  rcases exists_inverted_or_mem hsplit' hv E hpar hn hα hg e' y hadj' hfix' hcov' with
    ⟨j, hj⟩ | ⟨c, hc, hinf, hnorm, hmem⟩
  · refine .inl (exists_horizontalModel_of_vertexFibre hM hirr hbdM h hne hCM ht hsplit hstab hv
      hfibv hν hνinj hνsurj hνsmul E hpar (j₀ := j) ?_)
    have h1 := congrArg (fun z => (E z : D.FlipGroup a₀)) hj
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h1
    rcases hfib with h2 | h2 <;> rw [h2] at h1
    · exact h1
    · have hsq : (E (MirrorGroup.mirror _ j) : D.FlipGroup a₀) *
          E (MirrorGroup.mirror _ j) = 1 := by
        rw [← Subgroup.coe_mul, ← map_mul, MirrorGroup.mirror_mul_self, map_one,
          OneMemClass.coe_one]
      have h3 := congrArg (·⁻¹) h1
      simp only [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right hsq, ← mul_assoc] at h3
      exact h3
  refine .inr ?_
  have hval : (E (MirrorGroup.incl _ c) : D.FlipGroup a₀) = SemidirectProduct.inl t ∨
      (E (MirrorGroup.incl _ c) : D.FlipGroup a₀) = (SemidirectProduct.inl t)⁻¹ := hc ▸ hfib
  obtain ⟨c', hc', hinf', hnorm', hmem'⟩ : ∃ c', (E (MirrorGroup.incl _ c') : D.FlipGroup a₀) =
      SemidirectProduct.inl t ∧ ¬ IsOfFinOrder c' ∧ (Subgroup.zpowers c').Normal ∧
        ∀ j, c' ∈ peripheralSubgroupB _ (a j) (δ j) := by
    rcases hval with h2 | h2
    · exact ⟨c, h2, hinf, hnorm, hmem⟩
    · exact ⟨c⁻¹, by rw [map_inv, map_inv, Subgroup.coe_inv, h2, inv_inv],
        fun hf => hinf (isOfFinOrder_inv_iff.1 hf), Subgroup.zpowers_inv (g := c) ▸ hnorm,
        fun j => inv_mem (hmem j)⟩
  refine ⟨x, hx, γ, k, J, a, δ, E, c', hk, ha, hpar, hincl, hmir, hc'.trans hfibv.symm, hinf',
    hnorm', hmem', fun s => ?_⟩
  obtain ⟨j, ⟨d⟩⟩ := (ha s).exists
  refine ⟨(d.symm.map continuous_subtype_val).trans (δ j), ?_⟩
  obtain ⟨l, hl⟩ :=
    (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 (hmem' j)
  refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
    ⟨d.symm.trans (l.trans d), hl.trans (congrArg FundamentalGroup.fromPath ?_)⟩
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Canon.quotient_trans_symm, Canon.quotient_symm_symm]
  have hcancel : ∀ {u v w : ↥(piece R.cut x)} (p : Path.Homotopic.Quotient u v)
      (q : Path.Homotopic.Quotient u w), p.trans (p.symm.trans q) = q := fun p q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  simp [Path.Homotopic.Quotient.trans_assoc, hcancel]

end LowDimensionalTopology.Chambers

end
