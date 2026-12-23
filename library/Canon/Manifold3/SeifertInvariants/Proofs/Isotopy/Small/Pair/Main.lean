/-
The pair of discs of the small case, from the grid.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.DiscsMiddle
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Position

/-!
# The pair of discs of the small case

On a middle level of genus two a carried regular fibre that is a proper power on the lower side
and misses an essential disc of each side misses a pair of discs whose circles cross twice. The
non-separating discs, their position without bigons, the commutative group, the adjacency of the
squares and the band are proved steps; the straightening of two such circles to a grid is taken
as an input.

## Main results

* `Manifold3.SeifertIsotopy.exists_position_middle`: the position on either side of the level.
* `Manifold3.SeifertIsotopy.exists_isPair_of_grid`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}

/-- **Position, on a middle level.** -/
theorem exists_position_middle (hs : B.IsSweep ε) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hsub : γ ⊆ L)
    (hess : ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic)
    (htype : Surface.IsOfType ↥L 2 0 0) {p : Set M × Set M}
    (hp : p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M))) {m m' : Set M}
    (hm : IsSideDisc L p.1 m) (hmc : IsPreconnected (L \ m)) (hmγ : Disjoint m γ)
    (hm' : IsSideDisc L p.2 m') (hm'γ : Disjoint m' γ) :
    ∃ n, IsSideDisc L p.1 n ∧ IsPreconnected (L \ n) ∧ Disjoint n γ ∧ (n ∩ m' ∩ L).Finite ∧
      MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' m' : Set ↥(L \ γ)) (Subtype.val ⁻¹' n) ∧
      ¬ Surface.HasBigon (L \ γ) (n ∩ L) (m' ∩ L) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨h1, -, h3⟩ := hs.values_ordered
  obtain ⟨δ, Θ, hΘ, -, hreg'⟩ :=
    hs.exists_isBandFlow (t := t) ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  have hreg : ∀ x, B.height ε x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := fun x hx =>
    hreg' x (by rw [hx, sub_self, abs_zero]; exact hΘ.pos.le)
  have hcharts : Port.HasPlaneCharts ↥L :=
    hL ▸ hasPlaneCharts_level (B.contMDiff_height ε) hreg
  obtain ⟨e, hei, he, hen⟩ := hess
  have hγc : IsClosed γ := he ▸ (isCompact_range e.continuous).isClosed
  have hdense : L ⊆ closure (L \ γ) := subset_closure_sdiff_curve hcharts
    (g := fun u => ⟨e u, hsub (he.subset (mem_range_self u))⟩) (by fun_prop)
    (fun u v h => hei (congrArg Subtype.val h)) (by
      rw [inter_eq_left.2 hsub]
      exact he.symm.trans (congrArg range rfl))
  have hsep : IsPreconnected ((L \ γ) \ m) := by
    have h := (isConnected_compl_union_of_isSideDisc htype hm.1 hmc hmγ hsub
      ⟨e, hei, he, hen⟩).2.2.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn
    rwa [← preimage_union, ← preimage_compl, Subtype.image_preimage_coe, ← Set.sdiff_eq,
      ← union_comm γ m, ← Set.sdiff_sdiff] at h
  have fill : ∀ {h : M → ℝ} {s : ℝ} {A : Set M}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      (∀ x, h x = s → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) → L = h ⁻¹' {s} → A = h ⁻¹' Iic s →
      ∀ g : C(Circle, A), Injective g → (∀ z, (g z : M) ∈ L) → g.Nullhomotopic →
        ∃ D ⊆ A, IsProperDiscRel L D ∧ D ∩ L = range (Subtype.val ∘ g) := by
    rintro h s A hh hhreg hLs rfl g hg hgL hnull
    subst hLs
    exact exists_isProperDiscRel_of_nullhomotopic hh hhreg g hg hgL hnull
  have hneg : ∀ x, -B.height ε x = -t →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -B.height ε z) x ≠ 0 := fun x hx => by
    rw [show (fun z => -B.height ε z) = -B.height ε from rfl, mfderiv_neg]
    exact neg_ne_zero.2 (hreg x (neg_inj.1 hx))
  rcases hp with rfl | rfl
  · exact exists_disc_position hcharts (hL ▸ hA₀ ▸ preimage_mono fun x hx => le_of_eq hx)
      (fill (B.contMDiff_height ε) hreg hL hA₀) hγc hsub hdense hm hmγ hsep hm'.1.1 hm'γ
  · exact exists_disc_position hcharts (hL ▸ hA₁ ▸ preimage_mono fun x hx => ge_of_eq hx)
      (fill (B.contMDiff_height ε).neg hneg (hL.trans (by ext; simp)) (hA₁.trans (by ext; simp)))
      hγc hsub hdense hm hmγ hsep hm'.1.1 hm'γ

variable [ConnectedSpace M] {hβ : ∀ i, 0 < β i} {I : SeifertSymbol}

/-- **The pair, from the grid.** -/
theorem exists_isPair_of_grid (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hs : B.IsSweep ε) {W : (B.fibration hβ).FibredTube} (hW : W.α = 1)
    (g : M ≃ₜ M) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hγ : γ = g '' W.core) (hsub : γ ⊆ L)
    (hpow : IsProperPowerCurve A₀ γ) (hgenus : GenusTwoSides (B.height ε) t) {E E' : Set M}
    (hE : IsSideDisc L A₀ E) (hE' : IsSideDisc L A₁ E') (hd : Disjoint (E ∪ E') γ)
    (hgrid : ∀ p ∈ ({(A₀, A₁), (A₁, A₀)} : Set (Set M × Set M)), ∀ n n',
      IsSideDisc L p.1 n → IsPreconnected (L \ n) → Disjoint n γ →
      IsSideDisc L p.2 n' → IsPreconnected (L \ n') → Disjoint n' γ →
      (n ∩ n' ∩ L).Finite →
      MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' n' : Set ↥(L \ γ)) (Subtype.val ⁻¹' n) →
      ¬ Surface.HasBigon (L \ γ) (n ∩ L) (n' ∩ L) →
      IsCommutativeOff (L \ γ) (n ∩ L) (n' ∩ L) →
      ∃ gd Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) gd Ψ) :
    ∃ D D', IsPair L A₀ A₁ D D' ∧ Disjoint (D ∪ D') γ ∧ IsPassable L D γ ∧
      IsPassable L D' γ := by
  have hess := exists_essential_carried_core hI hB hsmall hW g hγ
  have htype : Surface.IsOfType ↥L 2 0 0 := hL ▸ hgenus.isOfType
  rw [disjoint_union_left] at hd
  refine exists_isPair_middle hI hB hsmall hs hW g ht hL hA₀ hA₁ hγ hsub hpow hgenus
    (fun p hp => exists_nonseparating_sideDisc_middle hs ht hL hA₀ hA₁ hsub hess hgenus hE hd.1
      hE' hd.2 hp) fun p hp m m' hm hmc hmγ hm' hm'c hm'γ _ => ?_
  obtain ⟨n, hn, hnc, hnγ, hfin, htr, hbig⟩ := exists_position_middle hs ht hL hA₀ hA₁ hsub hess
    htype hp hm hmc hmγ hm' hm'γ
  exact ⟨n, m', hn, hnc, hnγ, hm', hm'c, hm'γ, hgrid p hp n m' hn hnc hnγ hm' hm'c hm'γ hfin htr
    hbig (isCommutativeOff_level hI hB hsmall hs hW g ht hL hA₀ hA₁ hγ hsub hpow hgenus hp hn hnc
      hnγ hm' hm'c hm'γ)⟩

end Manifold3.SeifertIsotopy

end
