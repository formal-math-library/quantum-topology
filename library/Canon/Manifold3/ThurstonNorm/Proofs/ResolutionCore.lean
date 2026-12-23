/-
Resolutions of a fibred double sum are fibred.
-/
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Cover
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryBand
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryGrid
import Canon.Manifold3.ThurstonNorm.Proofs.CleanDoubleSum
import Canon.Manifold3.ThurstonNorm.Proofs.CoverIrreducible
import Canon.Manifold3.ThurstonNorm.Proofs.CoverLift
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.OffFibre
import Canon.Manifold3.ThurstonNorm.Proofs.LiftedFibre
import Canon.Manifold3.ThurstonNorm.Proofs.PieceReduced
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.SheetReduced
import Canon.Manifold3.ThurstonNorm.Proofs.ResolutionMap
import Canon.Manifold3.ThurstonNorm.Proofs.ResolutionRetract

/-!
# Resolutions of a fibred double sum

Let `f` and `G` turn forward along one field in the classes `α` and `α β`, with the norm of `α`
not zero and the norms of `α` and `β` adding up. A sheet in the class `β` that is least against a
fibre of `f` has no piece of positive weight, so the double sum is a surface in a fibred class
without null part and its lifts to the universal cover retract. So do the levels of every
resolution, and those bound bands that are products: every `qα + pβ` with `p, q` positive fibres.

## Main results

* `Manifold3.IsMinimalPair.exists_forall_isRetractOf_doubleSum`
* `Manifold3.fibersOverCircle_pow_mul_pow_of_norm_add`
-/

open scoped Manifold ContDiff Real Topology
open Set Function Topology

noncomputable section

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The double sum of a minimal pair retracts.**  If `f` and `G` are forward along
one field in the classes `α` and `α β`, the norm of `α` is not zero and the norms add, then for
small windows the levels of the lifted double sum are retracts, also on the boundary. -/
theorem IsMinimalPair.exists_forall_isRetractOf_doubleSum (o : Manifold.Orientation (𝓡∂ 3) N)
    {α β : FundamentalGroup N x₀ →* Multiplicative ℤ} {f G g : C(N, Circle)} {b₀ : Circle}
    (hmin : IsMinimalPair β f b₀ g) (hr : IsPieceReduced (f * ContinuousMap.const N b₀⁻¹) g)
    (hr' : IsPieceReduced g (f * ContinuousMap.const N b₀⁻¹))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) (f * ContinuousMap.const N b₀⁻¹) x (v x))
    (hGpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x))
    (hfw : ∀ γ, Circle.windingNumber ((f * ContinuousMap.const N b₀⁻¹) x₀)
      (FundamentalGroup.map (f * ContinuousMap.const N b₀⁻¹) x₀ γ) = α γ)
    (hGw : ∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ)
    (hα : thurstonNormOfHom α ≠ 0)
    (hadd : thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β) :
    ∃ ε > (0 : ℝ), ∀ (w : ℝ) (hw : 0 < w) (hw' : w < 1 / 2), w < ε →
      ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (π' : X → N),
        IsCoveringMap π' → ∀ τ : C(X, ℝ × ℝ),
        (∀ x, Circle.exp (2 * π * (τ x).1) = (f * ContinuousMap.const N b₀⁻¹) (π' x)) →
        (∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) → ∀ c : ℤ,
          {x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2}.IsRetractOf univ ∧
          ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N →
            Nonempty (↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) ≃ₜ ℝ × ℝ) ∧
            (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩
              {x | Topology.Grid.heightFn τ hw hw' 1 1 x = c + 1 / 2}).IsRetractOf
                (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
  obtain ⟨hfg, hgw, c, hgc, hgn⟩ := hmin.1
  obtain ⟨a, hfa, hαa⟩ :=
    exists_hasChiMinus_fibre_eq_norm o hfg.contMDiff_left hv htan hpos hfw 1
  obtain ⟨εc, hεc, hdouble⟩ := exists_jump_or_isRetractOf_doubleSum o hfg.symm hr' hr hgc hfa
    hG hv htan hGpos hgw hfw (fun γ => (hGw γ).trans (by rw [mul_comm]))
    (by rw [mul_comm, hadd, hαa, hgn, Nat.cast_add, add_comm])
    (by
      have : a ≠ 0 := fun h0 => hα (by rw [hαa, h0, Nat.cast_zero])
      omega)
  obtain ⟨εs, hεs, hswap⟩ := hmin.false_of_jump o hr'
  obtain ⟨εo, hεo, hoff⟩ := exists_ne_one_of_part o hfg hv htan hpos hfw hα
  refine ⟨min εc (min εs εo), lt_min hεc (lt_min hεs hεo),
    fun w hw hw' hwε X _ _ π' hπ τ hτf hτg k => ?_⟩
  obtain ⟨hwc, hws, hwo⟩ : w < εc ∧ w < εs ∧ w < εo := by simpa using hwε
  refine ((hdouble w hw hw' hwc).resolve_left ?_ X π' hπ τ hτf hτg k).2
  rintro ⟨T, g₁, n₁, s, hT, h0, hTc, hTk, hW, hs, hjump⟩
  exact hswap w hw hw' hws T s hTc hTk
    (by simpa only [mul_comm (Circle.stepMap hw hw' (g _))] using hW)
    (h0 ▸ Surface.IsOfType.hasChiMinus hT) (hoff w hw hw' hwo hT h0 hW)
    hs fun x hx => by simpa only [mul_comm (Circle.stepMap hw hw' (g _))] using hjump x hx

/-- **Resolutions of a fibred double sum are fibred.**  If `f` and `G` are forward along one field
in the classes `α` and `α β`, the norm of `α` is not zero and the norms of `α` and `β` add, then
all `qα + pβ` with `p, q` positive fiber over the circle.  The manifold is irreducible, its cover
being the product of a non-compact level and the line. -/
theorem fibersOverCircle_pow_mul_pow_of_norm_add (o : Manifold.Orientation (𝓡∂ 3) N)
    {α β : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {f G : C(N, Circle)} {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    (hGpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x))
    (hfw : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ)
    (hGw : ∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ)
    (hα : thurstonNormOfHom α ≠ 0)
    (hadd : thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : FibersOverCircle (β ^ p * α ^ q) := by
  -- a minimal pair
  obtain ⟨b₀, g, hmin⟩ := exists_isMinimalPair (thurstonNormOfHom_ne_top_of_compact o β) hf
    fun x => ⟨v x, htan x, hfpos x⟩
  obtain ⟨hfg, hgw, -⟩ := hmin.1
  set f' := f * ContinuousMap.const N b₀⁻¹ with hf'
  have hpos' : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f' x (v x) := fun x => by
    show 0 < Circle.angularSpeed (𝓡∂ 3) (fun y => f y * b₀⁻¹) x (v x)
    refine lt_of_lt_of_eq (hfpos x) ?_
    exact ((Circle.angularSpeed_mul (x := x) (hf.of_le (by simp)) contMDiff_const
      (show EuclideanSpace ℝ (Fin 3) from v x)).trans
        (by rw [Circle.angularSpeed_const, add_zero])).symm
  have hhom : f'.Homotopic f := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective b₀⁻¹
    exact ⟨{  toFun := fun q => f q.2 * Circle.exp ((1 - (q.1 : ℝ)) * t)
              continuous_toFun := by fun_prop
              map_zero_left := fun y => by simp [hf', ht]
              map_one_left := fun y => by simp }⟩
  have hfw' : ∀ γ, Circle.windingNumber (f' x₀) (FundamentalGroup.map f' x₀ γ) = α γ := fun γ =>
    (Circle.windingNumber_eq_of_homotopic_maps hhom γ).trans (hfw γ)
  -- the universal cover and the lifted pair
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  obtain ⟨X, _, π', hπ, hπs, _, _, _, _⟩ := exists_universalCover (N := N)
  obtain ⟨Lf, hLf⟩ := Circle.exists_lift_of_simplyConnected (f'.comp ⟨π', hπ.continuous⟩)
  obtain ⟨Lg, hLg⟩ := Circle.exists_lift_of_simplyConnected (g.comp ⟨π', hπ.continuous⟩)
  let τ : C(X, ℝ × ℝ) := Lf.prodMk Lg
  have hτf : ∀ x, Circle.exp (2 * π * (τ x).1) = f' (π' x) := hLf
  have hτg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x) := hLg
  have hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k} :=
    not_isCompact_liftedLevel o hfg.contMDiff_left hv htan hpos' hfw' hα hπ Lf hLf
  -- neither sheet has a piece of positive weight
  have hr : IsPieceReduced f' g := hmin.isPieceReduced o
  have : T2Space X := Canon.t2Space_of_isCoveringMap hπ
  have hr' : IsPieceReduced g f' :=
    IsPieceReduced.symm_of_forward hv htan hpos' hπ τ hτf hτg o hr hfg hπs hnc
  have hcirc := fun (z : ℤ × ℤ) (x : X) (hx : τ x = Topology.Grid.corner z) =>
    IsPieceReduced.not_circle_line hv htan hpos' hπ τ hτf hτg hr hfg hnc hx
  -- the flow
  obtain ⟨u, hu, hutan, huf, hug⟩ := hfg.exists_field
  obtain ⟨Φ, δ, m, hδ, hm, hrise⟩ := Circle.exists_flow_isRising hfg.contMDiff_left
    hfg.contMDiff_right hu hutan huf hug hπ τ hτf hτg
  -- small windows
  obtain ⟨ε₁, hε₁, hdouble⟩ :=
    hmin.exists_forall_isRetractOf_doubleSum o hr hr' hG hv htan hpos' hGpos hfw' hGw hα hadd
  obtain ⟨ε₂, hε₂, hres⟩ := exists_forall_angularSpeed_resolutionMap_pos hfg.contMDiff_right
    hfg.contMDiff_left hu hug huf
  obtain ⟨w, hw, hwlt⟩ := exists_between
    (show (0 : ℝ) < min (min ε₁ ε₂) (min δ (1 / 2)) by simp [hε₁, hε₂, hδ])
  obtain ⟨⟨hw₁, hw₂⟩, hwδ, hw'⟩ : (w < ε₁ ∧ w < ε₂) ∧ w < δ ∧ w < 1 / 2 := by
    simpa using hwlt
  -- the band about the exceptional value
  have hposF := hres hw hw' hw₂.le hq hp
  set a' := ((q : ℝ) + p) / 2 - 1 / 4 with ha'
  set b' := ((q : ℝ) + p) / 2 + 1 / 4 with hb'
  have harc : ∀ t ∈ Icc b' (a' + 1), ∀ n : ℤ, t ≠ ((q : ℝ) + p) / 2 + n := fun t ht n hn => by
    rw [hn] at ht
    have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith [ht.1])
    have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [ht.2])
    omega
  set F := resolutionMap hw hw' g f' q p
  obtain ⟨hprod, hh⟩ := exists_homeomorph_prod_resolutionMap hw hw' hfg.contMDiff_right
    hfg.contMDiff_left hutan hposF hu (a := b') (b := a' + 1) (by linarith) (by linarith) harc
  rw [show β ^ p * α ^ q = α ^ q * β ^ p from mul_comm _ _]
  obtain ⟨_, ⟨e⟩⟩ := Circle.exists_homeomorph_prod_liftedLevel hfg.contMDiff_left hv htan hpos'
    hπ Lf hLf (0 : ℤ)
  have : NoncompactSpace ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) :=
    not_compactSpace_iff.1 fun h => hnc 0 (isCompact_iff_compactSpace.2 h)
  have hirr : IsIrreducible N := by
    have : SimplyConnectedSpace ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) :=
      (Circle.isSimplyConnected_liftedLevel hfg.contMDiff_left hv htan hpos' hπ Lf hLf
        ((0 : ℤ) : ℝ)).simplyConnectedSpace
    exact isIrreducible_of_homeomorph_prod hπ hπs
      (hfg.isManifold_liftedLevel hπ.isLocalHomeomorph hLf 0).1 e
  have hd := hdouble w hw hw' hw₁ X π' hπ τ hτf hτg
  have hret : ∀ d : ℝ, d ∈ Ioo (((q : ℝ) + p) / 2 - 1) (((q : ℝ) + p) / 2 + 1) →
      d ≠ ((q : ℝ) + p) / 2 → ∀ k : ℤ,
      (Topology.Grid.heightFn τ hw hw' q p ⁻¹' {d + k}).IsRetractOf univ := by
    intro d hd' hne k
    rcases hne.lt_or_gt with h | h
    · exact hfg.isRetractOf_level_of_one_one hπ τ hτf hτg hcirc hm (fun x => (hrise x).1)
        (fun x => (hrise x).2) hw hw' hwδ (fun c => (hd c).1) hq hp (c := k)
        ⟨by linarith [hd'.1], by linarith⟩
    · exact hfg.isRetractOf_level_of_one_one hπ τ hτf hτg hcirc hm (fun x => (hrise x).1)
        (fun x => (hrise x).2) hw hw' hwδ (fun c => (hd c).1) hq hp (c := k + 1)
        ⟨by push_cast; linarith, by push_cast; linarith [hd'.2]⟩
  have hregF : ∀ d, d = a' ∨ d = b' → ∀ x, F x = Circle.exp (2 * π * d) →
      ∃ Y : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → Y 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x Y ≠ 0 :=
    fun d hd' x hx => ⟨u x, hutan x, (hposF x fun he => by
      obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1 (hx.symm.trans he)
      rcases hd' with rfl | rfl
      · exact harc (a' + 1) ⟨by linarith, le_rfl⟩ (1 - n) (by push_cast; linarith)
      · exact harc b' ⟨le_rfl, by linarith⟩ (-n) (by push_cast; linarith)).ne'⟩
  have hE : ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N →
      SimplyConnectedSpace ↥(connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) :=
    fun x₁ hx₁ => by
    obtain ⟨j⟩ := ((hd 0).2 x₁ hx₁).1
    exact j.toHomotopyEquiv.simplyConnectedSpace
  have hEret : ∀ x₁, π' x₁ ∈ (𝓡∂ 3).boundary N → ∀ d : ℝ, d = a' ∨ d = b' → ∀ k : ℤ,
      (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁ ∩
        Topology.Grid.heightFn τ hw hw' q p ⁻¹' {d + k}).IsRetractOf
          (connectedComponentIn (π' ⁻¹' (𝓡∂ 3).boundary N) x₁) := by
    intro x₁ hx₁ d hd' k
    have := hE x₁ hx₁
    rcases hd' with rfl | rfl
    · exact hfg.isRetractOf_boundary_level_of_one_one hπ.isLocalHomeomorph τ hτf hτg hm
        (fun x => (hrise x).1) (fun x => (hrise x).2) hw hw' hwδ (fun c => ((hd c).2 x₁ hx₁).2)
        hq hp (c := k) ⟨by linarith, by linarith⟩
    · exact hfg.isRetractOf_boundary_level_of_one_one hπ.isLocalHomeomorph τ hτf hτg hm
        (fun x => (hrise x).1) (fun x => (hrise x).2) hw hw' hwδ (fun c => ((hd c).2 x₁ hx₁).2)
        hq hp (c := k + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  exact fibersOverCircle_of_band_cover o hirr F (contMDiff_resolutionMap hw hw' hfg.contMDiff_right
    hfg.contMDiff_left q p) (windingNumber_resolutionMap hw hw' hgw hfw' q p) (a := a') (b := b')
    (by linarith) (by linarith) hregF hprod
    hh (mapsTo_image _ _) hπ hπs (Topology.Grid.heightFn τ hw hw' q p)
    (exp_heightFn hw hw' hτf hτg q p) (hret a' ⟨by linarith, by linarith⟩ (by linarith))
    (hret b' ⟨by linarith, by linarith⟩ (by linarith)) e
    fun y hy => exists_boundary_annulus o F
      (contMDiff_resolutionMap hw hw' hfg.contMDiff_right hfg.contMDiff_left q p) (by linarith)
      (by linarith) hregF hπ hπs _ (exp_heightFn hw hw' hτf hτg q p) hE hEret hy

end Manifold3

end
