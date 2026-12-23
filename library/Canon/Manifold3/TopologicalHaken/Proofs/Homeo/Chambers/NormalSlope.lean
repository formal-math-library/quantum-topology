/-
An annulus and a fibration with the slope of a normal cyclic subgroup of a toral piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.NormalCyclic
import Canon.Manifold3.TorusDecomposition.Proofs.PieceSlope

/-!
# The slope of a normal cyclic subgroup

Let a class `c` of infinite order of a toral piece generate a normal subgroup and lie in every
boundary group.  Then there is an essential annulus with a power of `c` at its core; this is the
argument of `TorusTheorem.nonempty_seifertFibration_of_normal` without atoroidality.  So a piece
that is Seifert fibred or atoroidal has one fibration with the slope of `c` on all of its
boundary: every simple loop of the boundary with a power freely homotopic to a power of `c`.

## Main results

* `LowDimensionalTopology.Chambers.exists_essentialAnnulus_of_normal`
* `LowDimensionalTopology.Chambers.exists_seifertFibration_slope`

This file contains auxiliary lemmas only.
-/

open Set Function Topology FundamentalGroup MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon.TreeSplitting (PreservesAdj NoInversion)
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open TorusTheorem (exists_hom_ne_one_on_boundary exists_kernel_quotient fg_fundamentalGroup
  exists_tree_of_isFreeGroup exists_fixed_of_elliptic exists_fixed_of_isFreeGroup_stabilizer
  mem_range_of_smul_eq mem_range_boundaryVal_of_map isFreeGroup_ker boundaryVal)

noncomputable section

namespace LowDimensionalTopology.Chambers

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A boundary element without fixed vertex gives an essential annulus with the class at its
core, up to powers. -/
theorem exists_essentialAnnulus_of_free (hX : IsToralPiece X)
    {c : FundamentalGroup X x₀} (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    {V : Type*} [MulAction (FundamentalGroup X x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : PreservesAdj (FundamentalGroup X x₀) T) (hinv : NoInversion (FundamentalGroup X x₀) T)
    (hv : ∃ v : V, c • v = v) (y : Canon.manifoldBoundary 3 X) (γ : Path x₀ (y : X))
    (hcy : fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range)
    {g : FundamentalGroup X x₀}
    (hgy : fundamentalGroupMulEquivOfPath γ g ∈ (map (boundaryVal X) y).range)
    (hfree : ∀ v : V, g • v ≠ v) :
    ∃ (a : C(Circle × unitInterval, X)) (p : Path x₀ (a (1, 0))) (m k : ℤ),
      NormalSurfaces.TorusUniqueness.IsEssentialAnnulus a ∧ m ≠ 0 ∧ k ≠ 0 ∧
      (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup X (a (1, 0))) ^ m = fundamentalGroupMulEquivOfPath p (c ^ k) := by
  set E := fundamentalGroupMulEquivOfPath γ
  let _ : MulAction (FundamentalGroup X (y : X)) V := MulAction.compHom V E.symm.toMonoidHom
  have hsmul : ∀ (u : FundamentalGroup X x₀) (v : V), E u • v = u • v := fun u v => by
    show E.symm (E u) • v = u • v
    rw [E.symm_apply_apply]
  have hnormal : (Subgroup.zpowers (E c)).Normal := by
    have := hn.map E.toMonoidHom E.surjective
    rwa [MonoidHom.map_zpowers] at this
  obtain ⟨a, p, m, k, ha, -, hm, hk, heq⟩ :=
    NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_action
      hX y (E c) (fun h => hc (E.symm_apply_apply c ▸ E.symm.toMonoidHom.isOfFinOrder h)) hnormal
      one_ne_zero (by rw [zpow_one]; exact hcy) hT
      (fun u => hadj (E.symm u)) (fun u => hinv (E.symm u))
      (hv.imp fun v hv => by rw [zpow_one, hsmul, hv])
      ⟨E g, hgy, fun v => by rw [hsmul]; exact hfree v⟩
  refine ⟨a, γ.trans p, m, k, ha, hm, hk, ?_⟩
  rw [heq, fundamentalGroupMulEquivOfPath_trans, map_zpow E]

/-- **A normal cyclic subgroup in every boundary group gives an essential annulus**, with the
class at its core up to powers. -/
theorem exists_essentialAnnulus_of_normal (hX : IsToralPiece X) (x₀ : X)
    (c : FundamentalGroup X x₀) (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Canon.Piece x₀ (Canon.manifoldBoundary 3 X), c • w = w) :
    ∃ (a : C(Circle × unitInterval, X)) (p : Path x₀ (a (1, 0))) (m k : ℤ),
      NormalSurfaces.TorusUniqueness.IsEssentialAnnulus a ∧ m ≠ 0 ∧ k ≠ 0 ∧
      (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup X (a (1, 0))) ^ m = fundamentalGroupMulEquivOfPath p (c ^ k) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcy : ∀ (y : Canon.manifoldBoundary 3 X) (γ : Path x₀ (y : X)),
      fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range :=
    fun y γ => mem_range_of_smul_eq y γ (hW _)
  obtain ⟨y, φy, gy, hgy, hφg⟩ := exists_hom_ne_one_on_boundary hX
  let γ : Path x₀ (y : X) := PathConnectedSpace.somePath _ _
  set P := fundamentalGroupMulEquivOfPath γ
  let φ : FundamentalGroup X x₀ →* Multiplicative ℤ := φy.comp P.toMonoidHom
  have hφ : φ (P.symm gy) ≠ 1 := by simpa [φ] using hφg
  by_cases hφc : φ c = 1
  · -- the line of the class
    let _ : MulAction (FundamentalGroup X x₀) ℤ := MulAction.compHom ℤ φ
    have hsmul : ∀ (g : FundamentalGroup X x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
    refine exists_essentialAnnulus_of_free hX hc hn Canon.isTree_intLine
      (fun g a b h => ?_) (fun g a b h hab hba => ?_) ⟨0, by simp [hsmul, hφc]⟩ y γ (hcy y γ)
      (g := P.symm gy) (by rwa [P.apply_symm_apply]) fun n h => hφ ?_
    · rw [Canon.intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
    · rw [Canon.intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
    · rw [hsmul] at h
      exact Multiplicative.toAdd.injective (by simpa using h)
  obtain ⟨L, χ, -, hχs, hχ⟩ :=
    NormalSurfaces.TorusUniqueness.exists_surjective_step φ ⟨c, hφc⟩
  have hχc : χ c ≠ 1 := fun h => hφc (Multiplicative.toAdd.injective (by simp [← hχ, h]))
  have hcomm : ∀ g, g * c = c * g := fun g => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hn.conj_mem c (Subgroup.mem_zpowers c) g)
    have h := congrArg (fun u => (χ u).toAdd) hk
    simp only [map_zpow, map_mul, map_inv, toAdd_zpow, toAdd_mul, toAdd_inv, smul_eq_mul] at h
    have hk1 : k = 1 := by
      refine (mul_eq_right₀ (fun h0 => hχc (Multiplicative.toAdd.injective h0))).1
        (h.trans ?_)
      ring
    rw [hk1, zpow_one] at hk
    conv_rhs => rw [hk]
    group
  have := fg_fundamentalGroup hX x₀
  obtain ⟨hfg, hj, hjfin⟩ := exists_kernel_quotient χ hχc hcomm
  have hKfree := isFreeGroup_ker hX x₀ hχs hfg hχc hcy
  -- the kernel meets each boundary group
  obtain ⟨eA⟩ := hX.nonempty_mulEquiv y
  let α : FundamentalGroup (Canon.manifoldBoundary 3 X) y →* FundamentalGroup X x₀ :=
    P.symm.toMonoidHom.comp (map (boundaryVal X) y)
  obtain ⟨a, ha, hχa⟩ :=
    NormalSurfaces.TorusUniqueness.exists_ne_one_of_kernel eA (χ.comp α)
  have : Nontrivial χ.ker := ⟨⟨α a, hχa⟩, 1, fun h => ha
    (hX.isPi1Injective y (P.symm.injective
      ((congrArg Subtype.val h).trans (map_one α).symm)))⟩
  obtain ⟨V, act, T, hT, hadj, hinv, hfix, hfin⟩ :=
    exists_tree_of_isFreeGroup ((QuotientGroup.mk' (Subgroup.zpowers c)).comp χ.ker.subtype) hj
  let π := QuotientGroup.mk' (Subgroup.zpowers c)
  let _ : MulAction (FundamentalGroup X x₀) V := MulAction.compHom V π
  have hπ : ∀ (g : FundamentalGroup X x₀) (v : V), g • v = π g • v := fun _ _ => rfl
  have hadj' : PreservesAdj (FundamentalGroup X x₀) T := fun g => hadj (π g)
  have hinv' : NoInversion (FundamentalGroup X x₀) T := fun g => hinv (π g)
  by_cases hell : ∀ (z : Canon.manifoldBoundary 3 X) (δ : Path x₀ (z : X))
      (g : FundamentalGroup X x₀),
      fundamentalGroupMulEquivOfPath δ g ∈ (map (boundaryVal X) z).range → ∃ v : V, g • v = v
  swap
  · push Not at hell
    obtain ⟨z, δ, g, hgz, hfree⟩ := hell
    exact exists_essentialAnnulus_of_free hX hc hn hT hadj' hinv'
      (hT.connected.nonempty.elim fun v => ⟨v, by
        rw [hπ, show π c = 1 from (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c),
          one_smul]⟩) z δ (hcy z δ) hgz hfree
  -- all boundary groups are elliptic
  exfalso
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have hor := hX.isOrientableManifold.of_homeomorph e
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup M (e x₀) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)
  let _ : MulAction (FundamentalGroup M (e x₀)) V := MulAction.compHom V E.symm.toMonoidHom
  have hE : ∀ (g : FundamentalGroup X x₀) (v : V), E g • v = g • v := fun g v => by
    show E.symm (E g) • v = g • v
    rw [E.symm_apply_apply]
  obtain ⟨v, hv⟩ := exists_fixed_of_isFreeGroup_stabilizer hor (hX.isIrreducible.of_homeomorph e)
    (x₀ := e x₀) hT (fun g => hadj' (E.symm g)) (fun g => hinv' (E.symm g)) (fun w => by
      obtain ⟨z', hz', p, rfl⟩ := w.exists_of
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨z, rfl⟩ := e.surjective z'
      have hz : z ∈ Canon.manifoldBoundary 3 X := by
        rwa [← e.injective.mem_set_image, Canon.image_manifoldBoundary e]
      let δ : Path x₀ z :=
        (p.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm (e.symm_apply_apply z).symm
      have hδ : δ.map e.continuous = p := Path.ext (funext fun t => e.apply_symm_apply _)
      obtain ⟨eZ⟩ := hX.nonempty_mulEquiv ⟨z, hz⟩
      obtain ⟨v, hv⟩ := exists_fixed_of_elliptic hT hadj'
        ((fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.comp (map (boundaryVal X) ⟨z, hz⟩)) eZ
        fun a => hell ⟨z, hz⟩ δ _ ⟨a, (MulEquiv.apply_symm_apply _ _).symm⟩
      refine ⟨v, fun g hgw => ?_⟩
      obtain ⟨g, rfl⟩ := E.surjective g
      rw [hE]
      have h : fundamentalGroupMulEquivOfPath δ g ∈ (map (boundaryVal X) ⟨z, hz⟩).range := by
        refine mem_range_boundaryVal_of_map e ⟨z, hz⟩ hz' ?_
        rw [map_fundamentalGroupMulEquivOfPath, hδ]
        exact mem_range_of_smul_eq ⟨e z, hz'⟩ p hgw
      obtain ⟨a, ha⟩ := h
      have := hv a
      rwa [MonoidHom.comp_apply, ha, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.symm_apply_apply] at this) fun u v huv => by
    -- an edge group embeds in the integers
    let St : Subgroup (FundamentalGroup M (e x₀)) :=
      stabilizer (FundamentalGroup M (e x₀)) u ⊓ stabilizer (FundamentalGroup M (e x₀)) v
    let res : St →* Multiplicative ℤ := (χ.comp E.symm.toMonoidHom).comp St.subtype
    let eFree := IsFreeGroup.toFreeGroup χ.ker
    have hres : Injective res := (injective_iff_map_eq_one _).2 fun ⟨g, hgu, hgv⟩ hg1 => by
      refine Subtype.ext (E.symm.injective ?_)
      let k : χ.ker := ⟨E.symm g, hg1⟩
      suffices k = 1 from (congrArg Subtype.val this).trans (map_one E.symm).symm
      apply eFree.injective
      rw [map_one]
      refine (isOfFinOrder_iff_eq_one _).1 ?_
      refine eFree.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ?_)
      -- the powers of the image are in a finite set
      have hmem : ∀ n : ℕ, π (E.symm g) ^ n ∈ {q | q • u = u ∧ q • v = v} := fun n => by
        exact ⟨mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2
            (show π (E.symm g) • u = u from hgu)) n),
          mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2
            (show π (E.symm g) • v = v from hgv)) n)⟩
      have hfo : IsOfFinOrder (π (E.symm g)) := finite_powers.1
        ((hfin u v huv).subset fun _ ⟨n, hn⟩ => hn ▸ hmem n)
      obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
      exact ⟨n, hn0, hj (by rw [map_pow, map_one]; exact hn)⟩
    have : IsFreeGroup (Multiplicative ℤ) :=
      IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))
    exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hres).symm
  obtain ⟨q, hq⟩ := hfix v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers c) q
  exact hq ((hE g v).symm.trans (hv (E g)))

/-- **One fibration has the slope of the normal cyclic subgroup on every boundary torus.**  A
simple loop of the boundary with a power that a path carries to a power of the class is, up to
homotopy in the boundary, a fibre. -/
theorem exists_seifertFibration_slope (hX : IsToralPiece X)
    (hXo : Manifold3.IsOrientableManifold X)
    (hSA : Nonempty (Manifold3.SeifertFibration X) ∨ Manifold3.IsAtoroidal X) (x₀ : X)
    (c : FundamentalGroup X x₀) (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Canon.Piece x₀ (Canon.manifoldBoundary 3 X), c • w = w) :
    ∃ S : Manifold3.SeifertFibration X, ∀ γ : C(Circle, X), Injective γ →
      (∀ z, γ z ∈ Canon.manifoldBoundary 3 X) → ∀ (l : Path x₀ (γ 1)) (m n : ℤ), m ≠ 0 → n ≠ 0 →
        fundamentalGroupMulEquivOfPath l (c ^ m) = Canon.curveClass γ ^ n →
          NormalSurfaces.TorusUniqueness.HasSlope S γ := by
  obtain ⟨a, p, m₀, k₀, ha, hm₀, hk₀, heq⟩ :=
    exists_essentialAnnulus_of_normal hX x₀ c hc hn hW
  obtain ⟨S, hS, -⟩ := NormalSurfaces.TorusUniqueness.exists_hasSlope hX hXo hSA ha
  refine ⟨S, fun γ hγ hb l m n hm hn' h =>
    NormalSurfaces.TorusUniqueness.hasSlope_of_isFibreLike hX S γ hγ hb ?_⟩
  set r := NormalSurfaces.TorusUniqueness.rim a 0
  obtain ⟨f, g, hf, hH, hg, hfib⟩ := hS
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpow : ∀ u : C(Circle, X), u.comp (NormalSurfaces.TorusUniqueness.circlePower 1) = u :=
    fun u => ContinuousMap.ext fun z => congrArg u (zpow_one z)
  have hr : NormalSurfaces.TorusUniqueness.IsFibreLike S r := by
    refine ⟨ι.comp g, 1, 1, one_ne_zero, one_ne_zero, Subtype.val_injective.comp hg, hfib,
      range_subset_iff.2 fun z => (g z).2, ?_⟩
    rw [hpow, hpow, show r = ι.comp f from ContinuousMap.ext fun z => (hf z).symm]
    exact (ContinuousMap.Homotopic.refl ι).comp hH
  refine hr.of_zpow_eq (l.symm.trans p) (m := n * k₀) (n := m₀ * m) (mul_ne_zero hn' hk₀)
    (mul_ne_zero hm₀ hm) ?_
  rw [zpow_mul, ← h]
  show (fundamentalGroupMulEquivOfPath (l.symm.trans p) :
    FundamentalGroup X (γ 1) ≃* FundamentalGroup X (a (1, 0)))
      (fundamentalGroupMulEquivOfPath l (c ^ m) ^ k₀) =
    (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
      FundamentalGroup X (a (1, 0))) ^ (m₀ * m)
  rw [← map_zpow (fundamentalGroupMulEquivOfPath l), fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm_apply, ← zpow_mul, mul_comm m k₀, zpow_mul, map_zpow,
    ← heq]
  exact (zpow_mul _ _ _).symm

end LowDimensionalTopology.Chambers

end
