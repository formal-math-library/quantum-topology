import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandsCut
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BandRegion
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The band dual to an isomorphism of surface groups

An isomorphism of the fundamental groups of closed oriented surfaces lets the first group act on
the tree of a nonseparating band of the second. Of the circles dual to this action a least family
is a single circle: with a suitable band and a path to it the isomorphism carries its core to the
given core, and its labels are the pieces over the complement of that core.

## Main results

* `Canon.exists_dualBand`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- A band run backwards is a band. -/
theorem IsAnnularBand.reverse (he : IsAnnularBand (𝓡 2) e) :
    IsAnnularBand (𝓡 2) fun q => e (-q.1, q.2) := by
  let r : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨he.contMDiff.comp r.contDiff.contMDiff, fun x s => ?_, fun p q h => ?_, fun q => ?_⟩
  · have h := he.apply_add_int (-x) s (-1)
    show e (-(x + 1), s) = e (-x, s)
    rw [neg_add]
    simpa using h
  · obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    simp only at h1
    exact ⟨h2, -m, by push_cast; linarith⟩
  · show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ r) q)
    rw [mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
      r.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, r.fderiv]
    exact (he.bijective_mfderiv _).comp r.bijective

variable [IsManifold (𝓡 2) ∞ M] {x₀ : M} {W : Set M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- An element that fixes a piece over a set in a band is a power of the core. -/
theorem IsAnnularBand.mem_zpowers_of_smul_piece (he : IsAnnularBand (𝓡 2) e)
    (hW : W ⊆ range e) (hb : e (0, 0) ∈ W) (p : Path x₀ (e (0, 0))) {g : FundamentalGroup M x₀}
    (h : g • Piece.of hb (qmk p) = Piece.of hb (qmk p)) :
    g ∈ Subgroup.zpowers ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
      (FundamentalGroup.fromPath (qmk he.coreLoop))) := by
  obtain ⟨a, rfl⟩ := (Piece.smul_mk_eq_iff g hb p).1 h
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  let γ' : Path (e (0, 0)) (e (0, 0)) := γ.map continuous_subtype_val
  obtain ⟨L, hL0, hL⟩ := he.exists_path_lift γ' (fun t => hW (γ t).2) (p := (0, 0)) rfl
  obtain ⟨h2, m, h1⟩ := he.injective_mod (0, 0) (L 1) ((hL 1).trans γ'.target).symm
  have hL1 : L 1 = ((m : ℝ), 0) := Prod.ext (by simpa using h1) h2.symm
  refine ⟨m, ?_⟩
  show _ ^ m = (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (FundamentalGroup.fromPath (qmk γ'))
  rw [he.fromPath_eq_zpow_of_lift he.coreLoop (fun _ => rfl) γ' L m hL0 hL1
    fun t => (hL t).symm, map_zpow]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The class of the core fixes the pieces over a set with the core in it. -/
theorem IsAnnularBand.coreLoop_smul_piece (he : IsAnnularBand (𝓡 2) e)
    (hW : ∀ t, e (t, 0) ∈ W) (p : Path x₀ (e (0, 0))) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.fromPath (qmk he.coreLoop)) • Piece.of (hW 0) (qmk p) =
      Piece.of (hW 0) (qmk p) :=
  (Piece.smul_mk_eq_iff _ (hW 0) p).2 ⟨FundamentalGroup.fromPath (qmk
    ⟨⟨fun t => ⟨he.coreLoop t, hW _⟩, he.coreLoop.continuous.subtype_mk _⟩,
      Subtype.ext he.coreLoop.source, Subtype.ext he.coreLoop.target⟩), rfl⟩

end

/-- Two pieces at joined points differ by an element of the group. -/
private theorem exists_smul_of_joinedIn {M : Type} [TopologicalSpace M] {x₀ : M} {W : Set M}
    {x y : M} (hx : x ∈ W) (hy : y ∈ W) (hj : JoinedIn W x y) (p : Quotient x₀ x)
    (q : Quotient x₀ y) :
    ∃ g : FundamentalGroup M x₀, g • Piece.of hx p = Piece.of hy q := by
  obtain ⟨η, hη⟩ := hj
  refine ⟨(FundamentalGroup.fromPath (q.trans (p.trans (qmk η)).symm))⁻¹, ?_⟩
  rw [← Piece.of_trans hx hy p η hη, Piece.smul_of, inv_inv]
  show Piece.of _ ((q.trans (p.trans (qmk η)).symm).trans (p.trans (qmk η))) = _
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

set_option maxHeartbeats 1000000 in
/-- An isomorphism of surface groups has a band in the first surface whose core it carries to
the given nonseparating core, with the pieces over the complement of the latter as labels of the
complement of the former that tell which classes miss it. -/
theorem exists_dualBand (F S : ClosedOrientedManifold 2) [ConnectedSpace F.carrier]
    [ConnectedSpace S.carrier] {e' : ℝ × ℝ → S.carrier} (he' : IsAnnularBand (𝓡 2) e')
    (hsep : IsPreconnected (range fun t : ℝ => e' (t, 0))ᶜ) {x₀ : F.carrier}
    (ψ : FundamentalGroup F.carrier x₀ ≃* FundamentalGroup S.carrier (e' (0, 0))) :
    ∃ (e : ℝ × ℝ → F.carrier) (_ : IsAnnularBand (𝓡 2) e) (q : Path x₀ (e (0, 0))),
      let ψ' := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.trans ψ
      (∀ (ℓ : Path (e (0, 0)) (e (0, 0))) (ℓ' : Path (e' (0, 0)) (e' (0, 0))),
        (∀ t : unitInterval, ℓ t = e ((t : ℝ), 0)) → (∀ t : unitInterval, ℓ' t = e' ((t : ℝ), 0)) →
          ψ' (FundamentalGroup.fromPath (.mk ℓ)) = FundamentalGroup.fromPath (.mk ℓ')) ∧
      ∃ Lc : Labelling
          (fun g (v : Piece (e' (0, 0)) (range fun t : ℝ => e' (t, 0))ᶜ) => ψ' g • v)
          (range fun t : ℝ => e (t, 0))ᶜ,
        (∀ (s : ℝ) (h : e (0, s) ∈ (range fun t : ℝ => e (t, 0))ᶜ)
          (h' : e' (0, s) ∈ (range fun t : ℝ => e' (t, 0))ᶜ) (η : Path (e (0, 0)) (e (0, s)))
          (η' : Path (e' (0, 0)) (e' (0, s))),
          (∀ t : unitInterval, η t = e (0, t * s)) → (∀ t : unitInterval, η' t = e' (0, t * s)) →
            Lc.toFun (e (0, s)) h (.mk η) = Piece.of h' (.mk η')) ∧
        ∀ (x y : ↥(range fun t : ℝ => e (t, 0))ᶜ)
          (p : Path.Homotopic.Quotient (e (0, 0)) (x : F.carrier))
          (γ : Path.Homotopic.Quotient (x : F.carrier) y),
          (∃ δ : Path.Homotopic.Quotient x y,
              δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
            Lc.toFun y y.2 (p.trans γ) = Lc.toFun x x.2 p := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace F.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let b' := e' (0, 0)
  let X : TwoSidedCut S.carrier :=
    bandsCut (band := fun _ : Unit => e') (fun _ => he') (fun c d h => absurd rfl h)
      (S := range fun t : ℝ => e' (t, 0)) fun y => ⟨fun ⟨t, ht⟩ => ⟨(), t, ht⟩,
        fun ⟨_, t, ht⟩ => ⟨t, ht⟩⟩
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := S.carrier)
  let _ : MulAction (FundamentalGroup F.carrier x₀) (Piece b' X.surfaceᶜ) :=
    MulAction.compHom _ ψ.toMonoidHom
  have hact : ∀ (g : FundamentalGroup F.carrier x₀) (v : Piece b' X.surfaceᶜ),
      g • v = ψ g • v := fun _ _ => rfl
  -- the tree and its standard edge
  have hb' : b' ∈ X.surface := ⟨0, rfl⟩
  set E₀ := Piece.of hb' (Quotient.refl b')
  have hjoin : ∀ {y}, y ∈ X.surface → JoinedIn X.surface b' y := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(Path.segment (0 : ℝ) t).map (f := fun x => e' (x, 0))
      (he'.contMDiff.continuous.comp (by fun_prop)), fun u => mem_range_self _⟩
  have hedges : ∀ P : Piece b' X.surface, ∃ h : FundamentalGroup S.carrier b', h • E₀ = P :=
    fun P => by
      obtain ⟨y, hy, r, rfl⟩ := P.exists_of
      exact exists_smul_of_joinedIn hb' hy (hjoin hy) _ _
  have horb : ∀ {u v}, (X.graph b').Adj u v → ∃ h : FundamentalGroup S.carrier b',
      h • X.minus E₀ = u ∧ h • X.plus E₀ = v ∨ h • X.minus E₀ = v ∧ h • X.plus E₀ = u := by
    intro u v h
    rcases (X.graph_adj_iff hloc).1 h with ⟨P, h1, h2⟩ | ⟨P, h1, h2⟩ <;>
      obtain ⟨k, rfl⟩ := hedges P <;> rw [X.minus_smul] at h1 <;> rw [X.plus_smul] at h2
    exacts [⟨k, .inl ⟨h1, h2⟩⟩, ⟨k, .inr ⟨h1, h2⟩⟩]
  have hfixed : ∀ {k : FundamentalGroup S.carrier b'} (P : Piece b' X.surface),
      k • X.minus P = X.minus P → k • X.plus P = X.plus P → k • P = P := fun P h1 h2 =>
    X.ends_injective hloc (by rw [X.minus_smul, h1]) (by rw [X.plus_smul, h2])
  set ℓS := (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl b')).symm
    (FundamentalGroup.fromPath (qmk he'.coreLoop))
  have hℓS' : ℓS = FundamentalGroup.fromPath (qmk he'.coreLoop) := by
    show FundamentalGroup.fromPath ((qmk (Path.refl b')).trans ((qmk he'.coreLoop).trans
      (qmk (Path.refl b')).symm)) = _
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  have hstab₀ : ∀ k : FundamentalGroup S.carrier b', k • E₀ = E₀ → k ∈ Subgroup.zpowers ℓS :=
    fun k hk => he'.mem_zpowers_of_smul_piece (by rintro _ ⟨t, rfl⟩; exact mem_range_self _) hb'
      (Path.refl b') (by rwa [Path.Homotopic.Quotient.mk_refl])
  have hℓE : ℓS • E₀ = E₀ := by
    have h := he'.coreLoop_smul_piece (W := X.surface) (fun t => mem_range_self t) (Path.refl b')
    rwa [Path.Homotopic.Quotient.mk_refl] at h
  have hT := X.isTree_graph (x₀ := b') hloc
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup F.carrier x₀) (X.graph b') :=
    fun g u v h => X.preservesAdj (ψ g) h
  have hinv : TreeSplitting.NoInversion (FundamentalGroup F.carrier x₀) (X.graph b') :=
    fun g u v h => X.noInversion hloc (ψ g) h
  have hcyc : ∀ u v, (X.graph b').Adj u v → ∃ d : FundamentalGroup F.carrier x₀,
      ∀ g : FundamentalGroup F.carrier x₀, g • (u, v) = (u, v) → g ∈ Subgroup.zpowers d := by
    intro u v h
    obtain ⟨k, hk⟩ := horb h
    refine ⟨ψ.symm (k * ℓS * k⁻¹), fun g hg => ?_⟩
    obtain ⟨hu, hv⟩ := Prod.ext_iff.1 hg
    have hu' : (k⁻¹ * ψ g * k) • (k⁻¹ • u) = k⁻¹ • u := by
      rw [mul_smul, smul_inv_smul, mul_smul]; exact congrArg _ hu
    have hv' : (k⁻¹ * ψ g * k) • (k⁻¹ • v) = k⁻¹ • v := by
      rw [mul_smul, smul_inv_smul, mul_smul]; exact congrArg _ hv
    have hfix : (k⁻¹ * ψ g * k) • E₀ = E₀ := by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [inv_smul_smul] at hu' hv'
      exacts [hfixed _ hu' hv', hfixed _ hv' hu']
    obtain ⟨n, hn⟩ := hstab₀ _ hfix
    refine ⟨n, ψ.injective ?_⟩
    show ψ (ψ.symm (k * ℓS * k⁻¹) ^ n) = ψ g
    rw [map_zpow, MulEquiv.apply_symm_apply, conj_zpow, show ℓS ^ n = k⁻¹ * ψ g * k from hn]
    group
  -- a least family of dual circles
  have hex : ∃ n, ∃ C : DualCurves (X.graph b') x₀, C.card = n :=
    let ⟨C⟩ := nonempty_dualCurves F hT hadj hinv
    ⟨_, C, rfl⟩
  obtain ⟨C, hCn⟩ := Nat.find_spec hex
  have hmin : ∀ C' : DualCurves (X.graph b') x₀, C.card ≤ C'.card := fun C' =>
    hCn ▸ Nat.find_min' hex ⟨C', rfl⟩
  have hess : ∀ c, ¬ (C.coreLoop c).Homotopic (Path.refl _) := fun c h => by
    obtain ⟨C', hC'⟩ := C.exists_card_lt_of_nullhomotopic c h
    exact hC'.not_ge (hmin C')
  -- there is a circle, as no vertex is fixed
  have hpos : 0 < C.card := by
    by_contra h0
    have huniv : ∀ y, y ∈ (bandCores C.band)ᶜ := fun y hy => by
      obtain ⟨c, -⟩ := mem_iUnion.1 hy
      exact h0 c.pos
    set v := C.vertex.toFun x₀ (huniv _) (Quotient.refl x₀)
    have hv : ∀ k : FundamentalGroup S.carrier b', k • v = v := fun k => by
      obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (ψ.symm k⁻¹).toPath
      have h1 := C.vertex.map_path x₀ x₀ (huniv _) (huniv _) (Quotient.refl x₀) η fun t => huniv _
      have h2 := C.vertex.map_loop x₀ (huniv _) (ψ.symm k⁻¹) (Quotient.refl x₀)
      rw [Path.Homotopic.Quotient.refl_trans, hη] at h1
      rw [Path.Homotopic.Quotient.trans_refl, h1] at h2
      rw [hact, map_inv, MulEquiv.apply_symm_apply, inv_inv] at h2
      exact h2.symm
    have he'1 : e' (0, 1) ∈ X.surfaceᶜ := fun ⟨t, ht⟩ => by
      simpa using (he'.injective_mod _ _ ht).1
    have hpc : IsPathConnected X.surfaceᶜ :=
      X.isCompact.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨_, he'1⟩, hsep⟩
    obtain ⟨y, hy, r, hvy⟩ := v.exists_of
    have hone : ∀ w : Piece b' X.surfaceᶜ, w = v := fun w => by
      obtain ⟨z, hz, r', rfl⟩ := w.exists_of
      obtain ⟨k, hk⟩ := exists_smul_of_joinedIn hy hz (hpc.joinedIn _ hy _ hz) r r'
      rw [← hk, hvy, hv]
    exact X.minus_ne_plus_self hloc E₀ ((hone _).trans (hone _).symm)
  set c₀ : Fin C.card := ⟨0, hpos⟩
  have hone : ∀ c, c = c₀ := fun c => by
    obtain ⟨p⟩ := PathConnectedSpace.joined x₀ (C.band c (0, 0))
    obtain ⟨p'⟩ := PathConnectedSpace.joined x₀ (C.band c₀ (0, 0))
    obtain ⟨k, hk⟩ := horb (C.adj _ (C.apply_zero_mem c 0) (qmk p))
    obtain ⟨k', hk'⟩ := horb (C.adj _ (C.apply_zero_mem c₀ 0) (qmk p'))
    refine C.circle_eq_of_smul_edge_eq F.orientation hmin hT hinv hcyc (qmk p) (qmk p')
      (g := ψ.symm (k' * k⁻¹)) ?_
    rw [hact, hact, MulEquiv.apply_symm_apply, mul_smul, mul_smul]
    rcases hk with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hk' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      rw [← a, ← b, ← a', ← b', inv_smul_smul, inv_smul_smul] <;> exact Sym2.eq_swap
  have hcores : bandCores C.band = C.core c₀ := Subset.antisymm
    (iUnion_subset fun c => by rw [hone c]; exact subset_rfl) (C.core_subset_bandCores c₀)
  -- sides and path
  set b := C.band c₀ (0, 0)
  obtain ⟨a, p, hp⟩ : ∃ (a : ℝ) (p : Path x₀ b),
      (a = 1 ∧ C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p) = (X.minus E₀, X.plus E₀)) ∨
      (a = -1 ∧ C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p) = (X.plus E₀, X.minus E₀)) := by
    obtain ⟨p₀⟩ := PathConnectedSpace.joined x₀ b
    obtain ⟨k, hk⟩ := horb (C.adj b (C.apply_zero_mem c₀ 0) (qmk p₀))
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective ((ψ.symm k).toPath.trans (qmk p₀))
    have he : C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p) =
        (k⁻¹ • (C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p₀)).1,
          k⁻¹ • (C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p₀)).2) := by
      rw [hp, C.edge.map_loop]
      refine Prod.ext ?_ ?_ <;>
      · simp only [Prod.smul_fst, Prod.smul_snd, hact, map_inv, MulEquiv.apply_symm_apply]
    rcases hk with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [← u, ← v, inv_smul_smul, inv_smul_smul] at he
    exacts [⟨1, p, .inl ⟨rfl, he⟩⟩, ⟨-1, p, .inr ⟨rfl, he⟩⟩]
  set φ := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  set gF := φ.symm (FundamentalGroup.fromPath (qmk (C.coreLoop c₀)))
  have hfixpair : ∀ g : FundamentalGroup F.carrier x₀,
      g • C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p) =
        C.edge.toFun b (C.apply_zero_mem c₀ 0) (qmk p) ↔ ψ g • E₀ = E₀ := fun g => by
    rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h, Prod.smul_mk, Prod.mk.injEq, hact, hact]
    · exact ⟨fun h => hfixed _ h.1 h.2,
        fun h => ⟨by rw [← X.minus_smul, h], by rw [← X.plus_smul, h]⟩⟩
    · exact ⟨fun h => hfixed _ h.2 h.1,
        fun h => ⟨by rw [← X.plus_smul, h], by rw [← X.minus_smul, h]⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ℓS ^ n = ψ gF := hstab₀ _ ((hfixpair gF).1 <| by
    have h := (C.isAnnularBand c₀).coreLoop_smul_piece (W := bandCores C.band)
      (fun t => C.apply_zero_mem c₀ t) p
    exact (Piece.lift_smul C.edge _ _).symm.trans (congrArg (Piece.lift C.edge) h))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, gF ^ m = ψ.symm ℓS := by
    refine (C.isAnnularBand c₀).mem_zpowers_of_smul_piece
      (W := C.cut.surface) (hcores.le.trans (C.core_subset_range c₀)) (C.apply_zero_mem c₀ 0) p ?_
    rw [Piece.smul_of]
    refine C.eq_of_lift_edge_eq F.orientation hess hcyc (x := 0) (y := 0) _ _ ?_
    rw [C.edge.map_loop, inv_inv]
    exact (hfixpair _).2 (by rw [MulEquiv.apply_symm_apply]; exact hℓE)
  have habs : n.natAbs = 1 := by
    have h1 : gF ^ (m * n) = gF := by
      rw [zpow_mul, hm]
      exact ψ.injective (by rw [map_zpow, MulEquiv.apply_symm_apply, hn])
    have h2 := C.natAbs_eq_one_of_zpow_eq_coreLoop F.orientation c₀ (hess c₀)
      (n := m * n) (d := FundamentalGroup.fromPath (qmk (C.coreLoop c₀))) (by
        have h3 := congrArg φ h1
        rwa [map_zpow, MulEquiv.apply_symm_apply] at h3)
    rw [Int.natAbs_mul] at h2
    exact (mul_eq_one.1 h2).2
  -- the band
  obtain ⟨e, he, heq⟩ : ∃ (e : ℝ × ℝ → F.carrier) (_ : IsAnnularBand (𝓡 2) e),
      ∀ x s, e (x, s) = C.band c₀ ((n : ℝ) * x, a * s) := by
    have hb := C.isAnnularBand c₀
    rcases Int.natAbs_eq_iff.1 habs with rfl | rfl <;> rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, hb, fun x s => by simp⟩
    · exact ⟨_, hb.flip, fun x s => by simp⟩
    · exact ⟨_, hb.reverse, fun x s => by simp⟩
    · exact ⟨_, hb.flip.reverse, fun x s => by simp⟩
  have h00 : e (0, 0) = b := by simp [heq, b]
  have hne : a ≠ 0 := by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hset : (range fun t : ℝ => e (t, 0)) = bandCores C.band := by
    rw [hcores]
    refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
    · simpa [heq] using C.apply_zero_mem_core c₀ ((n : ℝ) * t)
    · rintro _ ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
      refine ⟨(n : ℝ) * x, ?_⟩
      show e ((n : ℝ) * x, 0) = _
      rw [heq, mul_zero, ← mul_assoc]
      rcases Int.natAbs_eq_iff.1 habs with rfl | rfl <;> simp
  refine ⟨e, he, p.cast rfl h00, ?_⟩
  intro ψ'
  have hψ' : ∀ g, ψ' g = ψ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (p.cast rfl h00)).symm g) := fun _ => rfl
  refine ⟨fun ℓ ℓ' hℓ hℓ' => ?_, ?_⟩
  · have hℓ'eq : ℓ' = he'.coreLoop := Path.ext (funext hℓ')
    rw [hℓ'eq, hψ', ← hℓS']
    have key : ∀ {y : F.carrier} (h : y = b) (l : Path y y) (L : Path b b), (∀ t, l t = L t) →
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast rfl h)).symm
          (FundamentalGroup.fromPath (qmk l)) = φ.symm (FundamentalGroup.fromPath (qmk L)) := by
      rintro _ rfl l L h
      rw [show l = L from Path.ext (funext h)]
      rfl
    rcases Int.natAbs_eq_iff.1 habs with rfl | rfl
    · rw [key h00 ℓ (C.coreLoop c₀) fun t => by rw [hℓ, heq]; simp; rfl]
      exact hn.symm.trans (zpow_one ℓS)
    · rw [key h00 ℓ (C.coreLoop c₀).symm fun t => by
        rw [hℓ, heq]
        show C.band c₀ _ = C.band c₀ (((unitInterval.symm t : I) : ℝ), 0)
        rw [unitInterval.coe_symm_eq, sub_eq_add_neg, add_comm, (C.isAnnularBand c₀).periodic]
        simp,
        Path.Homotopic.Quotient.mk_symm]
      show ψ (φ.symm (FundamentalGroup.fromPath (qmk (C.coreLoop c₀)))⁻¹) = _
      rw [map_inv, map_inv]
      show (ψ gF)⁻¹ = ℓS
      rw [← hn]
      simp
  have hcompl : ∀ {y}, y ∈ (range fun t : ℝ => e (t, 0))ᶜ → y ∈ (bandCores C.band)ᶜ :=
    fun hy => hset ▸ hy
  set q' := qmk (p.cast rfl h00)
  refine ⟨{
    toFun := fun y hy P => C.vertex.toFun y (hcompl hy) (q'.trans P)
    map_loop := fun y hy g P => by
      have hg : q'.trans (g.toPath.trans P) =
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast rfl h00)).symm g).toPath.trans
            (q'.trans P) := by
        show _ = (q'.trans (g.toPath.trans q'.symm)).trans (q'.trans P)
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc q'.symm q', Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
      rw [hg, C.vertex.map_loop, hact, hψ', map_inv, map_inv, map_inv]
    map_path := fun x y hx hy P η hη => by
      rw [← Path.Homotopic.Quotient.trans_assoc]
      exact C.vertex.map_path x y (hcompl hx) (hcompl hy) _ η fun t => hcompl (hη t) },
    fun s h h' η η' hη hη' => ?_, fun x y P γ => ?_⟩
  · have hs : s ≠ 0 := fun h0 => h (by subst h0; exact ⟨0, rfl⟩)
    show C.vertex.toFun _ (hcompl h) (q'.trans (qmk η)) = _
    have hpt : e (0, s) = C.band c₀ (0, a * s) := by simp [heq]
    have hz : C.band c₀ (0, a * s) ∈ (bandCores C.band)ᶜ := fun hh =>
      mul_ne_zero hne hs ((C.band_mem_iff c₀ 0 _).1 hh)
    have hcongr : ∀ {y₀ y y' : F.carrier} (h₀ : y₀ = b) (hy : y = y')
        (hy' : y' ∈ (bandCores C.band)ᶜ) (α : Path y₀ y) (α' : Path b y'), (∀ t, α t = α' t) →
        C.vertex.toFun y (hy ▸ hy') ((qmk (p.cast rfl h₀)).trans (qmk α)) =
          C.vertex.toFun y' hy' ((qmk p).trans (qmk α')) := by
      rintro _ y y' rfl rfl hy' α α' hh
      rw [show α = α' from Path.ext (funext hh)]
      rfl
    refine (hcongr h00 hpt hz η (bandSegment (C.isAnnularBand c₀) 0 (a * s)) fun t => ?_).trans ?_
    · rw [hη, heq]
      show _ = C.band c₀ (0, AffineMap.lineMap (0 : ℝ) (a * s) (t : ℝ))
      rw [AffineMap.lineMap_apply_ring, mul_zero, mul_zero, zero_add]
      ring_nf
    have hX : ∀ {r : ℝ} (hr : r ≠ 0), 0 < r * s → X.side hr E₀ = Piece.of h' (qmk η') := by
      intro r hr hrs
      refine (X.side_of_out hr hs hrs ⟨b', hb'⟩ (Quotient.refl b')).trans ?_
      rw [Path.Homotopic.Quotient.refl_trans, TwoSidedCut.out_eq]
      have hcongr' : ∀ {y y' : S.carrier} (hy : y = y') (h₁ : y ∈ X.surfaceᶜ) (h₂ : y' ∈ X.surfaceᶜ)
          (α : Path b' y) (α' : Path b' y'), (∀ t, α t = α' t) →
          Piece.of h₁ (qmk α) = Piece.of h₂ (qmk α') := by
        rintro y y' rfl h₁ h₂ α α' hh
        rw [show α = α' from Path.ext (funext hh)]
      refine hcongr' (bandsCut_collar (band := fun _ : Unit => e') _ _ _
        () 0 s hb') _ h' _ η' fun t => ?_
      rw [hη']
      show X.collar (⟨b', hb'⟩, AffineMap.lineMap (0 : ℝ) s (t : ℝ)) = _
      refine (bandsCut_collar (band := fun _ : Unit => e') _ _ _ () 0 _ hb').trans ?_
      rw [AffineMap.lineMap_apply_ring, mul_zero, zero_add]
    have hv := C.vertex_band c₀ 0 (a * s) (C.apply_zero_mem c₀ 0) hz (qmk p)
    rcases lt_or_gt_of_ne hs with hs' | hs' <;> rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [hv.1 (by linarith), hp]
      exact hX (neg_ne_zero.2 one_ne_zero) (by linarith)
    · rw [hv.2 (by linarith), hp]
      exact hX (neg_ne_zero.2 one_ne_zero) (by linarith)
    · rw [hv.2 (by linarith), hp]
      exact hX one_ne_zero (by linarith)
    · rw [hv.1 (by linarith), hp]
      exact hX one_ne_zero (by linarith)
  · constructor
    · rintro ⟨δ, rfl⟩
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      show C.vertex.toFun _ (hcompl y.2) (q'.trans (P.trans (qmk (δ.map continuous_subtype_val)))) =
        C.vertex.toFun _ (hcompl x.2) (q'.trans P)
      rw [← Path.Homotopic.Quotient.trans_assoc]
      exact C.vertex.map_path _ _ _ _ _ _ fun t => hcompl (δ t).2
    · intro hh
      have hinj := C.injective_lift_vertex F.orientation hmin hT hinv hcyc
      obtain ⟨η, hη, hγ⟩ := Piece.of_eq_of_iff.1 (hinj
        (a₁ := Piece.of (W := C.cut.surfaceᶜ) (hcompl x.2) (q'.trans P))
        (a₂ := Piece.of (W := C.cut.surfaceᶜ) (hcompl y.2) (q'.trans (P.trans γ))) hh.symm)
      rw [← Path.Homotopic.Quotient.trans_assoc] at hγ
      have hγ' : γ = qmk η := by
        generalize q'.trans P = X at hγ
        have h1 := congrArg X.symm.trans hγ
        rwa [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
          Path.Homotopic.Quotient.refl_trans] at h1
      have hη' : ∀ t, η t ∈ (range fun t : ℝ => e (t, 0))ᶜ := fun t h => hη t (hset.subset h)
      let δ : Path x y := ⟨⟨fun t => ⟨η t, hη' t⟩, η.continuous.subtype_mk hη'⟩,
        Subtype.ext η.source, Subtype.ext η.target⟩
      exact ⟨qmk δ, hγ'.symm⟩

end Canon

end
