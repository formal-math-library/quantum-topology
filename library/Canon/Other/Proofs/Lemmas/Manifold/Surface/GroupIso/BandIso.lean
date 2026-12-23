import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfGroupIso
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PathIsoOps
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BandCut
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideLabels
import Canon.Other.Proofs.Lemmas.Topology.HomeomorphPaste
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Pieces
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Surfaces with matched nonseparating bands

Let an isomorphism of the fundamental groups of two closed oriented surfaces carry the core of a
band to that of a nonseparating one, and let the pieces over the complement of the second core
label the complement of the first compatibly, telling which classes miss the core. Then the
exteriors of the bands have corresponding path classes, so they are homeomorphic, and the
homeomorphism pasted with that of the bands induces the isomorphism.

## Main results

* `Canon.exists_homeomorph_of_dualBand`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic renaming Quotient.mk → cls

namespace Canon

open Path.Homotopic (Quotient)
open IsAnnularBand (closedBand exterior)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem map_class_injective {k : C(X, Y)} {x y : X}
    (h : Injective (FundamentalGroup.map k x)) :
    Injective fun γ : Quotient x y => γ.map k := fun γ δ hγδ => by
  replace hγδ : γ.map k = δ.map k := hγδ
  have h1 : γ.trans δ.symm = Quotient.refl x :=
    (fundamentalGroup_map_injective_iff k x).1 h _ (by
      rw [quotient_map_trans, quotient_map_symm, hγδ, Path.Homotopic.Quotient.trans_symm])
  calc γ = γ.trans (δ.symm.trans δ) := by simp
    _ = δ := by
      rw [← Path.Homotopic.Quotient.trans_assoc, h1, Path.Homotopic.Quotient.refl_trans]

section Radial

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- The image of the segment from the origin to a point of the plane. -/
private def bandWhisker (he : IsAnnularBand (𝓡 2) e) {q : ℝ × ℝ} {x : M} (hx : e q = x) :
    Path (e (0, 0)) x :=
  ((Path.segment ((0 : ℝ), (0 : ℝ)) q).map he.contMDiff.continuous).cast rfl hx.symm

private theorem bandWhisker_apply (he : IsAnnularBand (𝓡 2) e) {q : ℝ × ℝ} {x : M} (hx : e q = x)
    (t : I) : bandWhisker he hx t = e (t * q.1, t * q.2) :=
  congrArg e (Prod.ext (by simp [Path.segment_apply, AffineMap.lineMap_apply_module])
    (by simp [Path.segment_apply, AffineMap.lineMap_apply_module]))

private theorem bandWhisker_mem (he : IsAnnularBand (𝓡 2) e) {q : ℝ × ℝ} {x : M} (hx : e q = x)
    (hq : |q.2| ≤ 1) (t : I) : bandWhisker he hx t ∈ closedBand e :=
  ⟨(t * q.1, t * q.2), ⟨trivial, abs_le.1 (by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (abs_nonneg _) hq)⟩, (bandWhisker_apply he hx t).symm⟩

private theorem bandWhisker_trans (he : IsAnnularBand (𝓡 2) e) {p q : ℝ × ℝ} {x y : M}
    (hx : e p = x) (hy : e q = y) (β : Path x y) (B : Path p q) (hB : ∀ t, β t = e (B t)) :
    (cls (bandWhisker he hx)).trans (cls β) = cls (bandWhisker he hy) := by
  subst hx hy
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 ?_
  have h := (SimplyConnectedSpace.paths_homotopic ((Path.segment ((0 : ℝ), (0 : ℝ)) p).trans B)
    (Path.segment ((0 : ℝ), (0 : ℝ)) q)).map ⟨e, he.contMDiff.continuous⟩ |>.pathCast
      (rfl : e (0, 0) = e (0, 0)) (rfl : e q = e q)
  convert h using 1
  ext t
  simp only [Path.trans_apply, Path.map_coe, comp_apply, bandWhisker, Path.cast_coe,
    ContinuousMap.coe_mk]
  · split_ifs <;> simp [hB]
  · rfl

private theorem exists_segment (he : IsAnnularBand (𝓡 2) e) {p q : ℝ × ℝ} {x y : M}
    (hx : e p = x) (hy : e q = y) :
    ∃ β : Path x y, (∀ t, ∃ a ∈ segment ℝ p q, β t = e a) ∧
      (cls (bandWhisker he hx)).trans (cls β) = cls (bandWhisker he hy) :=
  ⟨((Path.segment p q).map he.contMDiff.continuous).cast hx.symm hy.symm,
    fun t => ⟨_, Path.range_segment p q ▸ mem_range_self t, rfl⟩,
    bandWhisker_trans he hx hy _ (Path.segment p q) fun _ => rfl⟩

end Radial

set_option maxHeartbeats 1000000 in
/-- An isomorphism of surface groups carrying the core of a band to that of a nonseparating one,
with a labelling of the complement by the pieces that tells the classes missing the core, is
induced by a homeomorphism. -/
theorem exists_homeomorph_of_dualBand (F S : ClosedOrientedManifold 2) [ConnectedSpace F.carrier]
    [ConnectedSpace S.carrier] {e : ℝ × ℝ → F.carrier} (he : IsAnnularBand (𝓡 2) e)
    {e' : ℝ × ℝ → S.carrier} (he' : IsAnnularBand (𝓡 2) e')
    (hsep : IsPreconnected (range fun t : ℝ => e' (t, 0))ᶜ)
    (ψ : FundamentalGroup F.carrier (e (0, 0)) ≃* FundamentalGroup S.carrier (e' (0, 0)))
    (hψ : ∀ (ℓ : Path (e (0, 0)) (e (0, 0))) (ℓ' : Path (e' (0, 0)) (e' (0, 0))),
      (∀ t : I, ℓ t = e ((t : ℝ), 0)) → (∀ t : I, ℓ' t = e' ((t : ℝ), 0)) →
        ψ (FundamentalGroup.fromPath (cls ℓ)) = FundamentalGroup.fromPath (cls ℓ'))
    (hinf : ∀ ℓ' : Path (e' (0, 0)) (e' (0, 0)), (∀ t : I, ℓ' t = e' ((t : ℝ), 0)) →
      ¬ IsOfFinOrder (FundamentalGroup.fromPath (cls ℓ')))
    (Lc : Labelling (fun g (v : Piece (e' (0, 0)) (range fun t : ℝ => e' (t, 0))ᶜ) => ψ g • v)
      (range fun t : ℝ => e (t, 0))ᶜ)
    (hfibre : ∀ (s : ℝ) (h : e (0, s) ∈ (range fun t : ℝ => e (t, 0))ᶜ)
      (h' : e' (0, s) ∈ (range fun t : ℝ => e' (t, 0))ᶜ) (η : Path (e (0, 0)) (e (0, s)))
      (η' : Path (e' (0, 0)) (e' (0, s))),
      (∀ t : I, η t = e (0, t * s)) → (∀ t : I, η' t = e' (0, t * s)) →
        Lc.toFun (e (0, s)) h (cls η) = Piece.of h' (cls η'))
    (hclass : ∀ (x y : ↥(range fun t : ℝ => e (t, 0))ᶜ)
      (p : Quotient (e (0, 0)) (x : F.carrier)) (γ : Quotient (x : F.carrier) y),
      (∃ δ : Quotient x y, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = γ) ↔
        Lc.toFun y y.2 (p.trans γ) = Lc.toFun x x.2 p) :
    ∃ (g : F.carrier ≃ₜ S.carrier) (hg : g (e (0, 0)) = e' (0, 0)),
      ∀ a, FundamentalGroup.mapOfEq (g : C(F.carrier, S.carrier)) hg a = ψ a := by
  classical
  have : SecondCountableTopology F.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F.carrier
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace F.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let C : Set F.carrier := (range fun t : ℝ => e (t, 0))ᶜ
  let C' : Set S.carrier := (range fun t : ℝ => e' (t, 0))ᶜ
  -- the cores
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path (e (0, 0)) (e (0, 0)), ∀ t : I, ℓ t = e (t, 0) :=
    ⟨⟨⟨fun t => e (t, 0), he.contMDiff.continuous.comp (by fun_prop)⟩, rfl,
      by simpa using he.periodic 0 0⟩, fun _ => rfl⟩
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : Path (e' (0, 0)) (e' (0, 0)), ∀ t : I, ℓ' t = e' (t, 0) :=
    ⟨⟨⟨fun t => e' (t, 0), he'.contMDiff.continuous.comp (by fun_prop)⟩, rfl,
      by simpa using he'.periodic 0 0⟩, fun _ => rfl⟩
  have hinfF : ¬ IsOfFinOrder (FundamentalGroup.fromPath (cls ℓ)) := fun h =>
    hinf ℓ' hℓ' (hψ ℓ ℓ' hℓ hℓ' ▸ ψ.toMonoidHom.isOfFinOrder h)
  -- a loop in the band is a power of the core
  have hloop : ∀ (γ : Path (e (0, 0)) (e (0, 0))) (γ' : Path (e' (0, 0)) (e' (0, 0))),
      (∀ t, γ t ∈ range e) → (∀ t q, e q = γ t → γ' t = e' q) →
      ψ (FundamentalGroup.fromPath (cls γ)) = FundamentalGroup.fromPath (cls γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨L, hL0, hL⟩ := he.exists_path_lift γ hγ (p := (0, 0)) rfl
    obtain ⟨h2, m, h1⟩ := he.injective_mod (0, 0) (L 1) ((hL 1).trans γ.target).symm
    have hL1 : L 1 = ((m : ℝ), 0) := Prod.ext (by simpa using h1) h2.symm
    rw [he.fromPath_eq_zpow_of_lift ℓ hℓ γ L m hL0 hL1 fun t => (hL t).symm, map_zpow,
      hψ ℓ ℓ' hℓ hℓ', he'.fromPath_eq_zpow_of_lift ℓ' hℓ' γ' L m hL0 hL1
        fun t => hγ' t _ (hL t)]
  -- connectedness
  have hper : Periodic (fun t : ℝ => e (t, 0)) 1 := fun t => he.periodic t 0
  have hper' : Periodic (fun t : ℝ => e' (t, 0)) 1 := fun t => he'.periodic t 0
  have hCo' : IsOpen C' := (hper'.compact_of_continuous one_ne_zero
    (he'.contMDiff.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  have he'1 : e' (0, 1) ∈ C' := (he'.mem_compl_core_iff _).2 one_ne_zero
  have hC'pc : IsPathConnected C' :=
    hCo'.isConnected_iff_isPathConnected.1 ⟨⟨_, he'1⟩, hsep⟩
  have hCpc : ∀ x y, x ∈ C → y ∈ C → JoinedIn C x y := by
    intro x y hx hy
    let p : Quotient (e (0, 0)) x := cls (PathConnectedSpace.somePath _ x)
    let q : Quotient (e (0, 0)) y := cls (PathConnectedSpace.somePath _ y)
    obtain ⟨x', hx', p', hp⟩ := (Lc.toFun x hx p).exists_of
    obtain ⟨y', hy', q', hq⟩ := (Lc.toFun y hy q).exists_of
    obtain ⟨η, hη⟩ := hC'pc.joinedIn x' hx' y' hy'
    let k : FundamentalGroup S.carrier (e' (0, 0)) :=
      FundamentalGroup.fromPath (q'.trans (p'.trans (cls η)).symm)
    have hkey : Lc.toFun y hy (((ψ.symm k)⁻¹).toPath.trans q) = Lc.toFun x hx p := by
      rw [Lc.map_loop, inv_inv, MulEquiv.apply_symm_apply, ← hq, ← hp, Piece.smul_of,
        ← Piece.of_trans hx' hy' p' η hη]
      congr 1
      show (q'.trans (p'.trans (cls η)).symm).symm.trans q' = _
      simp [quotient_trans_symm, quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]
    have h := (hclass ⟨x, hx⟩ ⟨y, hy⟩ p (p.symm.trans (((ψ.symm k)⁻¹).toPath.trans q))).2 (by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
      exact hkey)
    obtain ⟨η₀, hη₀, -⟩ := (exists_map_subtype_eq_iff _).1 h
    exact ⟨η₀, hη₀⟩
  have he1 : e (0, 1) ∈ C := (he.mem_compl_core_iff _).2 one_ne_zero
  have hC : IsPreconnected C := IsPathConnected.isConnected
    (F := C) ⟨_, he1, fun {y} hy => hCpc _ y he1 hy⟩ |>.isPreconnected
  have : ConnectedSpace (exterior e) :=
    isConnected_iff_connectedSpace.1 (he.isConnected_exterior hC)
  have : ConnectedSpace (exterior e') :=
    isConnected_iff_connectedSpace.1 (he'.isConnected_exterior hsep)
  -- the closed bands
  have : PathConnectedSpace (closedBand e) := isPathConnected_iff_pathConnectedSpace.1
    ((((convex_univ.prod (convex_Icc (-1 : ℝ) 1)).isPathConnected
      ⟨((0 : ℝ), (0 : ℝ)), mem_prod.2 ⟨mem_univ _, by norm_num⟩⟩)).image he.contMDiff.continuous)
  obtain ⟨h, hh⟩ : ∃ h : closedBand e ≃ₜ closedBand e',
      ∀ q (hq : e q ∈ closedBand e), (h ⟨e q, hq⟩ : S.carrier) = e' q :=
    he.exists_homeomorph_image he' (Icc (-1 : ℝ) 1)
  have hhsymm : ∀ q (hq : e' q ∈ closedBand e'), (h.symm ⟨e' q, hq⟩ : F.carrier) = e q :=
    fun q hq => by
      have hq' : e q ∈ closedBand e := (he.mem_image_iff q).2 ((he'.mem_image_iff q).1 hq)
      rw [show (⟨e' q, hq⟩ : closedBand e') = h ⟨e q, hq'⟩ from Subtype.ext (hh q hq').symm]
      exact congrArg Subtype.val (h.symm_apply_apply ⟨e q, hq'⟩)
  have hbd := fun z => (he.mem_manifoldBoundary_exterior_iff z).1
  have hbd' := fun z => (he'.mem_manifoldBoundary_exterior_iff z).1
  have hmemA : ∀ z : manifoldBoundary 2 (exterior e), z.1.1 ∈ closedBand e := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hbd _ z.2
    exact hz ▸ (he.mem_image_iff _).2 (abs_le.1 hs.le)
  have hmemA' : ∀ z : manifoldBoundary 2 (exterior e'), z.1.1 ∈ closedBand e' := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hbd' _ z.2
    exact hz ▸ (he'.mem_image_iff _).2 (abs_le.1 hs.le)
  let ρ : C(manifoldBoundary 2 (exterior e), closedBand e) :=
    ⟨fun z => ⟨z.1.1, hmemA z⟩, by fun_prop⟩
  let ρ' : C(manifoldBoundary 2 (exterior e'), closedBand e') :=
    ⟨fun z => ⟨z.1.1, hmemA' z⟩, by fun_prop⟩
  have hto : ∀ z, ∃ θ s : ℝ, |s| = 1 ∧ e' (θ, s) = (h (ρ z) : S.carrier) := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hbd _ z.2
    refine ⟨θ, s, hs, ?_⟩
    rw [show ρ z = ⟨e (θ, s), hz ▸ hmemA z⟩ from Subtype.ext hz.symm]
    exact (hh _ _).symm
  have hinv : ∀ z, ∃ θ s : ℝ, |s| = 1 ∧ e (θ, s) = (h.symm (ρ' z) : F.carrier) := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hbd' _ z.2
    refine ⟨θ, s, hs, ?_⟩
    rw [show ρ' z = ⟨e' (θ, s), hz ▸ hmemA' z⟩ from Subtype.ext hz.symm]
    exact (hhsymm _ _).symm
  have hto' : ∀ z, (h (ρ z) : S.carrier) ∈ exterior e' := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hto z
    exact hz ▸ he'.edge_mem_exterior θ hs
  have hinv' : ∀ z, (h.symm (ρ' z) : F.carrier) ∈ exterior e := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hinv z
    exact hz ▸ he.edge_mem_exterior θ hs
  let b : manifoldBoundary 2 (exterior e) ≃ₜ manifoldBoundary 2 (exterior e') :=
    { toFun := fun z => ⟨⟨h (ρ z), hto' z⟩, (he'.mem_manifoldBoundary_exterior_iff _).2 (hto z)⟩
      invFun := fun z =>
        ⟨⟨h.symm (ρ' z), hinv' z⟩, (he.mem_manifoldBoundary_exterior_iff _).2 (hinv z)⟩
      left_inv := fun z => Subtype.ext (Subtype.ext
        (congrArg (fun a : closedBand e => a.1) (h.symm_apply_apply (ρ z)) :))
      right_inv := fun z => Subtype.ext (Subtype.ext
        (congrArg (fun a : closedBand e' => a.1) (h.apply_symm_apply (ρ' z)) :))
      continuous_toFun := ((continuous_subtype_val.comp
        (h.continuous.comp ρ.continuous)).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp
        (h.symm.continuous.comp ρ'.continuous)).subtype_mk _).subtype_mk _ }
  -- whiskers
  have hrep : ∀ z : manifoldBoundary 2 (exterior e), ∃ q : ℝ × ℝ,
      |q.2| = 1 ∧ e q = z.1.1 ∧ e' q = (b z).1.1 := fun z => by
    obtain ⟨θ, s, hs, hz⟩ := hbd _ z.2
    refine ⟨(θ, s), hs, hz, ?_⟩
    show _ = (h (ρ z) : S.carrier)
    rw [show ρ z = ⟨e (θ, s), hz ▸ hmemA z⟩ from Subtype.ext hz.symm]
    exact (hh _ _).symm
  choose r hr1 hr hr' using hrep
  let T : ∀ z : manifoldBoundary 2 (exterior e), Path (e (0, 0)) (z : exterior e).1 :=
    fun z => bandWhisker he (hr z)
  let T' : ∀ z : manifoldBoundary 2 (exterior e),
      Path (e' (0, 0)) ((b z : exterior e') : S.carrier) := fun z => bandWhisker he' (hr' z)
  -- the correspondence on the closed bands
  let a₀ : closedBand e := ⟨e (0, 0), (he.mem_image_iff _).2 (by norm_num)⟩
  let iA : C(closedBand e, F.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let iA' : C(closedBand e', S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let hA : C(closedBand e, closedBand e') := h
  have hy : e' (0, 0) = iA' (hA a₀) := (hh _ a₀.2).symm
  obtain ⟨φ, hφψ⟩ : ∃ φ : FundamentalGroup F.carrier (e (0, 0)) ≃*
      FundamentalGroup S.carrier (iA' (hA a₀)),
      ∀ g, Path.Homotopic.Quotient.cast (φ g) hy hy = ψ g := by
    have : ∀ y (hy : e' (0, 0) = y), ∃ φ : FundamentalGroup F.carrier (e (0, 0)) ≃*
        FundamentalGroup S.carrier y, ∀ g, Path.Homotopic.Quotient.cast (φ g) hy hy = ψ g := by
      intro y hy
      subst hy
      exact ⟨ψ, fun g => Path.Homotopic.Quotient.cast_rfl_rfl _⟩
    exact this _ hy
  have hcastinj : ∀ {x x' : S.carrier} (hx : x' = x) {γ δ : Quotient x x},
      γ.cast hx hx = δ.cast hx hx → γ = δ := by
    intro x x' hx γ δ hγδ
    subst hx
    simpa using hγδ
  obtain ⟨ΘA, hΘA⟩ := exists_boundaryPathIso (i := iA) (i' := iA') (b := hA) a₀ φ fun α => by
    induction α using Path.Homotopic.Quotient.ind with | mk η => ?_
    refine hcastinj hy ((hφψ _).trans ?_)
    refine hloop (η.map iA.continuous) (((η.map hA.continuous).map iA'.continuous).cast hy hy)
      (fun t => image_subset_range _ _ (η t).2) fun t q hq => ?_
    show ((h (η t)) : S.carrier) = _
    rw [show η t = ⟨e q, hq ▸ (η t).2⟩ from Subtype.ext hq.symm]
    exact hh _ _
  have hT : ∀ z : manifoldBoundary 2 (exterior e),
      (ΘA.toEquiv a₀ (ρ z) (cls (T z))).cast hy rfl = cls (T' z) := fun z => by
    let α : Path a₀ (ρ z) := pathInSet (T z) fun t => bandWhisker_mem he (hr z) (hr1 z).le t
    rw [show cls (T z) = (cls α).map iA from congrArg cls (Path.ext rfl),
      ΘA.map_boundary a₀ (ρ z) (cls α)]
    refine congrArg cls (Path.ext (funext fun t => ?_))
    show ((h (α t)) : S.carrier) = _
    rw [show α t = ⟨e (t * (r z).1, t * (r z).2), by
        rw [← bandWhisker_apply he (hr z) t]; exact (α t).2⟩ from
      Subtype.ext (bandWhisker_apply he (hr z) t), hh]
    exact (bandWhisker_apply he' (hr' z) t).symm
  let k : C(exterior e, F.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let k' : C(exterior e', S.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(manifoldBoundary 2 (exterior e), exterior e) := ⟨Subtype.val, continuous_subtype_val⟩
  let j' : C(manifoldBoundary 2 (exterior e'), exterior e') :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let Θd : BoundaryPathIso (k.comp j) (k'.comp j')
      (b : C(manifoldBoundary 2 (exterior e), manifoldBoundary 2 (exterior e'))) :=
    ΘA.comap ρ ρ' b (ContinuousMap.ext fun z => Subtype.ext rfl)
  have hΘd : ∀ (z w : manifoldBoundary 2 (exterior e))
      (γ : Quotient (z : exterior e).1 (w : exterior e).1),
      Θd.toEquiv z w γ = ΘA.toEquiv (ρ z) (ρ w) γ := fun z w γ =>
    Path.Homotopic.Quotient.cast_rfl_rfl _
  let gOf : ∀ z w : manifoldBoundary 2 (exterior e),
      Quotient (z : exterior e).1 (w : exterior e).1 →
      FundamentalGroup F.carrier (e (0, 0)) := fun z w γ =>
    FundamentalGroup.fromPath ((cls (T z)).trans (γ.trans (cls (T w)).symm))
  have hcrux : ∀ (z w : manifoldBoundary 2 (exterior e)) γ, (cls (T' z)).trans (Θd.toEquiv z w γ) =
      (ψ (gOf z w γ)).toPath.trans (cls (T' w)) := fun z w γ => by
    have h1 : (gOf z w γ).toPath.trans (cls (T w)) = (cls (T z)).trans γ := by
      show ((cls (T z)).trans (γ.trans (cls (T w)).symm)).trans (cls (T w)) = _
      simp [Path.Homotopic.Quotient.trans_assoc]
    have h2 := congrArg (fun q => (ΘA.toEquiv a₀ (ρ w) q).cast hy rfl) h1
    have e1 := ΘA.map_trans a₀ a₀ (ρ w) (gOf z w γ).toPath (cls (T w))
    have e2 := ΘA.map_trans a₀ (ρ z) (ρ w) (cls (T z)) γ
    erw [e1, e2, quotient_cast_trans _ _ hy hy rfl, quotient_cast_trans _ _ hy rfl rfl] at h2
    rw [hT, hT, hΘA, Path.Homotopic.Quotient.cast_rfl_rfl] at h2
    erw [hφψ] at h2
    rw [hΘd]
    exact h2.symm
  -- labels
  have hlabel : ∀ z : manifoldBoundary 2 (exterior e),
      ∀ (m : (z : exterior e).1 ∈ C) (m' : (b z : exterior e').1 ∈ C'),
      Lc.toFun _ m (cls (T z)) = Piece.of m' (cls (T' z)) := fun z m m' => by
    have hs : (r z).2 ≠ 0 := fun h0 => by simpa [h0] using hr1 z
    have m0 : e (0, (r z).2) ∈ C := (he.mem_compl_core_iff _).2 hs
    have m0' : e' (0, (r z).2) ∈ C' := (he'.mem_compl_core_iff _).2 hs
    obtain ⟨β, hβ, hβT⟩ := exists_segment he (p := (0, (r z).2)) rfl (hr z)
    obtain ⟨β', hβ', hβT'⟩ := exists_segment he' (p := (0, (r z).2)) rfl (hr' z)
    have hseg : ∀ a ∈ segment ℝ ((0 : ℝ), (r z).2) (r z), a.2 = (r z).2 := by
      rintro a ⟨u, v, -, -, huv, rfl⟩
      simp [← add_mul, huv]
    have hm : ∀ t, β t ∈ C := fun t => by
      obtain ⟨a, ha, hat⟩ := hβ t
      rw [hat]
      exact (he.mem_compl_core_iff _).2 (hseg a ha ▸ hs)
    have hm' : ∀ t, β' t ∈ C' := fun t => by
      obtain ⟨a, ha, hat⟩ := hβ' t
      rw [hat]
      exact (he'.mem_compl_core_iff _).2 (hseg a ha ▸ hs)
    rw [← hβT, ← hβT', Lc.map_path _ _ m0 m _ β hm, Piece.of_trans m0' m' _ β' hm']
    exact hfibre _ m0 m0' _ _ (fun t => by simp [bandWhisker_apply])
      fun t => by simp [bandWhisker_apply]
  have hlab : ∀ (z w : manifoldBoundary 2 (exterior e)) γ
      (m : (w : exterior e).1 ∈ C) (m' : (b w : exterior e').1 ∈ C'),
      Lc.toFun _ m ((cls (T z)).trans γ) =
        Piece.of m' ((cls (T' z)).trans (Θd.toEquiv z w γ)) := fun z w γ m m' => by
    have h1 : (cls (T z)).trans γ = (gOf z w γ).toPath.trans (cls (T w)) := by
      show _ = ((cls (T z)).trans (γ.trans (cls (T w)).symm)).trans (cls (T w))
      simp [Path.Homotopic.Quotient.trans_assoc]
    rw [h1, Lc.map_loop, hlabel w m m', hcrux, Piece.smul_of, map_inv, inv_inv]
  have hrange : ∀ (z w : manifoldBoundary 2 (exterior e))
      (γ : Quotient (z : exterior e).1 (w : exterior e).1),
      (∃ δ : Quotient (j z) (j w), δ.map k = γ) ↔
        ∃ δ : Quotient (j' (b z)) (j' (b w)), δ.map k' = Θd.toEquiv z w γ := fun z w γ => by
    have mz : (z : exterior e).1 ∈ C := he.exterior_subset_compl_core z.1.2
    have mw : (w : exterior e).1 ∈ C := he.exterior_subset_compl_core w.1.2
    have mz' : (b z : exterior e').1 ∈ C' := he'.exterior_subset_compl_core (b z).1.2
    have mw' : (b w : exterior e').1 ∈ C' := he'.exterior_subset_compl_core (b w).1.2
    rw [he.exists_class_exterior_iff, he'.exists_class_exterior_iff]
    refine ((exists_map_subtype_eq_iff (x := (⟨_, mz⟩ : C)) (y := ⟨_, mw⟩) γ).symm.trans
      (hclass ⟨_, mz⟩ ⟨_, mw⟩ (cls (T z)) γ)).trans ?_
    show Lc.toFun _ mw _ = Lc.toFun _ mz _ ↔ _
    rw [hlab z w γ mw mw', hlabel z mz mz', eq_comm, Piece.of_eq_of_iff]
    refine exists_congr fun η => and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg (fun q => (cls (T' z)).symm.trans q) h
    simpa [← Path.Homotopic.Quotient.trans_assoc] using this
  let ΘK := Θd.restrict (k := k) (k' := k') (j := j) (j' := j')
    (fun z w => map_class_injective (he.injective_exterior ℓ hℓ hinfF (j z)))
    (fun z w => map_class_injective (he'.injective_exterior ℓ' hℓ' (hinf ℓ' hℓ') (j' (b z))))
    hrange
  -- the homeomorphism
  obtain ⟨z₁, hz₁⟩ : ∃ z : manifoldBoundary 2 (exterior e), (z : exterior e).1 = e (0, 1) :=
    ⟨⟨⟨e (0, 1), he.edge_mem_exterior 0 (by simp)⟩,
      (he.mem_manifoldBoundary_exterior_iff _).2 ⟨0, 1, by simp, rfl⟩⟩, rfl⟩
  have : Nonempty (manifoldBoundary 2 (exterior e)) := ⟨z₁⟩
  obtain ⟨gK, hgb, hgΘ⟩ := he.bandDomain_exterior.exists_homeomorph_of_boundaryPathIso
    he'.bandDomain_exterior F.orientation S.orientation he.isClosed_exterior.isCompact
    he'.isClosed_exterior.isCompact ΘK
  obtain ⟨G, hGA, hGK⟩ := exists_homeomorph_paste he.isCompact_closedBand.isClosed
    he.isClosed_exterior (IsAnnularBand.closedBand_union_exterior e)
    (IsAnnularBand.closedBand_union_exterior e') h gK (fun x ha hb => by
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := ha
      have h1 : |q.2| = 1 := le_antisymm (abs_le.2 hq) ((he.mem_exterior_iff q).1 hb)
      exact (congrArg Subtype.val (hgb ⟨⟨e q, hb⟩,
        (he.mem_manifoldBoundary_exterior_iff _).2 ⟨q.1, q.2, h1, rfl⟩⟩)).symm)
    (fun x hx => by
      obtain ⟨x, q, hq, rfl⟩ := x
      exact (he.mem_exterior_iff q).2 ((he'.mem_exterior_iff q).1 (hh q _ ▸ hx)))
  have hGe : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → G (e q) = e' q := fun q hq =>
    (hGA ⟨e q, (he.mem_image_iff q).2 (abs_le.1 hq)⟩).trans (hh _ _)
  have hG0 : G (e (0, 0)) = e' (0, 0) := hGe _ (by norm_num)
  refine ⟨G, hG0, fun a => ?_⟩
  -- generation
  let Φ := FundamentalGroup.mapOfEq (G : C(F.carrier, S.carrier)) hG0
  let Good : Quotient (e (0, 0)) (e (0, 0)) → Prop := fun γ =>
    Φ (FundamentalGroup.fromPath γ) = ψ (FundamentalGroup.fromPath γ)
  have hmul : ∀ γ δ, Good γ → Good δ → Good (γ.trans δ) := fun γ δ h1 h2 => by
    show Φ (FundamentalGroup.fromPath δ * FundamentalGroup.fromPath γ) =
      ψ (FundamentalGroup.fromPath δ * FundamentalGroup.fromPath γ)
    rw [map_mul, map_mul, h1, h2]
  have hsymm : ∀ γ, Good γ → Good γ.symm := fun γ h1 => by
    show Φ (FundamentalGroup.fromPath γ)⁻¹ = ψ (FundamentalGroup.fromPath γ)⁻¹
    rw [map_inv, map_inv, h1]
  have hinA : ∀ γ : Path (e (0, 0)) (e (0, 0)), (∀ t, γ t ∈ closedBand e) → Good (cls γ) := by
    intro γ hγ
    refine (FundamentalGroup.mapOfEq_apply _ hG0 _).trans (Eq.trans ?_ (hloop γ
      ((γ.map G.continuous).cast hG0.symm hG0.symm) (fun t => image_subset_range _ _ (hγ t))
      fun t q hq => ?_).symm)
    · rfl
    · show G (γ t) = _
      rw [← hq]
      exact hGe q (abs_le.2 ((he.mem_image_iff q).1 (hq ▸ hγ t)))
  have hkey : ∀ (z w : manifoldBoundary 2 (exterior e))
      (η : Path (z : exterior e).1 (w : exterior e).1), (∀ t, η t ∈ C) →
      Good ((cls (T z)).trans ((cls η).trans (cls (T w)).symm)) := fun z w η hη => by
    obtain ⟨δ, hδ⟩ := (he.exists_class_exterior_iff (j z) (j w) (cls η)).2 ⟨η, hη, rfl⟩
    have hK : Θd.toEquiv z w (δ.map k) =
        (quotientHomeomorphEquiv gK (hgb z) (hgb w) δ).map k' := by
      rw [← hgΘ z w δ]
      refine Eq.symm ?_
      exact Equiv.apply_ofInjective_symm
        (map_class_injective (he'.injective_exterior ℓ' hℓ' (hinf ℓ' hℓ') (j' (b z)))) _
    have hψg : ψ (gOf z w (cls η)) = FundamentalGroup.fromPath
        (((cls (T' z)).trans (Θd.toEquiv z w (cls η))).trans (cls (T' w)).symm) := by
      show _ = ((cls (T' z)).trans _).trans _
      rw [hcrux]
      simp [Path.Homotopic.Quotient.trans_assoc]
    refine Eq.trans ?_ hψg.symm
    refine (FundamentalGroup.mapOfEq_apply _ hG0 _).trans ?_
    rw [← hδ, hK]
    induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
    show ((cls ((T z).trans ((d.map k.continuous).trans (T w).symm))).map _).cast _ _ = _
    refine Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    show cls _ = cls ((T' z).trans
      ((((d.map gK.continuous).cast (hgb z).symm (hgb w).symm).map k'.continuous).trans
        (T' w).symm))
    refine congrArg cls (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply,
      ContinuousMap.coe_coe]
    have hGT : ∀ (v : manifoldBoundary 2 (exterior e)) (s : I), G (T v s) = T' v s := fun v s => by
      rw [bandWhisker_apply, bandWhisker_apply]
      refine hGe _ ?_
      rw [abs_mul, hr1, mul_one, abs_of_nonneg s.2.1]
      exact s.2.2
    split_ifs
    · exact hGT _ _
    · exact hGK (d _)
    · exact hGT _ _
  -- base paths
  have hz₁C : (z₁ : exterior e).1 ∈ C := he.exterior_subset_compl_core z₁.1.2
  let π : ∀ a (ha : a ∈ C), Path (z₁ : exterior e).1 a := fun a ha =>
    (hCpc _ a hz₁C ha).somePath
  have hcore : ∀ a, a ∉ C → ∃ q : ℝ × ℝ, q.2 = 0 ∧ e q = a := fun a ha => by
    obtain ⟨θ, hθ⟩ := not_not.1 ha
    exact ⟨(θ, 0), rfl, hθ⟩
  let p : ∀ a, Path (e (0, 0)) a := fun a =>
    if ha : a ∈ C then (T z₁).trans (π a ha) else bandWhisker he (hcore a ha).choose_spec.2
  -- leaving a point of the open band through it
  have hX : ∀ (q : ℝ × ℝ), |q.2| < 1 →
      Good ((cls (p (e q))).trans (cls (bandWhisker he (rfl : e q = e q))).symm) := fun q hq => by
    by_cases hq0 : q.2 = 0
    · have ha : e q ∉ C := fun h => (he.mem_compl_core_iff q).1 h hq0
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      refine hinA _ fun t => ?_
      simp only [p, dif_neg ha, Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact bandWhisker_mem he _ (by rw [(hcore _ ha).choose_spec.1]; norm_num) _
      · exact bandWhisker_mem he _ hq.le _
    · have ha : e q ∈ C := (he.mem_compl_core_iff q).2 hq0
      set s : ℝ := if 0 < q.2 then 1 else -1 with hs
      obtain ⟨w, hw⟩ : ∃ w : manifoldBoundary 2 (exterior e), (w : exterior e).1 = e (0, s) := by
        have h1 : |s| = 1 := by rw [hs]; split_ifs <;> simp
        exact ⟨⟨⟨e (0, s), he.edge_mem_exterior 0 h1⟩,
          (he.mem_manifoldBoundary_exterior_iff _).2 ⟨0, s, h1, rfl⟩⟩, rfl⟩
      have hws : (r w).2 = s := (he.injective_mod _ _ ((hr w).trans hw)).1
      obtain ⟨β, hβ, hβT⟩ := exists_segment he (hr w) (rfl : e q = e q)
      have hβC : ∀ t, β t ∈ C := fun t => by
        obtain ⟨a, ⟨u, v, hu, hv, huv, rfl⟩, hat⟩ := hβ t
        rw [hat]
        refine (he.mem_compl_core_iff _).2 ?_
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hws, hs]
        rcases lt_or_gt_of_ne hq0 with hlt | hlt
        · rw [if_neg hlt.not_gt]
          intro h0
          nlinarith [mul_nonneg hu (sub_nonneg.2 (le_of_lt (abs_lt.1 hq).1))]
        · rw [if_pos hlt]
          intro h0
          nlinarith [mul_nonneg hu (sub_nonneg.2 (le_of_lt (abs_lt.1 hq).2))]
      have hmem : ∀ t, ((π _ ha).trans β.symm) t ∈ C := fun t => by
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs
        exacts [(hCpc _ _ hz₁C ha).somePath_mem _, hβC _]
      convert hkey z₁ w ((π _ ha).trans β.symm) hmem using 1
      simp only [p, dif_pos ha, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        ← hβT, quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc]
      rfl
  let N : Subgroup (FundamentalGroup F.carrier (e (0, 0))) := MonoidHom.eqLocus Φ ψ.toMonoidHom
  have hN : ∀ {x y} (α : Path x y), range α ⊆ univ → basedClass p α ∈ N.op := by
    intro x y α _
    let U : Bool → Set F.carrier := fun c => bif c then C else e '' (univ ×ˢ Ioo (-1) 1)
    refine basedClass_mem_of_cover (U := U) (fun c => ?_) ?_ α fun x _ => ?_
    · cases c
      · exact he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      · exact (hper.compact_of_continuous one_ne_zero
          (he.contMDiff.continuous.comp (by fun_prop))).isClosed.isOpen_compl
    · rintro (_ | _) x y β hβ
      · obtain ⟨q, ⟨-, hq⟩, hqx⟩ := hβ ⟨0, β.source⟩
        obtain ⟨q', ⟨-, hq'⟩, hqy⟩ := hβ ⟨1, β.target⟩
        subst hqx hqy
        have hY : Good (((cls (bandWhisker he (rfl : e q = e q))).trans (cls β)).trans
            (cls (bandWhisker he (rfl : e q' = e q'))).symm) := by
          rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
            ← Path.Homotopic.Quotient.mk_trans]
          refine hinA _ fun t => ?_
          simp only [Path.trans_apply, Path.symm_apply]
          split_ifs
          · exact bandWhisker_mem he _ (abs_le.2 ⟨hq.1.le, hq.2.le⟩) _
          · exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) (hβ (mem_range_self _))
          · exact bandWhisker_mem he _ (abs_le.2 ⟨hq'.1.le, hq'.2.le⟩) _
        have := hmul _ _ (hmul _ _ (hX q (abs_lt.2 hq)) hY) (hsymm _ (hX q' (abs_lt.2 hq')))
        show Good (cls (((p (e q)).trans β).trans (p (e q')).symm))
        convert this using 1
        simp only [quotient_trans_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
        simp [← Path.Homotopic.Quotient.trans_assoc]
      · have hx : x ∈ C := hβ ⟨0, β.source⟩
        have hy' : y ∈ C := hβ ⟨1, β.target⟩
        show Good (cls (((p x).trans β).trans (p y).symm))
        have hmem : ∀ t, (((π x hx).trans β).trans (π y hy').symm) t ∈ C := fun t => by
          simp only [Path.trans_apply, Path.symm_apply]
          split_ifs
          exacts [(hCpc _ _ hz₁C hx).somePath_mem _, hβ (mem_range_self _),
            (hCpc _ _ hz₁C hy').somePath_mem _]
        convert hkey z₁ z₁ _ hmem using 1
        simp only [p, dif_pos hx, dif_pos hy', quotient_trans_symm,
          Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
    · by_cases hxC : x ∈ C
      · exact mem_iUnion.2 ⟨true, hxC⟩
      · obtain ⟨q, hq0, rfl⟩ := hcore x hxC
        exact mem_iUnion.2 ⟨false, q, ⟨trivial, by rw [hq0]; norm_num⟩, rfl⟩
  suffices hgood : a ∈ N from hgood
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have h0 : FundamentalGroup.fromPath (cls (p (e (0, 0)))) ∈ N := by
    refine hinA _ fun t => ?_
    have ha : e (0, 0) ∉ C := fun h => (he.mem_compl_core_iff _).1 h rfl
    simp only [p, dif_neg ha]
    exact bandWhisker_mem he _ (by rw [(hcore _ ha).choose_spec.1]; norm_num) t
  have h1 := hN γ (subset_univ _)
  rw [basedClass_loop] at h1
  have key : ∀ c g : FundamentalGroup F.carrier (e (0, 0)), c ∈ N → c⁻¹ * (g * c) ∈ N → g ∈ N :=
    fun c g hc h => by
      rw [show g = c * (c⁻¹ * (g * c)) * c⁻¹ by group]
      exact N.mul_mem (N.mul_mem hc h) (N.inv_mem hc)
  exact key _ _ h0 (Subgroup.mem_op.1 h1)

end Canon
