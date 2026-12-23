import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.LiftedSense
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCrossing.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.FreeHomotopyClass
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Two markings are related by a map that preserves the sense

The generators of two markings of one splitting are carried to each other by a homeomorphism of
the surface. As the first two generators of each cross once and positively, the homeomorphism
preserves the sense: in the plane over the surface the lifted lines are moved to each other,
meeting only in a bounded set of parameters.

## Main results

* `Canon.CharacterVariety.IsStandardSurfaceGenerators.exists_mulEquiv`
* `Canon.CassonHeegaard.exists_homeomorph_of_markings`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

namespace Canon

namespace CharacterVariety.IsStandardSurfaceGenerators

variable {g : ℕ} {G H : Type*} [Group G] [Group H] {a b : Fin g → G} {a' b' : Fin g → H}

/-- Standard generators of two surface groups of one genus are carried to each other by an
isomorphism. -/
theorem exists_mulEquiv (h : IsStandardSurfaceGenerators a b)
    (h' : IsStandardSurfaceGenerators a' b') :
    ∃ ψ : G ≃* H, ∀ j : Fin g × Fin 2, ψ (![a j.1, b j.1] j.2) = ![a' j.1, b' j.1] j.2 := by
  obtain ⟨e, he⟩ := h.exists_mulEquiv_presentedGroup
  obtain ⟨e', he'⟩ := h'.exists_mulEquiv_presentedGroup
  exact ⟨e.symm.trans e', fun j => by simp [← he, ← he']⟩

/-- Standard generators take any values under a homomorphism to a commutative group. -/
theorem exists_hom_of_commGroup (h : IsStandardSurfaceGenerators a b) {C : Type*} [CommGroup C]
    (v : Fin g × Fin 2 → C) :
    ∃ φ : G →* C, ∀ j : Fin g × Fin 2, φ (![a j.1, b j.1] j.2) = v j := by
  obtain ⟨e, he⟩ := h.exists_mulEquiv_presentedGroup
  have hr : ∀ r ∈ ({SurfaceWord.orientableWord g} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift v r = 1 := by
    rintro r rfl
    refine (map_list_prod (FreeGroup.lift v) _).trans (List.prod_eq_one fun c hc => ?_)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact ⟨(PresentedGroup.toGroup hr).comp e.symm.toMonoidHom, fun j => by simp [← he]⟩

end CharacterVariety.IsStandardSurfaceGenerators

namespace CassonHeegaard

/-- Loops carried to each other by the change along a path are homotopic after it. -/
theorem homotopic_of_equivOfPath_eq {X : Type*} [TopologicalSpace X] {x y : X} {c : Path x y}
    {A : Path x x} {B : Path y y}
    (h : fundamentalGroupMulEquivOfPath c (fromPath (Path.Homotopic.Quotient.mk A)) =
      fromPath (Path.Homotopic.Quotient.mk B)) : (A.trans c).Homotopic (c.trans B) := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  replace h : (Path.Homotopic.Quotient.mk (c.symm.trans (A.trans c))) =
      Path.Homotopic.Quotient.mk B := h
  have h' := congrArg (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk c)) h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at h'
  rw [h', Path.Homotopic.Quotient.mk_trans]

/-- The plane covers a closed surface whose fundamental group turns a loop about the circle. -/
theorem exists_plane_covering {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    (hS : IsClosedTopologicalManifold 2 S)
    (hloc : ∀ x : S, ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ SimplyConnectedSpace W)
    {x : S} (A : Path x x) (f : C(S, Circle))
    (hf : ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = f (A t)) → L 1 = L 0 + 2 * Real.pi) :
    ∃ π : EuclideanPlane → S, IsCoveringMap π ∧ Function.Surjective π := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.secondCountable
  obtain ⟨cS, _⟩ := exists_chartedSpace_isManifold_of_surface hS.interior_eq_univ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨E, tE, p, hp, hps, hE, hEl⟩ := exists_simplyConnected_covering (X := S) fun y => by
    obtain ⟨W, hW, hy, hWs⟩ := hloc y
    refine ⟨W, hW.mem_nhds hy, fun a l hl => ?_⟩
    have ha : a ∈ W := l.source ▸ hl (mem_range_self 0)
    let l' : Path (⟨a, ha⟩ : W) ⟨a, ha⟩ :=
      { toFun := fun t => ⟨l t, hl (mem_range_self t)⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic l' (Path.refl _)
    exact ⟨(K.map ⟨_, continuous_subtype_val⟩).cast (by ext; rfl) (by ext; rfl)⟩
  have : T2Space E := t2Space_of_isCoveringMap hp
  have : SecondCountableTopology E := secondCountableTopology_of_isCoveringMap hp
  have : LocallyCompactSpace E := locallyCompactSpace_of_isCoveringMap hp
  have hplane : HasPlaneCharts E := fun v => by
    obtain ⟨φ, hv, -⟩ := hp.isLocalHomeomorph v
    obtain ⟨c, hc⟩ := hasPlaneCharts_of_manifoldInterior_eq_univ hS.interior_eq_univ (φ v)
    exact ⟨φ.trans c, hv, hc⟩
  obtain ⟨e₀, he₀⟩ := hps x
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f (p e₀))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨p, hp.continuous⟩) e₀ r hr
  have hnc : ¬ CompactSpace E := fun _ => by
    obtain ⟨e, he, hmax⟩ := (isClosed_singleton.preimage hp.continuous).isCompact.exists_isMaxOn
      (⟨e₀, he₀⟩ : (p ⁻¹' {x}).Nonempty) θ.continuous.continuousOn
    obtain ⟨L, hL, hL0⟩ := hp.exists_path_lifts A.toContinuousMap e
      (A.source.trans he.symm)
    have h1 : p (L 1) = x := (congrFun hL 1).trans A.target
    have h2 := hf (θ.comp L) fun t => (congrFun hθ (L t)).trans (congrArg f (congrFun hL t))
    have h3 : θ (L 1) ≤ θ e := hmax h1
    simp only [ContinuousMap.comp_apply, hL0] at h2
    linarith [Real.two_pi_pos]
  obtain ⟨T⟩ := hplane.nonempty_homeomorph_complex hnc
  let T' : EuclideanPlane ≃ₜ E :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.trans T
  exact ⟨p ∘ T', hp.comp_homeomorph T', hps.comp T'.surjective⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- The first two generators of a marking cross in a side chart. -/
theorem exists_isCrossing (m : HeegaardMarking o g U V) {i : Fin g} (hi : (i : ℕ) = 0) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (h : IsSideChart o U V φ) (p q : Path m.base m.base),
      IsCrossing h.planeChart p q ∧ fromPath (Path.Homotopic.Quotient.mk p) = m.a i ∧
        fromPath (Path.Homotopic.Quotient.mk q) = m.b i := by
  obtain ⟨φ, p, q, hφ, hor, hU, hV, h0, hp, hq, hpi, hqi, hpq, hax⟩ := m.crossing i hi
  let h : IsSideChart o U V φ := ⟨hφ, hor, hU, hV⟩
  have key : ∀ (y : ↥(U ∩ V)) (k : Fin 2) (a : ℝ),
      (y : M) = φ (EuclideanSpace.single k.castSucc a) →
      y = h.planeChart (EuclideanSpace.single k a) := fun y k a e =>
    Subtype.ext (e.trans (by rw [h.coe_planeChart, planePoint_single]))
  refine ⟨φ, h, p, q, ⟨h.isOpenEmbedding_planeChart,
    Subtype.ext (by rw [h.coe_planeChart, planePoint_zero, h0]), hpi, hqi, hpq, ?_⟩, hp, hq⟩
  exact hax.mono fun t ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, ⟨c, hc, h3⟩, ⟨d, hd, h4⟩⟩ =>
    ⟨⟨a, ha, key _ 0 a h1⟩, ⟨b, hb, key _ 0 b h2⟩, ⟨c, hc, key _ 1 c h3⟩, ⟨d, hd, key _ 1 d h4⟩⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- The surface is simply connected near each point. -/
theorem exists_simplyConnected_nhds (o : ManifoldOrientation (𝓡 3) M)
    (hs : IsHeegaardSplitting g U V) (x : ↥(U ∩ V)) :
    ∃ W : Set ↥(U ∩ V), IsOpen W ∧ x ∈ W ∧ SimplyConnectedSpace W := by
  obtain ⟨φ, h, hx⟩ := exists_planeChart o hs x
  refine ⟨range h.planeChart, h.isOpenEmbedding_planeChart.isOpen_range, ⟨0, hx⟩, ?_⟩
  have := SimplyConnectedSpace.ofContractible EuclideanPlane
  exact h.isOpenEmbedding_planeChart.isEmbedding.toHomeomorph.symm.toHomotopyEquiv
    |>.simplyConnectedSpace

/-- The surface generators of two markings are carried to each other by a homeomorphism of the
surface that preserves the sense. -/
theorem exists_homeomorph_of_markings (m m' : HeegaardMarking o g U V) (hg : 2 ≤ g) :
    ∃ (h : ↥(U ∩ V) ≃ₜ ↥(U ∩ V)) (q : Path (h m.base) m'.base), PreservesSense o U V h ∧
      ∀ j : Fin g × Fin 2, fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map (h : C(↥(U ∩ V), ↥(U ∩ V))) m.base (![m.a j.1, m.b j.1] j.2)) =
          ![m'.a j.1, m'.b j.1] j.2 := by
  have hs := m.splitting
  have hS := isClosedTopologicalManifold_inter o hs
  have hSo := isOrientableManifold_inter o hs
  have := hS.compactSpace
  have := hS.t2Space
  have : PathConnectedSpace ↥(U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.1 hs.isPathConnected_inter
  obtain ⟨cS, _⟩ := exists_chartedSpace_isManifold_of_surface hS.interior_eq_univ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) ↥(U ∩ V)
  have hloc := exists_simplyConnected_nhds o hs
  have := m.generators.nontrivial (by omega)
  obtain ⟨ψ, hψ⟩ := m.generators.exists_mulEquiv m'.generators
  obtain ⟨h, q, hq⟩ := exists_homeomorph_inducing hS hS hSo hSo ψ
  refine ⟨h, q, ?_, fun j => (hq _).trans (hψ j)⟩
  set i : Fin g := ⟨0, by omega⟩
  obtain ⟨φ, k, A, B, hc, hAa, hBb⟩ := exists_isCrossing m (i := i) rfl
  obtain ⟨φ', k', A', B', hc', hAa', hBb'⟩ := exists_isCrossing m' (i := i) rfl
  -- maps to the circle that tell the two loops apart
  have hf : ∀ s : Fin 2, ∃ f : C(↥(U ∩ V), Circle), ∀ r : Fin 2, ∀ C : Path m.base m.base,
      fromPath (Path.Homotopic.Quotient.mk C) = ![m.a i, m.b i] r →
      ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = f (C t)) →
        L 1 = L 0 + 2 * Real.pi * ((if s = r then 1 else 0 : ℤ) : ℝ) := by
    intro s
    obtain ⟨χ, hχ⟩ := m.generators.exists_hom_of_commGroup
      fun j => Multiplicative.ofAdd (if j = (i, s) then (1 : ℤ) else 0)
    obtain ⟨f, a, ha, hfa⟩ := CircleMaps.exists_circleMap hloc m.base
      (Abelianization.lift χ).toAdditiveLeft
    refine ⟨f, fun r C hC L hL => ?_⟩
    have hL0 : Circle.exp (L 0) = f m.base := by rw [hL, C.source]
    have h1 := circleTurns_abelianizedClass f m.base (L 0) hL0 C L rfl hL
    rw [CircleMaps.circleTurns_eq f m.base (L 0) a hL0 ha, hfa] at h1
    have h2 : (Abelianization.lift χ).toAdditiveLeft
        (abelianizedClass (fromPath (Path.Homotopic.Quotient.mk C))) =
          (if s = r then 1 else 0 : ℤ) := by
      show Multiplicative.toAdd (Abelianization.lift χ (Abelianization.of _)) = _
      rw [Abelianization.lift_apply_of, hC, hχ (i, r)]
      simp [eq_comm]
    change 2 * Real.pi * (((Abelianization.lift χ).toAdditiveLeft
      (abelianizedClass (fromPath (Path.Homotopic.Quotient.mk C))) : ℤ) : ℝ) = _ at h1
    rw [h2] at h1
    linarith
  choose f hf using hf
  obtain ⟨p, hp, hpsurj⟩ := exists_plane_covering hS hloc A (f 0) fun L hL => by
    simpa using hf 0 0 A (by simpa using hAa) L hL
  obtain ⟨z, hz⟩ := hpsurj m.base
  obtain ⟨w, hw⟩ := hpsurj (h m.base)
  obtain ⟨H, ⟨hH0, hHp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ((h : C(↥(U ∩ V), ↥(U ∩ V))).comp ⟨p, hp.continuous⟩) z w (by simp [hw, hz])
  obtain ⟨G₀, hG₀, hG₀z, hG₀p⟩ := exists_openEmbedding_lift hp k.isOpenEmbedding_planeChart
    (a := 0) (hz.trans hc.map_zero.symm)
  have hA : ((A.map h.continuous).trans q).Homotopic (q.trans A') :=
    homotopic_of_equivOfPath_eq (by
      have := hq (m.a i)
      rw [show ψ (m.a i) = m'.a i by simpa using hψ (i, 0), ← hAa, ← hAa'] at this
      exact this)
  have hB : ((B.map h.continuous).trans q).Homotopic (q.trans B') :=
    homotopic_of_equivOfPath_eq (by
      have := hq (m.b i)
      rw [show ψ (m.b i) = m'.b i by simpa using hψ (i, 1), ← hBb, ← hBb'] at this
      exact this)
  have hback : ∀ y, h.symm (h y) = y := h.symm_apply_apply
  obtain ⟨G, G', hG, hG', hGz, hGp, hGp', hiff⟩ := (hc.map h).exists_lifts_iff hc' hp hw q hA hB
    (f := fun s => (f s).comp (h.symm : C(↥(U ∩ V), ↥(U ∩ V))))
    (fun s L hL => hf s 0 A (by simpa using hAa) L fun t => by simpa [hback] using hL t)
    (fun s L hL => hf s 1 B (by simpa using hBb) L fun t => by simpa [hback] using hL t)
  have hHp' : ∀ y, p (H y) = h (p y) := congrFun hHp
  have hGH : G = H ∘ G₀ := hp.eq_of_comp_eq hG.continuous (H.continuous.comp hG₀.continuous)
    (funext fun v => by simp [hGp, hHp', hG₀p]) 0
    (by rw [Function.comp_apply, hG₀z, hH0, hGz])
  exact preservesSense_of_lift_iff hs hp hpsurj h H.continuous hHp' k k' hG₀ hG₀p hG' hGp'
    (hGH ▸ hiff)

end CassonHeegaard

end Canon

end
