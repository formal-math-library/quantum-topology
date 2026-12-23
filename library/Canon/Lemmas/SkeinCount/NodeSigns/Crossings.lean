/-
The weights of holomorphic curves satisfy the conditions on a scheme at a crossing.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.BareCurves.PathLevel.NodeCurves
import Canon.Lemmas.SkeinCount.Invariance.Nodal
import Canon.Lemmas.SkeinCount.NodeSigns.Approach
import Canon.Lemmas.SkeinCount.NodeSigns.ClosedParts
import Canon.Lemmas.SkeinCount.NodeSigns.Elliptic
import Canon.Lemmas.SkeinCount.NodeSigns.Hyperbolic
import Canon.Lemmas.SkeinCount.NodeSigns.Rigid

/-!
# The weights of holomorphic curves at a crossing

In a perturbation scheme, at a hyperbolic or elliptic crossing, the weights of the maps that branch
off are given by the weight of the map that passes the node.
-/

open AlgebraicTopology BareCurves Filter Manifold FurtherProofs.OoguriVafa Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes.NodeSigns

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The maps near isomorphic maps are the same. -/
private theorem around_le_of_isIsomorphic {L : Set X} {t : ℝ} {u v : BareMap L}
    (h : u.IsIsomorphic v) : around t u ≤ around t v := by
  obtain ⟨e, he, h⟩ := h
  exact iSup_le fun P => le_iSup_of_le (P.map e.toEquiv.toEmbedding)
    (tendsto_map.comp (tendsto_id.prodMap (BareMap.tendsto_exactApproach he h P)))

/-- The holomorphic curves near a nodal curve with the map of `c` are near `c` as bare maps. -/
private theorem eventually_mem_around [T2Space X] {Ω : Type*} [TopologicalSpace Ω]
    {curve : Ω → NodalMap E X} (h : HasCurveTopology curve) {L : Set X} {J : ℝ → EndoField E X}
    {t₀ : ℝ} (hJ : IsSmoothFamily J t₀) {c c' : Ω} {n : Finset (Sym2 (curve c).carrier)}
    (hc' : (curve c').IsomorphicWithNodes (curve c) n)
    {hL : MapsTo (curve c).toFun ((𝓡∂ 2).boundary (curve c).carrier) L} {hc : (curve c).IsBare}
    (hu : ((curve c).bareMap hL hc).IsHolomorphic fun _ => J t₀)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (curve c).toFun p))
    {G : Set (ℝ × BareMap L)} (hG : G ∈ around t₀ ((curve c).bareMap hL hc)) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ 𝓝 c',
      ∀ (hL' : MapsTo (curve q.2).toFun ((𝓡∂ 2).boundary (curve q.2).carrier) L)
        (hb' : (curve q.2).IsBare), ((curve q.2).bareMap hL' hb').IsHolomorphic (fun _ => J q.1) →
          (q.1, (curve q.2).bareMap hL' hb') ∈ G := by
  obtain ⟨e, he, h1, -⟩ := hc'
  have h1' : (curve c).toFun ∘ e = (curve c').toFun := funext h1
  have hL' : MapsTo (curve c').toFun ((𝓡∂ 2).boundary (curve c').carrier) L := fun p hp =>
    h1 p ▸ hL ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
  have hb' : (curve c').IsBare := fun p => by
    obtain ⟨q, hq, hne⟩ := hc (e p)
    refine ⟨e.symm q, ?_, ?_⟩
    · have := e.symm.continuous.image_connectedComponent_subset (e p) ⟨q, hq, rfl⟩
      rwa [e.symm_apply_apply] at this
    · rwa [← h1, ← h1, e.apply_symm_apply]
  have hd (p : (curve c').carrier) := h1' ▸ curveDeriv_comp (E := E) (curve c).toFun e p
  have hJt : IsAlmostComplexStructure (J t₀) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact hO' _ (mem_of_mem_nhds hO)
  have h2 : SkeinCount.turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [SkeinCount.turn]
  refine h.eventually_mem_around hJ hL' hb' ⟨(curve c').contMDiff_toFun, fun p => ?_⟩ (fun p => ?_)
    (around_le_of_isIsomorphic ⟨e, he, h1'⟩ hG)
  · exact (DFunLike.congr_fun (hd p) (.single 0 1)).trans ((congrArg _ ((congrArg _ h2.symm).trans
      (surfaceDeriv_turn he p _))).trans ((curveDeriv_turn_of_isHolomorphic hJt hu (e p) _).trans
        (congrArg₂ (fun x (b : E) => structureAt (J t₀) x b) (h1 p)
          (DFunLike.congr_fun (hd p) _).symm)))
  · exact (congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Function.Injective D) (hd p)).mpr
      ((hi (e p)).comp (e.mfderivToContinuousLinearEquiv (by simp) p).injective)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A Lagrangian of a brane in another parametrisation. -/
theorem isLagrangianEmbedding_comp [Nonempty N] (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M) (s : ℝ) :
    (σ s).IsLagrangianEmbedding (𝓡 3) fun x => B.map s (φ x) := by
  obtain ⟨h1, h2, h3⟩ := B.isLagrangian s
  have hd (x : N) := mfderiv_comp x ((h1.contMDiff (φ x)).mdifferentiableAt (by simp))
    ((φ.contMDiff x).mdifferentiableAt (by simp))
  have hφ (x : N) : Function.Injective (mfderiv (𝓡 3) IM φ x) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨x⟩ := ‹Nonempty N›
  refine ⟨⟨h1.isEmbedding.comp φ.toHomeomorph.isEmbedding, h1.contMDiff.comp φ.contMDiff,
    fun x => ?_⟩, h2.trans (congrArg (2 * ·)
    (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq.symm), fun x v w => ?_⟩
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => Function.Injective L) (hd x)).mpr
      ((h1.injective_mfderiv (φ x)).comp (hφ x))
  · exact (congrArg₂ (fun a b : E => (σ s).toFun (B.map s (φ x)) ![a, b])
      (DFunLike.congr_fun (hd x) v) (DFunLike.congr_fun (hd x) w)).trans (h3 (φ x) _ _)

variable (S : PerturbationScheme B.toBraneFamily A) {γ : ℝ → S.Param} {t₀ : ℝ} {c c₁ : S.Point}
  {i : N → X}
  {J : ℝ → EndoField E X} (φ : N ≃ₘ^∞⟮𝓡 3, IM⟯ M)

omit [IsManifold (𝓡 3) ∞ N] in
/-- What holds for all holomorphic curves near `c` holds for the maps near `c₁`, a nodal curve with
the domain of `c`. -/
private theorem exists_nhds_forall [T2Space X] (hJ : IsSmoothFamily J t₀)
    (hi : ∀ᶠ t in 𝓝 t₀, ∀ x, B.map (S.time (γ t)) (φ x) = i x)
    (hS : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ S.moduli (γ t),
      (S.curve a).IsBare ∧ (S.curve a).IsHolomorphicOn (J t) univ)
    {n : Finset (Sym2 (S.curve c).carrier)} (hc₁ : (S.curve c₁).IsomorphicWithNodes (S.curve c) n)
    {hL : MapsTo (S.curve c).toFun ((𝓡∂ 2).boundary (S.curve c).carrier) (range i)}
    {hc : (S.curve c).IsBare} (hu : ((S.curve c).bareMap hL hc).IsHolomorphic fun _ => J t₀)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun p))
    {Q : ℝ × BareMap (range i) → Prop}
    (hQ : ∀ᶠ q in around t₀ ((S.curve c).bareMap hL hc), q.2.IsHolomorphic (fun _ => J q.1) → Q q) :
    ∃ O ∈ 𝓝 c₁, ∀ᶠ t in 𝓝 t₀, ∀ a ∈ O ∩ S.moduli (γ t),
      ∃ hL' hc', Q (t, (S.curve a).bareMap hL' hc') := by
  obtain ⟨T, hT, Z, hZ, h⟩ := eventually_prod_iff.1
    (eventually_mem_around S.hasCurveTopology hJ hc₁ hu hu' hQ)
  refine ⟨{x | Z x}, hZ, ?_⟩
  filter_upwards [hT, hi, hS] with t ht hit hSt a ha
  obtain ⟨hb, hh⟩ := hSt a ha.2
  obtain ⟨⟨v, hv⟩, -⟩ := S.isCurveAt_time (γ t) a ha.2
  have hr : range (B.map (S.time (γ t))) = range i :=
    (φ.surjective.range_comp _).symm.trans (congrArg range (funext hit))
  have hL' : MapsTo (S.curve a).toFun ((𝓡∂ 2).boundary (S.curve a).carrier) (range i) :=
    hv ▸ hr ▸ v.mapsTo_boundary
  have h1 : ((S.curve a).bareMap hL' hb).IsHolomorphic fun _ => J t :=
    ⟨(S.curve a).contMDiff_toFun, fun p => hh p trivial⟩
  exact ⟨hL', hb, h ht ha.1 hL' hb h1 h1⟩

variable [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N} {p₀ : OrientedFrameBundle o}
  {𝔰 : SpinStructureB o p₀} {w : S.IntegralWeights}

omit [IsManifold IM ∞ M] in
/-- The condition of the count on the weight `n` of a holomorphic curve of the weight `τ`. -/
private theorem forall_hasSign_iff {J : EndoField E X} (hη : ∃ η : SymplecticForm 𝓘(ℝ, E) X,
      η.IsTamed J ∧ η.IsLagrangianEmbedding (𝓡 3) i) {u : BareMap (range i)}
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {τ : ℤˣ}
    (h : HasWeight J i 𝔰 u τ) (n : ℤ) :
    (∀ ε, HasSign J u.toFun i 𝔰 ε → n = ((-1) ^ (eulerCharacteristic
      {p : u.carrier | connectedComponent p ⊆ (𝓡∂ 2).interior u.carrier} / 2) * ε : ℤˣ)) ↔
      n = τ := by
  have h1 (a b : ℤˣ) : a * (a * b) = b := by rw [← mul_assoc, Int.units_mul_self, one_mul]
  obtain ⟨η, hη, hi⟩ := hη
  rw [sign_eq_closedSign]
  refine ⟨fun h2 => (h2 _ h).trans (congrArg _ (h1 _ _)), fun h2 ε hε => h2.trans (congrArg _ ?_)⟩
  rw [eq_of_hasSign hη hi hu hu' hε h, h1]

/-- The last step for both kinds of crossings. -/
private theorem exists_weight_eq_iff_of_isMotion [T2Space X]
    (hi : ∀ᶠ t in 𝓝 t₀, ∀ x, B.map (S.time (γ t)) (φ x) = i x) (hJ : IsSmoothFamily J t₀)
    (hJσ : ∀ᶠ t in 𝓝 t₀, (σ (S.time (γ t))).IsTamed (J t))
    (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω)
    (hS : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ S.moduli (γ t),
      (S.curve a).IsBare ∧ (S.curve a).IsHolomorphicOn (J t) univ)
    {hL : MapsTo (S.curve c).toFun ((𝓡∂ 2).boundary (S.curve c).carrier) (range i)}
    {hc : (S.curve c).IsBare} {τ k : ℤˣ} (hτ : HasWeight (J t₀) i 𝔰 ((S.curve c).bareMap hL hc) τ)
    (hu₀ : ((S.curve c).bareMap hL hc).IsHolomorphic fun _ => J t₀) (hn : (S.curve c).nodes = ∅)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun p))
    (ha : ∃ a : ℝ → S.Point, Tendsto a (𝓝 t₀) (𝓝 c) ∧ ∀ᶠ t in 𝓝 t₀, a t ∈ S.moduli (γ t))
    {v : ℝ → (S.curve c).carrier → X} (hv : IsMotion J t₀ ((S.curve c).bareMap hL hc) v)
    (hQ : ∀ᶠ q in around t₀ ((S.curve c).bareMap hL hc), q.2.IsHolomorphic (fun _ => J q.1) →
      (∃ e : (S.curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = v q.1) ∨
        eulerCharacteristic q.2.carrier = eulerCharacteristic (S.curve c).carrier - 1 ∧
          ∀ ε : ℤˣ, 0 < (ε : ℝ) * (q.1 - t₀) → HasWeight (J q.1) i 𝔰 q.2 (-(k * ε) * τ))
    (hw : IsFamilyAbout S.curve S.moduli γ t₀ c v → ∃ n : Sym2 (S.curve c).carrier,
      (n.IsDiag ∨ ∃ x ∈ n, x ∈ (𝓡∂ 2).boundary (S.curve c).carrier) ∧
      ∃ c₁, (S.curve c₁).IsomorphicWithNodes (S.curve c) {n} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
        ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ O ∩ S.moduli (γ t), ∀ b ∈ O₁ ∩ S.moduli (γ t), ∀ ε : ℤˣ,
          0 < (ε : ℝ) * (t - t₀) → w (γ t) b = -(k * ε) • w (γ t) a) :
    ∃ n c₁, (S.curve c₁).IsomorphicWithNodes (S.curve c) {n} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
      ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ O ∩ S.moduli (γ t), ∀ b ∈ O₁ ∩ S.moduli (γ t),
        (S.curve a).IsEmbedded → (S.curve b).IsEmbedded →
        ((∀ ε, HasSign (J t) (S.curve a).toFun i 𝔰 ε → w (γ t) a = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve a).carrier} / 2) * ε : ℤˣ)) ↔
        ∀ ε, HasSign (J t) (S.curve b).toFun i 𝔰 ε → w (γ t) b = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve b).carrier} / 2) * ε : ℤˣ)) := by
  have hrefl : (S.curve c).IsomorphicWithNodes (S.curve c) (S.curve c).nodes :=
    NodalMap.Isomorphic.refl _
  have hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
      η.IsLagrangianEmbedding (𝓡 3) i := by
    filter_upwards [hi, hJσ] with t h1 h2
    refine ⟨_, h2, ?_⟩
    rw [← funext h1]
    exact isLagrangianEmbedding_comp φ _
  -- the maps near `c`
  obtain ⟨O, hO, hO'⟩ := exists_nhds_forall S φ hJ hi hS hrefl hu₀ hu
    (hQ.mono fun q hq h => (⟨h, hq h⟩ : q.2.IsHolomorphic _ ∧ _))
  have hc' := inter_mem hO (S.hasCurveTopology.1.eventually_eq c)
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ O ∩ {a | (S.curve a).smoothedEuler = (S.curve c).smoothedEuler},
      a ∈ S.moduli (γ t) → ∃ (hL' : MapsTo (S.curve a).toFun _ (range i)) (hc' : _),
        ((S.curve a).bareMap hL' hc').IsHolomorphic (fun _ => J t) ∧
        ∃ e : (S.curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (S.curve a).carrier,
          (S.curve a).toFun ∘ e = v t := by
    filter_upwards [hO'] with t ht a ⟨haO, haχ⟩ hat
    obtain ⟨hL', hc', h1, h2⟩ := ht a ⟨haO, hat⟩
    refine ⟨hL', hc', h1, h2.resolve_right fun h3 => ?_⟩
    have h4 : (S.curve a).smoothedEuler ≤ eulerCharacteristic (S.curve a).carrier :=
      sub_le_self _ (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have h5 : (S.curve c).smoothedEuler = eulerCharacteristic (S.curve c).carrier := by
      rw [NodalMap.smoothedEuler, hn, Finset.sum_empty, sub_zero]
    have h6 : eulerCharacteristic (S.curve a).carrier =
      eulerCharacteristic (S.curve c).carrier - 1 := h3.1
    have h7 : (S.curve a).smoothedEuler = (S.curve c).smoothedEuler := haχ
    omega
  have hfam : IsFamilyAbout S.curve S.moduli γ t₀ c v := by
    obtain ⟨a, hac, hat⟩ := ha
    refine ⟨hv.1.of_le (by simp), hv.2.1, a, hac, ?_⟩
    filter_upwards [hat, hac.eventually hc', hnear] with t h1 h2 h3
    obtain ⟨-, -, -, e, he⟩ := h3 _ h2 h1
    exact ⟨h1, e, congrFun he⟩
  obtain ⟨n, hn', c₁, hc₁, V, hV, V₁, hV₁, hw⟩ := hw hfam
  obtain ⟨O₁, hO₁, hO₁'⟩ := exists_nhds_forall S φ hJ hi hS hc₁ hu₀ hu
    (hQ.mono fun q hq h => (⟨h, hq h⟩ : q.2.IsHolomorphic _ ∧ _))
  refine ⟨n, c₁, hc₁, _, inter_mem hc' hV, _,
    inter_mem (inter_mem hO₁ (S.hasCurveTopology.1.eventually_eq c₁)) hV₁, ?_⟩
  filter_upwards [hw, self_mem_nhdsWithin, nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hO₁',
    nhdsWithin_le_nhds hη, nhdsWithin_le_nhds (eventually_hasWeight_of_comp_eq hJ hη hΩ hu hτ hv)]
    with t hwt ht hnt hbt hηt hvt a ⟨⟨ha, haV⟩, hat⟩ b ⟨⟨⟨hb, hbχ⟩, hbV⟩, hbm⟩ hae hbe
  obtain ⟨ε, hε⟩ := exists_units_mul_pos (sub_ne_zero.2 ht)
  obtain ⟨hLa, hca, hah, e, he⟩ := hnt a ha hat
  obtain ⟨hLb, hcb, hbh, hb'⟩ := hbt b ⟨hb, hbm⟩
  have h1 : (S.curve b).smoothedEuler = (S.curve c₁).smoothedEuler := hbχ
  rw [hc₁.smoothedEuler_eq_sub_one hn hn', NodalMap.smoothedEuler, NodalMap.smoothedEuler, hn,
    hbe.1, Finset.sum_empty, Finset.sum_empty, sub_zero, sub_zero] at h1
  obtain ⟨e', -⟩ | ⟨-, hb'⟩ := hb'
  · have h2 : eulerCharacteristic (S.curve c).carrier = eulerCharacteristic (S.curve b).carrier :=
      eulerCharacteristic_eq_of_homeomorph e'.toHomeomorph
    omega
  refine (forall_hasSign_iff hηt hah hae.2.2 (hvt _ e hah he) _).trans
    (.trans ?_ (forall_hasSign_iff hηt hbh hbe.2.2 (hb' ε hε) _).symm)
  rw [hwt a ⟨haV, hat⟩ b ⟨hbV, hbm⟩ ε hε, Units.smul_def, smul_eq_mul, Units.val_mul]
  exact (mul_right_injective₀ (Units.ne_zero _)).eq_iff.symm

/-- At a standard degeneration there is a map near `c` at each time. -/
private theorem exists_tendsto {n : Sym2 (S.curve c).carrier} {ι κ : Type} {D : Set ℂ}
    {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ} {g : ℝ → κ → ℂ → Fin 3 → ℂ}
    (h : IsStandardDegeneration B.toBraneFamily S.time S.curve S.moduli w γ t₀ c n D f D' g) :
    ∃ a : ℝ → S.Point, Tendsto a (𝓝 t₀) (𝓝 c) ∧ ∀ᶠ t in 𝓝 t₀, a t ∈ S.moduli (γ t) := by
  obtain ⟨a, _, O, _, T, _, _, _, _, _, ha₀, -, ha, -, -, -, hT, -, -, hall⟩ := h
  exact ⟨a, ha₀ ▸ ha, mem_of_superset (hT.1.mem_nhds hT.2.1) fun t ht =>
    ((hall t ht).1.symm.subset rfl).2⟩

/-- **The weights of holomorphic maps at a crossing.** At a hyperbolic or elliptic crossing of a
scheme of holomorphic maps, the embedded maps near `c` have the weights which the count of
holomorphic curves gives them iff the embedded maps with a band or a hole at the node have them. -/
theorem exists_weight_eq_iff [T2Space X] [SecondCountableTopology X]
    (h : IsHyperbolicCrossing B.toBraneFamily S.time S.curve S.moduli w γ t₀ c ∨
      IsEllipticCrossing B.toBraneFamily S.time S.curve S.moduli w γ t₀ c)
    (ho : o.Preserves B.orientation φ)
    (hi : ∀ᶠ t in 𝓝 t₀, ∀ x, B.map (S.time (γ t)) (φ x) = i x) (hJ : IsSmoothFamily J t₀)
    (hJσ : ∀ᶠ t in 𝓝 t₀, (σ (S.time (γ t))).IsTamed (J t))
    (hJB : B.IsCompatible (S.time (γ t₀)) (J t₀))
    (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J t) i Ω)
    (hflat : IsFlat J i (range (S.curve c).toFun) t₀)
    (hS : ∀ᶠ t in 𝓝 t₀, ∀ a ∈ S.moduli (γ t),
      (S.curve a).IsBare ∧ (S.curve a).IsHolomorphicOn (J t) univ)
    {hL : MapsTo (S.curve c).toFun ((𝓡∂ 2).boundary (S.curve c).carrier) (range i)}
    {hc : (S.curve c).IsBare} (hp : PassesNode J t₀ ((S.curve c).bareMap hL hc))
    (hs : ∃ ε, HasSign (J t₀) (S.curve c).toFun i 𝔰 ε) :
    ∃ n c₁, (S.curve c₁).IsomorphicWithNodes (S.curve c) {n} ∧ ∃ O ∈ 𝓝 c, ∃ O₁ ∈ 𝓝 c₁,
      ∀ᶠ t in 𝓝[≠] t₀, ∀ a ∈ O ∩ S.moduli (γ t), ∀ b ∈ O₁ ∩ S.moduli (γ t),
        (S.curve a).IsEmbedded → (S.curve b).IsEmbedded →
        ((∀ ε, HasSign (J t) (S.curve a).toFun i 𝔰 ε → w (γ t) a = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve a).carrier} / 2) * ε : ℤˣ)) ↔
        ∀ ε, HasSign (J t) (S.curve b).toFun i 𝔰 ε → w (γ t) b = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior (S.curve b).carrier} / 2) * ε : ℤˣ)) := by
  obtain ⟨ε₀, hε₀⟩ := hs
  have hτ : HasWeight (J t₀) i 𝔰 ((S.curve c).bareMap hL hc)
      (IsTotalCount.closedSign ((S.curve c).bareMap hL hc) * ε₀) := by
    rw [HasWeight, ← mul_assoc, Int.units_mul_self, one_mul]
    exact hε₀
  obtain ⟨hJ₀, -, -, hs⟩ := (hasSign_iff_hasSignFor _ i _ 𝔰 _).1 hτ
  have hrange : range (B.map (S.time (γ t₀))) = range i :=
    (φ.surjective.range_comp _).symm.trans (congrArg range (funext hi.self_of_nhds))
  have hcl : IsClosed (range i) := by
    rw [← hrange]
    convert B.isClosedEmbedding_map.isClosed_range.preimage
      (Continuous.prodMk_right (S.time (γ t₀))) using 1
    ext x
    simp
  have hη : ∀ᶠ t in 𝓝 t₀, ∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed (J t) ∧
      η.IsLagrangianEmbedding (𝓡 3) i := by
    filter_upwards [hi, hJσ] with t h1 h2
    refine ⟨_, h2, ?_⟩
    rw [← funext h1]
    exact isLagrangianEmbedding_comp φ _
  obtain rfl : (fun x => B.map (S.time (γ t₀)) (φ x)) = i := funext hi.self_of_nhds
  obtain ⟨v, hv, hp⟩ := hp
  have hu₀ := hv.isHolomorphic hs
  have hb (hu) := isBorderedCurve_of_isHolomorphic (isLagrangianEmbedding_comp φ _) hJ₀
    hJσ.self_of_nhds hu₀ hu
  obtain h | h := h
  · obtain ⟨hn, hu, -, p, q, hpq, -, -, huniq, -, hdeg⟩ := id h
    obtain ⟨hv', hB⟩ | ⟨hv', -⟩ := hp
    · obtain ⟨k, hk⟩ := hv'.exists_hasBandSign (o := o) (hb hu) hv
      refine exists_weight_eq_iff_of_isMotion S φ hi hJ hJσ hΩ hS hτ hu₀ hn hu
        (exists_tendsto S hdeg) hv
        (eventually_hasWeight_band hJ hη hΩ hu hτ hv hcl hflat hv' hk hB) fun hfam => ?_
      obtain ⟨p, hp, q, -, -, -, h⟩ := exists_weight_band h hfam φ ho hL hc hk
      exact ⟨s(p, q), .inr ⟨p, Sym2.mem_mk_left p q, hp⟩, h⟩
    · exact (hpq (hv'.1 ((huniq p q).2 (.inr rfl)))).elim
  · obtain ⟨⟨hn, hinj, hu⟩, p, hp', hpL, -, -, hdeg⟩ := id h
    obtain ⟨hv', -⟩ | ⟨hv', hB⟩ := hp
    · obtain ⟨-, x, -, y, -, hxy, huv, -⟩ := hv'
      exact (hxy (hinj ((huv x y).2 (.inr rfl)))).elim
    · obtain ⟨k, hk⟩ := hv'.exists_hasHoleSign (o := o) (hb hu)
      have hk' : HasHoleSign (J t₀) (fun x => B.map (S.time (γ t₀)) (φ x)) o t₀
          ((S.curve c).bareMap hL hc) v
          (BareCurves.closedSign p * (BareCurves.closedSign p * k)) := by
        rwa [← mul_assoc, Int.units_mul_self, one_mul]
      refine exists_weight_eq_iff_of_isMotion S φ hi hJ hJσ hΩ hS hτ hu₀ hn hu
        (exists_tendsto S hdeg) hv (eventually_hasWeight_hole hJ hη hΩ hu hτ hv hcl hflat hv' hp'
          (hrange.subset hpL.1) hk' hB) fun hfam =>
          ⟨s(p, p), .inl rfl, exists_weight_hole h hfam φ ho
            (hi.mono fun t ht => ?_) hJσ.self_of_nhds hJB (fun p _ => hu₀.2 p) hL hc hp' hpL.1 hk'⟩
      exact funext (φ.surjective.forall.2 ht)

end SkeinsOnBranes.NodeSigns
