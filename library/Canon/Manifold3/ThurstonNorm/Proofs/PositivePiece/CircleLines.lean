/-
Without discs in the fibre no line over a corner is a circle.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.CircleLift
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.InteriorCharts
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LevelSurface
import Canon.Lemmas.Topology.Grid.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InnermostRim
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# No circles over the corners

Let `f` turn forward everywhere and let no disc in the interior of the fibre of `f` over one have
its rim in the crossing with the fibre of `g` and its inside free of it. In the universal cover the
lifted fibre is a simply connected surface, so a circle component over a crossing would bound a
disc there that covers its rim once, and an innermost disc of its image would be such a disc.

## Main results

* `Circle.IsTransversePair.not_circle_line`
-/

noncomputable section

open scoped Topology Manifold ContDiff Real
open Set Filter Function Metric Canon

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- The interior of the fibre is a surface. -/
theorem IsTransversePair.hasPlaneCharts_interiorFibre (h : IsTransversePair f g) :
    HasPlaneCharts ↥({x : N | f x = 1} \ manifoldBoundary 3 N) := by
  set Y := {x : N | f x = 1} \ manifoldBoundary 3 N
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hid : IsLocalHomeomorph (id : N → N) := (Homeomorph.refl N).isLocalHomeomorph
  -- the interior of the fibre
  obtain ⟨hS, hSb⟩ := h.isManifold_fibre hid (isOpen_univ (X := N))
  set S := {x : N | x ∈ univ ∧ f (id x) = 1}
  let e : manifoldInterior 2 S ≃ₜ Y :=
    { toFun := fun x => ⟨x.1.1, x.1.2.2, fun hb => (hSb x.1).2 hb x.2⟩
      invFun := fun y => ⟨⟨y.1, trivial, y.2.1⟩, not_not.1 fun hn => y.2.2 ((hSb _).1 hn)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hasPlaneCharts_of_manifoldInterior_eq_univ (by
    rw [← image_manifoldInterior e, manifoldInterior_coe_eq_univ isOpen_manifoldInterior subset_rfl,
      image_univ, e.surjective.range_eq])

/-- A curve in the crossing, in the interior, that bounds a singular disc in the interior of the
fibre gives a disc there that is free of the crossing inside. -/
theorem IsTransversePair.exists_innermost_disc (h : IsTransversePair f g) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1))
    (hFY : MapsTo F (closedBall 0 1) ({x | f x = 1} \ manifoldBoundary 3 N))
    (hFi : InjOn F (sphere 0 1)) (hFC : MapsTo F (sphere 0 1) {x | f x = 1 ∧ g x = 1}) :
    ∃ G : ℂ → N, IsDiscMap G ∧
      MapsTo G (closedBall 0 1) ({x | f x = 1} \ manifoldBoundary 3 N) ∧
      G '' sphere 0 1 ⊆ {x | f x = 1 ∧ g x = 1} ∧
      Disjoint (G '' ball 0 1) {x | f x = 1 ∧ g x = 1} := by
  set C := {x : N | f x = 1 ∧ g x = 1}
  set Y := {x : N | f x = 1} \ manifoldBoundary 3 N
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hid : IsLocalHomeomorph (id : N → N) := (Homeomorph.refl N).isLocalHomeomorph
  have hY : HasPlaneCharts Y := h.hasPlaneCharts_interiorFibre
  -- the circles of the crossing in the interior
  obtain ⟨hC, hCb⟩ := h.isManifold_crossing hid
  set C₁ := {x : N | f (id x) = 1 ∧ g (id x) = 1}
  choose c hc using hC.exists_chart
  let _ : ChartedSpace (EuclideanHalfSpace 1) C₁ :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 1) :=
    (EuclideanHalfSpace.convex (n := 1)).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace C₁ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 1) C₁
  set A : Set C₁ := {y | Disjoint (connectedComponent y) (manifoldBoundary 1 C₁)}
  have hAo : IsOpen A := isOpen_iff_forall_mem_open.2 fun y hy =>
    ⟨connectedComponent y, fun z hz => show Disjoint _ _ by
      rw [← connectedComponent_eq hz]; exact hy, isOpen_connectedComponent, mem_connectedComponent⟩
  have hAc : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_forall_mem_open.2 fun y hy =>
    ⟨connectedComponent y, fun z hz hzA => hy (show Disjoint _ _ by
      rw [connectedComponent_eq hz]; exact hzA), isOpen_connectedComponent,
      mem_connectedComponent⟩
  set C₀ : Set N := Subtype.val '' A
  have hC₀c : IsCompact C₀ := by
    have : CompactSpace C₁ := isCompact_iff_compactSpace.1
      ((isClosed_eq f.continuous continuous_const).inter
        (isClosed_eq g.continuous continuous_const)).isCompact
    exact hAc.isCompact.image continuous_subtype_val
  have hAint : A ⊆ manifoldInterior 1 C₁ := fun y hy =>
    not_not.1 fun hn => disjoint_left.1 hy mem_connectedComponent hn
  have hC₀a : HasArcs C₀ := by
    refine hasArcs_of_manifoldInterior_eq_univ ?_
    let φ : A ≃ₜ C₀ := Topology.IsEmbedding.subtypeVal.homeomorphImage A
    rw [← image_manifoldInterior φ, manifoldInterior_coe_eq_univ hAo hAint, image_univ,
      φ.surjective.range_eq]
  have hC₀Y : C₀ ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2.1, fun hb => (hCb y).2 hb (hAint hy)⟩
  have hFC₀ : MapsTo F (sphere 0 1) C₀ := fun z hz => by
    refine ⟨⟨F z, hFC hz⟩, disjoint_left.2 fun w hw hwb => ?_, rfl⟩
    -- the rim is a whole component, as it is a circle
    let γ : Circle → C₁ := fun u => ⟨F u, hFC (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩
    have hγ : Continuous γ := (hF.comp_continuous continuous_subtype_val fun u =>
      sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).subtype_mk _
    have hγi : Injective γ := fun u u' he => Subtype.ext (hFi
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u')) (congrArg Subtype.val he))
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hopen : IsOpen (range γ) := isOpen_iff_mem_nhds.2 fun q ⟨u, hu⟩ => by
      set I := manifoldInterior 1 C₁
      have hIa : HasArcs I := hasArcs_of_manifoldInterior_eq_univ
        (manifoldInterior_coe_eq_univ isOpen_manifoldInterior subset_rfl)
      have hsub : ∀ u, γ u ∈ I := fun u => not_not.1 fun hn =>
        (hFY (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))).2
          ((hCb _).1 hn)
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      have h1 := hIa.isOpen_image (F := fun s : ℝ => (⟨γ (Circle.exp s), hsub _⟩ : I))
        (U := Ioo (t - 1) (t + 1)) isOpen_Ioo
        ((hγ.comp Circle.exp.continuous).subtype_mk _).continuousOn fun s hs s' hs' he => by
          have h2 := hγi (congrArg Subtype.val he)
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
          have hπ := Real.two_le_pi
          obtain rfl : m = 0 := by
            by_contra hm0
            have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
            have h3 : |s - s'| < 2 := abs_lt.2
              ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
            rw [hm, add_sub_cancel_left, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
            nlinarith
          simpa using hm
      refine mem_of_superset ((isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isOpenMap _
        h1).mem_nhds ⟨_, mem_image_of_mem _ (show t ∈ Ioo (t - 1) (t + 1) by simp), hu⟩) ?_
      rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
      exact mem_range_self _
    have hclo : IsClopen (range γ) := ⟨(isCompact_range hγ).isClosed, hopen⟩
    have hz : (⟨F z, hFC hz⟩ : C₁) ∈ range γ :=
      ⟨⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hclo.connectedComponent_subset hz hw
    exact (hFY (sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))).2
      ((hCb _).1 hwb)
  obtain ⟨G, hG, hGY, hGC, hGfree⟩ := exists_innermost_rim hY hC₀c hC₀a hC₀Y hF hFY hFi hFC₀
  refine ⟨G, hG, hGY, fun q hq => ?_, disjoint_left.2 fun q hq hqC => ?_⟩
  · obtain ⟨y, -, rfl⟩ := hGC hq
    exact y.2
  · -- a component that meets the boundary cannot enter the disc
    have hy : (⟨q, hqC⟩ : C₁) ∉ A := fun hy => disjoint_left.1 hGfree hq ⟨_, hy, rfl⟩
    obtain ⟨w, hw, hwb⟩ := not_disjoint_iff.1 hy
    set K := Subtype.val '' connectedComponent (⟨q, hqC⟩ : C₁)
    have hKd : Disjoint K (G '' sphere 0 1) := disjoint_left.2 fun p ⟨y, hy', hye⟩ hp => by
      obtain ⟨y', hy'A, hye'⟩ := hGC hp
      obtain rfl : y' = y := Subtype.ext (hye'.trans hye.symm)
      exact hy (show Disjoint _ _ by rw [connectedComponent_eq hy']; exact hy'A)
    by_cases hKY : K ⊆ Y
    · exact (hKY (mem_image_of_mem Subtype.val hw)).2 ((hCb w).1 hwb)
    · -- the part of the component in the surface is open and closed in it
      obtain ⟨O, hO, hOe⟩ := hG.exists_isOpen_inter_eq hY hGY
      have hKp : IsPreconnected K :=
        isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
      obtain ⟨p, hp, hpY⟩ := not_subset.1 hKY
      have hcl : ∀ y ∈ K ∩ G '' closedBall 0 1, y ∈ O := fun y ⟨hyK, z, hz, hzy⟩ => by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
        · exact (hOe.ge (hzy ▸ mem_image_of_mem G (mem_ball_zero_iff.2 h1))).2
        · exact absurd (hzy ▸ mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h1))
            (disjoint_left.1 hKd hyK)
      have hYo : IsOpen (manifoldInterior 3 N) := isOpen_manifoldInterior
      obtain ⟨y, hyK, ⟨hyO, hyi⟩, hyc⟩ := hKp (O ∩ manifoldInterior 3 N)
        (G '' closedBall 0 1)ᶜ (hO.inter hYo) hG.isCompact_image.isClosed.isOpen_compl
        (fun y hy => (em (y ∈ G '' closedBall 0 1)).imp (fun hc => ⟨hcl y ⟨hy, hc⟩, by
          obtain ⟨z, hz, rfl⟩ := hc
          exact not_not.1 (hGY hz).2⟩) id)
        ⟨q, ⟨⟨q, hqC⟩, mem_connectedComponent, rfl⟩, hcl q
          ⟨⟨⟨q, hqC⟩, mem_connectedComponent, rfl⟩, image_mono ball_subset_closedBall hq⟩, by
          obtain ⟨z, hz, rfl⟩ := hq
          exact not_not.1 (hGY (ball_subset_closedBall hz)).2⟩
        ⟨p, hp, fun ⟨z, hz, hzp⟩ => hpY (hzp ▸ hGY hz)⟩
      obtain ⟨w', hw', rfl⟩ := hyK
      exact hyc (image_mono ball_subset_closedBall (hOe.le ⟨⟨w'.2.1, not_not.2 hyi⟩, hyO⟩))

variable {v : (x : N) → TangentSpace (𝓡∂ 3) x}
  (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
  (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
  (hfv : ∀ x, 0 < angularSpeed (𝓡∂ 3) f x (v x))
  {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [T2Space X] [SecondCountableTopology X] {π' : X → N} (hπ : IsCoveringMap π') (τ : C(X, ℝ × ℝ))
  (hτf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
  (hτg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x))

include hv htan hfv hπ hτf hτg

/-- **No line over a corner is a circle**, if the lifted fibres are not compact and no disc in the
interior of the fibre with rim in the crossing is free of it inside. -/
theorem IsTransversePair.not_circle_line (h : IsTransversePair f g)
    (hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k})
    (hfree : ∀ G : ℂ → N, IsDiscMap G →
      MapsTo G (closedBall 0 1) ({x | f x = 1} \ manifoldBoundary 3 N) →
      G '' sphere 0 1 ⊆ {x | f x = 1 ∧ g x = 1} →
      ¬ Disjoint (G '' ball 0 1) {x | f x = 1 ∧ g x = 1})
    {z : ℤ × ℤ} {x : X} (hx : τ x = Topology.Grid.corner z) :
    ¬ Nonempty (connectedComponentIn (τ ⁻¹' {τ x}) x ≃ₜ Circle) := by
  rintro ⟨γ⟩
  set T := {y : X | f (π' y) = 1 ∧ g (π' y) = 1}
  set L := connectedComponentIn (τ ⁻¹' {τ x}) x
  have hTint : ∀ y ∈ T, (∃ k : ℤ, (τ y).1 = k) ∧ ∃ k : ℤ, (τ y).2 = k := fun y hy =>
    ⟨(eq_one_iff_exists_int (hτf y)).1 hy.1, (eq_one_iff_exists_int (hτg y)).1 hy.2⟩
  have hxT : x ∈ T := by
    constructor
    · exact (eq_one_iff_exists_int (hτf x)).2 ⟨z.1, congrArg Prod.fst hx⟩
    · exact (eq_one_iff_exists_int (hτg x)).2 ⟨z.2, congrArg Prod.snd hx⟩
  have hxmem : x ∈ τ ⁻¹' {τ x} := rfl
  have hsubT : τ ⁻¹' {τ x} ⊆ T := fun y hy => by
    replace hy : τ y = τ x := hy
    exact ⟨(eq_one_iff_exists_int (hτf y)).2 ⟨z.1, by rw [hy, hx]; rfl⟩,
      (eq_one_iff_exists_int (hτg y)).2 ⟨z.2, by rw [hy, hx]; rfl⟩⟩
  have hLT : L = connectedComponentIn T x := by
    refine (connectedComponentIn_mono x hsubT).antisymm ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxT) fun y hy => ?_
    have hcT : connectedComponentIn T x ⊆ T := connectedComponentIn_subset _ _
    exact Prod.ext
      (eq_of_int_values isPreconnected_connectedComponentIn (q := fun y => (τ y).1) (by fun_prop)
        (fun y hy => (hTint y (hcT hy)).1) hy (mem_connectedComponentIn hxT))
      (eq_of_int_values isPreconnected_connectedComponentIn (q := fun y => (τ y).2) (by fun_prop)
        (fun y hy => (hTint y (hcT hy)).2) hy (mem_connectedComponentIn hxT))
  -- the component is open in the crossing and misses the boundary
  obtain ⟨hT, hTb⟩ := h.isManifold_crossing hπ.isLocalHomeomorph
  change IsTopologicalManifoldWithBoundary 1 T at hT
  choose c hc using hT.exists_chart
  let _ : ChartedSpace (EuclideanHalfSpace 1) T :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 1) :=
    (EuclideanHalfSpace.convex (n := 1)).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace T :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 1) T
  set L₁ : Set T := connectedComponent ⟨x, hxT⟩
  have hL₁ : Subtype.val '' L₁ = L := by rw [hLT, connectedComponentIn_eq_image hxT]
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hxT⟩ : T)))
  have hOL : O ∩ T = L := by
    rw [← hL₁, inter_comm, ← Subtype.image_preimage_coe, hOe]
  have hLint : ∀ y ∈ L, π' y ∉ manifoldBoundary 3 N := by
    intro y hy hb
    obtain ⟨y₁, hy₁, rfl⟩ := hL₁.ge hy
    have hn : Nonempty L₁ := ⟨⟨y₁, hy₁⟩⟩
    let e : L₁ ≃ₜ L :=
      (Topology.IsEmbedding.subtypeVal.homeomorphImage L₁).trans (Homeomorph.setCongr hL₁)
    refine (hTb y₁).2 hb ((OpenPartialHomeomorph.mem_manifoldInterior_iff
      ((isOpen_connectedComponent (x := (⟨x, hxT⟩ : T))).isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph) (x := (⟨y₁, hy₁⟩ : L₁)) (by simp)).1 ?_)
    have := image_manifoldInterior (n := 1) (e.trans γ).symm
    rw [manifoldInterior_eq_univ_of_chartedSpace, image_univ,
      (e.trans γ).symm.surjective.range_eq] at this
    rw [← this]
    exact mem_univ _
  -- the lifted fibre
  let u : C(X, ℝ) := ⟨fun y => (τ y).1, by fun_prop⟩
  have hu : ∀ y, Circle.exp (2 * π * u y) = f (π' y) := hτf
  set k := z.1
  have hSC := (isSimplyConnected_liftedLevel h.contMDiff_left hv htan hfv hπ u hu (k : ℝ))
  obtain ⟨hP, hPb⟩ := h.isManifold_liftedLevel hπ.isLocalHomeomorph hu k
  set P : Set X := u ⁻¹' {(k : ℝ)}
  have : SimplyConnectedSpace P := hSC.simplyConnectedSpace
  have := hP.simplyConnectedSpace_manifoldInterior
  have hE : HasPlaneCharts (manifoldInterior 2 P) := hasPlaneCharts_of_manifoldInterior_eq_univ
    (manifoldInterior_coe_eq_univ isOpen_manifoldInterior subset_rfl)
  have hEnc : ¬ CompactSpace (manifoldInterior 2 P) := fun hc => by
    have hI := (isCompact_iff_compactSpace.2 hc).isClosed.closure_eq.symm.trans
      hP.dense_manifoldInterior.closure_eq
    refine hnc k ?_
    have hPc : IsCompact (univ : Set P) := hI ▸ isCompact_iff_compactSpace.2 hc
    have := hPc.image continuous_subtype_val
    rwa [image_univ, Subtype.range_coe] at this
  let p : manifoldInterior 2 P → N := fun y => π' y.1.1
  have hdeck : ∀ a b, p a = p b → ∃ e : manifoldInterior 2 P ≃ₜ manifoldInterior 2 P, e a = b ∧
      (∀ y, p (e y) = p y) ∧ ∀ y, e y = y → a = b := by
    intro a b hab
    obtain ⟨d, hd, hπd, hud, hfix⟩ :=
      exists_deck_level hu hπ hab (a.1.2.trans b.1.2.symm)
    let eP : P ≃ₜ P := d.subtype fun y => by
      show u y = k ↔ u (d y) = k
      rw [hud]
    refine ⟨eP.subtype fun y => OpenPartialHomeomorph.mem_manifoldInterior_iff
      eP.toOpenPartialHomeomorph (mem_univ y), Subtype.ext (Subtype.ext hd),
      fun y => hπd _, fun y hy => Subtype.ext (Subtype.ext ?_)⟩
    exact hfix y.1.1 (congrArg (fun w : manifoldInterior 2 P => w.1.1) hy)
  set L₂ : Set (manifoldInterior 2 P) := (fun y => y.1.1) ⁻¹' L
  have hLP : ∀ y ∈ L, y ∈ P := fun y hy =>
    (by
      have : τ y = τ x := connectedComponentIn_subset (τ ⁻¹' {τ x}) x hy
      show (τ y).1 = _
      rw [this, hx]
      rfl)
  have hLI : ∀ y (hy : y ∈ L), (⟨y, hLP y hy⟩ : P) ∈ manifoldInterior 2 P := fun y hy =>
    not_not.1 fun hn => hLint y hy ((hPb _).1 hn)
  let eL : L₂ ≃ₜ L :=
    { toFun := fun y => ⟨y.1.1.1, y.2⟩
      invFun := fun y => ⟨⟨⟨y.1, hLP y.1 y.2⟩, hLI y.1 y.2⟩, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨D, hD, hDL, hDi⟩ := exists_isDiscMap_injOn_of_circle hE hEnc hdeck
    (K := {y | f y = 1 ∧ g y = 1}) (L := L₂)
    (fun y hy => hsubT (connectedComponentIn_subset _ _ hy))
    (O := (fun y : manifoldInterior 2 P => y.1.1) ⁻¹' O) (hO.preimage (by fun_prop))
    (by
      ext y
      exact Iff.of_eq (congrArg (y.1.1 ∈ ·) hOL))
    ⟨eL.trans γ⟩
  obtain ⟨G, hG, hGY, hGC, hGfree⟩ := h.exists_innermost_disc (F := p ∘ D)
    (Continuous.comp_continuousOn
      (hπ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) hD.continuousOn)
    (fun w _ => ⟨(eq_one_iff_exists_int (hu _)).2 ⟨k, (D w).1.2⟩,
      fun hb => (hPb _).2 hb (D w).2⟩) hDi
    (fun w hw => hsubT (connectedComponentIn_subset _ _ (hDL.le (mem_image_of_mem D hw))))
  exact hfree G hG hGY hGC hGfree

end Circle
