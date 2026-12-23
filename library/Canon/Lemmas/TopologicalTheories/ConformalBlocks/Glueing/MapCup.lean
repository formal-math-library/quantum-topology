/-
The cup pairing of classes pulled back from the space in which two points of a surface are one.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Periods
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# The cup pairing along the collapse

Two classes of the space in which the two points of a glueing are one pull back to the surface
and to the glued surface, and the two pairs have one cup product: the images of the fundamental
cycles differ by a boundary and a chain near the double point, and a class has a cocycle which
vanishes there, since a neighbourhood of the double point shrinks to it.

## Main results

* `FarTopology.ConformalBlocks.exists_mk_eq_vanishing_of_cone`: cocycles vanishing on a set
  which shrinks to a point.
* `FarTopology.ConformalBlocks.exists_pinch_cone`: neighbourhoods of the double point shrink.
* `FarTopology.ConformalBlocks.apply_map_eq_apply_map_pinch`: the cup pairings agree.
* `FarTopology.ConformalBlocks.cupForm_map_collapse`: they agree for glueing data.
-/

open AlgebraicTopology BordismB Set Filter Function TopologicalSpace SingularSimplex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **A class has a cocycle which vanishes on a set that shrinks to a point.** -/
theorem exists_mk_eq_vanishing_of_cone {Y : Type} [TopologicalSpace Y] {N : Set Y} {P : Y}
    (K : C(I × N, Y)) (h0 : ∀ x, K (0, x) = P) (h1 : ∀ x : N, K (1, x) = x)
    (a : singularCohomologyB ℤ Y ℤ 1) :
    ∃ α : singularCocyclesB ℤ Y ℤ 1, Submodule.Quotient.mk α = a ∧
      ∀ c ∈ singularChainsIn Y N 1,
        Finsupp.linearCombination ℤ (α : singularCochain Y ℤ 1) c = 0 := by
  classical
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hφ := singularCocyclesB_mem_oneCocycles φ
  let ray₀ : ∀ x : N, Path P (x : Y) := fun x =>
    { toFun := fun t => K (t, x)
      continuous_toFun := K.continuous.comp (Continuous.prodMk_left x)
      source' := h0 x
      target' := h1 x }
  let g : Y → ℤ := fun x =>
    if h : x ∈ N then (φ : singularCochain Y ℤ 1) (ofPath (ray₀ ⟨x, h⟩)) else 0
  let δg : singularCochain Y ℤ 1 := fun e =>
    g (toMap ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 e) default) -
      g (toMap ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 e) default)
  have hδg : δg ∈ singularCoboundariesB ℤ Y ℤ 1 :=
    (singularCoboundaries_one_eq ℤ Y ℤ).ge
      ((SingularCochain.mem_oneCoboundariesSubmodule ℤ).2
        ⟨fun v => g (toMap v default), fun _ => rfl⟩)
  have hmem : (φ : singularCochain Y ℤ 1) - δg ∈ singularCocyclesB ℤ Y ℤ 1 :=
    Submodule.sub_mem _ φ.2 ((singularCoboundaries_le_singularCocycles 1) hδg)
  refine ⟨⟨_, hmem⟩, (Submodule.Quotient.eq _).2 ?_, fun c hc => ?_⟩
  · show ((φ : singularCochain Y ℤ 1) - δg) - φ ∈ singularCoboundariesB ℤ Y ℤ 1
    rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _ hδg
  · rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨u, v, γ, rfl⟩ : ∃ (u v : Y) (γ : Path u v), ofPath γ = e :=
      ⟨_, _, edgePath e, ofPath_edgePath e⟩
    have hγ : ∀ t, γ t ∈ N := fun t => by
      have ht := (mem_singularChainsIn_iff c).1 hc _ he
        ⟨![1 - (t : ℝ), t], fun i => by
          fin_cases i
          · simpa using t.2.2
          · simpa using t.2.1, by simp [Fin.sum_univ_two]⟩
      rw [toMap_ofPath] at ht
      convert ht using 2
      exact Subtype.ext rfl
    have hu : u ∈ N := γ.source ▸ hγ 0
    have hv : v ∈ N := γ.target ▸ hγ 1
    have hval := SingularCochain.map_ofPath_eq_sub_of_cone hφ K h0 h1 γ hγ (ray₀ ⟨u, hu⟩)
      (ray₀ ⟨v, hv⟩) (fun t => congrArg (fun x => K (t, x)) (Subtype.ext γ.source.symm))
      fun t => congrArg (fun x => K (t, x)) (Subtype.ext γ.target.symm)
    have hd : δg (ofPath γ) = g v - g u := by
      simp only [δg, δ_zero_ofPath, δ_one_ofPath]
      simp [vertexAt]
    show c (ofPath γ) • ((φ : singularCochain Y ℤ 1) (ofPath γ) - δg (ofPath γ)) = 0
    rw [hd, hval, show g v = (φ : singularCochain Y ℤ 1) (ofPath (ray₀ ⟨v, hv⟩)) from dif_pos hv,
      show g u = (φ : singularCochain Y ℤ 1) (ofPath (ray₀ ⟨u, hu⟩)) from dif_pos hu]
    simp

/-- An open set about a point of a manifold on a normed space contains an open set about it
which shrinks to the point. -/
theorem exists_shrinking {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (D : Set X) (H : I × X → X), IsOpen D ∧ x ∈ D ∧ D ⊆ U ∧
      ContinuousOn H (univ ×ˢ D) ∧ (∀ t, H (t, x) = x) ∧
        (∀ z ∈ D, H (0, z) = x) ∧ ∀ z ∈ D, H (1, z) = z := by
  set e := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source E x
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (e.symm.isOpen_inter_preimage hU) (e x)
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hx⟩
  let seg : I × X → E := fun p => e x + (p.1 : ℝ) • (e p.2 - e x)
  have hmem : ∀ p ∈ (univ : Set I) ×ˢ (e.source ∩ e ⁻¹' Metric.ball (e x) r),
      seg p ∈ Metric.ball (e x) r := by
    rintro ⟨t, z⟩ ⟨-, -, hz⟩
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) hz
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, fun p => e.symm (seg p),
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hxe, Metric.mem_ball_self hr⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hzr⟩
    have h := (hrs hzr).2
    rwa [mem_preimage, e.left_inv hz] at h
  · refine e.continuousOn_symm.comp ?_ fun p hp => (hrs (hmem p hp)).1
    exact continuousOn_const.add
      ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
        ((e.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
          continuousOn_const))
  · intro t
    simp [seg, e.left_inv hxe]
  · intro z _
    simp [seg, e.left_inv hxe]
  · intro z hz
    simp [seg, e.left_inv hz.1]

/-- **A neighbourhood of the double point shrinks to it.** -/
theorem exists_pinch_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] {a b : X} (hab : a ≠ b) :
    ∃ (W : Set X) (K : C(I × (pinchMap a b '' W), Pinch a b)), IsOpen W ∧ a ∈ W ∧ b ∈ W ∧
      (∀ z, K (0, z) = pinchMap a b a) ∧ ∀ z : pinchMap a b '' W, K (1, z) = z := by
  classical
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hab
  obtain ⟨D, H, hDo, haD, hDU, hH, hHa, hH0, hH1⟩ := exists_shrinking (E := E) hUo haU
  obtain ⟨D', H', hD'o, hbD', hD'V, hH', hH'b, hH'0, hH'1⟩ := exists_shrinking (E := E) hVo hbV
  have hDD : Disjoint D D' := hUV.mono hDU hD'V
  set n := pinchMap a b
  set W := D ∪ D'
  have hN : IsOpen (n '' W) :=
    isOpen_image_pinchMap (hDo.union hD'o) (iff_of_true (Or.inl haD) (Or.inr hbD'))
  have hsat : ∀ x, n x ∈ n '' W → x ∈ W := by
    rintro x ⟨y, hy, he⟩
    rcases (pinchMap_eq_iff _ _ y x).1 he with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hy, Or.inr hbD', Or.inl haD]
  let F : I × X → Pinch a b := fun p => if p.2 ∈ D then n (H p) else n (H' p)
  have hF : ∀ (t : I) (x y : X), n x = n y → F (t, x) = F (t, y) := by
    intro t x y h
    have key : F (t, a) = F (t, b) := by
      simp only [F, if_pos haD, if_neg (disjoint_right.1 hDD hbD'), hHa, hH'b]
      exact pinchMap_left_eq_right a b
    rcases (pinchMap_eq_iff _ _ x y).1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, key, key.symm]
  have hout : ∀ z : Pinch a b, n z.out = z := fun z => Quotient.out_eq z
  have hcont : Continuous fun p : I × (n ⁻¹' (n '' W)) => F (p.1, p.2.1) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hincl : Continuous fun p : I × (n ⁻¹' (n '' W)) => (p.1, p.2.1) := by fun_prop
    rcases hsat p.2.1 p.2.2 with hp | hp
    · have h : ContinuousOn F (univ ×ˢ D) :=
        (n.continuous.comp_continuousOn hH).congr fun x hx => if_pos hx.2
      exact (h.continuousAt ((isOpen_univ.prod hDo).mem_nhds ⟨trivial, hp⟩)).comp
        (f := fun p : I × (n ⁻¹' (n '' W)) => (p.1, p.2.1)) hincl.continuousAt
    · have h : ContinuousOn F (univ ×ˢ D') :=
        (n.continuous.comp_continuousOn hH').congr fun x hx =>
          if_neg (disjoint_right.1 hDD hx.2)
      exact (h.continuousAt ((isOpen_univ.prod hD'o).mem_nhds ⟨trivial, hp⟩)).comp
        (f := fun p : I × (n ⁻¹' (n '' W)) => (p.1, p.2.1)) hincl.continuousAt
  let K : C(I × (n '' W), Pinch a b) := ⟨fun p => F (p.1, (p.2 : Pinch a b).out), by
    refine ((isQuotientMap_quotient_mk'.restrictPreimage_isOpen
      hN).continuous_lift_prod_right ?_)
    exact hcont.congr fun p => hF p.1 _ _ (hout _).symm⟩
  refine ⟨W, K, hDo.union hD'o, Or.inl haD, Or.inr hbD', ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    show F (0, (n x).out) = n a
    rw [hF 0 _ _ (hout (n x))]
    rcases hx with hx | hx
    · simp only [F, if_pos hx, hH0 x hx]
    · simp only [F, if_neg (disjoint_right.1 hDD hx), hH'0 x hx]
      exact (pinchMap_left_eq_right a b).symm
  · rintro ⟨_, x, hx, rfl⟩
    show F (1, (n x).out) = n x
    rw [hF 1 _ _ (hout (n x))]
    rcases hx with hx | hx
    · simp only [F, if_pos hx, hH1 x hx]
    · simp only [F, if_neg (disjoint_right.1 hDD hx), hH'1 x hx]

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The value of the cup pairing on two classes pulled back along a map is that of the cup
product on the image of a fundamental cycle. -/
theorem apply_map_map {T : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ T.carrier ℤ 1)}
    (hβ : T.IsCupPairing (p := 1) (q := 1) ℤ β) {Y : Type} [TopologicalSpace Y]
    (f : C(T.carrier, Y)) {μ : singularChain T.carrier 2}
    (hμ : Manifold.IsFundamentalCycle T.orientation μ) (α η : singularCocyclesB ℤ Y ℤ 1) :
    β (singularCohomologyB.map ℤ ℤ 1 f (Submodule.Quotient.mk α))
        (singularCohomologyB.map ℤ ℤ 1 f (Submodule.Quotient.mk η)) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α.1 η.1)
        (singularChainPush 2 f μ) := by
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk]
  refine (hβ.apply_mk_mk hμ _ _).trans ?_
  rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
    ← singularCochainMap_cochainCup]
  rfl

/-- **The cup pairing and a pinched collapse.**  A map of closed oriented surfaces which is, on an
open set, one to one onto the complement of two points and preserves orientation, and is one of
the points elsewhere, carries the cup pairing of classes of the pinched surface along. -/
theorem apply_map_eq_apply_map_pinch {A M : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ A.carrier ℤ 1)}
    (hβ : A.IsCupPairing (p := 1) (q := 1) ℤ β)
    {β' : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 1)}
    (hβ' : M.IsCupPairing (p := 1) (q := 1) ℤ β') {p q : A.carrier} (hpq : p ≠ q)
    (f : M.carrier → A.carrier) (O : Opens M.carrier)
    (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f O)
    (ho : ∀ y ∈ O, M.orientation.PreservesAt A.orientation f y)
    (hbij : BijOn f O {p, q}ᶜ) (hout : ∀ y ∉ O, f y = p)
    (hk : Continuous fun y => pinchMap p q (f y))
    (a b : singularCohomologyB ℤ (Pinch p q) ℤ 1) :
    β' (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩ a) (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩ b) =
      β (singularCohomologyB.map ℤ ℤ 1 (pinchMap p q) a)
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap p q) b) := by
  set n := pinchMap p q
  obtain ⟨W, K, hWo, hpW, hqW, hK0, hK1⟩ : ∃ (W : Set A.carrier)
      (K : C(I × (n '' W), Pinch p q)), IsOpen W ∧ p ∈ W ∧ q ∈ W ∧
        (∀ z, K (0, z) = n p) ∧ ∀ z : n '' W, K (1, z) = z :=
    exists_pinch_cone (E := EuclideanSpace ℝ (Fin 2)) hpq
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨η, rfl, hη⟩ := exists_mk_eq_vanishing_of_cone K hK0 hK1 b
  obtain ⟨μ⟩ := FundamentalCycle.nonempty A
  obtain ⟨μ'⟩ := FundamentalCycle.nonempty M
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_push_sub n ⟨_, hk⟩ f O hf ho (fun _ _ => rfl)
    (isOpen_image_pinchMap hWo (iff_of_true hpW hqW))
    (fun z hz => by
      show n (f z) ∈ n '' W
      rw [hout z hz]
      exact mem_image_of_mem n hpW)
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn (show x ∈ ({p, q} : Set A.carrier)ᶜ from fun hm => by
        rcases hm with rfl | hm
        · exact hx (mem_image_of_mem n hpW)
        · exact hx (mem_image_of_mem n (mem_singleton_iff.1 hm ▸ hqW)))
      exact ⟨z, ⟨hz, rfl⟩, fun z' hz' => hbij.injOn hz'.1 hz hz'.2⟩)
    μ.isFundamentalCycle μ'.isFundamentalCycle
  rw [apply_map_map hβ' _ μ'.isFundamentalCycle, apply_map_map hβ _ μ.isFundamentalCycle,
    ← sub_eq_zero, ← map_sub]
  have hsub : singularChainPush 2 ⟨_, hk⟩ μ'.chain - singularChainPush 2 n μ.chain =
      singularChainBoundary _ 3 w + u := by
    rw [hw]
    abel
  have hzero : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α.1 η.1) u = 0 := by
    rw [show (LinearMap.mul ℤ ℤ : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) = (LinearMap.lsmul ℤ ℤ).flip from
      LinearMap.ext₂ fun x y => mul_comm x y]
    exact linearCombination_cochainCup_eq_zero_of_mem_singularChainsIn _ hη _ u hu
  rw [hsub, map_add, hzero, add_zero, ← linearCombination_singularCoboundary_eq (R := ℤ),
    mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ) α.2 η.2),
    Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- **The cup pairing is carried along the collapse.** -/
theorem cupForm_map_collapse (G : S.Glueing p q g S')
    (a b : singularCohomologyB ℤ (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1) :
    S'.cupForm
        (singularCohomologyB.map ℤ ℤ 1
          (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
            C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) a)
        (singularCohomologyB.map ℤ ℤ 1
          (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
            C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b) =
      S.cupForm (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) a)
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b) := by
  exact apply_map_eq_apply_map_pinch S.isCupPairing_cupForm S'.isCupPairing_cupForm
    (fun h => G.isGlueingMap.1 (Subtype.ext h)) G.collapse
    ⟨(range G.seam)ᶜ, G.isClosed_range_seam.isOpen_compl⟩ G.contMDiffOn_collapse
    (fun z hz => G.preservesAt_collapse z hz) G.bijOn_collapse
    (fun z hz => (G.mem_range_seam_iff z).1 (not_not.1 hz)) G.continuous_pinch a b

end FarTopology.ConformalBlocks

end
