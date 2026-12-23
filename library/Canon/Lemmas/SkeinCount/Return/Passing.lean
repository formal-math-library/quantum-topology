/-
The linking number does not change when the boundary of a curve passes the returning chain.
-/
import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.SkeinCount.Return.BoundaryValue
import Canon.Lemmas.SkeinCount.Return.Linking

/-!
# The boundary of a curve passes the returning chain

When the boundary of a curve passes the curve in which the chain comes back to the Lagrangian, a hit
of the curve with the chain appears or disappears, and the linking form of the boundary changes by
its sign.  Together the two are constant.

## Main results

* `SkeinsOnBranes.NodalMap.PassesAt.exists_total`: for maps near the curve.
* `SkeinsOnBranes.HasCurveTopology.exists_eventually_hitSum_add_degree`: for the curves near it.
-/

open Set Filter Function Manifold Module Skein AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

/-- The map itself is close to itself in the first derivatives. -/
theorem pure_le_c1Filter {F H Y F' H' Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I 1 Y] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F' H'} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J 1 Z]
    (u : Y → Z) (R : Set Y) : pure u ≤ c1Filter I J u R :=
  le_iInf₂ fun _ hp => le_principal_iff.2 (mem_pure.2 hp.2.2.2)

section Loops

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ} {γ : Fin n → ℝ → S}

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- Boundary loops with another starting point. -/
theorem IsBoundaryLoops.shift (hγ : IsBoundaryLoops γ) (c : ℝ) :
    IsBoundaryLoops fun k θ => γ k (θ + c) := by
  refine ⟨fun k => ⟨(hγ.1 k).1.comp (contDiff_id.add contDiff_const).contMDiff, fun θ =>
    ⟨?_, ((hγ.1 k).2 _).2.1, ?_⟩⟩, fun p hp => ?_⟩
  · show γ k (θ + 1 + c) = γ k (θ + c)
    rw [add_right_comm]
    exact ((hγ.1 k).2 _).1
  · have := ((hγ.1 k).2 (θ + c)).2.2
    unfold BorderedRiemannSurface.boundarySpeed at this ⊢
    rw [derivWithin_univ] at this ⊢
    rwa [deriv_comp_add_const (f := fun x => (chartAt (EuclideanHalfSpace 2) (γ k (θ + c))
      (γ k x)).val 1)]
  · obtain ⟨⟨k, θ⟩, ⟨-, hkθ⟩, -⟩ := hγ.2 p hp
    have hfr : γ k (Int.fract (θ - c) + c) = p := by
      have hper : Periodic (γ k) 1 := fun θ => ((hγ.1 k).2 θ).1
      have := hper.sub_int_mul_eq (x := θ) ⌊θ - c⌋
      rw [mul_one] at this
      rw [← hkθ, ← this, Int.fract]
      congr 1
      ring
    refine ⟨(k, Int.fract (θ - c)), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hfr⟩, ?_⟩
    rintro ⟨j, t⟩ ⟨ht, hjt⟩
    obtain ⟨rfl, m, hm⟩ := hγ.eq_iff (show γ j (t + c) = γ k (Int.fract (θ - c) + c) from
      hjt.trans hfr.symm)
    have h1 : t = Int.fract (θ - c) + m := by linarith
    have h2 : Int.fract t = t := Int.fract_eq_self.2 ht
    refine Prod.ext rfl (show t = Int.fract (θ - c) from ?_)
    rw [← h2, h1, Int.fract_add_intCast, Int.fract_fract]

end Loops

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- A closed curve in a Lagrangian has a lift to the cover of the solid torus. -/
theorem BraneFamily.exists_lift [T2Space X] {s : ℝ} {f : ℝ → X} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f)
    (hp : Periodic f 1) (hr : ∀ θ, f θ ∈ range (B.map s)) :
    ∃ a : ℝ → ℝ × ℂ, ContDiff ℝ ∞ a ∧ (∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck) ∧
      ∀ θ, B.map s (SolidTorus.cover (a θ)) = f θ := by
  choose c hc using hr
  have he : B.map s ∘ c = f := funext hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c := by
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hf)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hf.continuous)
  obtain ⟨g, hg, hgc⟩ := SolidTorus.exists_lift (hcs.comp contDiff_fst.contMDiff)
  have hgc' : ∀ θ, SolidTorus.cover (g (θ, 0)) = c θ := fun θ => hgc (θ, 0)
  refine ⟨fun θ => g (θ, 0), hg.comp (contDiff_id.prodMk contDiff_const), fun θ => ?_, fun θ =>
    (congrArg (B.map s) (hgc' θ)).trans (hc θ)⟩
  refine (SolidTorus.isLatticeCover_cover.2.2.2 _ _).1 ((hgc' _).trans (Eq.trans ?_ (hgc' θ).symm))
  exact (B.isLagrangian s).1.isEmbedding.injective ((hc _).trans ((hp θ).trans (hc θ).symm))

namespace NodalMap

variable {u : NodalMap E X}

/-- The maps near `u` at times near `s₀`, with their boundaries on the Lagrangians and lifts of
these near the given ones. -/
def nearby (u : NodalMap E X) (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (s₀ : ℝ) {n : ℕ}
    (γ : Fin n → ℝ → u.carrier) (a₀ : Fin n → ℝ → ℝ × ℂ) :
    Filter ((ℝ × (u.carrier → X)) × (Fin n → ℝ → ℝ × ℂ)) :=
  ((𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun univ) ×ˢ Filter.pi fun k => nearLifts (a₀ k)) ⊓
    𝓟 {x | (∀ p, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) x.1.2 p) ∧
      MapsTo x.1.2 ((𝓡∂ 2).boundary u.carrier) (range (B.map x.1.1)) ∧
      ∀ k θ, B.map x.1.1 (SolidTorus.cover (x.2 k θ)) = x.1.2 (γ k θ)}

namespace PassesAt

variable {s₀ : ℝ} {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {p₀ : u.carrier} {w₀ : B.Chain} (H : u.PassesAt B s₀ J p₀ w₀)
  {n : ℕ} {γ : Fin n → ℝ → u.carrier} {k₀ : Fin n} {θ₀ : ℝ} {a₀ : Fin n → ℝ → ℝ × ℂ}
include H

/-- **The total is constant** for the maps near the curve. -/
theorem exists_total [T2Space X] (hdim : finrank ℝ E = 6) (κ : B.LinkingForm)
    (hγ : IsBoundaryLoops γ) (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) (hγ₀ : γ k₀ θ₀ = p₀)
    (ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k)) (hper : ∀ k θ, a₀ k (θ + 1) - a₀ k θ ∈ SolidTorus.deck)
    (hcore : ∀ k θ, B.map s₀ (SolidTorus.cover (a₀ k θ)) = u.toFun (γ k θ)) :
    ∃ K : ℤ, ∀ᶠ x in u.nearby B s₀ γ a₀, ∀ c : Fin n → C(Circle, B.offReturn),
      (∀ k θ, (c k (Circle.exp (2 * Real.pi * θ)) : X × ℝ) = B.trackPoint (x.1.1, x.2 k θ)) →
        u.hitSum B x.1.2 x.1.1 + (∑ k, κ.toFun (BraneFamily.loopClass (c k))).degree = K := by
  set L := u.nearby B s₀ γ a₀ with hL
  have hbd : ∀ k θ, γ k θ ∈ (𝓡∂ 2).boundary u.carrier := fun k θ => ((hγ.1 k).2 θ).2.1
  have hs : Tendsto (fun x : (ℝ × (u.carrier → X)) × (Fin n → ℝ → ℝ × ℂ) => x.1.1) L (𝓝 s₀) :=
    (tendsto_fst.comp tendsto_fst).mono_left inf_le_left
  have ha : ∀ k, Tendsto (fun x : (ℝ × (u.carrier → X)) × (Fin n → ℝ → ℝ × ℂ) => x.2 k) L
      (nearLifts (a₀ k)) := fun k =>
    ((tendsto_eval_pi _ k).comp tendsto_snd).mono_left inf_le_left
  have hgood := eventually_inf_principal.2 (Eventually.of_forall fun x hx => hx) |>.filter_mono
    (le_refl L)
  have hsnd : Tendsto (fun x : (ℝ × (u.carrier → X)) × (Fin n → ℝ → ℝ × ℂ) => x.1.2) L
      (c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun univ ⊓
        𝓟 {f | ∀ p ∈ univ, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f p}) :=
    tendsto_inf.2 ⟨(tendsto_snd.comp tendsto_fst).mono_left inf_le_left,
      tendsto_principal.2 (hgood.mono fun x hx p _ => hx.1 p)⟩
  have hh : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) L (fun x => x.1.2) u.toFun q := fun q =>
    (tendstoC1At_c1Filter (u.contMDiff_toFun.of_le (by simp))
      (by rw [interior_univ]; trivial)).comp_tendsto hsnd
  have hmatch : ∀ (v : ℝ × ℂ), ∀ᶠ q : ((ℝ × (u.carrier → X)) × (Fin n → ℝ → ℝ × ℂ)) × ℝ in
      L ×ˢ 𝓝 θ₀, B.sweep q.1.1.1 (q.1.2 k₀) v (q.2 * Complex.I) = q.1.1.2 (γ k₀ q.2) := fun v =>
    (hgood.prod_inl (𝓝 θ₀)).mono fun q hq => (congrArg (fun y => B.map q.1.1.1
      (SolidTorus.cover y)) (strip_ofReal_mul_I _ _ _)).trans (hq.2.2 k₀ q.2)
  have hself : pure ((s₀, u.toFun), a₀) ≤ L := by
    refine le_inf ?_ (le_principal_iff.2 (mem_pure.2
      ⟨u.contMDiff_toFun.mdifferentiable (by simp), H.mapsTo, hcore⟩))
    rw [← prod_pure_pure, ← prod_pure_pure]
    exact Filter.prod_mono (Filter.prod_mono (pure_le_nhds s₀) (pure_le_c1Filter _ _))
      (le_pi.2 fun k => (Filter.map_pure _ _).trans_le (pure_le_nearLifts (ha₀ k)))
  obtain ⟨v, k, hk⟩ := H.exists_direction (hγ.1 k₀).1 hγ₀ (ha₀ k₀) (hcore k₀)
  set r := BorderedRiemannSurface.boundarySpeed (γ k₀) univ θ₀ with hr
  have hr0 : 0 < r := ((hγ.1 k₀).2 θ₀).2.2
  have hP₀ : B.sweep s₀ (a₀ k₀) v (θ₀ * Complex.I) = u.toFun (γ k₀ θ₀) :=
    (congrArg (fun y => B.map s₀ (SolidTorus.cover y)) (strip_ofReal_mul_I _ _ _)).trans
      (hcore k₀ θ₀)
  have hbij := H.bijective hdim H.hit H.notMem_range
  have hhit := H.hit
  rw [← hγ₀] at hbij hhit
  obtain ⟨N₁, hN₁, N₂, hN₂, hbend⟩ := exists_eventually_bent_hit (hh (γ k₀ θ₀))
    (B.tendstoC1At_chainMap hs w₀) (B.tendstoC1At_sweep hs (ha₀ k₀) (ha k₀) v (θ₀ * Complex.I))
    (isInteriorPoint_chain H.notMem_range) (hγ.1 k₀).1 (hbd k₀) hr0
    (SkeinCount.mfderiv_eq_boundarySpeed_smul ((hγ.1 k₀).1.mdifferentiableAt (by simp)) (hbd k₀ θ₀))
    (hmatch v) hhit.symm hP₀ hbij hk
  obtain ⟨hbase, hno⟩ : (∀ y ∈ N₂, 0 ≤ y.1.re → B.sweep s₀ (a₀ k₀) v y.1 = B.chainMap s₀ y.2 →
      y = (θ₀ * Complex.I, w₀)) ∧ ∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior u.carrier →
        u.toFun y.1 ≠ B.chainMap s₀ y.2 := by
    have h0 : (0 : ℝ) ≤ (θ₀ * Complex.I : ℂ).re := by simp
    rcases mem_pure.1 (hself (hbend univ univ_mem univ univ_mem)) with
      ⟨x, -, -, -, -, h⟩ | ⟨x, -, -, -, h1, h2⟩
    · exact absurd (hP₀.trans hhit) (h _ (mem_of_mem_nhds hN₂) h0)
    · exact ⟨fun y hy hyr hyh => (h1 y hy hyr hyh).trans
        (h1 _ (mem_of_mem_nhds hN₂) h0 (hP₀.trans hhit)).symm, h2⟩
  obtain ⟨hbij', hsign⟩ := intersectionSign_bent hr0 hhit hP₀ hbij hk (u.orientation_eq _)
    B.chainOrientation B.ambientOrientation
  rw [hγ₀] at hN₁ hsign
  obtain ⟨K₁, M₁, hM₁, hMN, hK₁⟩ := H.exists_hitSum hdim hs hh (hgood.mono fun x hx => hx.2.1)
    hN₁ hno
  obtain ⟨K₂, M₂, hM₂, hK₂⟩ := H.exists_linkingSum κ hγ hθ₀ hγ₀ ha₀ hper hcore hN₂ hbase hbij' hs ha
  refine ⟨K₁ + K₂ + B.chainWeight w₀ * intersectionSign u.orientation B.chainOrientation
    B.ambientOrientation u.toFun (B.chainMap s₀) p₀ w₀, ?_⟩
  rw [← hγ₀] at hM₁
  filter_upwards [hbend M₁ hM₁ M₂ hM₂, hK₁, hK₂] with x hx h1 h2 c hc
  rcases hx with ⟨y, hy, hyi, hyh, hyu, hnone⟩ | ⟨y, hy, hyr, hyh, hyu, hnone⟩
  · rw [h1.2 y hy hyi hyh fun z hz => hyu z (hMN hz), (h2 c hc).1 hnone]
    ring
  · rw [h1.1 fun z hz => hnone z (hMN hz), (h2 c hc).2 y hy hyr hyh hyu, hsign]
    ring

end PassesAt

/-- A reparametrisation keeps the number of hits. -/
theorem hitSum_comp {u v : NodalMap E X} {ψ : u.carrier → v.carrier}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hb : Bijective ψ)
    (hp : ∀ p, u.orientation.PreservesAt v.orientation ψ p ∧
      (p ∈ (𝓡∂ 2).boundary u.carrier ↔ ψ p ∈ (𝓡∂ 2).boundary v.carrier)) (s : ℝ) :
    v.hitSum B v.toFun s = u.hitSum B (v.toFun ∘ ψ) s := by
  classical
  refine (finsum_eq_of_bijective (Prod.map ψ id) (hb.prodMap bijective_id) fun x => ?_).symm
  have hint : x.1 ∈ (𝓡∂ 2).interior u.carrier ↔ ψ x.1 ∈ (𝓡∂ 2).interior v.carrier :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) x.1).trans
      ((not_congr (hp x.1).2).trans
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) (ψ x.1)).symm)
  refine if_congr hint ?_ rfl
  rw [intersectionSign_comp_of_preservesAt (hψ.mdifferentiableAt (by simp))
    (v.contMDiff_toFun.mdifferentiableAt (by simp)) (hp x.1).1]
  rfl

end NodalMap

/-- **The boundary of a curve passes the returning chain.**  If the boundary of a curve without
nodes meets the returning chain in one point, transversely, then the number of hits of a nearby
curve with the chain and the value of the linking form on its boundary have a constant sum. -/
theorem HasCurveTopology.exists_eventually_hitSum_add_degree [T2Space X] {Ω : Type*}
    [TopologicalSpace Ω] {curve : Ω → NodalMap E X} (h : HasCurveTopology curve) {s₀ : ℝ} {c₀ : Ω}
    (hdim : finrank ℝ E = 6) (hn : (curve c₀).nodes = ∅) (κ : B.LinkingForm)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {p₀ : (curve c₀).carrier} {w₀ : B.Chain} (H : (curve c₀).PassesAt B s₀ J p₀ w₀) :
    ∃ K : ℤ, ∀ᶠ q : ℝ × Ω in 𝓝 (s₀, c₀), ∀ N, κ.IsBoundaryValue q.1 (curve q.2) N →
      (curve q.2).hitSum B (curve q.2).toFun q.1 + N.degree = K := by
  obtain ⟨n, γ₁, hγ₁⟩ := exists_isBoundaryLoops (curve c₀).orientation (curve c₀).orientation_eq
  obtain ⟨⟨k₀, θ₁⟩, ⟨-, hθ₁⟩, -⟩ := hγ₁.2 p₀ H.mem_boundary
  let γ : Fin n → ℝ → (curve c₀).carrier := fun k θ => γ₁ k (θ + (θ₁ - 1 / 2))
  have hγ : IsBoundaryLoops γ := hγ₁.shift _
  have hγ₀ : γ k₀ (1 / 2) = p₀ := by
    show γ₁ k₀ (1 / 2 + (θ₁ - 1 / 2)) = p₀
    rw [add_sub_cancel]
    exact hθ₁
  choose a₀ ha₀ hper hcore using fun k => B.exists_lift (s := s₀) (f := (curve c₀).toFun ∘ γ k)
    ((curve c₀).contMDiff_toFun.comp (hγ.1 k).1)
    (fun θ => congrArg (curve c₀).toFun ((hγ.1 k).2 θ).1)
    fun θ => H.mapsTo ((hγ.1 k).2 θ).2.1
  obtain ⟨K, hK⟩ := H.exists_total hdim κ hγ (θ₀ := 1 / 2) (by norm_num) hγ₀ ha₀ hper hcore
  refine ⟨K, ?_⟩
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 hK)
  obtain ⟨⟨I, ε⟩, ⟨-, hε⟩, hIε⟩ := (hasBasis_pi fun k => hasBasis_nearLifts (a₀ k)).mem_iff.1 hpb
  have hlift : ∀ k, ∀ᶠ p : ℝ × ((curve c₀).carrier → X) in
      𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun univ,
      (∀ q, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 q) →
      MapsTo p.2 ((𝓡∂ 2).boundary (curve c₀).carrier) (range (B.map p.1)) →
      ∃ a : ℝ → ℝ × ℂ, (k ∈ I → a ∈ nearSet (a₀ k) (ε k)) ∧
        ∀ θ, B.map p.1 (SolidTorus.cover (a θ)) = p.2 (γ k θ) := fun k => by
    obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 ∧ (k ∈ I → η ≤ ε k) := by
      by_cases hk : k ∈ I
      · exact ⟨min (ε k) 1, lt_min (hε k hk) one_pos, min_le_right _ _, fun _ => min_le_left _ _⟩
      · exact ⟨1, one_pos, le_rfl, fun h => absurd h hk⟩
    filter_upwards [(curve c₀).eventually_exists_lift (B := B) (hγ.1 k).1
      (fun θ => ((hγ.1 k).2 θ).1) (R := univ) (fun _ => trivial) (ha₀ k) (hcore k)
      (V := fun _ => (0 : ℝ))
      continuous_const (fun _ _ _ _ => rfl) hη] with p hp hsm hmap
    obtain ⟨a, ha, hac, had, hae⟩ := hp (fun θ => hsm _) fun θ => hmap ((hγ.1 k).2 θ).2.1
    refine ⟨a, fun hk => ?_, hac⟩
    have := mem_nearSet_of_Icc hη1 ha (ha₀ k) had (hper k) fun θ hθ =>
      ⟨(hae θ hθ).1, (hae θ hθ).2.1⟩
    exact ⟨this.1, this.2.1, fun θ => ⟨(this.2.2 θ).1.trans_le (hηε hk),
      (this.2.2 θ).2.trans_le (hηε hk)⟩⟩
  obtain ⟨ps, hps, pf, hpf, hQ⟩ := eventually_prod_iff.1 (hpa.and (eventually_all.2 hlift))
  have hR : (curve c₀).toFun ⁻¹' (∅ : Set X)ᶜ = univ := by simp
  have hrep := h.eventually_exists_reparam c₀ isOpen_empty
    (fun p q hpq => absurd hpq (hn ▸ Finset.notMem_empty _)) (P := pf) (by rw [hR]; exact hpf)
  rw [nhds_prod_eq]
  filter_upwards [hps.prod_mk hrep] with x hx N hN
  set c := curve x.2
  obtain ⟨hxs, -, W, ψ, -, hsub, hψ, hinj, hp, hpx, hrest⟩ := hx
  have hW : W = univ := univ_subset_iff.1 fun p _ => hsub (notMem_empty _)
  subst hW
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := contMDiffOn_univ.1 hψ
  have hsurj : Surjective ψ := fun y => by
    by_contra hy
    exact hrest ⟨y, fun ⟨p, _, hpy⟩ => hy ⟨p, hpy⟩, rfl⟩
  have hoff := hN.mem_offReturn
  have hmaps : MapsTo (c.toFun ∘ ψ) ((𝓡∂ 2).boundary (curve c₀).carrier) (range (B.map x.1)) :=
    fun p hpb => by
      obtain ⟨m, hm, -⟩ := hoff _ ((hp p trivial).2.1 hpb)
      exact ⟨m, hm⟩
  have hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (c.toFun ∘ ψ) := c.contMDiff_toFun.comp hψs
  obtain ⟨hx1, hx2⟩ := hQ hxs hpx
  choose a haI hac using fun k => hx2 k hsm hmaps
  have hloops : IsBoundaryLoops fun k => ψ ∘ γ k :=
    hγ.comp isOpen_univ (subset_univ _) hψ hinj hp fun y _ =>
      (hsurj y).imp fun q hq => ⟨trivial, hq⟩
  obtain ⟨e, he⟩ := BraneFamily.LinkingForm.exists_loops_offReturn hoff hloops
  have h1 := hP hx1 (hIε fun k hk => haI k hk) ⟨hsm.mdifferentiable (by simp), hmaps, hac⟩ e
    fun k θ => (he k θ).trans (congrArg (fun y => (y, x.1)) (hac k θ).symm)
  rw [hN.eq_sum hloops he, NodalMap.hitSum_comp hψs ⟨fun p q hpq => hinj trivial trivial hpq, hsurj⟩
    (fun p => hp p trivial)]
  exact h1

end SkeinsOnBranes
