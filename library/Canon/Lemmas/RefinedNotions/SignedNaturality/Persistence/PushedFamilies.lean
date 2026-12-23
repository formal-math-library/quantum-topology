/-
Continuous families of representatives of triangles carried by a diffeomorphism of the target.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Uniform
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles

/-!
# Families of triangles under a diffeomorphism

A diffeomorphism carries continuous families of representatives of triangles to continuous families:
at each end the map and the frame settle uniformly in the chart, and so do their images.  So it
carries the determinant line bundle over a class of triangles to that over the image class.

## Main results

* `RefinedNotions.SignedNaturality.hasUniformEnd_pushRep_of_late`: uniform ends.
* `RefinedNotions.SignedNaturality.isContinuousTriangleFamily_pushRep`: continuous families.
* `RefinedNotions.SignedNaturality.detLineSign_pushRep`: the determinant line bundle.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs FarFloer.Sutured
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep triangleOperator scaleBy
  IsOverTriangle IsContinuousTriangleFamily HasUniformStructure IsFramingOver DetLineSign
  triangleSections triangleTargets triangleForms)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']

/-- **Uniform ends.**  A family that is continuous near an end, settles there uniformly and has its
ends at `z` is carried to one that settles uniformly at the image of `z`. -/
theorem hasUniformEnd_pushRep_of_late {r : ℝ → StripRep d X} {z : X} {σ : ℤˣ} {N : ℝ}
    (hc : ∀ w, ContinuousOn (fun a : ℝ × ℝ × ℝ => (⟨(r a.1).map a.2, (r a.1).frame a.2 w⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ endRegion σ N))
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) :
    StripRep.HasUniformEnd (fun τ => pushRep Φ (r τ)) (Φ z) σ := by
  have hσ : ∀ t : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * t) = t := fun t => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set G := chartMap (E := Fin d → ℂ) Φ z (Φ z)
  set D := chartMapDomain (E := Fin d → ℂ) Φ z (Φ z)
  have hcD : e z ∈ D := extChartAt_mem_chartMapDomain Φ z
  have hDo : IsOpen D := isOpen_chartMapDomain Φ.continuous z (Φ z)
  have hGc : ContDiffOn ℝ ∞ G D := contDiffOn_chartMap Φ.contMDiff z (Φ z)
  -- the map and the frame in the chart, and their limits
  set f : ℝ → ℝ × ℝ → (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun τ q =>
    (e ((r τ).map q), (r τ).frameInChart z q)
  have hs : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f τ (s, t) - f τ (s, t')‖ < ε :=
    exists_settling_prodMk (f := fun τ q => e ((r τ).map q))
      (g := fun τ q => (r τ).frameInChart z q) (fun ε hε => by
      obtain ⟨R, hR⟩ := hu ε hε
      exact ⟨R, fun τ hτ s hs t t' ht ht' => (hR τ hτ s hs t t' ht ht').2.1⟩) fun ε hε => by
      obtain ⟨R, hR⟩ := hu ε hε
      exact ⟨R, fun τ hτ s hs t t' ht ht' => (hR τ hτ s hs t t' ht ht').2.2.1⟩
  have hlim : ∀ τ : ℝ, ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), τ ∈ Icc (0 : ℝ) 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun T => f τ (s, ((σ : ℤ) : ℝ) * T)) atTop
        (𝓝 (e z, l s)) := fun τ => by
    by_cases hτ : τ ∈ Icc (0 : ℝ) 1
    · obtain ⟨l, l', -, -, -, hm, hf, -⟩ := he τ hτ
      exact ⟨l, fun _ s hs => (tendsto_of_norm_sub_le (l := fun _ => e z)
        (fun ε hε => exists_norm_sub_le_of_convergesAtEnd hm hε) hs).prodMk_nhds
        (tendsto_of_norm_sub_le (fun ε hε => exists_norm_sub_le_of_convergesAtEnd hf hε) hs)⟩
    · exact ⟨fun _ => 0, fun h => absurd h hτ⟩
  choose l hl using hlim
  have hU : TendstoUniformlyOn (fun T (a : ℝ × ℝ) => f a.1 (a.2, ((σ : ℤ) : ℝ) * T))
      (fun a => (e z, l a.1 a.2)) atTop (Icc 0 1 ×ˢ Icc 0 1) :=
    tendstoUniformlyOn_of_settling hs fun τ hτ s hs => hl τ hτ s hs
  obtain ⟨R₀, hR₀⟩ := hu 1 one_pos
  have hlc : ContinuousOn (fun a : ℝ × ℝ => (e z, l a.1 a.2)) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hU.continuousOn (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop N] with T hT hT'
    have hin : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (r a.1).map (a.2, ((σ : ℤ) : ℝ) * T) ∈ e.source := fun a ha =>
      (hR₀ a.1 ha.1 a.2 ha.2 _ _ ((hσ T).symm ▸ hT) ((hσ T).symm ▸ hT)).1
    have hcw : ∀ w, ContinuousOn (fun a : ℝ × ℝ => (⟨(r a.1).map (a.2, ((σ : ℤ) : ℝ) * T),
        (r a.1).frame (a.2, ((σ : ℤ) : ℝ) * T) w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
        (Icc 0 1 ×ˢ Icc 0 1) := fun w =>
      (hc w).comp (f := fun a : ℝ × ℝ => (a.1, a.2, ((σ : ℤ) : ℝ) * T)) (by fun_prop)
        fun a ha => ⟨ha.1, ⟨ha.2, mem_univ _⟩, by
          show N < ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T)
          rwa [hσ]⟩
    exact ((continuousOn_extChartAt z).comp ((FiberBundle.continuous_proj (Fin d → ℂ)
        (TangentSpace 𝓘(ℝ, Fin d → ℂ))).comp_continuousOn (hcw 0)) hin).prodMk
      (continuousOn_frameInChart_comp (r := fun a : ℝ × ℝ => r a.1) hcw hin)
  -- the same for the images
  have hg : ContinuousAt G (e z) := hGc.continuousOn.continuousAt (hDo.mem_nhds hcD)
  have hg' : ContinuousAt (fderiv ℝ G) (e z) :=
    (hGc.fderiv_of_isOpen hDo (m := ∞) le_rfl).continuousOn.continuousAt (hDo.mem_nhds hcD)
  have hU' := tendstoUniformlyOn_comp_graph (isCompact_Icc.prod isCompact_Icc) hlc hU
    (Φ := fun b => (G b.2.1, fderiv ℝ G b.2.1 * b.2.2)) fun a _ => by
      have h1 : ContinuousAt (fun b : (ℝ × ℝ) × (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        b.2.1) (a, e z, l a.1 a.2) := by fun_prop
      have h2 : ContinuousAt (fun b : (ℝ × ℝ) × (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        b.2.2) (a, e z, l a.1 a.2) := by fun_prop
      exact ((hg.comp_of_eq h1 rfl).prodMk ((hg'.comp_of_eq h1 rfl).mul h2)).continuousWithinAt
  obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.1 (hDo.mem_nhds hcD)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU ρ hρ)
  intro ε hε
  obtain ⟨R₂, hR₂⟩ := exists_settling_of_tendstoUniformlyOn (f := fun τ q =>
    (G (f τ q).1, fderiv ℝ G (f τ q).1 * (f τ q).2)) hU' hε
  obtain ⟨R₃, hR₃⟩ := hu ε hε
  refine ⟨max (max R₀ R₁) (max R₂ R₃), fun τ hτ s hs t t' ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  have key : ∀ t : ℝ, R₀ ≤ ((σ : ℤ) : ℝ) * t → R₁ ≤ ((σ : ℤ) : ℝ) * t → _ := fun t h₀ h₁ =>
    pushRep_in_chart (Φ := Φ) (r := r τ) (z := z) (p := (s, t))
      (hR₀ τ hτ s hs t t h₀ h₀).1 (hρD (Metric.mem_ball'.2 ((le_max_left _ _).trans_lt
        (show dist (e z, l τ s) (f τ (s, t)) < ρ by
          simpa only [hσ] using hR₁ _ h₁ (τ, s) ⟨hτ, hs⟩))))
  obtain ⟨h1, h2, h3⟩ := key t ht.1.1 ht.1.2
  obtain ⟨-, h2', h3'⟩ := key t' ht'.1.1 ht'.1.2
  have hfin := hR₂ τ hτ s hs t t' ht.2.1 ht'.2.1
  refine ⟨h1, ?_, ?_, (hR₃ τ hτ s hs t t' ht.2.2 ht'.2.2).2.2.2⟩
  · rw [h2, h2']
    exact (le_max_left _ _).trans_lt hfin
  · rw [h3, h3']
    exact (le_max_right _ _).trans_lt hfin

/-- **Continuous families of representatives of triangles are carried to continuous families.** -/
theorem isContinuousTriangleFamily_pushRep {Tα Tβ Tγ : Set X} {x y v : X}
    {ψ : TriangleClass Tα Tβ Tγ x y v} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {K' : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'} {r : ℝ → StripRep d X}
    (h : ∀ τ z, Intertwines Φ (fun _ => K τ z) fun _ => K' τ z)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) (K τ) ψ)
    (hc : IsContinuousTriangleFamily r K x y v) :
    IsContinuousTriangleFamily (fun τ => pushRep Φ (r τ)) K' (Φ x) (Φ y) (Φ v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have hw : ∀ w, ContinuousOn (fun a : ℝ × ℝ × ℝ => (⟨(r a.1).map a.2, (r a.1).frame a.2 w⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ triangleStrip) := fun w =>
    h1.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, a.2, w)) (by fun_prop)
      fun a ha => ⟨ha.1, ha.2, mem_univ _⟩
  have hend : ∀ σ : ℤˣ, endRegion σ 0 ⊆ triangleStrip := fun σ p hp => ⟨hp.1, fun h => by
    have h' : (0 : ℝ) < ((σ : ℤ) : ℝ) * p.2 := hp.2
    rw [mem_singleton_iff.1 h] at h'
    simp at h'⟩
  refine ⟨(Φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).continuous.comp_continuousOn h1, h2,
    hasUniformEnd_pushRep_of_late (fun w => (hw w).mono (prod_mono Subset.rfl (hend (-1)))) h3
      fun τ hτ => (hr τ hτ).2.2.2.2.2.1,
    hasUniformEnd_pushRep_of_late (fun w => (hw w).mono (prod_mono Subset.rfl (hend 1))) h4
      fun τ hτ => (hr τ hτ).2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · simp only [fun τ => cornerRep_pushRep (h τ) (r τ)]
    refine hasUniformEnd_pushRep_of_late (N := 0) (fun w => ?_) h5
      fun τ hτ => (hr τ hτ).2.2.2.2.2.2.2
    refine (hw w).comp (f := fun a : ℝ × ℝ × ℝ => (a.1, cornerPoint a.2))
      (continuousOn_fst.prodMk (contDiffOn_cornerPoint.continuousOn.comp continuousOn_snd
        fun a ha => ?_)) fun a ha => ⟨ha.1, (cornerPoint_mem ha.2.1 ?_).1⟩
    all_goals
      have h' : (0 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) * a.2.2 := ha.2.2
      simpa using h'
  all_goals
    unfold HasUniformStructure
    simpa only [fun τ => frameStructure_pushRep (h τ) (r τ)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The passage between two frames along one triangle is that between the carried frames. -/
theorem reframe_pushRep_triangle {r r' : StripRep d X}
    (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ p ∉ triangleStrip, ξ p = 0) :
    (pushRep Φ r).reframe (pushRep Φ r') 0 ξ = r.reframe r' 0 ξ := by
  refine funext fun p => ?_
  by_cases hp : p ∈ triangleStrip
  · exact reframe_pushRep (by rw [sub_zero]; exact hm p hp) _
  · have h0 : ξ (p.1, p.2 - 0) = 0 := by
      rw [sub_zero]
      exact hξ p hp
    show (r'.coframe p).comp (diffeoDeriv Φ.symm _) (diffeoDeriv Φ _ (r.frame _ (ξ _))) =
      r'.coframe p (r.frame _ (ξ _))
    rw [h0]
    simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- **A framing written in another frame** along one triangle is the same for the carried
representatives. -/
theorem transport_reframe_triangle {r r' : StripRep d X}
    (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p) {b : StripBorder d}
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hb : b.IsFraming D (triangleSections d) (triangleTargets d) (triangleForms d)) :
    b.transport ((pushRep Φ r).reframe (pushRep Φ r') 0) ((pushRep Φ r').reframe (pushRep Φ r) 0) =
      b.transport (r.reframe r' 0) (r'.reframe r 0) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have hψ : (fun j => (pushRep Φ r).reframe (pushRep Φ r') 0 (ψ j)) =
      fun j => r.reframe r' 0 (ψ j) := funext fun j => reframe_pushRep_triangle hm (hb.1 j).1
  have hQ : (fun u => Q ((pushRep Φ r').reframe (pushRep Φ r) 0 u)) =
      fun u => Q (r'.reframe r 0 u) := by
    refine funext fun u => funext fun i => ?_
    obtain ⟨p, ℓ, hp, heq⟩ := hb.2.1 i
    have h : ∀ w, Q w i = ℓ (w p) := congrFun heq
    rw [h, h, reframe_pushRep (by rw [sub_zero]; exact (hm p hp).symm)]
  show (⟨m, n, fun j => (pushRep Φ r).reframe (pushRep Φ r') 0 (ψ j),
      fun u => Q ((pushRep Φ r').reframe (pushRep Φ r) 0 u), M⟩ : StripBorder d) =
    ⟨m, n, fun j => r.reframe r' 0 (ψ j), fun u => Q (r'.reframe r 0 u), M⟩
  rw [hψ, hQ]

section Determinant

variable {Tα Tβ Tγ : Set X} {Tα' Tβ' Tγ' : Set X'} {x y v : X} {x' y' v' : X'}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X')}
  {P : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}
  (hP : MapsTo P 𝒦 𝒦') (hi : ∀ K z, Intertwines Φ (fun _ => K z) fun _ => P K z)
  (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hγ : Φ '' Tγ = Tγ') (hx : Φ x = x') (hy : Φ y = y')
  (hv : Φ v = v') {ψ : TriangleClass Tα Tβ Tγ x y v}
include hP hi

/-- A framing over a class is one over the image class. -/
theorem isFramingOver_pushRep {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
    {b : StripBorder d} (h : IsFramingOver 𝒦 ψ K r b) :
    IsFramingOver 𝒦' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) (P K) (pushRep Φ r) b :=
  ⟨hP h.1, isOverTriangle_pushRep (hi K) hα hβ hγ hx hy hv h.2.1,
    (triangleOperator_pushRep (hi K) r).symm ▸ h.2.2⟩

/-- **The determinant line bundle is carried to that of the image class.** -/
theorem detLineSign_pushRep (hc : ContinuousOn P 𝒦) {K K₁ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {r r₁ : StripRep d X} {b b₁ : StripBorder d} {σ : ℤˣ} (h : DetLineSign 𝒦 ψ K r b K₁ r₁ b₁ σ) :
    DetLineSign 𝒦' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) (P K) (pushRep Φ r) b
      (P K₁) (pushRep Φ r₁) b₁ σ := by
  have hfr := fun {K r b} => isFramingOver_pushRep hP hi hα hβ hγ hx hy hv (ψ := ψ) (K := K)
    (r := r) (b := b)
  induction h with
  | compare K r b b' σ hb hb' hσ =>
    exact .compare _ _ b b' σ (hfr hb) (hfr hb') ((triangleOperator_pushRep (hi K) r).symm ▸ hσ)
  | deform K r b b' σ hr hK hcr hb hb' hσ =>
    refine .deform (fun τ => P (K τ)) (fun τ => pushRep Φ (r τ)) b b' σ (fun τ hτ =>
      ⟨hP (hr τ hτ).1, isOverTriangle_pushRep (hi _) hα hβ hγ hx hy hv (hr τ hτ).2⟩)
      (hc.comp hK fun τ hτ => (hr τ hτ).1) ?_ (hfr hb) (hfr hb') ?_
    · subst hx hy hv
      exact isContinuousTriangleFamily_pushRep (fun τ => hi (K τ)) (fun τ hτ => (hr τ hτ).2) hcr
    · simpa only [fun τ => triangleOperator_pushRep (hi (K τ)) (r τ)] using hσ
  | reframe K r r' b hb hb' hmap hop =>
    have key := transport_reframe_triangle (Φ := Φ) hmap hb.2.2
    rw [← key] at hb' ⊢
    refine .reframe (P K) (pushRep Φ r) (pushRep Φ r') b (hfr hb) (hfr hb')
      (fun p hp => congrArg Φ (hmap p hp)) fun ξ hξ p hp => ?_
    have hp' := FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hp
    rw [triangleOperator_pushRep (hi K), triangleOperator_pushRep (hi K),
      reframe_pushRep_triangle hmap hξ.1.1, reframe_pushRep (by rw [sub_zero]; exact hmap p hp')]
    exact hop ξ hξ p hp
  | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ h h' =>
    exact .trans _ _ _ _ _ _ b b' b'' σ σ' h h'

end Determinant

end RefinedNotions.SignedNaturality
