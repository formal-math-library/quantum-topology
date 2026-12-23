/-
The normal section of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceMotion
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSectionExists
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOffSurface

/-!
# The section of the surface of a disc

A holomorphic disc in the symmetric product of the Heegaard surface gives a surface in the product
of the line and the manifold. We find a section of the spinor line bundle that vanishes on it. At
early times it is near the section of a generator, and where nothing moves it is equal to this
section.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSurfaceSection`: the section.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {x y : SymmetricProductSpace S g}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {K κ ℓ η : ℝ} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {V : Set M}

/-- **The section of the surface of a disc.** -/
theorem AlignedField.IsGuided.exists_isSurfaceSection (hD : IsPlugDiagram a b c T)
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2))
    (hB : H.radius 0 < B) (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hG : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V')
    (hVp : ∀ q ∈ F.page.source, q.2 ∈ Icc (1 + ε) (2 - ε) → F.page q ∉ V)
    (hVs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ → N.line j p ∉ V)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)
    {Ω : Set (ℝ × M)} (hS : IsMovingCurve G Ω (N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ))
    (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hu : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0])
    {v : ℝ → M → Fin 3 → ℝ} (hv : IsSteady N.frame v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    {V₀ V₁ : Set M} (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hV : IsOpen V) (hV₀₁ : V₀ ⊆ V₁)
    (hV₁V : V₁ ⊆ V) (hΩ : ∀ t, ∀ y ∉ V₀, (t, y) ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hrF : r ≤ F.short.radius) (hVT : Disjoint V (F.short.image r))
    (hvT : ∀ t, ∀ y ∈ F.short.image r, v t y = ![1, 0, 0])
    (hVv : ∀ t, ∀ y ∈ V, v t y = v 0 y)
    (hGv : ∀ t, ∀ y ∉ V₀, ∃ l : ℝ, 0 < l ∧ (G t).field y = l • v t y)
    {ξ₀ : Fin g ⊕ Fin g → ℝ → ℂ}
    (hξ : ∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (s, t)) atBot (𝓝 (ξ₀ j t)))
    {v₀ : M → Fin 3 → ℝ} (hv₀ : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (v₀ y))) {s : M → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hsv : ∀ y, imQ (v₀ y) * s y = s y * imQ (direction N.isFrame u y)) {k : ℕ}
    (hsS : ∀ y ∉ V₀, IsSectionAt N.isFrame u v₀ (fun _ : Unit => F.short.congr hF) (fun _ => k)
      (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) fun j p => ξ₀ j p.2}) (fun _ => s) (0, y))
    {n : ℤ} (hsT : ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      s (F.short p) = orbitSpinor (exp (2 * Real.pi * I * n * p.1) * p.2 ^ k))
    (hs0 : ∀ y ∈ V₀, s y = 0 → ∀ w : ℍ[ℝ], imQ (v₀ y) * w = w * imQ (direction N.isFrame u y) →
      normalVector N.frame (fun _ => s) 0 y w = 0 → w = 0) :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    let m := {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ c.symm 0 ∈ points (narrowDisc ε μ q ζ)}.ncard
    ∃ (a' : Fin (k + m) → ℂ → ℂ) (σ : ℝ → M → ℍ[ℝ]), IsSurfaceSection N.isFrame u v
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k) (fun _ => k) (fun _ => k + m)
      (fun _ => F.short.rotation 0) V₀ (N.surface q ξ) (fun _ _ _ => 0) (fun _ => a') σ ∧
        (∃ R, HasRate (2 * π / T) R a' m) ∧ ∀ t, ∀ y ∈ V₁, σ t y = s y := by
  intro q m
  have hT := hD.lt
  have hTi := hD.irrational
  set X := N.surface q ξ
  have hrr : F.short.image r ⊆ F.short.image F.short.radius :=
    image_mono fun p hp => lt_of_lt_of_le hp hrF
  -- the polynomials near the short orbit
  obtain ⟨hX0, c', a', S₁, hc', ha', hra⟩ :=
    hG.exists_isPolynomialEnd hD hℓ hμ hd hε hB hf hJ hc hF hu k hr hrF
  -- the surface in `V`
  set Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) fun j p => ξ₀ j p.2} with hZ
  have hψ {O : Set (M × M)} (hO : O ∈ 𝓝ˢ (diagonal M)) {δ' : ℝ} (hδ' : 0 < δ') :=
    hG.eventually_exists_isSmallMotion_atBot hD hκ hℓ hμ hd hε hB hFA hVp hVs hO hδ' hf hfe hξ
  have hVX (t : ℝ) (y : M) (hy : y ∈ V) : (t, y) ∈ X ↔ y ∈ Z := by
    obtain ⟨b, φ, -, -, -, h1, h2⟩ := (hψ univ_mem one_pos).exists
    have h3 := h2 b le_rfl y
    rw [h1 b y (.inl hy)] at h3
    exact ⟨fun h => h3.1 (hG.mem_surface_of_mem hμ hd hε hVp hVs hy h),
      fun h => hG.mem_surface_of_mem hμ hd hε hVp hVs hy (h3.2 h)⟩
  have hZT (y : M) (hy : y ∈ F.short.image r) : y ∉ Z := by
    obtain ⟨b, ⟨φ, -, -, -, h1, h2⟩, h3⟩ := ((hψ univ_mem one_pos).and hX0).exists
    have h4 := h2 b le_rfl y
    rw [h1 b y (.inr (hrr hy))] at h4
    exact fun h => h3 y (hrr hy) (h4.2 h)
  have hv₀V (y : M) (hy : y ∈ V) : v₀ y = v 0 y :=
    tendsto_nhds_unique (hv₀ y) (tendsto_const_nhds.congr fun t => (hVv t y hy).symm)
  have hsV (y : M) (hy : y ∈ V) (hy0 : y ∉ V₀) (t : ℝ) : IsMovingSectionAt N.isFrame u
      (fun _ : Unit => F.short.congr hF) (fun _ => k) X v (fun _ => s) (t, y) := by
    refine (isSectionAt_const (hsS y hy0) t).congr_field ?_
    filter_upwards [continuousAt_snd.eventually (hV.mem_nhds hy)] with p hp
    exact ⟨by rw [hv₀V _ hp, hVv _ _ hp], (hVX p.1 p.2 hp).trans (by simp [hZ])⟩
  -- local sections
  have hS' (p : ℝ × M) (hp : p.2 ∉ V₀) : ∃ τ, IsMovingSectionAt N.isFrame u
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k) X v τ p := by
    by_cases hpX : p ∈ X
    · refine (hS.isCurveAt p ⟨hpX, hΩ _ _ hp⟩).exists_isMovingSectionAt hn hn1 hv.contMDiff hv1
        hG.frame_eq ?_ fun _ t _ => hG.ne_short_of_mem_surface hT hTi hμ hd hB hε.1 hpX t
      filter_upwards [continuousAt_snd.eventually (hV₀.isOpen_compl.mem_nhds hp)] with p' hp' _
      obtain ⟨l, hl, h2⟩ := hGv p'.1 p'.2 hp'
      exact ⟨l, hl.ne', h2⟩
    · refine exists_isMovingSectionAt_of_notMem hn hn1 hv.contMDiff hv1 (fun _ t p hp =>
        ⟨hvT t _ ⟨p, hp, rfl⟩, hu _ (hrr ⟨p, hp, rfl⟩)⟩) (fun i j h => (h rfl).elim) ?_
      have h2 : p ∉ X ∪ Ωᶜ := fun h => h.elim hpX fun h => h (hΩ _ _ hp)
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds h2] with q hq h3 using hq (.inl h3)
  have hc1 : IsPolynomialEnd N.isFrame u (fun _ => ![1, 0, 0])
      (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k)
      (X ∩ {p | ∃ _ : Unit, p.2 ∈ F.short.image r}) 1 c' := by simpa using hc'
  have hx0 (y : M) (hy : y ∈ V₁) (hsy : s y = 0) (w : ℍ[ℝ])
      (hw : imQ (v₀ y) * w = w * imQ (direction N.isFrame u y))
      (hw0 : normalVector N.frame (fun _ => s) 0 y w = 0) : w = 0 := by
    by_cases hy0 : y ∈ V₀
    · exact hs0 y hy0 hsy w hw hw0
    have h1 : IsSectionAt N.isFrame u (v 0) (fun _ : Unit => F.short.congr hF) (fun _ => k)
        (univ ×ˢ Z) (fun _ => s) (0, y) := by
      refine (hsS y hy0).congr_field ?_
      filter_upwards [continuousAt_snd.eventually (hV.mem_nhds (hV₁V hy))] with p hp
        using ⟨(hv₀V _ hp).symm, .rfl⟩
    have h2 : ((0 : ℝ), y) ∈ (univ : Set ℝ) ×ˢ Z := by
      refine (h1.eventually_eq_zero_iff.self_of_nhds.1 hsy).resolve_right fun ⟨_, t, _, ht⟩ => ?_
      exact disjoint_left.1 hVT (hV₁V hy) ⟨(t, 0), by simpa, ht.symm⟩
    exact h1.isTransverseAt hn (hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd))
      (fun _ => hv1 0) h2 w (hv₀V y (hV₁V hy) ▸ hw) hw0
  have hsh {v : ℝ → M → Fin 3 → ℝ} {C : Set (ℝ × M)} {σ : ℝ → M → ℍ[ℝ]} {p : ℝ × M}
      (h : IsMovingSectionAt N.isFrame u (fun _ : Unit => F.short.congr hF) (fun _ => k) C v σ p) :
      IsMovingSectionAt N.isFrame u (fun _ : Unit => (F.short.congr hF).shrink hr hrF) (fun _ => k)
        C v σ p := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
  obtain ⟨σ, hσ, hσs⟩ := SeibergWitten.VortexEnd.exists_isSurfaceSection
    (T := fun _ : Unit => (F.short.congr hF).shrink hr hrF) hn hn1 hv hv1
    (fun i j h => (h rfl).elim)
    (fun _ t p hp => ⟨hvT t _ ⟨p, hp, rfl⟩, hu _ (hrr ⟨p, hp, rfl⟩)⟩) hV₁ hV hV₁V
    (fun _ => hVT) hVv (fun p hp => hS' p fun h => hp (hV₀₁ h)) hc1
    (fun O hO δ' hδ' => by
      filter_upwards [hG.eventually_exists_isSmallMotion hD hκ hℓ hμ hd hε hB hFA hVp hVs hO hδ' hf
        hfe (half_pos hr)] with b ⟨φ, h1, h2, h3, h4, h5⟩
      exact ⟨φ, h1, h2, h3, fun t y hy => h4 t y (.inl hy), fun t _ y hy => h4 t y (.inr (hrr hy)),
        fun t ht y _ hy => h5 t ht y (hy ())⟩)
    (fun p hp _ t _ => hG.ne_short_of_mem_surface hT hTi hμ hd hB hε.1 hp t)
    (ν := fun _ => F.short.rotation 0)
    (fun _ _ t => by
      obtain ⟨k, hk⟩ := F.short_rotation
      exact ⟨(hk t).trans (hk 0).symm, F.short_shear t⟩)
    (fun _ _ => ha') (hX0.mono fun t h _ y hy => h y (hrr hy)) (fun _ => hZT)
    (fun O hO δ' hδ' => by
      filter_upwards [hψ hO hδ'] with b ⟨φ, h1, h2, h3, h4, h5⟩
      exact ⟨φ, h1, h2, h3, fun t y hy => h4 t y (.inl hy), fun t _ y hy => h4 t y (.inr (hrr hy)),
        fun t ht y _ _ => h5 t ht y⟩)
    (fun t y hy => hVX t y hy.1) hv₀ hs hsv
    (fun y hy => hsh (hsS y fun h => hy (hV₀₁ h))) (d := fun _ => n)
    (fun _ p hp => by
      rw [show ((F.short.congr hF).shrink hr hrF).period = 1 from F.short_period, ofReal_one,
        div_one]
      exact hsT p hp) hx0
  refine ⟨a', σ, { hσ with isMovingSectionAt := fun p hp => ?_ }, ⟨S₁, hra⟩,
    fun t y hy => (hσs y hy).self_of_nhds t⟩
  by_cases hp1 : p.2 ∈ V₁
  · refine (hsh (hsV p.2 (hV₁V hp1) hp p.1)).congr ?_
    filter_upwards [continuousAt_snd.eventually (hσs p.2 hp1)] with p' hp' using hp' p'.1
  · exact hσ.isMovingSectionAt p hp1

end SeibergWitten.HeegaardPlug
