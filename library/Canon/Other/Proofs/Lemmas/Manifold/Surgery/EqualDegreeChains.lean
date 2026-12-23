import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreShiftDegreeSetup

/-!
# Spanning chains with equal degrees of the two shifted fields

For new cores shifted onto a subcomplex, collar fields and a reading can be chosen so that on all
narrow tubes the components bound chains spanned by ribbons on which the collar shift of the
singular field of the subdivision along flags and that of minus its hybrid, turned, have equal
degrees.

## Main results

* `Canon.SpatialFramedLink.exists_collar_equalDegreeChains`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink

open FieldDegree SphereThree Link SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      {o : ManifoldOrientation (𝓡 3) M}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
      {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

/-- **Spanning chains with equal degrees.** The collar of a shift can be chosen with width below
any bound so that on all narrower tubes there are spanning chains off the zeros of the singular
fields on which the two shifted fields have equal degrees. -/
theorem exists_collar_equalDegreeChains (g : L.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hF : T.IsFlagSubdivision T' F)
    (S : Fin L.numComponents → ShiftedTube M) (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hloc : ∀ x ∉ tubeCores σ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (hK : h '' tubeCores σ = T.simplex C) (hne : (tubeCores σ).Nonempty) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    let D := Finset.univ.filter fun v => ¬F v ⊆ C
    ∃ (A B : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)) (ε : ℝ)
      (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (δ e c : ℝ) (b R : ∀ q : M, TangentSpace (𝓡 3) q),
      T.IsShiftRegions T' C F A B θ χ ε ∧ 0 < e ∧ 4 * e < ε ∧ 4 * e ≤ ε₀ ∧ e < δ ∧ 0 < c ∧
      c ≤ 1 / 8 ∧
      IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ ∧
      (∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y) ∧
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s) ∧
      T'.offWeight D (φ (h (ψ northPole))) < 1 / 4 ∧
      (∀ x ∈ L.toLink.complement,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h ∘ ψ ∘ toSphereThree) x) ∧
      InjOn (φ ∘ h ∘ ψ ∘ toSphereThree) L.toLink.complement ∧
      (φ ∘ h ∘ ψ ∘ toSphereThree) '' L.toLink.complement =
        {q | 0 < T'.offWeight D q} \ {φ (h (ψ northPole))} ∧
      (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
          (EuclideanSpace ℝ (Fin 3))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
          ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) ∧
      (∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0) ∧
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) ∧
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) ∧
      (∀ A' : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A' →
          ∃ v, HasStrictDerivAt (S i).curve v t ∧
            Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
              (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 v)) →
        Continuous fun q : A' => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) ∧
      ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
        {q | 0 < T'.offWeight D q} ∧
      ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
        {q | 0 < T'.offWeight D q} ∧
      (∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0) ∧
      (∀ q, T'.offWeight D q < e → b q ≠ 0) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e) ∧
      ∀ d ∈ Ioc 0 c,
        (∀ x ∈ thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4),
          T'.offWeight D (φ (h (ψ (toSphereThree x)))) ≤ e) ∧
        EqOn (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) b)
          (collarField fun i => τ i ∘ tubeScale d)
          (thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4)) ∧
        ∀ (hd : L.toLink.IsOpenTubeFamily fun i => τ i ∘ tubeScale d) {r : ℝ},
          0 < r → r < 1 / 4 →
          ∃ (εs : Fin L.numComponents → ℤ) (Ss cb : Fin L.numComponents → singularChains
              (EuclideanSpace ℝ (Fin 3)) 2),
            (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Ss i) =
              tubeBoundary hd i (fun j => εs j * L.linkingMatrix i j) r) ∧
            (∀ i, Ss i ∈ chainsWithin (L.toLink.complement \
              {x | (φ ∘ h ∘ ψ ∘ toSphereThree) x ∈ T'.barycentres}) 2) ∧
            (∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2) ∧
            (∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) = fieldPush
                (collarField fun i => τ i ∘ tubeScale d)
              1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Ss i))) ∧
            T.IsRibbonSpanned T' F C S (φ ∘ h ∘ ψ ∘ toSphereThree) L.toLink.complement Ss ∧
            ∀ i, sphereDegree (fieldPush (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree)
                (T'.coreShift D e b R T'.stiefelField)) 2 (Ss i) - cb i) =
              sphereDegree (fieldPush (FieldDegree.turnedField
                (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) (T'.coreShift D e b R fun q =>
                  -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
                (collarRadial fun i => τ i ∘ tubeScale d)
                (turnWeight fun i => τ i ∘ tubeScale d)) 2 (Ss i) - cb i) := by
  intro D
  obtain ⟨εs, -, h₀⟩ := exists_chain_boundary_eq_tubeBoundary (F := L) hτ
  obtain ⟨ε₁, P, hε₁, hP, hdeg⟩ := g.exists_width_seifert_degree hF S hS h hh hK
    (cf := fun i j => εs j * L.linkingMatrix i j) (fun i _ hr => h₀ i hr)
  obtain ⟨A, B, θ, χ, ε, φ, δ, e, c, b, R, hR, he, he4, he0, heδ, hc, hc8, hPφ, hφ, hfix, hoffp,
    hq4, hf, hinj, him, hb, hb0, hlb, hlR, hbc, hbc', hRc', hbR, hbne, hw, hthin, hcol, hrad⟩ :=
    g.exists_shiftCollar hF S hS h hh hloc hK hne (lt_min hε₀ hε₁) hP
  refine ⟨A, B, θ, χ, ε, φ, δ, e, c, b, R, hR, he, he4, he0.trans (min_le_left _ _), heδ, hc,
    hc8, hφ, hfix, hoffp, hq4, hf, hinj, him, hb, hb0, hlb, hlR, hbc, hbc', hRc', hbR, hbne, hw,
    fun d hd => ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    refine hthin x ?_
    rw [thinCollar_scale hd.1] at hx
    rw [thinCollar_scale hc]
    exact thinCollar_mono (mul_le_mul_of_nonneg_right hd.2 (by norm_num)) hx
  · rw [g.tubes.collarField_scale hd.1, ← g.tubes.collarField_scale hc]
    refine hcol.mono ?_
    rw [thinCollar_scale hd.1, thinCollar_scale hc]
    exact thinCollar_mono (mul_le_mul_of_nonneg_right hd.2 (by norm_num))
  intro ht r hr hr4
  obtain ⟨Ss, hSsL, hSsb, hspan, hdegree⟩ := hdeg hR he he4.le (he0.trans (min_le_right _ _)) heδ hc
    hPφ hq4 hfix hf hinj him hlb hlR hbc' hRc' hbR hw hcol hrad d hd r ⟨hr, hr4⟩
  choose cb hcb hcbb using fun i => ht.exists_filling (fun j => ht.tubeSign_ne_zero j)
    (hSsb i ▸ ht.tubeBoundary_mem_thinCollar i (fun j => εs j * L.linkingMatrix i j) hr hr4)
    (singularBoundary_boundary (Ss i))
  exact ⟨εs, Ss, cb, hSsb, hSsL, hcb, hcbb, hspan,
    fun i => hdegree i (cb i) (hcb i) (hcbb i)⟩

end Canon.SpatialFramedLink

end
