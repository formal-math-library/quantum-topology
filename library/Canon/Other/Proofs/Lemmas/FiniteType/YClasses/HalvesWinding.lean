import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.FramingTransport

/-!
# Surgery on halves that clasp in pairs keeps framings

Let surgery on a framed link in the sphere give the sphere back, and let its components come in
pairs, in each of which one component links, as a meridian or a longitude does, nothing but its
partner. Then a further component that does not link these components keeps its framing: the
meridians of their partners die after the surgery.

## Main results

* `Canon.winds_longitude_eq_of_halves`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon

open YGraphSurgery
open UnknotTube (V)

/-- A solid torus open in the sphere has a map off its core that winds once on its meridian. -/
theorem exists_winds_meridian_of_isOpenEmbedding {σ : Circle × ℂ → SphereThree}
    (hσ : IsOpenEmbedding σ) :
    ∃ Θ : SphereThree → Circle, ContinuousOn Θ (coreCircle σ)ᶜ ∧
      Winds (fun t => Θ (σ (1, (Circle.exp t : ℂ)))) 1 := by
  let T : SolidTorus → SphereThree := closedUnitTube σ
  have hT : IsTube T := ⟨_, hσ, fun _ => rfl⟩
  have hK : tubeCore T = coreCircle σ := rfl
  obtain ⟨θ, L, hL, hd⟩ := hT.exists_circleMap_meridian
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_extend θ
  rw [hK] at hΘc
  exact ⟨Θ, hΘc, L, fun t => (hL t).trans (hΘ (hT.torusToCompl (1, Circle.exp t))).symm,
    by rw [hd]; simp⟩

variable {κ : Type*} {ρ σ : κ → Circle × ℂ → SphereThree} {ψ : SphereThree → SphereThree}
  {τ : Circle × ℂ → SphereThree}

/-- Surgery on tubes in the sphere that gives the sphere back keeps the winding on the longitude
of a further tube, for maps that wind once on its meridian, when the tubes come in pairs `c`,
`π c` such that one of each, marked by `P`, links nothing but its partner, and the further tube
does not link the marked ones. -/
theorem winds_longitude_eq_of_halves
    (hg : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      ρ σ ψ)
    (ht : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle τ) τ)
    (hdis : ∀ c, Disjoint (range τ) (range (ρ c))) (P : κ → Prop) (π' : κ → κ)
    (hπ : ∀ c, π' (π' c) = c) (hcover : ∀ c, P c ∨ P (π' c))
    (hK : ∀ c, P c → ∀ Θ : SphereThree → Circle, ContinuousOn Θ (coreCircle (ρ c))ᶜ →
      Winds (fun t => Θ (τ (Circle.exp t, 1))) 0)
    (hKc : ∀ c, P c → ∀ Θ : SphereThree → Circle, ContinuousOn Θ (coreCircle τ)ᶜ →
      Winds (fun t => Θ (ρ c (Circle.exp t, 1))) 0)
    (hrow : ∀ c, P c → ∀ k, k ≠ π' c → ∀ Θ : SphereThree → Circle,
      ContinuousOn Θ (coreCircle (ρ k))ᶜ → Winds (fun t => Θ (ρ c (Circle.exp t, 1))) 0)
    {F F' : SphereThree → Circle} (hF : ContinuousOn F (coreCircle τ)ᶜ)
    (hF' : ContinuousOn F' (coreCircle (ψ ∘ τ))ᶜ)
    (hFm : Winds (fun t => F (τ (1, (Circle.exp t : ℂ)))) 1)
    (hF'm : Winds (fun t => F' (ψ (τ (1, (Circle.exp t : ℂ))))) 1) {m m' : ℤ}
    (hFl : Winds (fun t => F (τ (Circle.exp t, 1))) m)
    (hF'l : Winds (fun t => F' (ψ (τ (Circle.exp t, 1)))) m') : m' = m := by
  classical
  have := hg.link.finite
  have : Fintype κ := Fintype.ofFinite κ
  let ρ' : Option κ → Circle × ℂ → SphereThree := fun k => k.elim τ ρ
  have hρ : IsFramedLinkTubes (ManifoldOrientation.sphere 3) ρ' := by
    refine ⟨fun k => ?_, fun i k hik => ?_, inferInstance⟩
    · rcases k with _ | c
      exacts [ht, hg.link.tube c]
    · rcases i with _ | i <;> rcases k with _ | k
      exacts [absurd rfl hik, hdis k, (hdis i).symm,
          hg.link.disjoint fun q => hik (congrArg some q)]
  set U : Set SphereThree := (⋃ k, coreCircle (ρ' k))ᶜ with hU
  have hoff : ∀ k (p : Circle × ℂ), p.2 ≠ 0 → ρ' k p ∈ U := fun k p hp hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    by_cases hik : i = k
    · subst hik
      exact hp (congrArg Prod.snd ((hρ.tube i).isOpenEmbedding.injective hz)).symm
    · exact disjoint_left.1 (hρ.disjoint hik) ⟨_, hz⟩ (mem_range_self p)
  have hUk : ∀ k, U ⊆ (coreCircle (ρ' k))ᶜ := fun k =>
    compl_subset_compl.2 (subset_iUnion (fun j => coreCircle (ρ' j)) k)
  have hτU : ∀ p, τ p ∈ (⋃ c, coreCircle (ρ c))ᶜ := fun p hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hdis c) (mem_range_self p) (coreCircle_subset_range _ hc)
  have hUρ : U ⊆ (⋃ c, coreCircle (ρ c))ᶜ :=
    compl_subset_compl.2 (iUnion_subset fun c => subset_iUnion_of_subset (some c) subset_rfl)
  -- the windings of the longitudes about the components
  let lon : Option κ → C(ℝ, SphereThree) := fun k =>
    ⟨fun t => ρ' k (Circle.exp t, 1),
      (hρ.tube k).isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hlonper : ∀ k, lon k (2 * π) = lon k 0 := fun k => by simp [lon]
  have hlonU : ∀ k t, lon k t ∈ U := fun k t => hoff k _ one_ne_zero
  choose Θ hΘc hΘm using fun c => (hg.link.tube c).exists_winds_meridian
  let Φ : Option κ → SphereThree → Circle := fun k => k.elim F Θ
  have hΦ : ∀ k, ContinuousOn (Φ k) (coreCircle (ρ' k))ᶜ := by
    rintro (_ | c)
    exacts [hF, hΘc c]
  have hΦm : ∀ k, Winds (fun t => Φ k (ρ' k (1, (Circle.exp t : ℂ)))) 1 := by
    rintro (_ | c)
    exacts [hFm, hΘm c]
  choose w hw using fun i k => exists_winds (f := fun t => Φ k (lon i t))
    (((hΦ k).mono (hUk k)).comp_continuous (lon i).continuous (hlonU i)) (by rw [hlonper])
  have hrow₀ : ∀ c, P c → w (some c) none = 0 := fun c hc =>
    (hw (some c) none).unique (hKc c hc F hF)
  have hrow₁ : ∀ c, P c → ∀ k, k ≠ π' c → w (some c) (some k) = 0 := fun c hc k hk =>
    (hw (some c) (some k)).unique (hrow c hc k hk (Θ k) (hΘc k))
  -- a map off the link winds on the longitude of a marked component as on its partner's meridian
  have key : ∀ {Δ : SphereThree → Circle}, ContinuousOn Δ U → ∀ c, P c → ∀ {b : ℤ},
      Winds (fun t => Δ (ρ (π' c) (1, (Circle.exp t : ℂ)))) b → ∀ {n : ℤ},
      Winds (fun t => Δ (ρ c (Circle.exp t, 1))) n → n = b * w (some c) (some (π' c)) := by
    intro Δ hΔ c hc b hb n hn
    choose α hα using fun k => exists_winds (f := fun t => Δ (ρ' k (1, (Circle.exp t : ℂ))))
      (hΔ.comp_continuous ((hρ.tube k).isOpenEmbedding.continuous.comp (by fun_prop))
        fun t => hoff k _ (Circle.coe_ne_zero _)) (by simp)
    rw [hρ.winds_eq_sum (hlonper (some c)) (hlonU (some c)) hΦ hΦm hΔ hα (hw (some c)) hn,
      Finset.sum_eq_single (some (π' c)) (fun k _ hk => ?_) (by simp), (hα (some (π' c))).unique hb]
    rcases k with _ | k
    · rw [hrow₀ c hc, mul_zero]
    · rw [hrow₁ c hc k fun e => hk (congrArg some e), mul_zero]
  -- the new solid tori
  have hσlon : ∀ (Δ : SphereThree → Circle) c {n : ℤ},
      Winds (fun t => Δ (σ c (1, (Circle.exp t : ℂ)))) n →
      Winds (fun t => Δ (ψ (ρ c (Circle.exp t, 1)))) n := fun Δ c n h => by
    obtain ⟨L, hL, hd⟩ := h
    refine ⟨L, fun t => (hL t).trans ?_, hd⟩
    show Δ _ = Δ (ψ _)
    rw [hg.gluing _ _ _ one_ne_zero]
    simp [exchangeCircles]
  -- a marked component links its partner
  have hpartner : ∀ c, P c → w (some c) (some (π' c)) ≠ 0 := fun c hc h0 => by
    obtain ⟨E, hE, hEm⟩ := exists_winds_meridian_of_isOpenEmbedding (hg.newTube_isOpenEmbedding c)
    have hψ : MapsTo ψ U (coreCircle (σ c))ᶜ := fun q hq =>
      hg.map_notMem_core (hUρ hq) c
    have hΔ : ContinuousOn (E ∘ ψ) U :=
      hE.comp (hg.contMDiffOn.continuousOn.mono hUρ) hψ
    obtain ⟨b, hb⟩ := exists_winds
      (f := fun t => (E ∘ ψ) (ρ (π' c) (1, (Circle.exp t : ℂ))))
      (hΔ.comp_continuous ((hg.link.tube _).isOpenEmbedding.continuous.comp (by fun_prop))
        fun t => hoff (some (π' c)) _ (Circle.coe_ne_zero _)) (by simp)
    have := key hΔ c hc hb (hσlon E c hEm)
    rw [h0, mul_zero] at this
    omega
  -- the map after the surgery
  have hψU : MapsTo ψ U (coreCircle (ψ ∘ τ))ᶜ := fun q hq ⟨z, hz⟩ =>
    hUk none hq ⟨z, hg.injOn (hτU _) (hUρ hq) hz⟩
  set G : SphereThree → Circle := F' ∘ ψ
  have hG : ContinuousOn G U := hF'.comp (hg.contMDiffOn.continuousOn.mono hUρ) hψU
  choose a ha using fun k => exists_winds (f := fun t => G (ρ' k (1, (Circle.exp t : ℂ))))
    (hG.comp_continuous ((hρ.tube k).isOpenEmbedding.continuous.comp (by fun_prop))
      fun t => hoff k _ (Circle.coe_ne_zero _)) (by simp)
  have hG₀ : ∀ c, Winds (fun t => G (ρ c (Circle.exp t, 1))) 0 := fun c => by
    have hσ : ∀ x : ℂ, σ c (1, x) ∈ (coreCircle (ψ ∘ τ))ᶜ := fun x ⟨z, hz⟩ => by
      by_cases hx : x = 0
      · subst hx
        exact hg.map_notMem_core (hτU (z, 0)) c ⟨1, hz.symm⟩
      · rw [hg.newTube_eq _ hx] at hz
        exact disjoint_left.1 (hdis c) (mem_range_self _)
          ⟨_, (hg.injOn (hτU _)
            (hUρ (hoff (some c) _ (exchangeCircles_snd_ne_zero hx))) hz).symm⟩
    refine hσlon F' c (Winds.of_homotopy
      (fun v : ℝ × ℝ => F' (σ c (1, (v.2 : ℂ) * (Circle.exp v.1 : ℂ))))
      (hF'.comp_continuous ((hg.newTube_isOpenEmbedding _).continuous.comp (by fun_prop))
        fun v => hσ _)
      (fun r => by simp) (f := fun _ => F' (σ c (1, 0))) (fun t => by simp)
      (fun t => by simp) (winds_const _))
  have hdie : ∀ c, P c → a (some (π' c)) = 0 := fun c hc =>
    (mul_eq_zero.1 (key hG c hc (ha (some (π' c))) (hG₀ c)).symm).resolve_right (hpartner c hc)
  rw [hρ.winds_eq_sum (hlonper none) (hlonU none) hΦ hΦm hG ha (hw none)
      (m := m') hF'l, Finset.sum_eq_single none (fun k _ hk => ?_) (by simp),
    (ha none).unique hF'm, one_mul]
  · exact (hw none none).unique hFl
  · rcases k with _ | k
    · exact absurd rfl hk
    · rcases hcover k with hc | hc
      · rw [(hw none (some k)).unique (hK k hc (Θ k) (hΘc k)), mul_zero]
      · have := hdie _ hc
        rw [hπ] at this
        rw [this, zero_mul]

end Canon

end
