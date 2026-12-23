import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.MeridianWindings

/-!
# Framings survive surgery on Y-graphs

If surgery on a family of Y-graphs in the sphere gives the sphere back, a component outside the
handlebodies keeps its framing number. Indeed an ellipse links nothing but its leaf, so the
meridians of the leaves die after the surgery, and the component does not link the ellipses.

## Main results

* `Canon.YGraphSurgery.winds_longitude_of_gluing`
* `Canon.YGraphSurgery.framing_eq_of_gluing`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon.YGraphSurgery

open BorromeanTubes
open UnknotTube (V)

/-- Between two injective loops with the same image, winding zero passes from one to the other. -/
theorem winds_zero_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X] {α β : C(Circle, X)}
    (hβ : Injective β) (hαβ : range α ⊆ range β) {f : X → Circle}
    (h : Winds (fun t => f (β (Circle.exp t))) 0) :
    Winds (fun t => f (α (Circle.exp t))) 0 := by
  obtain ⟨L, hL, hd⟩ := h
  let u := (β.continuous.isClosedEmbedding hβ).isEmbedding.toHomeomorph
  let φ : C(ℝ, Circle) :=
    ⟨fun t => u.symm ⟨α (Circle.exp t), hαβ (mem_range_self _)⟩,
      u.symm.continuous.comp ((α.continuous.comp Circle.exp.continuous).subtype_mk _)⟩
  have hφ : ∀ t, β (φ t) = α (Circle.exp t) := fun t =>
    congrArg Subtype.val (u.apply_symm_apply ⟨α (Circle.exp t), hαβ (mem_range_self _)⟩)
  have hper : φ (2 * π) = φ 0 := hβ (by simp [hφ])
  obtain ⟨d, A, hA, hAd⟩ := exists_winding φ hper
  have hp : Periodic L (2 * π) := fun t => by
    have hc := Circle.isCoveringMap_exp.const_of_comp (g := fun s => L (s + 2 * π) - L s)
      (by fun_prop) (fun a b => by simp [Circle.exp_sub, hL, Circle.exp_add]) t 0
    simp only [zero_add, Int.cast_zero, mul_zero] at hc hd
    linarith
  refine ⟨L.comp A, fun t => ?_, ?_⟩
  · show Circle.exp (L (A t)) = _
    refine (hL _).trans ?_
    show f (β (Circle.exp (A t))) = _
    rw [hA, hφ]
  · show L (A (2 * π)) - L (A 0) = _
    rw [show A (2 * π) = A 0 + (d : ℝ) * (2 * π) by linarith, hp.int_mul d, sub_self]
    simp

/-- Off a set that a tube misses, winding zero passes from the core of the tube to its longitude
and back. -/
theorem winds_core_iff {X : Type*} [TopologicalSpace X] {τ : Circle × ℂ → X} (hτ : Continuous τ)
    {f : X → Circle} {U : Set X} (hf : ContinuousOn f U) (hU : ∀ p, τ p ∈ U) {n : ℤ} :
    Winds (fun t => f (τ (Circle.exp t, 0))) n ↔ Winds (fun t => f (τ (Circle.exp t, 1))) n := by
  constructor <;> intro h
  · exact Winds.of_homotopy (fun v : ℝ × ℝ => f (τ (Circle.exp v.1, (v.2 : ℂ))))
      (hf.comp_continuous (hτ.comp (by fun_prop)) fun v => hU _)
      (fun r => by simp) (fun t => by simp) (fun t => by simp) h
  · exact Winds.of_homotopy (fun v : ℝ × ℝ => f (τ (Circle.exp v.1, ((1 - v.2 : ℝ) : ℂ))))
      (hf.comp_continuous (hτ.comp (by fun_prop)) fun v => hU _)
      (fun r => by simp) (fun t => by simp) (fun t => by simp) h

variable {ι : Type*} [Finite ι] {e : ι → V → SphereThree}
  (h : IsStandardYGraphTubes standardTubes) {σ : ι × Bool × Fin 3 → Circle × ℂ → SphereThree}
  {ψ : SphereThree → SphereThree} {τ : Circle × ℂ → SphereThree}
  {θ : Bool × Fin 3 → Circle × ℂ → V}

include h

/-- Surgery on a family of Y-graphs in the sphere, along any standard tubes, that gives the
sphere back keeps the winding on the longitude of a tube whose core avoids the handlebodies, for
maps that wind once on its meridian. -/
theorem winds_longitude_of_gluing (hθ : IsStandardYGraphTubes θ)
    (he : IsYGraphFamily (ManifoldOrientation.sphere 3) e)
    (hg : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c : ι × Bool × Fin 3 => e c.1 ∘ θ c.2) σ ψ)
    (ht : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle τ) τ)
    (hdis : ∀ c : ι × Bool × Fin 3, Disjoint (range τ) (range (e c.1 ∘ θ c.2)))
    (hK : ∀ a, Disjoint (coreCircle τ) (e a '' yGraphDomain))
    {F F' : SphereThree → Circle} (hF : ContinuousOn F (coreCircle τ)ᶜ)
    (hF' : ContinuousOn F' (coreCircle (ψ ∘ τ))ᶜ)
    (hFm : Winds (fun t => F (τ (1, (Circle.exp t : ℂ)))) 1)
    (hF'm : Winds (fun t => F' (ψ (τ (1, (Circle.exp t : ℂ))))) 1) {m m' : ℤ}
    (hFl : Winds (fun t => F (τ (Circle.exp t, 1))) m)
    (hF'l : Winds (fun t => F' (ψ (τ (Circle.exp t, 1)))) m') : m' = m := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hs := isFramedLinkTubes_familyTubes h he
  let τθ : ι × Bool × Fin 3 → Circle × ℂ → SphereThree := fun c => e c.1 ∘ θ c.2
  have hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) τθ := hg.link
  have hcore : ∀ c, coreCircle (τθ c) = coreCircle (familyTubes e c) := fun c => by
    obtain ⟨ht', -⟩ := (hθ.1 c.2).1
    rw [coreCircle_familyTubes h, ← ht'.range_core, ← range_comp]
    rfl
  let ρ : Option (ι × Bool × Fin 3) → Circle × ℂ → SphereThree := fun k => k.elim τ τθ
  have hρ : IsFramedLinkTubes (ManifoldOrientation.sphere 3) ρ := by
    refine ⟨fun k => ?_, fun i k hik => ?_, inferInstance⟩
    · rcases k with _ | c
      exacts [ht, hl.tube c]
    · rcases i with _ | i <;> rcases k with _ | k
      exacts [absurd rfl hik, hdis k, (hdis i).symm, hl.disjoint fun q => hik (congrArg some q)]
  set U : Set SphereThree := (⋃ k, coreCircle (ρ k))ᶜ with hU
  have hoff : ∀ k (p : Circle × ℂ), p.2 ≠ 0 → ρ k p ∈ U := fun k p hp hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    by_cases hik : i = k
    · subst hik
      exact hp (congrArg Prod.snd ((hρ.tube i).isOpenEmbedding.injective hz)).symm
    · exact disjoint_left.1 (hρ.disjoint hik) ⟨_, hz⟩ (mem_range_self p)
  have hUk : ∀ k, U ⊆ (coreCircle (ρ k))ᶜ := fun k =>
    compl_subset_compl.2 (subset_iUnion (fun j => coreCircle (ρ j)) k)
  have hUs : ∀ c, U ⊆ (coreCircle (familyTubes e c))ᶜ := fun c => hcore c ▸ hUk (some c)
  have hτU : ∀ p, τ p ∈ (⋃ c, coreCircle (τθ c))ᶜ := fun p hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hdis c) (mem_range_self p) (coreCircle_subset_range _ hc)
  have hUfam : U ⊆ (⋃ c, coreCircle (τθ c))ᶜ :=
    compl_subset_compl.2 (iUnion_subset fun c => subset_iUnion_of_subset (some c) subset_rfl)
  have hψU : MapsTo ψ U (coreCircle (ψ ∘ τ))ᶜ := fun q hq ⟨z, hz⟩ =>
    hUk none hq ⟨z, hg.injOn (hτU _) (hUfam hq) hz⟩
  set G : SphereThree → Circle := F' ∘ ψ
  have hG : ContinuousOn G U := hF'.comp (hg.contMDiffOn.continuousOn.mono hUfam) hψU
  -- windings on the meridians and the longitudes
  let μ : Option (ι × Bool × Fin 3) → ℝ → SphereThree := fun k t => ρ k (1, (Circle.exp t : ℂ))
  let Loop := {γ : C(ℝ, SphereThree) // γ (2 * π) = γ 0 ∧ ∀ t, γ t ∈ U}
  let lon : Option (ι × Bool × Fin 3) → Loop := fun k =>
    ⟨⟨fun t => ρ k (Circle.exp t, 1), (hρ.tube k).isOpenEmbedding.continuous.comp (by fun_prop)⟩,
      by simp, fun t => hoff k _ one_ne_zero⟩
  let std : ι × Bool × Fin 3 → Loop := fun c =>
    ⟨⟨fun t => familyTubes e c (Circle.exp t, 1),
      (hs.tube c).isOpenEmbedding.continuous.comp (by fun_prop)⟩, by simp, fun t hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        rcases i with _ | d
        · exact disjoint_left.1 (hK c.1) hi ⟨_, (h.1 c.2).2 (mem_range_self _), rfl⟩
        · change _ ∈ coreCircle (τθ d) at hi
          rw [hcore] at hi
          by_cases hdc : d = c
          · subst hdc
            obtain ⟨z, hz⟩ := hi
            exact one_ne_zero (congrArg Prod.snd ((hs.tube d).isOpenEmbedding.injective hz)).symm
          · exact disjoint_left.1 (hs.disjoint hdc) (coreCircle_subset_range _ hi)
              (mem_range_self _)⟩
  have hμ : ∀ {f : SphereThree → Circle}, ContinuousOn f U →
      ∀ k, ∃ a, Winds (fun t => f (μ k t)) a := fun hf k =>
    exists_winds (hf.comp_continuous
      ((hρ.tube k).isOpenEmbedding.continuous.comp (by fun_prop)) fun t => hoff k _
        (Circle.coe_ne_zero _)) (by simp [μ])
  choose a ha using hμ hG
  choose Θ hΘc hΘm using fun c => (hl.tube c).exists_winds_meridian
  let Φ : Option (ι × Bool × Fin 3) → SphereThree → Circle := fun k => k.elim F Θ
  have hΦ : ∀ k, ContinuousOn (Φ k) (coreCircle (ρ k))ᶜ := by
    rintro (_ | c)
    exacts [hF, hΘc c]
  have hΦm : ∀ k, Winds (fun t => Φ k (μ k t)) 1 := by
    rintro (_ | c)
    exacts [hFm, hΘm c]
  choose w hw using fun (γ : Loop) k => exists_winds (f := fun t => Φ k (γ.1 t))
    (((hΦ k).mono (hUk k)).comp_continuous γ.1.continuous γ.2.2) (by rw [γ.2.1])
  have hsum : ∀ (γ : Loop) {Δ : SphereThree → Circle}, ContinuousOn Δ U →
      ∀ {α : Option (ι × Bool × Fin 3) → ℤ}, (∀ k, Winds (fun t => Δ (μ k t)) (α k)) →
      ∀ {n : ℤ}, Winds (fun t => Δ (γ.1 t)) n → n = ∑ k, α k * w γ k := fun γ _ hΔ _ hα _ hn =>
    hρ.winds_eq_sum γ.2.1 γ.2.2 hΦ hΦm hΔ hα (hw γ) hn
  -- a map off one component winds like a multiple of the meridian map there
  have hone : ∀ (c : ι × Bool × Fin 3) (E : SphereThree → Circle),
      ContinuousOn E (coreCircle (familyTubes e c))ᶜ → ∃ b : ℤ, ∀ (γ : Loop) {n : ℤ},
        Winds (fun t => E (γ.1 t)) n → n = b * w γ (some c) := fun c E hE => by
    have hE' : ContinuousOn E (coreCircle (τθ c))ᶜ := hcore c ▸ hE
    have hEU : ContinuousOn E U := hE'.mono (hUk (some c))
    obtain ⟨b, hb⟩ := hμ hEU (some c)
    refine ⟨b, fun γ n hn => ?_⟩
    rw [hsum γ hEU (α := Pi.single (some c) b) (fun k => ?_) hn]
    · simp [Pi.single_apply]
    by_cases hk : k = some c
    · subst hk
      simpa using hb
    · rw [Pi.single_eq_of_ne hk]
      exact winds_meridian_of_disjoint (hρ.tube k).isOpenEmbedding.continuous hE'
        ((hρ.disjoint hk).mono_right (coreCircle_subset_range _))
  -- the longitude of the tube does not link the ellipses
  have hellipse : ∀ g j, w (lon none) (some (g, false, j)) = 0 := fun g j => by
    obtain ⟨E, hE, hE1, -, hEw⟩ := exists_ellipse_windings h he (g, j)
    obtain ⟨b, hb⟩ := hone _ E hE
    have h₁ := hb (std (g, true, j)) (hEw (g, true, j))
    rw [if_pos ⟨rfl, rfl, rfl⟩] at h₁
    have h₀ : Winds (fun t => E (τ (Circle.exp t, 1))) 0 := by
      refine (winds_core_iff ht.isOpenEmbedding.continuous
        (U := (coreCircle (τθ (g, false, j)))ᶜ) (hcore (g, false, j) ▸ hE)
        fun p hm => disjoint_left.1 (hdis _) (mem_range_self p)
          (coreCircle_subset_range _ hm)).1 ?_
      simp only [fun t => hE1 _ fun hm => disjoint_left.1 (hK g) ⟨Circle.exp t, rfl⟩ hm]
      exact winds_const 1
    refine (mul_eq_zero.1 (hb (lon none) h₀).symm).resolve_left fun hb0 => ?_
    rw [hb0, zero_mul] at h₁
    omega
  -- winding zero passes between the standard longitudes and the others
  have htr : ∀ (c d : ι × Bool × Fin 3), c ≠ d → ∀ {f : SphereThree → Circle},
      ContinuousOn f (coreCircle (familyTubes e c))ᶜ →
      (Winds (fun t => f ((std d).1 t)) 0 ↔ Winds (fun t => f ((lon (some d)).1 t)) 0) := by
    intro c d hcd f hf
    have hθd : ∀ p, τθ d p ∈ (coreCircle (familyTubes e c))ᶜ := fun p hm => by
      rw [← hcore] at hm
      exact disjoint_left.1 (hl.disjoint hcd) (coreCircle_subset_range _ hm) (mem_range_self p)
    have hsd : ∀ p, familyTubes e d p ∈ (coreCircle (familyTubes e c))ᶜ := fun p hm =>
      disjoint_left.1 (hs.disjoint hcd) (coreCircle_subset_range _ hm) (mem_range_self p)
    refine (winds_core_iff (hs.tube d).isOpenEmbedding.continuous hf hsd).symm.trans ?_
    refine Iff.trans ?_ (winds_core_iff (hl.tube d).isOpenEmbedding.continuous hf hθd)
    let A : C(Circle, SphereThree) := ⟨fun z => familyTubes e d (z, 0),
      (hs.tube d).isOpenEmbedding.continuous.comp (by fun_prop)⟩
    let B : C(Circle, SphereThree) := ⟨fun z => τθ d (z, 0),
      (hl.tube d).isOpenEmbedding.continuous.comp (by fun_prop)⟩
    have hr : range B = range A := hcore d
    exact ⟨winds_zero_of_range_eq (α := B) (β := A) (fun p q e' => congrArg Prod.fst
        ((hs.tube d).isOpenEmbedding.injective e')) hr.subset,
      winds_zero_of_range_eq (α := A) (β := B) (fun p q e' => congrArg Prod.fst
        ((hl.tube d).isOpenEmbedding.injective e')) hr.symm.subset⟩
  -- the meridians of the leaves die
  have hleaf : ∀ g j, a (some (g, true, j)) = 0 := fun g j => by
    set i : ι × Bool × Fin 3 := (g, false, j) with hi
    have hG₀ : Winds (fun t => G ((lon (some i)).1 t)) 0 := by
      have hσ : ∀ x : ℂ, σ i (1, x) ∈ (coreCircle (ψ ∘ τ))ᶜ := fun x ⟨z, hz⟩ => by
        by_cases hx : x = 0
        · subst hx
          exact hg.map_notMem_core (hτU (z, 0)) i ⟨1, hz.symm⟩
        · rw [hg.newTube_eq _ hx] at hz
          exact disjoint_left.1 (hdis i) (mem_range_self _)
            ⟨_, (hg.injOn (hτU _)
              (hUfam (hoff (some i) _ (exchangeCircles_snd_ne_zero hx))) hz).symm⟩
      refine Winds.of_homotopy (fun v : ℝ × ℝ =>
          F' (σ i (1, (v.2 : ℂ) * (Circle.exp v.1 : ℂ))))
        (hF'.comp_continuous ((hg.newTube_isOpenEmbedding _).continuous.comp (by fun_prop))
          fun v => hσ _)
        (fun r => by simp) (f := fun _ => F' (σ i (1, 0))) (fun t => by simp)
        (fun t => ?_) (winds_const _)
      show _ = F' (ψ (τθ i (Circle.exp t, 1)))
      rw [hg.gluing _ _ _ one_ne_zero]
      simp [exchangeCircles]
    have hwK : w (lon (some i)) none = 0 := by
      let cl : ℝ → ℝ := fun r => max 0 (min 1 r)
      have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hclc : Continuous cl := by fun_prop
      obtain ⟨hto, -⟩ := (hθ.1 (false, j)).1
      let p : ℝ → V := fun t => θ (false, j) (Circle.exp t, 0)
      have hpc : Continuous p := hto.isOpenEmbedding.continuous.comp (by fun_prop)
      have hd : ∀ t r, cl r • p t ∈ yGraphDomain := fun t r => by
        obtain ⟨h₁, h₂⟩ : p t ∈ yGraphComponent (false, j) :=
          hto.range_core ▸ mem_range_self (Circle.exp t)
        refine (disc_point (j := j) ?_ (by simp [h₂])).1
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc (cl r * p t j) ^ 2 / 4 + (cl r * p t (j + 1)) ^ 2
            = cl r ^ 2 * (p t j ^ 2 / 4 + p t (j + 1) ^ 2) := by ring
          _ ≤ 1 := by rw [h₁, mul_one]; exact pow_le_one₀ (hcl r).1 (hcl r).2
      refine (hw (lon (some i)) none).unique ((winds_core_iff
        (hl.tube i).isOpenEmbedding.continuous hF fun q hm => disjoint_left.1 (hdis i)
          (coreCircle_subset_range _ hm) (mem_range_self _)).1 ?_)
      refine Winds.of_homotopy (fun v : ℝ × ℝ => F (e g (cl v.2 • p v.1)))
        (hF.comp_continuous ?_ fun v hm => disjoint_left.1 (hK g) hm ⟨_, hd _ _, rfl⟩)
        (fun r => by simp [p]) (f := fun _ => F (e g 0)) (fun t => by simp [cl])
        (fun t => by simp [cl, p, τθ, i]) (winds_const _)
      exact continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (g := e g)
        ((he.yGraph g).isLocalDiffeomorphAt _ (hd _ _)).contMDiffAt.continuousAt
        ((hclc.comp continuous_snd).smul (hpc.comp continuous_fst)).continuousAt
    have hwE : ∀ g' j', w (lon (some i)) (some (g', false, j')) = 0 := fun g' j' => by
      obtain ⟨E, hE, -, hdisc, hEw⟩ := exists_ellipse_windings h he (g', j')
      obtain ⟨b, hb⟩ := hone _ E hE
      have h₁ := hb (std (g', true, j')) (hEw (g', true, j'))
      rw [if_pos ⟨rfl, rfl, rfl⟩] at h₁
      have h₂ : Winds (fun t => E ((lon (some i)).1 t)) 0 := by
        by_cases hown : (g', false, j') = i
        · obtain ⟨rfl, rfl⟩ : g' = g ∧ j' = j := by simpa [i] using hown
          obtain ⟨hto, hnull⟩ := (hθ.1 (false, j')).1
          let π' : C(↥(yGraphComponent (false, j'))ᶜ, Circle) :=
            ⟨fun p => discAngle j' p.1, continuous_iff_continuousAt.2 fun p =>
              (continuousAt_discAngle p.2).comp continuous_subtype_val.continuousAt⟩
          obtain ⟨l, hl'⟩ := exists_lift_of_isNullHomologousCurve hnull π'
          refine ⟨⟨fun t => l (Circle.exp t), by fun_prop⟩, fun t => ?_, by simp⟩
          exact (hl' _).trans (hdisc _ ((hθ.1 (false, j')).2 ⟨_, rfl⟩)
            (hto.longitude (Circle.exp t)).2).symm
        · refine (htr _ i hown hE).1 ?_
          have := hEw i
          rwa [if_neg (by simp [i])] at this
      refine (mul_eq_zero.1 (hb _ h₂).symm).resolve_left fun hb0 => ?_
      rw [hb0, zero_mul] at h₁
      omega
    have hwF : ∀ g' j', (g = g' ∧ j = j') ↔ w (lon (some i)) (some (g', true, j')) ≠ 0 :=
        fun g' j' => by
      obtain ⟨E, hE, hEw⟩ := exists_leaf_windings h he (g', j')
      obtain ⟨b, hb⟩ := hone _ E hE
      have h₁ := hb (std (g', false, j')) (hEw g' j')
      rw [if_pos ⟨rfl, rfl⟩] at h₁
      have hb0 : b ≠ 0 := fun hb0 => by rw [hb0, zero_mul] at h₁; omega
      have hiff := htr (g', true, j') i (by simp [i]) hE
      constructor
      · intro hc hw0
        obtain ⟨n, hn⟩ := exists_winds (f := fun t => E ((lon (some i)).1 t))
          ((hE.mono (hUs _)).comp_continuous (lon (some i)).1.continuous (lon (some i)).2.2)
          (by rw [(lon (some i)).2.1])
        obtain rfl : n = 0 := by rw [hb _ hn, hw0, mul_zero]
        have := (hiff.2 hn).unique (hEw g j)
        rw [if_pos hc] at this
        omega
      · intro hne
        by_contra hc
        have := hEw g j
        rw [if_neg hc] at this
        exact hne ((mul_eq_zero.1 (hb _ (hiff.1 this)).symm).resolve_left hb0)
    have key := hsum (lon (some i)) hG ha hG₀
    rw [Finset.sum_eq_single (some (g, true, j)) (fun k _ hk => ?_) (by simp)] at key
    · exact (mul_eq_zero.1 key.symm).resolve_right ((hwF g j).1 ⟨rfl, rfl⟩)
    · rcases k with _ | ⟨g', _ | _, j'⟩
      · rw [hwK, mul_zero]
      · rw [hwE, mul_zero]
      · rw [not_not.1 ((hwF g' j').not.1 fun hc => hk (by rw [hc.1, hc.2])), mul_zero]
  have key := hsum (lon none) hG ha (show Winds (fun t => G ((lon none).1 t)) m' from hF'l)
  rw [Finset.sum_eq_single none (fun k _ hk => ?_) (by simp)] at key
  · rw [key, (ha none).unique hF'm, one_mul]
    exact (hw (lon none) none).unique hFl
  · rcases k with _ | ⟨g', _ | _, j'⟩
    · exact absurd rfl hk
    · rw [hellipse, mul_zero]
    · rw [hleaf, zero_mul]

open Link.IsOpenTubeFamily (sphereTube)

/-- Surgery on a family of Y-graphs in the sphere that gives the sphere back carries a component
outside the handlebodies, with its tube, to a component with the same framing number. -/
theorem framing_eq_of_gluing (hθ : IsStandardYGraphTubes θ)
    (he : IsYGraphFamily (ManifoldOrientation.sphere 3) e)
    (hg : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c : ι × Bool × Fin 3 => e c.1 ∘ θ c.2) σ ψ)
    {L L' : Link} {T : Fin L.numComponents → ℝ × ℂ → V}
    {T' : Fin L'.numComponents → ℝ × ℂ → V} {n : Fin L.numComponents → ℤ}
    {n' : Fin L'.numComponents → ℤ} (hT : L.HasTubeFramings T n) (hT' : L'.HasTubeFramings T' n')
    {i : Fin L.numComponents} {i' : Fin L'.numComponents}
    (ho : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i))
    (ho' : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T' i'))
      (sphereTube T' i'))
    (hK : ∀ a, Disjoint (toSphereThree '' range (L.curve i)) (e a '' yGraphDomain))
    (hdis : ∀ c : ι × Bool × Fin 3, Disjoint (range (sphereTube T i)) (range (e c.1 ∘ θ c.2)))
    (hψ : sphereTube T' i' = ψ ∘ sphereTube T i) : n' i' = n i := by
  have hcore : coreCircle (sphereTube T i) ⊆ toSphereThree '' range (L.curve i) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
    refine ⟨_, ⟨p.1, rfl⟩, congrArg toSphereThree ?_⟩
    rw [← hp, Link.onSolidTorus_tubeCover (hT.1.periodic i), ← hT.1.core i p.1,
      show p = (p.1, (0 : ℂ)) from Prod.ext rfl (congrArg Prod.snd hp :)]
  obtain ⟨F, hF, hFm⟩ := ho.exists_winds_meridian
  obtain ⟨F', hF', hF'm⟩ := ho'.exists_winds_meridian
  have hne : ∀ {L : Link} {T : Fin L.numComponents → ℝ × ℂ → V} (hT : L.IsOpenTubeFamily T)
      (i : Fin L.numComponents) (t : ℝ),
      sphereTube T i (Circle.exp t, 1) ∈ (coreCircle (sphereTube T i))ᶜ :=
    fun hT i t ⟨w, hw⟩ => one_ne_zero (congrArg Prod.snd (hT.sphereTube_eq hw).2).symm
  obtain ⟨m, hm⟩ := exists_winds (f := fun t => F (sphereTube T i (Circle.exp t, 1)))
    (hF.comp_continuous ((hT.1.isOpenEmbedding_sphereTube i).continuous.comp (by fun_prop))
      (hne hT.1 i)) (by simp)
  obtain ⟨m', hm'⟩ := exists_winds (f := fun t => F' (sphereTube T' i' (Circle.exp t, 1)))
    (hF'.comp_continuous ((hT'.1.isOpenEmbedding_sphereTube i').continuous.comp (by fun_prop))
      (hne hT'.1 i')) (by simp)
  rw [← hT.winds_longitude_eq i ho hF hFm hm, ← hT'.winds_longitude_eq i' ho' hF' hF'm hm']
  rw [hψ] at hF' hF'm hm'
  exact winds_longitude_of_gluing h hθ he hg ho hdis (fun a => (hK a).mono_left hcore) hF hF' hFm
    hF'm hm hm'

end Canon.YGraphSurgery

end
