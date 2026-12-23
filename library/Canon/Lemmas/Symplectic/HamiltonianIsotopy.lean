/-
Exact Hamiltonian isotopies are smooth families of diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.Symplectic.HamiltonianField

/-!
# Exact Hamiltonian isotopies are smooth families of diffeomorphisms

The flow of a smooth time-dependent field on a subset of a vector space, by bijections of the
subset, is smooth, and so is the family of the inverse maps.  For the Hamiltonian field of a
function on a symplectic submanifold this makes an exact Hamiltonian isotopy a smooth family of
diffeomorphisms.

## Main results

* `EmbeddedKahler.exists_smooth_inverse_of_isSolution`: flows on subsets.
* `EmbeddedKahler.exists_evolution_eqOn`: flows on compact subsets come from the whole space.
* `EmbeddedKahler.exists_field_isExactHamiltonianIsotopy_iff`: exact Hamiltonian isotopies.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedKahler

section Flow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Y W : Set V}
  {X : ℝ × V → V} {Φ : ℝ → V → V}

/-- Two solutions in an open set where the field is smooth agree if they meet at one time. -/
theorem eqOn_of_isSolution_of_eq (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W)) {f g : ℝ → V}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ W ∧ HasDerivWithinAt f (X (s, f s)) (Icc 0 1) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ W ∧ HasDerivWithinAt g (X (s, g s)) (Icc 0 1) s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : f t = g t) : EqOn f g (Icc 0 1) := by
  have hfc : ContinuousOn f (Icc 0 1) := fun s hs => (hf s hs).2.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 1) := fun s hs => (hg s hs).2.continuousWithinAt
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := SeidelSmith.exists_cutoff (isOpen_univ.prod hW)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc)))
    (prod_mono (subset_univ _) (union_subset (image_subset_iff.2 fun s hs => (hf s hs).1)
      (image_subset_iff.2 fun s hs => (hg s hs).1)))
  obtain ⟨K, hK⟩ := ((SeidelSmith.contDiff_smul_of_tsupport_subset (isOpen_univ.prod hW) hχ hχs
    hX).of_le (by simp)).lipschitzWith_of_hasCompactSupport hχc.smul_right one_ne_zero
  have hχ' := hχ1.self_of_nhdsSet
  have hv : ∀ s, LipschitzOnWith K (fun x => χ (s, x) • X (s, x)) univ := fun s => by
    have h := hK.comp (LipschitzWith.prodMk_left s)
    rw [mul_one] at h
    exact h.lipschitzOnWith
  have hf' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (χ (s, f s) • X (s, f s)) (Icc 0 1) s :=
    fun s hs => by
      rw [hχ' (s, f s) ⟨hs, .inl ⟨s, hs, rfl⟩⟩, one_smul]
      exact (hf s hs).2
  have hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (χ (s, g s) • X (s, g s)) (Icc 0 1) s :=
    fun s hs => by
      rw [hχ' (s, g s) ⟨hs, .inr ⟨s, hs, rfl⟩⟩, one_smul]
      exact (hg s hs).2
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  refine EqOn.union ?_ ?_
  · have hs : ∀ {s}, s ∈ Ioc 0 t → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have hn : ∀ {s}, s ∈ Ioc 0 t → Icc (0 : ℝ) 1 ∈ 𝓝[≤] s := fun {s} h =>
      mem_of_superset (Icc_mem_nhdsLE_of_mem h) (Icc_subset_Icc_right ht.2)
    exact ODE_solution_unique_of_mem_Icc_left (v := fun s x => χ (s, x) • X (s, x))
      (fun s _ => hv s) (hfc.mono (Icc_subset_Icc_right ht.2))
      (fun s h => (hf' s (hs h)).mono_of_mem_nhdsWithin (hn h)) (fun _ _ => trivial)
      (hgc.mono (Icc_subset_Icc_right ht.2))
      (fun s h => (hg' s (hs h)).mono_of_mem_nhdsWithin (hn h)) (fun _ _ => trivial) h
  · have hs : ∀ {s}, s ∈ Ico t 1 → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨ht.1.trans hs.1, hs.2.le⟩
    have hn : ∀ {s}, s ∈ Ico t 1 → Icc (0 : ℝ) 1 ∈ 𝓝[≥] s := fun {s} h =>
      mem_of_superset (Icc_mem_nhdsGE_of_mem h) (Icc_subset_Icc_left ht.1)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s x => χ (s, x) • X (s, x))
      (fun s _ => hv s) (hfc.mono (Icc_subset_Icc_left ht.1))
      (fun s h => (hf' s (hs h)).mono_of_mem_nhdsWithin (hn h)) (fun _ _ => trivial)
      (hgc.mono (Icc_subset_Icc_left ht.1))
      (fun s h => (hg' s (hs h)).mono_of_mem_nhdsWithin (hn h)) (fun _ _ => trivial) h

/-- A smooth field on an open set has an evolution of the whole space that carries along the
solutions near a compact subset. -/
theorem exists_evolution_of_isCompact (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W))
    {K : Set V} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (G : Set V) (Θ : ℝ → ℝ → V → V), IsOpen G ∧ K ⊆ G ∧ G ⊆ W ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => Θ p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s s y = y) ∧ (∀ r s t y, Θ s t (Θ r s y) = Θ r t y) ∧
      (∀ s t y, Θ s t y ∈ G → HasDerivAt (fun r => Θ s r y) (X (t, Θ s t y)) t) ∧
      ∀ f : ℝ → V, (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ G ∧ HasDerivWithinAt f (X (s, f s)) (Icc 0 1) s) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f t = Θ s t (f s) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := SeidelSmith.exists_cutoff hW hK hKW
  obtain ⟨G, hG, hKG, hGχ⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hX' := contDiff_smul_snd hW hχ hχs hX
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘt⟩ := SeidelSmith.exists_evolution hX' hχc.isCompact fun s y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨G, Θ, hG, hKG, fun x hx => hχs (subset_tsupport χ (by simp [hGχ x hx])), hΘ, hΘ0, hΘt,
    fun s t y h => by simpa [hGχ _ h] using hΘd s t y, fun f hf s hs => ?_⟩
  exact eqOn_of_isSolution_of_eq isOpen_univ hX'.contDiffOn (fun t ht => ⟨trivial, by
    simpa [hGχ _ (hf t ht).1] using (hf t ht).2⟩)
    (fun t _ => ⟨trivial, (hΘd s t _).hasDerivWithinAt⟩) hs (hΘ0 s _).symm

/-- Near one trajectory the flow on the subset is the evolution of a field on the whole space. -/
theorem exists_evolution_eq (hW : IsOpen W) (hYW : Y ⊆ W) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W))
    (hΦ : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
      Φ s y ∈ Y ∧ HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s)
    {x₀ : V} (hx₀ : x₀ ∈ Y) :
    ∃ Θ : ℝ → ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => Θ p.1 p.2.1 p.2.2) ∧
      ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × V in 𝓝 (s₀, Φ s₀ x₀), p.1 ∈ Icc (0 : ℝ) 1 →
        ∀ x ∈ Y, Φ p.1 x = p.2 → ∀ r ∈ Icc (0 : ℝ) 1, Φ r x = Θ p.1 r p.2 := by
  have hc : IsCompact ((fun r => Φ r x₀) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn fun s hs => (hΦ x₀ hx₀ s hs).2.continuousWithinAt
  obtain ⟨G, Θ, hG, hCG, hGW, hΘ, hΘ0, -, hd, hΘf⟩ := exists_evolution_of_isCompact hW hX hc
    (image_subset_iff.2 fun s hs => hYW (hΦ x₀ hx₀ s hs).1)
  refine ⟨Θ, hΘ, fun s₀ hs₀ => ?_⟩
  have h1 := hΘf (fun r => Φ r x₀)
    (fun s hs => ⟨hCG (mem_image_of_mem _ hs), (hΦ x₀ hx₀ s hs).2⟩) s₀ hs₀
  have h2 : ∀ᶠ p : ℝ × V in 𝓝 (s₀, Φ s₀ x₀), ∀ r ∈ Icc (0 : ℝ) 1, Θ p.1 r p.2 ∈ G := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have h3 : Continuous fun q : (ℝ × V) × ℝ => Θ q.1.1 q.2 q.1.2 :=
      hΘ.continuous.comp (f := fun q : (ℝ × V) × ℝ => (q.1.1, q.2, q.1.2)) (by fun_prop)
    exact h3.continuousAt.eventually_mem (hG.mem_nhds (h1 r hr ▸ hCG ⟨r, hr, rfl⟩))
  filter_upwards [h2] with p hp hp1 x hx hxp
  refine eqOn_of_isSolution_of_eq hW hX (fun s hs => ⟨hYW (hΦ x hx s hs).1, (hΦ x hx s hs).2⟩)
    (fun s hs => ⟨hGW (hp s hs), (hd _ s _ (hp s hs)).hasDerivWithinAt⟩) hp1 ?_
  exact hxp.trans (hΘ0 _ _).symm

/-- **Flows on subsets.**  Bijections of a subset that carry its points along a smooth field form a
smooth family, and so do their inverses. -/
theorem exists_smooth_inverse_of_isSolution (hW : IsOpen W) (hYW : Y ⊆ W)
    (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W)) (h0 : ∀ y ∈ Y, Φ 0 y = y)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Φ s) Y Y)
    (hd : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s) :
    ContDiffOn ℝ ∞ (uncurry Φ) (Icc 0 1 ×ˢ Y) ∧ ∃ Ψ : ℝ → V → V,
      ContDiffOn ℝ ∞ (uncurry Ψ) (Icc 0 1 ×ˢ Y) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (Ψ s) Y Y ∧ InvOn (Ψ s) (Φ s) Y Y := by
  have h1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hΦ : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
      Φ s y ∈ Y ∧ HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s :=
    fun y hy s hs => ⟨(hb s hs).mapsTo hy, hd y hy s hs⟩
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (invFunOn (Φ s) Y) Y Y ∧
      InvOn (invFunOn (Φ s) Y) (Φ s) Y Y := fun s hs =>
    ⟨(hb s hs).surjOn.mapsTo_invFunOn, (hb s hs).invOn_invFunOn⟩
  refine ⟨fun p hp => ?_, fun s => invFunOn (Φ s) Y, fun p hp => ?_, hi⟩
  · obtain ⟨Θ, hΘ, h⟩ := exists_evolution_eq hW hYW hX hΦ hp.2
    have h2 := h 0 h1
    rw [h0 _ hp.2] at h2
    have h3 : Tendsto (fun q : ℝ × V => ((0 : ℝ), q.2)) (𝓝 p) (𝓝 (0, p.2)) :=
      (continuous_const.prodMk continuous_snd).tendsto p
    refine (hΘ.comp (f := fun q : ℝ × V => ((0 : ℝ), q.1, q.2))
      (by fun_prop)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h3.eventually h2), self_mem_nhdsWithin]
      with q hq hq'
    exact hq h1 q.2 hq'.2 (h0 _ hq'.2) q.1 hq'.1
  · obtain ⟨hx, -, hr⟩ := hi p.1 hp.1
    obtain ⟨Θ, hΘ, h⟩ := exists_evolution_eq hW hYW hX hΦ (hx hp.2)
    have h2 := h p.1 hp.1
    rw [hr hp.2] at h2
    refine (hΘ.comp (f := fun q : ℝ × V => (q.1, (0 : ℝ), q.2))
      (by fun_prop)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with q hq hq'
    obtain ⟨hx', -, hr'⟩ := hi q.1 hq'.1
    exact (h0 _ (hx' hq'.2)).symm.trans (hq hq'.1 _ (hx' hq'.2) (hr' hq'.2) 0 h1)

/-- **The flow of the ambient space.**  On a compact subset such a flow is the restriction of a
smooth evolution of the whole space. -/
theorem exists_evolution_eqOn (hW : IsOpen W) (hYW : Y ⊆ W) (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W))
    (h0 : ∀ y ∈ Y, Φ 0 y = y) (hb : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Φ s) Y Y)
    (hd : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s)
    {L : Set V} (hL : IsCompact L) (hLY : L ⊆ Y) :
    ∃ Θ : ℝ → ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => Θ p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s s y = y) ∧ (∀ r s t y, Θ s t (Θ r s y) = Θ r t y) ∧
      ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y = Θ 0 s y := by
  have hK : IsCompact (uncurry Φ '' Icc 0 1 ×ˢ L) := (isCompact_Icc.prod hL).image_of_continuousOn
    ((exists_smooth_inverse_of_isSolution hW hYW hX h0 hb hd).1.continuousOn.mono
      (prod_mono_right hLY))
  obtain ⟨G, Θ, -, hKG, -, hΘ, hΘ0, hΘt, -, hΘf⟩ := exists_evolution_of_isCompact hW hX hK
    (image_subset_iff.2 fun p hp => hYW ((hb p.1 hp.1).mapsTo (hLY hp.2)))
  refine ⟨Θ, hΘ, hΘ0, hΘt, fun y hy s hs => ?_⟩
  have h1 := hΘf (fun r => Φ r y) (fun s hs => ⟨hKG ⟨(s, y), ⟨hs, hy⟩, rfl⟩, hd y (hLY hy) s hs⟩) 0
    (left_mem_Icc.2 zero_le_one) s hs
  rwa [h0 y (hLY hy)] at h1

end Flow

/-- **Exact Hamiltonian isotopies.**  A smooth time-dependent function `H` on a symplectic
submanifold `Y` has a unique Hamiltonian vector field `X`, tangent to `Y` with `ω(X_s, ·) = dH_s`.
The exact Hamiltonian isotopies along `H` are the smooth one-parameter families of diffeomorphisms
`Φ_s` of `Y`, with inverses `Ψ_s`, that integrate it: `Φ_0` is the identity and `dΦ_s/ds = X_s`. -/
theorem exists_field_isExactHamiltonianIsotopy_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Y : Set E} (hY : IsSymplecticSubmanifold Y) {H : ℝ → E → ℝ}
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) :
    ∃ X : ℝ → E → E, ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ Y) ∧
      (∀ s, ∀ y ∈ Y, ∀ v, v = X s y ↔ v ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, symplecticForm v w = fderivWithin ℝ (H s) Y y w) ∧
      ∀ Φ : ℝ → E → E, IsExactHamiltonianIsotopy Y H Φ ↔
        (ContDiffOn ℝ ∞ (uncurry Φ) (Icc 0 1 ×ˢ Y) ∧ ∃ Ψ : ℝ → E → E,
          ContDiffOn ℝ ∞ (uncurry Ψ) (Icc 0 1 ×ˢ Y) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (Φ s) Y Y ∧ MapsTo (Ψ s) Y Y ∧ InvOn (Ψ s) (Φ s) Y Y) ∧
        (∀ y ∈ Y, Φ 0 y = y) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y,
          HasDerivWithinAt (fun r => Φ r y) (X s (Φ s y)) (Icc 0 1) s := by
  have := hY.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨W, X, hW, hYW, hX, hXH⟩ := exists_hamiltonianField hY hH
  have hu : ∀ s, ∀ y ∈ Y, ∀ v, v = X (s, y) ↔ v ∈ tangent Y y ∧
      ∀ w ∈ tangent Y y, symplecticForm v w = fderivWithin ℝ (H s) Y y w := by
    refine fun s y hy v => ⟨fun h => h ▸ hXH s y hy, fun h => sub_eq_zero.1 ?_⟩
    refine hY.nondegenerate y hy _ (sub_mem h.1 (hXH s y hy).1) fun w hw => ?_
    have h1 : symplecticForm (v - X (s, y)) w =
        symplecticForm v w - symplecticForm (X (s, y)) w := by
      simp [symplecticForm, inner_sub_left]
    rw [h1, h.2 w hw, (hXH s y hy).2 w hw, sub_self]
  refine ⟨curry X, hX.mono (prod_mono subset_rfl hYW), hu, fun Φ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hd : ∀ y ∈ Y, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s := fun y hy s hs => by
      obtain ⟨V, hV, hd, hw⟩ := h.exists_velocity y hy s hs
      rwa [← (hu s _ ((h.bijOn s hs).mapsTo hy) V).2 ⟨hV, hw⟩]
    obtain ⟨h1, Ψ, h2, h3⟩ := exists_smooth_inverse_of_isSolution hW hYW hX h.map_zero h.bijOn hd
    exact ⟨⟨h1, Ψ, h2, fun s hs => ⟨(h.bijOn s hs).mapsTo, h3 s hs⟩⟩, h.map_zero,
      fun s hs y hy => hd y hy s hs⟩
  · obtain ⟨⟨-, Ψ, -, hΨ⟩, h0, hd⟩ := h
    exact ⟨hY, hH, h0, fun s hs => (hΨ s hs).2.2.bijOn (hΨ s hs).1 (hΨ s hs).2.1, fun y hy s hs =>
      ⟨X (s, Φ s y), (hXH s _ ((hΨ s hs).1 hy)).1, hd s hs y hy, (hXH s _ ((hΨ s hs).1 hy)).2⟩⟩

end EmbeddedKahler
