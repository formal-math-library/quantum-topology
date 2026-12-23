/-
Almost conformal maps from a compact part of a fibre to the nearby fibres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.LocalInverse

/-!
# Maps from a part of a fibre to the nearby fibres

Let `i` map an open part of a Riemann surface into a fibre of a holomorphic map `π` with fibres of
dimension one, and let `ρ` be a smooth map back to the surface with `ρ ∘ i = id`.  If `π` is a
submersion at the points of a compact set, then `ρ` has near this set an inverse on each nearby
fibre, and its dilatation is small.

## Main results

* `StableMappingClass.Moduli.exists_inverse_near`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {π : E → P} {b₀ : P} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {i : X → E} {S : Set X} {W : Set E} {ρ : E → X}

/-- **Inverses of a retraction near a compact part of a fibre.** -/
theorem exists_inverse_near (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) (hW : IsOpen W)
    (hρ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W) (hS : IsOpen S)
    (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, V) i S) (hiS : InjOn i S) (hπi : ∀ x ∈ S, π (i x) = b₀)
    (hρi : ∀ x ∈ S, i x ∈ W ∧ ρ (i x) = x) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hsurj : ∀ x ∈ K, Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x))) {W' : Set E} (hW' : IsOpen W')
    (hKW' : MapsTo i K W') {ε : ℝ} (hε : 0 < ε) :
    ∃ W₁ ⊆ W', IsOpen W₁ ∧ MapsTo i K W₁ ∧ ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ δ > (0 : ℝ),
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
        [Nonempty Y] {b : P} {j : Y → E}, b ∈ ball b₀ δ → IsFibreEmbedding V π b j →
        ∃ h : X → Y, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U ∧ HasDilatationLE h U ε ∧
          (∀ x ∈ U, j (h x) ∈ W₁ ∧ ρ (j (h x)) = x) ∧
          ∀ y, j y ∈ W₁ → h (ρ (j y)) = y := by
  classical
  -- the retraction and the projection are jointly injective near the compact set
  obtain ⟨t, ht, hKt, hinj⟩ : ∃ t, IsOpen t ∧ i '' K ⊆ t ∧ InjOn (fun y => (ρ y, π y)) t := by
    refine InjOn.exists_isOpen_superset ?_ (hK.image_of_continuousOn (hi.continuousOn.mono hKS))
      ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
      have h1 : ρ (i x) = ρ (i x') := congrArg Prod.fst h
      rw [(hρi x (hKS hx)).2, (hρi x' (hKS hx')).2] at h1
      rw [h1]
    · rintro _ ⟨x, hx, rfl⟩
      exact (hρ.continuousOn.continuousAt (hW.mem_nhds (hρi x (hKS hx)).1)).prodMk
        hπ.continuous.continuousAt
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨O, -, hO, hxO, -, hOi, -⟩ := exists_local_inverse hπ hdim hW hρ hS hi hiS hπi hρi
        (hKS hx) (hsurj x hx) univ_mem one_pos
      exact ⟨O, hO.mem_nhds hxO, fun y hy y' hy' h =>
        hOi y hy y' hy' (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  set W₁ : Set E := t ∩ W'
  have hW₁ : IsOpen W₁ := ht.inter hW'
  have hKW₁ : MapsTo i K W₁ := fun x hx => ⟨hKt (mem_image_of_mem i hx), hKW' hx⟩
  have hloc := fun x : K => exists_local_inverse hπ hdim hW hρ hS hi hiS hπi hρi
    (hKS x.2) (hsurj x x.2) (hW₁.mem_nhds (hKW₁ x.2)) hε
  choose O hOW hO hxO hOW₀ hOi N hN hxN δ hδ hex hreg using hloc
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover N hN fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxN _⟩
  obtain ⟨δ₀, hδ₀, hδle⟩ : ∃ δ₀ > (0 : ℝ), ∀ k ∈ F, δ₀ ≤ δ k := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨F.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun k _ => hδ k, fun k hk =>
        Finset.inf'_le δ hk⟩
  refine ⟨W₁, inter_subset_right, hW₁, hKW₁, ⋃ k ∈ F, N k,
    isOpen_biUnion fun k _ => hN k, hF, δ₀, hδ₀, ?_⟩
  intro Y _ _ _ _ _ b j hb hj
  have hπj : ∀ y, π (j y) = b := fun y => hj.range_eq.subset (mem_range_self y)
  -- the point of the fibre over a point of the surface
  have huniq : ∀ y y', j y ∈ W₁ → j y' ∈ W₁ → ρ (j y) = ρ (j y') → y = y' := fun y y' h h' he =>
    hj.injective (hinj h.1 h'.1 (Prod.ext he ((hπj y).trans (hπj y').symm)))
  have hpt : ∀ k ∈ F, ∀ x ∈ N k, ∃ y, j y ∈ O k ∧ ρ (j y) = x := fun k hk x hx => by
    obtain ⟨y, hy, hyb, hyx⟩ := hex k b (ball_subset_ball (hδle k hk) hb) x hx
    obtain ⟨u, rfl⟩ := hj.range_eq.superset hyb
    exact ⟨u, hy, hyx⟩
  let h : X → Y := fun x => if hx : ∃ y, j y ∈ W₁ ∧ ρ (j y) = x then hx.choose else
    Classical.arbitrary Y
  have hh : ∀ y, j y ∈ W₁ → h (ρ (j y)) = y := fun y hy => by
    have hx : ∃ y', j y' ∈ W₁ ∧ ρ (j y') = ρ (j y) := ⟨y, hy, rfl⟩
    simp only [h, dif_pos hx]
    exact huniq _ _ hx.choose_spec.1 hy hx.choose_spec.2
  have hhO : ∀ k ∈ F, ∀ x ∈ N k, j (h x) ∈ O k ∧ ρ (j (h x)) = x := fun k hk x hx => by
    obtain ⟨y, hy, rfl⟩ := hpt k hk x hx
    rw [hh y (hOW k hy)]
    exact ⟨hy, rfl⟩
  have hU : ∀ x ∈ ⋃ k ∈ F, N k, ∃ k ∈ F, x ∈ N k := fun x hx => by simpa using hx
  have hhU : ∀ x ∈ ⋃ k ∈ F, N k, j (h x) ∈ W₁ ∧ ρ (j (h x)) = x := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := hU x hx
    exact ⟨hOW k (hhO k hk x hxk).1, (hhO k hk x hxk).2⟩
  have hr : ∀ x ∈ ⋃ k ∈ F, N k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HasDilatationLE h {x} ε :=
    fun x hx => by
      obtain ⟨k, hk, hxk⟩ := hU x hx
      exact hreg k (ball_subset_ball (hδle k hk) hb) hj (hhO k hk) x hxk
  exact ⟨h, fun x hx => (hr x hx).1.contMDiffWithinAt, fun x hx x' hx' he => by
      rw [← (hhU x hx).2, he, (hhU x' hx').2],
    fun x hx L hL => (hr x hx).2 x rfl L hL, hhU, hh⟩

end StableMappingClass.Moduli
