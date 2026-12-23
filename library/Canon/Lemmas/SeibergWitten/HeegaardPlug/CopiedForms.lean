/-
The fields of copies in two handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix

/-!
# The fields of copies in two handles

Two copies of the plug turn one handle each. If these two handles are exchanged, then the fields of
the copies agree in all handles.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.field_handle_eq`: **the fields of two copies.**
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

open private HasBentNecks.form_handle from Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightStops

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **Copies of fields agree in two handles**, if the fields are `N` in these handles, and the
diffeomorphisms are the same map `ρ` of the coordinates. -/
private theorem field_handle_eq_of_isCopy (N : AlignedField F A H P ν ε δ μ B) (hμ : μ ≠ 0)
    {E E' G G' : ExactField o} {Φ Φ' : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : E.IsCopy G Φ) (h' : E'.IsCopy G' Φ')
    (hE : E.frame = N.frame) (hE' : E'.frame = N.frame) {k l : Fin g ⊕ Fin g}
    (hkl : k.isLeft = l.isLeft) {r : ℝ} (hr : r ≤ B)
    (hEN : ∀ p ∈ ball 0 r, E.field (N.handle k p) = N.field (N.handle k p))
    (hEN' : ∀ p ∈ ball 0 r, E'.field (N.handle l p) = N.field (N.handle l p))
    {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hρ : MapsTo ρ (ball 0 r) (ball 0 r))
    (hρ' : ball 0 r ⊆ ρ '' ball 0 r)
    (hΦ : ∀ p ∈ ball 0 r, Φ (N.handle k p) = N.handle k (ρ p))
    (hΦ' : ∀ p ∈ ball 0 r, Φ' (N.handle l p) = N.handle l (ρ p))
    (hf : IsFrameIdentification G.frame G'.frame (N.exchange k l r)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 r) : G'.field (N.handle l p) = G.field (N.handle k p) := by
  obtain ⟨q, hq, rfl⟩ := hρ' hp
  let e := N.exchange k l r
  let D (Ψ : M → M) (x : M) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) Ψ x v
  let V (K : ExactField o) (v : Fin 3 → ℝ) (x : M) : EuclideanSpace ℝ (Fin 3) := K.vector v x
  have he {p} (hp : p ∈ ball 0 r) : e (N.handle k p) = N.handle l p :=
    N.exchange_handle r (ball_subset_ball hr hp)
  have hs {p} (hp : p ∈ ball 0 r) : N.handle k p ∈ e.source :=
    N.mem_source_exchange.2 ⟨p, ball_subset_ball hr hp, hp, rfl⟩
  have hN : IsFrameIdentification N.frame N.frame e :=
    N.isFrameIdentification_exchange hμ fun p _ => by rw [frameMatrix_self, frameMatrix_self]
  have hv {K K' : ExactField o} (h : IsFrameIdentification K.frame K'.frame e) (v : Fin 3 → ℝ) {p}
      (hp : p ∈ ball 0 r) : D e (N.handle k p) (V K v (N.handle k p)) = V K' v (N.handle l p) := by
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) e (N.handle k p)) _ _).trans ?_
    rw [← he hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h.mfderiv_eq _ (hs hp)]
  -- the fields `E` and `E'` agree in the handles
  have h0 : E'.field (N.handle l q) = E.field (N.handle k q) := by
    have h3 : (zeroSign l : ℝ) = zeroSign k := by
      cases k <;> cases l <;> simp_all [zeroSign]
    rw [hEN q hq, hEN' q hq, (N.isScaled _).field_apply q (ball_subset_ball hr hq),
      (N.isScaled _).field_apply q (ball_subset_ball hr hq), h3]
  have h1 := hv (K := E) (K' := E') (by rwa [hE, hE']) (E.field (N.handle k q)) hq
  -- both diffeomorphisms are the same in the handles
  have h2 : e ∘ Φ =ᶠ[𝓝 (N.handle k q)] Φ' ∘ e := by
    have h3 : IsOpen (N.handle k '' ball 0 r) := (N.handle k).isOpen_image_of_subset_source
      isOpen_ball ((N.isScaled k).source_eq ▸ ball_subset_ball hr)
    filter_upwards [h3.mem_nhds ⟨q, hq, rfl⟩]
    rintro _ ⟨p, hp, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, hΦ p hp, he (hρ hp), he hp, hΦ' p hp]
  have h3 (v : EuclideanSpace ℝ (Fin 3)) : D e (Φ (N.handle k q)) (D Φ (N.handle k q) v) =
      D Φ' (e (N.handle k q)) (D e (N.handle k q) v) := by
    have h4 := (hN.mdifferentiableAt (hΦ q hq ▸ hs (hρ hq))).hasMFDerivAt.comp (N.handle k q)
      (Φ.mdifferentiable (by simp) _).hasMFDerivAt
    have h5 := (Φ'.mdifferentiable (by simp) _).hasMFDerivAt.comp (N.handle k q)
      (hN.mdifferentiableAt (hs hq)).hasMFDerivAt
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      (h4.mfderiv.symm.trans (h2.mfderiv_eq.trans h5.mfderiv))
  have h4 : D Φ (N.handle k q) (V E (E.field (N.handle k q)) (N.handle k q)) =
      V G (G.field (Φ (N.handle k q))) (Φ (N.handle k q)) := h.mfderiv_field _
  have h5 : D Φ' (N.handle l q) (V E' (E'.field (N.handle l q)) (N.handle l q)) =
      V G' (G'.field (Φ' (N.handle l q))) (Φ' (N.handle l q)) := h'.mfderiv_field _
  have h6 := h3 (V E (E.field (N.handle k q)) (N.handle k q))
  rw [h4, he hq, h1, ← h0, h5, hΦ q hq, hΦ' q hq, hv hf _ (hρ hq)] at h6
  refine (G'.coord (N.handle l (ρ q))).symm.injective ?_
  rw [G'.coord_symm_apply, G'.coord_symm_apply]
  exact h6.symm

/-- **The turns of two copies** are the same in two handles that are exchanged. -/
private theorem IsFullTurn.exists_motion {N : AlignedField F A H P ν ε δ μ B} {i j : Fin g ⊕ Fin g}
    {Φ Θ Φ' Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : N.IsFullTurn i Φ Θ) (h' : N.IsFullTurn j Φ' Θ')
    (hB : H.radius 0 ≤ B) {k l : Fin g ⊕ Fin g} (hkl : k = i ↔ l = j) (s : ℝ) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      MapsTo ρ (ball 0 (H.radius 0)) (ball 0 (H.radius 0)) ∧
        ball 0 (H.radius 0) ⊆ ρ '' ball 0 (H.radius 0) ∧ ∀ p ∈ ball 0 (H.radius 0),
          Φ s (N.handle k p) = N.handle k (ρ p) ∧ Φ' s (N.handle l p) = N.handle l (ρ p) := by
  by_cases hk : k = i
  · obtain rfl := hkl.1 hk
    obtain rfl := hk
    obtain ⟨α, hα⟩ : ∃ α, α = 2 * π * Real.smoothTransition (1 - s) := ⟨_, rfl⟩
    let R (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
      !₂[Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1, p 2]
    have h1 (α : ℝ) {p} (hp : p ∈ ball 0 (H.radius 0)) : R α p ∈ ball 0 (H.radius 0) := by
      have h2 : ‖R α p‖ ^ 2 = ‖p‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        simp [R]
        linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq α
      rwa [mem_ball_zero_iff, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2,
        ← mem_ball_zero_iff]
    have h2 (p) : R α (R (-α) p) = p := by
      have h0 := Real.cos_sq_add_sin_sq α
      ext k
      fin_cases k <;> simp [R] <;> first
        | linear_combination p 0 * h0 | linear_combination p 1 * h0
    refine ⟨R α, fun p => h1 α, fun p hp => ⟨R (-α) p, h1 _ hp, h2 p⟩, fun p hp => ?_⟩
    rw [hα]
    exact ⟨h.turn_handle s p hp, h'.turn_handle s p hp⟩
  · have h0 {k j : Fin g ⊕ Fin g} (hkj : k ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
        (hp : p ∈ ball 0 (H.radius 0)) : N.handle k p ∉ (N.handle j).target := fun h1 =>
      disjoint_left.1 (N.disjoint hkj) (.inl ((N.handle k).map_source
        ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp))) (.inl h1)
    exact ⟨id, fun _ => id, by simp, fun p hp => ⟨(h.eq_self _ (h0 hk hp)).1 s,
      (h'.eq_self _ (h0 (fun h => hk (hkl.2 h)) hp)).1 s⟩⟩

/-- **Before and after the copies** the field of the way is the aligned field in the cores of the
handles, in the frame of the way. -/
private theorem IsTurnWay.eqOn_field {N : AlignedField F A H P ν ε δ μ B}
    {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
    {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
    (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') (h₁ : N.HasBentNecks G₁)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℝ}
    (hu : u = 3 ∨ u = 4) (i : Fin g ⊕ Fin g) :
    EqOn (K (u, 0)).field (N.inFrame (K (u, 0))).field (N.handle i '' ball 0 (H.radius 0)) := by
  have hE := h.isSlide_out.isFlat
  have hB0 : H.radius 0 < B := (H.radius_le_norm_neckPoint 0 le_rfl).trans_lt
    (hB (0, 0) (by simp) ⟨le_rfl, by linarith [hE.one_le, hE.lt, hE.le_sub]⟩)
  have hs (i : Fin g ⊕ Fin g) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  -- nothing but a full turn happens near the zeros
  have hU : IsOpen (N.handle i '' ball 0 (H.radius 0)) :=
    (N.handle i).isOpen_image_of_subset_source isOpen_ball (hs i ▸ ball_subset_ball hB0.le)
  have hrest {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      Θ 0 1 z = z ∧ Θ 1 1 z = z := by
    obtain ⟨p, hp, rfl⟩ := hz
    obtain rfl | hij := eq_or_ne i j
    · refine ⟨(h.isFullTurn.turn_handle 1 p hp).trans (congrArg _ ?_),
        h.isFullTurn.slide_handle p hp⟩
      ext k
      fin_cases k <;> simp
    · have h3 := h.isFullTurn.eq_self (N.handle i p) fun h3 =>
        disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source
          (hs i ▸ ball_subset_ball hB0.le hp))) (.inl h3)
      exact ⟨h3.1 1, h3.2⟩
  have hpull {Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΨ : ∀ z ∈ N.handle i '' ball 0 (H.radius 0), Ψ z = z)
      (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {z : M}
      (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) : pullback (𝓡 3) (𝓡 3) Ψ α z = α z :=
    (pullback_eq_of_eventuallyEq (g := fun y => y) _ (eventually_of_mem (hU.mem_nhds hz) hΨ)).trans
      (pullback_id_at _ z)
  have h2 {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      (K (3, 0)).form z = (K (0, 0)).form z := by
    have h3 := h.isCopyWay.form_slide 2 (by norm_num)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h3
    rw [h.isCopyWay.form_third 3 (by norm_num), ← h.isCopyWay.form_first 1 le_rfl, ← h3,
      hpull (fun z hz => (hrest hz).2) _ hz]
  have h3 {z : M} (hz : z ∈ N.handle i '' ball 0 (H.radius 0)) :
      (K (u, 0)).form z = (K (0, 0)).form z := by
    obtain rfl | rfl := hu
    · exact h2 hz
    · have h3 := h.isCopyWay.isCopy 3 (by norm_num)
      rw [show (4 : ℝ) - 3 = 1 by norm_num] at h3
      refine Eq.trans ?_ ((hpull (fun z hz => (hrest hz).1) _ hz).trans (h2 hz))
      ext v
      rw [pullback_apply, ← show (fun _ => v 0) = v from
        funext fun i => congrArg v (Subsingleton.elim 0 i)]
      exact (h3.form_apply z (v 0)).symm
  intro z hz
  have h5 : extDeriv (𝓡 3) (K (u, 0)).form z = extDeriv (𝓡 3) N.form z := by
    rw [extDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) fun _ => h3),
      (ExactField.field_eq_iff (h.isCopyWay.start 0).1).1 (h.isCopyWay.start 0).2]
    refine extDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact HasBentNecks.form_handle h₁ hB hB0 hp
  funext k
  rw [ExactField.field_apply, h5]
  rfl

variable {N : AlignedField F A H P ν ε δ μ B} {y y' : SymmetricProductSpace S g}
  {x x' : Fin g ⊕ Fin g → ℝ} {i j : Fin g ⊕ Fin g} {ζ ζ' : ℝ} {G G₀ G₁ G' G₀' G₁' : ExactField o}
  {Θ Θ' : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K₁ K' K₁' : ℝ × ℝ → ExactField o}

/-- **The fields of two copies** agree in the handles that are exchanged. -/
theorem IsTurnWay.field_handle_eq (h : N.IsTurnWay y x i ζ G G₀ G₁ Θ K K₁)
    (h' : N.IsTurnWay y' x' j ζ' G' G₀' G₁' Θ' K' K₁') (h₁ : N.HasBentNecks G₁)
    (h₁' : N.HasBentNecks G₁') (hμ : μ ≠ 0)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {k l : Fin g ⊕ Fin g} (hkl : k = i ↔ l = j) (hkl' : k.isLeft = l.isLeft) {u : ℝ}
    (hu : u ∈ Icc (3 : ℝ) 4)
    (hf : IsFrameIdentification (K (u, 0)).frame (K' (u, 0)).frame (N.exchange k l (H.radius 0)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    (K' (u, 0)).field (N.handle l p) = (K (u, 0)).field (N.handle k p) := by
  have hE := h.isSlide_out.isFlat
  have hB0 : H.radius 0 ≤ B := (H.radius_le_norm_neckPoint 0 le_rfl).trans
    (hB (0, 0) (by simp) ⟨le_rfl, by linarith [hE.one_le, hE.lt, hE.le_sub]⟩).le
  have h0 := (h.isCopyWay.frame_slide' 4 le_rfl).trans h₁.frame_eq
  have h0' := (h'.isCopyWay.frame_slide' 4 le_rfl).trans h₁'.frame_eq
  have h2 := h.eqOn_field h₁ hB (.inr rfl) k
  have h2' := h'.eqOn_field h₁' hB (.inr rfl) l
  rw [ExactField.inFrame_eq_self h0] at h2
  rw [ExactField.inFrame_eq_self h0'] at h2'
  obtain ⟨ρ, h3, h4, h5⟩ := h.isFullTurn.exists_motion h'.isFullTurn hB0 hkl (4 - u)
  exact N.field_handle_eq_of_isCopy hμ (h.isCopyWay.isCopy u hu) (h'.isCopyWay.isCopy u hu) h0 h0'
    hkl' hB0 (fun p hp => h2 ⟨p, hp, rfl⟩) (fun p hp => h2' ⟨p, hp, rfl⟩) h3 h4
      (fun p hp => (h5 p hp).1) (fun p hp => (h5 p hp).2) hf hp

end SeibergWitten.HeegaardPlug.AlignedField
