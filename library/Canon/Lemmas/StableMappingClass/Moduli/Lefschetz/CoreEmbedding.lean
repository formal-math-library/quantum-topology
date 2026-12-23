/-
Almost conformal maps from a fibre of a Lefschetz fibration, without its nodes, to nearby fibres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.CentralFibre
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Inverse

/-!
# Maps of a fibre without its nodes to the nearby fibres

The part of a fibre of a Lefschetz fibration away from the nodes is embedded in the nearby fibres
by almost conformal maps that near the boundary are given by the coordinates at the nodes.

## Main definitions

* `StableMappingClass.Moduli.IsCoreEmbedding`

## Main results

* `StableMappingClass.Moduli.IsCentralFibre.eventually_exists_isCoreEmbedding`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup P]
  {E : Type*} [TopologicalSpace E] [ChartedSpace V E] {π : E → P} {b₀ : P} {X : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} {n : ℕ}

/-- The map `h` embeds the surface `X` without the discs of radius `r` at the branches in the
surface `Y`, which `j` maps to the total space: on the circles of radius `r` it is given by the
coordinates in the plumbing charts, and what it leaves out lies in these charts. -/
structure IsCoreEmbedding {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ) (Γ : ι → PlumbingChart V π b₀) (r : ℝ)
    (j : Y → E) (h : X → Y) : Prop where
  exists_nhds : ∃ U, IsOpen U ∧ core (z ∘ Sum.inl) r ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U
  eq_of_norm_eq : ∀ k β y, j y ∈ (Γ k).source → ‖(Γ k).val (j y) β‖ = r →
    ‖(Γ k).val (j y) !β‖ ≤ r / 4 → h ((z (.inl (k, β))).symm ((Γ k).val (j y) β)) = y
  exists_mem_rim : ∀ k, ∀ x ∈ core (z ∘ Sum.inl) r, j (h x) ∈ (Γ k).source →
    ‖(Γ k).val (j (h x))‖ ≤ r → ∃ β, x ∈ rim (z (.inl (k, β))) r
  cover : ∀ y, y ∈ h '' core (z ∘ Sum.inl) r ∨ ∃ k, j y ∈ (Γ k).source ∧ ‖(Γ k).val (j y)‖ < r

variable [FiniteDimensional ℂ V] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [T2Space E]
  [SigmaCompactSpace E] [IsManifold 𝓘(ℂ, V) ω E] [CompactSpace X] [Nonempty X] [RiemannSurface X]
  [Finite ι] {i : X → E} {p : (ι × Bool) ⊕ Fin n → X}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {Γ : ι → PlumbingChart V π b₀}

/-- **A fibre without its nodes embeds in the nearby fibres**, almost conformally, with marks going
to the given sections. -/
theorem IsCentralFibre.eventually_exists_isCoreEmbedding (H : IsCentralFibre i p z Γ)
    (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) {L : Set P} (hL : L ∈ 𝓝 b₀)
    (hπL : IsCompact (π ⁻¹' L)) {σ : Fin n → P → E} {B : Set P} (hB : IsOpen B) (hb₀ : b₀ ∈ B)
    (hσ : ∀ m, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (σ m) B) (hπσ : ∀ m, ∀ b ∈ B, π (σ m b) = b)
    (hσ₀ : ∀ m, σ m b₀ = i (p (.inr m))) {r ε : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 b₀, ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      [CompactSpace Y] [Nonempty Y] {j : Y → E}, IsFibreEmbedding V π b j →
      ∃ h : X → Y, IsCoreEmbedding z Γ r j h ∧ HasDilatationLE h (core (z ∘ Sum.inl) r) ε ∧
        ∀ m y, j y = σ m b → h (p (.inr m)) = y := by
  have hz := H.isCoordinateSystem
  have hz' : IsCoordinateSystem (p ∘ Sum.inl) (z ∘ Sum.inl) :=
    ⟨fun s => hz.1 _, fun s t hst => hz.2 (Sum.inl_injective.ne hst)⟩
  have hr1 : r ≤ 1 := hr4.trans (by norm_num)
  have hπi : ∀ x, π (i x) = b₀ := fun x => H.range_eq.subset (mem_range_self x)
  obtain ⟨W, ρ, hW, hρ, hρi, hρF, hρσ⟩ :=
    H.exists_retraction hπ hdim hB hb₀ hσ hπσ hσ₀ hr hr4
  set K := core (z ∘ Sum.inl) r with hKdef
  have hKr : K ⊆ core (z ∘ Sum.inl) (r / 2) := core_antitone (by linarith)
  have hKp : ∀ x ∈ K, x ∉ range (p ∘ Sum.inl) := by
    rintro _ hx ⟨q, rfl⟩
    refine hx q ⟨0, mem_ball_self hr, ?_⟩
    rw [← (hz'.1 q).2.2.1, ((z ∘ Sum.inl) q).left_inv (hz'.1 q).2.1]
  -- the parts of the total space near the boundary and near the nodes
  let F : ι → Bool → Set E := fun k β => {y ∈ (Γ k).source |
    (Γ k).val y ∈ {u | r / 2 < ‖u β‖ ∧ ‖u β‖ < 2 * r ∧ ‖u !β‖ < r / 4} ∧
      π y ∈ ball b₀ ((Γ k).radius / 2)}
  let Q : ι → Set E := fun k => {y ∈ (Γ k).source | (Γ k).val y ∈ closedBall 0 r ∧
    π y ∈ closedBall b₀ ((Γ k).radius / 2)}
  let D : ι → Set X := fun k => ⋃ β, (z (.inl (k, β))).symm '' closedBall 0 r
  have hnorm : ∀ β, Continuous fun u : Bool → ℂ => ‖u β‖ := fun β => (continuous_apply β).norm
  have hF : ∀ k β, IsOpen (F k β) := fun k β =>
    (Γ k).isOpen_piece hπ.continuous ((isOpen_lt continuous_const (hnorm β)).inter
      ((isOpen_lt (hnorm β) continuous_const).inter (isOpen_lt (hnorm !β) continuous_const)))
      isOpen_ball
  have hQ : ∀ k, IsClosed (Q k) := fun k => ((Γ k).isCompact_piece isClosed_closedBall
    (fun u hu => (mem_closedBall_zero_iff.1 hu).trans hr1) (half_lt_self (Γ k).radius_pos)).isClosed
  have hD : ∀ k, IsClosed (D k) := fun k =>
    isClosed_iUnion_of_finite fun β => (hz.isCompact_closedDisc hr1 _).isClosed
  have hKF : ∀ k β w, ‖w‖ ≤ r → (z (.inl (k, β))).symm w ∈ K →
      i ((z (.inl (k, β))).symm w) ∈ F k β := by
    intro k β w hw hx
    have hrw : r ≤ ‖w‖ := (hz'.symm_mem_core_iff (s := (k, β)) hr1 (hw.trans hr1)).1 hx
    refine ⟨H.mem_source k β w (hw.trans hr1), ?_, ?_⟩
    · rw [H.val_eq k β w (hw.trans hr1)]
      simp only [mem_ofPred_eq, Pi.single_eq_same]
      rw [Pi.single_eq_of_ne (by simp)]
      simp only [norm_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [hπi]
      exact mem_ball_self (half_pos (Γ k).radius_pos)
  let W' : Set E := interior {y ∈ W | ∀ k, y ∈ Q k ∨ ρ y ∈ D k → ∃ β, y ∈ F k β}
  have hKW' : MapsTo i K W' := by
    intro x hx
    obtain ⟨hxW, hρx⟩ := hρi x (hKr hx)
    refine mem_interior_iff_mem_nhds.2 ((hW.eventually_mem hxW).and (eventually_all.2 fun k => ?_))
    by_cases h : ∃ β, i x ∈ F k β
    · obtain ⟨β, hβ⟩ := h
      filter_upwards [(hF k β).mem_nhds hβ] with y hy _ using ⟨β, hy⟩
    · have hxD : x ∉ D k := fun hxD => by
        obtain ⟨β, w, hw, rfl⟩ := mem_iUnion.1 hxD
        exact h ⟨β, hKF k β w (mem_closedBall_zero_iff.1 hw) hx⟩
      have hxQ : i x ∉ Q k := fun hxQ => by
        obtain ⟨β, w, hw, he, hxe⟩ := H.exists_eq_symm hxQ.1 (hπi x)
          ((mem_closedBall_zero_iff.1 hxQ.2.1).trans hr1)
        obtain rfl := H.eq_of_eq _ _ hxe (hKp x hx)
        refine hxD (mem_iUnion.2 ⟨β, w, mem_closedBall_zero_iff.2 ?_, rfl⟩)
        have h1 := (norm_le_pi_norm _ β).trans (mem_closedBall_zero_iff.1 hxQ.2.1)
        rwa [he, Pi.single_eq_same] at h1
      filter_upwards [(hQ k).isOpen_compl.mem_nhds hxQ,
        (hρ.continuousOn.continuousAt (hW.mem_nhds hxW)).preimage_mem_nhds
          ((hD k).isOpen_compl.mem_nhds (by rwa [hρx]))] with y h1 h2 h3
      exact absurd h3 (not_or.2 ⟨h1, h2⟩)
  let S : Set X := ⋂ q : ι × Bool, ((z (.inl q)).symm '' closedBall 0 (r / 2))ᶜ
  have hS : IsOpen S := isOpen_iInter_of_finite fun q =>
    (hz.isCompact_closedDisc (by linarith) (.inl q)).isClosed.isOpen_compl
  have hSr : S ⊆ core (z ∘ Sum.inl) (r / 2) := fun x hx q hq =>
    mem_iInter.1 hx q (image_mono ball_subset_closedBall hq)
  have hKS : K ⊆ S := fun x hx => mem_iInter.2 fun q hq =>
    hx q (image_mono (closedBall_subset_ball (by linarith)) hq)
  have hSp : ∀ x ∈ S, x ∉ range (p ∘ Sum.inl) := by
    rintro _ hx ⟨q, rfl⟩
    refine mem_iInter.1 hx q ⟨0, mem_closedBall_self (by linarith), ?_⟩
    rw [← (hz'.1 q).2.2.1]
    exact ((z ∘ Sum.inl) q).left_inv (hz'.1 q).2.1
  obtain ⟨W₁, hW₁, hW₁o, hKW₁, U, hU, hKU, δ, hδ, hh⟩ := exists_inverse_near hπ hdim hW hρ hS
    H.mdifferentiable.mdifferentiableOn (fun x hx y _ he => H.eq_of_eq x y he (hSp x hx))
    (fun x _ => hπi x) (fun x hx => hρi x (hSr hx)) (K := K) (hz'.isClosed_core hr1).isCompact
    hKS (fun x hx => H.surjective x (hKp x hx)) isOpen_interior hKW' hε
  have hW₁' : ∀ y ∈ W₁, ∀ k, y ∈ Q k ∨ ρ y ∈ D k → ∃ β, y ∈ F k β := fun y hy =>
    (interior_subset (hW₁ hy)).2
  -- the nearby fibres are covered
  let N : ι → Set E := fun k => {y ∈ (Γ k).source | (Γ k).val y ∈ ball 0 r ∧ π y ∈ univ}
  have hN : ∀ k, IsOpen (N k) := fun k =>
    (Γ k).isOpen_piece hπ.continuous isOpen_ball isOpen_univ
  have hcover : ∀ᶠ b in 𝓝 b₀, ∀ y, π y = b → y ∈ W₁ ∨ ∃ k, y ∈ N k := by
    have h := eventually_inter_fibre_subset hπ.continuous hπL (hW₁o.union (isOpen_iUnion hN))
      (b₀ := b₀) (by
        rintro _ ⟨-, hy⟩
        obtain ⟨x, rfl⟩ := H.range_eq.symm.subset hy
        by_cases hx : x ∈ K
        · exact Or.inl (hKW₁ hx)
        · obtain ⟨⟨k, β⟩, hq⟩ := not_forall.1 hx
          obtain ⟨w, hw, rfl⟩ := not_not.1 hq
          have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le.trans hr1
          refine Or.inr (mem_iUnion.2 ⟨k, H.mem_source k β w hw1, ?_, mem_univ _⟩)
          rw [comp_apply, H.val_eq k β w hw1, mem_ball_zero_iff, Pi.norm_single]
          exact mem_ball_zero_iff.1 hw)
    filter_upwards [h, hL] with b hb hbL y hy
    obtain h1 | h1 := hb ⟨show π y ∈ L by rwa [hy], hy⟩
    exacts [Or.inl h1, Or.inr (mem_iUnion.1 h1)]
  have hle1 : ∀ β, ∀ u : Bool → ℂ, ‖u β‖ ≤ r → ‖u !β‖ ≤ r → ‖u‖ ≤ 1 := fun β u h1 h2 => by
    refine ((pi_norm_le_iff_of_nonneg hr.le).2 fun β' => ?_).trans hr1
    obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
    exacts [h1, h2]
  -- the circles of radius `r`
  let R : ι → Bool → Set E := fun k β => {y ∈ (Γ k).source |
    (Γ k).val y ∈ {u | ‖u β‖ = r ∧ ‖u !β‖ ≤ r / 4} ∧ π y ∈ closedBall b₀ ((Γ k).radius / 2)}
  have hcircle : ∀ᶠ b in 𝓝 b₀, ∀ k β, ∀ y ∈ R k β, π y = b → y ∈ W₁ := by
    refine eventually_all.2 fun k => eventually_all.2 fun β => ?_
    have h := eventually_inter_fibre_subset hπ.continuous (K := R k β) ((Γ k).isCompact_piece
      ((isClosed_eq (hnorm β) continuous_const).inter (isClosed_le (hnorm !β) continuous_const))
      (fun u hu => hle1 β u hu.1.le (hu.2.trans (by linarith))) (half_lt_self (Γ k).radius_pos))
      hW₁o (b₀ := b₀) (by
        rintro y ⟨hy, hyb⟩
        obtain ⟨β', w, hw, he, rfl⟩ := H.exists_eq_symm hy.1 hyb
          (hle1 β _ hy.2.1.1.le (hy.2.1.2.trans (by linarith)))
        obtain ⟨h1, -⟩ := hy.2.1
        have hβ : β = β' := by
          by_contra hβ
          rw [he, Pi.single_eq_of_ne hβ, norm_zero] at h1
          exact hr.ne h1
        subst hβ
        rw [he, Pi.single_eq_same] at h1
        exact hKW₁ ((hz'.symm_mem_core_iff (s := (k, β)) hr1 hw).2 h1.ge))
    filter_upwards [h] with b hb y hy hyb using hb ⟨hy, hyb⟩
  have hmark : ∀ᶠ b in 𝓝 b₀, ∀ m, σ m b ∈ W₁ ∧ ρ (σ m b) = p (.inr m) := by
    refine eventually_all.2 fun m => Eventually.and ?_ ((hρσ m).mono fun b hb => hb.2)
    refine ((hσ m).continuousOn.continuousAt (hB.mem_nhds hb₀)).eventually
      (hW₁o.mem_nhds (hσ₀ m ▸ hKW₁ fun q hq => ?_))
    obtain ⟨w, hw, he⟩ := hq
    rw [← (z (.inr m)).left_inv (hz.1 (.inr m)).2.1, (hz.1 (.inr m)).2.2.1] at he
    exact Sum.inl_ne_inr (hz.eq_of_symm_eq (s := .inl q) ((mem_ball_zero_iff.1 hw).le.trans hr1)
      (by simp) he).1
  have hnear : ∀ᶠ b in 𝓝 b₀, ∀ k, b ∈ ball b₀ ((Γ k).radius / 2) :=
    eventually_all.2 fun k => ball_mem_nhds b₀ (half_pos (Γ k).radius_pos)
  filter_upwards [ball_mem_nhds b₀ hδ, hcover, hcircle, hmark, hnear] with b hbδ hcover hcircle
    hmark hnear Y _ _ _ _ _ j hj
  obtain ⟨h, hh1, hhi, hhd, hhj, hhρ⟩ := hh hbδ hj
  have hπj : ∀ y, π (j y) = b := fun y => hj.range_eq.subset (mem_range_self y)
  have hin : ∀ k y, π (j y) ∈ closedBall b₀ ((Γ k).radius / 2) := fun k y => by
    rw [hπj]
    exact ball_subset_closedBall (hnear k)
  have hFρ : ∀ k β y, j y ∈ F k β → ρ (j y) = (z (.inl (k, β))).symm ((Γ k).val (j y) β) :=
    fun k β y hy => (hρF k β (j y) ⟨hy.1, ⟨hy.2.1.1.le, hy.2.1.2.1.le, hy.2.1.2.2.le⟩,
      hin k y⟩).2
  refine ⟨h, ⟨⟨U, hU, hKU, hh1, hhi⟩, fun k β y hy h1 h2 => ?_, fun k x hx h1 h2 => ?_,
    fun y => ?_⟩, hhd.mono hKU le_rfl, fun m y hy => ?_⟩
  · rw [← (hρF k β (j y) ⟨hy, ⟨by linarith, by linarith, h2⟩, hin k y⟩).2]
    exact hhρ y (hcircle k β _ ⟨hy, ⟨h1, h2⟩, hin k y⟩ (hπj y))
  · obtain ⟨h3, h4⟩ := hhj x (hKU hx)
    obtain ⟨β, hβ⟩ := hW₁' _ h3 k (Or.inl ⟨h1, mem_closedBall_zero_iff.2 h2, hin k _⟩)
    have h5 := (hFρ k β _ hβ).symm.trans h4
    have h6 := (norm_le_pi_norm _ β).trans h2
    refine ⟨β, _, mem_sphere_zero_iff_norm.2 (le_antisymm h6 ?_), h5⟩
    rw [← h5] at hx
    exact (hz'.symm_mem_core_iff (s := (k, β)) hr1 (h6.trans hr1)).1 hx
  · by_cases hyN : ∃ k, j y ∈ N k
    · obtain ⟨k, hk⟩ := hyN
      exact Or.inr ⟨k, hk.1, mem_ball_zero_iff.1 hk.2.1⟩
    have hyW := (hcover (j y) (hπj y)).resolve_right hyN
    refine Or.inl ⟨ρ (j y), ?_, hhρ y hyW⟩
    rintro ⟨k, β⟩ ⟨w, hw, hwy⟩
    rw [mem_ball_zero_iff] at hw
    obtain ⟨β', hβ'⟩ := hW₁' _ hyW k (Or.inr (mem_iUnion.2
      ⟨β, w, mem_closedBall_zero_iff.2 hw.le, hwy⟩))
    obtain ⟨hs, h6⟩ := hz'.eq_of_symm_eq (s := (k, β)) (t := (k, β')) (hw.le.trans hr1)
      (hβ'.2.1.2.1.le.trans (by linarith)) (hwy.trans (hFρ k β' y hβ'))
    obtain rfl := (Prod.ext_iff.1 hs).2
    refine hyN ⟨k, hβ'.1, mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 fun β' => ?_), mem_univ _⟩
    obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
    · rwa [← h6]
    · exact hβ'.2.1.2.2.trans (by linarith)
  · rw [← (hmark m).2, ← hy]
    exact hhρ y (hy ▸ (hmark m).1)

end StableMappingClass.Moduli
