/-
Functions that increase along fields near a given one.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedTime

/-!
# Functions that increase along nearby fields

Near some lines of a field there are functions that increase along this field. We change the field
in a part of the three-manifold, and with it the lines and the functions. The new functions increase
along all fields near the new one, too. So they increase along fields that move a little.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasTimes.exists_mem_nhds`: functions that increase along
  nearby fields.
* `SeibergWitten.HeegaardPlug.exists_mem_nhds_forall_le_dotProduct`: nearby fields are not opposite
  to each other.
-/

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- A function grows along moving fields where they are equal to a field along which it grows. -/
theorem GrowsAt.of_eventually_eq {G : ExactField o} {G' : ℝ → ExactField o} {Z : Set M} {f : M → ℝ}
    {x : M} (h : GrowsAt (fun _ => G) Z f x)
    (hG : ∀ᶠ y in 𝓝 x, ∀ s, (G' s).field y = G.field y ∧ ∀ k, (G' s).frame k y = G.frame k y) :
    GrowsAt G' Z f x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, hG] with y hy hGy s
  have h1 : (G' s).gradient f y = G.gradient f y := funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, frameDeriv, frameDeriv, (hGy s).2]
  rw [h1, (hGy s).1]
  exact hy 0

variable [T2Space M] [CompactSpace M] {Y : Type*} [TopologicalSpace Y] {Γ : Y → ExactField o}
  {p₀ : Y} {U : Set M}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The lengths of a continuous field are bounded. -/
private theorem exists_dotProduct_self_lt {u : M → Fin 3 → ℝ} (hu : Continuous u) :
    ∃ C, ∀ y, u y ⬝ᵥ u y < C := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (hu.dotProduct hu).continuousOn
  exact ⟨C + 1, fun y => (hC ⟨y, trivial, rfl⟩).trans_lt (lt_add_one C)⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Nearby fields** are not opposite to each other, if they are equal where they have zeros. -/
theorem exists_mem_nhds_forall_le_dotProduct {u : Y → M → Fin 3 → ℝ}
    (hu : Continuous fun q : Y × M => u q.1 q.2) (hU : IsClosed U)
    (huU : ∀ p, ∀ y ∉ U, u p y = u p₀ y) (h₀ : ∀ y ∈ U, u p₀ y ≠ 0) :
    ∃ V ∈ 𝓝 p₀, ∀ C, IsCompact C → (∀ y ∈ C, u p₀ y ≠ 0) →
      ∃ c > 0, ∀ y ∈ C, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 ∧ ∀ p ∈ V, c ≤ v ⬝ᵥ u p y := by
  have hp : Continuous (u p₀) := hu.comp (Continuous.prodMk_right p₀)
  have h1 (y : M) (hy : u p₀ y ≠ 0) : 0 < u p₀ y ⬝ᵥ u p₀ y :=
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' (mt dotProduct_self_eq_zero.1 hy)
  obtain ⟨c₁, hc₁, h2⟩ := hU.isCompact.exists_forall_le' (hp.dotProduct hp).continuousOn
    fun y hy => h1 y (h₀ y hy)
  have h3 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ U, c₁ / 2 < u p₀ y ⬝ᵥ u p y :=
    hU.isCompact.eventually_forall_of_forall_eventually fun y hy =>
      ((hp.comp continuous_snd).dotProduct hu).continuousAt.eventually
        (lt_mem_nhds ((half_lt_self hc₁).trans_le (h2 y hy)))
  obtain ⟨B, hB⟩ := exists_dotProduct_self_lt hp
  refine ⟨_, h3, fun C hC hC0 => ?_⟩
  obtain ⟨c₂, hc₂, h4⟩ := hC.exists_forall_le' (hp.dotProduct hp).continuousOn
    fun y hy => h1 y (hC0 y hy)
  have hm : 0 < √(max B 1) := Real.sqrt_pos.2 (lt_max_of_lt_right one_pos)
  refine ⟨(√(max B 1))⁻¹ * min (c₁ / 2) c₂, by positivity,
    fun y hy => ⟨(√(max B 1))⁻¹ • u p₀ y, ?_, fun p hp => ?_⟩⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, inv_mul_le_one₀ hm,
      inv_mul_le_iff₀ hm, Real.mul_self_sqrt (by positivity)]
    exact (hB y).le.trans (le_max_left _ _)
  · rw [smul_dotProduct, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le)
    by_cases hyU : y ∈ U
    · exact (min_le_left _ _).trans (hp y hyU).le
    · exact (min_le_right _ _).trans ((h4 y hy).trans_eq (by rw [huU p y hyU]))

/-- **Functions that increase along nearby fields.** The fields `Γ p` are equal to `G` off the set
`U`. There the diffeomorphism `Ξ p₀` carries the lines `Z` of `G` to lines of the field `Γ p₀`. -/
theorem AlignedField.HasTimes.exists_mem_nhds {G : ExactField o} {Z : Set M}
    (h : N.HasTimes (fun _ => G) Z) (hU : IsClosed U) (hU0 : ∀ j, N.handle j 0 ∉ U)
    (hUw : ∀ y ∈ U, 1 / 2 ≤ ‖F.winding y‖) (hΓe : ∀ p, (Γ p).frame = (Γ p₀).frame)
    (hΓ : Continuous fun q : Y × M => (Γ q.1).field q.2)
    (hΓU : ∀ p, ∀ y ∉ U, (Γ p).field y = G.field y ∧ ∀ k, (Γ p).frame k y = G.frame k y)
    {Ξ : Y → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΞ : Continuous fun q : Y × M => Ξ q.1 q.2)
    (hΞU : ∀ p, ∀ y ∉ U, Ξ p y = y) (h₀ : ∀ y ∈ closure Z ∩ U, ∃ k : ℝ, 0 < k ∧
      (Γ p₀).vector ((Γ p₀).field (Ξ p₀ y)) (Ξ p₀ y) =
        k • mfderiv (𝓡 3) (𝓡 3) (Ξ p₀) y (G.vector (G.field y) y)) :
    ∃ V ∈ 𝓝 p₀, ∀ γ : ℝ → Y, (∀ t, γ t ∈ V) →
      N.HasTimes (fun t => Γ (γ t)) {y | ∃ t, y ∈ Ξ (γ t) '' Z} := by
  obtain ⟨f₀, C₀, hf₀, hf₀0, hC₀, hZC₀, hwC₀, hg₀⟩ :=
    h Uᶜ (fun j => hU.isOpen_compl.mem_nhds (hU0 j)) (1 / 2) (by norm_num)
  -- the function moves with the lines
  set f' : M → ℝ := fun y => f₀ ((Ξ p₀).symm y)
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f' := hf₀.comp (Ξ p₀).symm.contMDiff
  have hf'U (x : M) (hx : x ∉ U) : f' =ᶠ[𝓝 x] f₀ := by
    filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy
    exact congrArg f₀ ((congrArg (Ξ p₀).symm (hΞU p₀ y hy)).symm.trans ((Ξ p₀).symm_apply_apply y))
  have hgr (f : M → ℝ) (p : Y) : (Γ p).gradient f = (Γ p₀).gradient f := by
    funext y k
    rw [ExactField.gradient, ExactField.gradient, hΓe]
  have hgc {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : Continuous ((Γ p₀).gradient f) :=
    continuous_pi fun k => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn (Γ p₀).isFrame k) hf).continuous
  have hρ : Continuous fun q : Y × M => (Γ p₀).gradient f' q.2 ⬝ᵥ (Γ q.1).field q.2 :=
    ((hgc hf').comp continuous_snd).dotProduct hΓ
  have hZU : IsCompact (closure Z ∩ U) := (isClosed_closure.inter hU).isCompact
  have hD : IsCompact (Ξ p₀ '' (closure Z ∩ U)) := hZU.image (Ξ p₀).continuous
  obtain ⟨c₁, hc₁, h1⟩ := hD.exists_forall_le' (a := 0)
    (hρ.comp (Continuous.prodMk_right p₀)).continuousOn (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk, h1⟩ := h₀ x hx
      obtain ⟨c, hc, h2⟩ := hg₀ x (closure_minimal hZC₀ hC₀.isClosed hx.1)
      have h3 := hc.trans_le ((h2.self_of_nhds 0).2 fun h3 =>
        h3.elim (fun h3 => h3 hx.2) (hUw x hx.2).not_gt)
      have h4 : f' ∘ Ξ p₀ = f₀ := funext fun y => congrArg f₀ ((Ξ p₀).symm_apply_apply y)
      have h5 := mfderiv_comp x (hf'.mdifferentiableAt (by simp))
        ((Ξ p₀).contMDiff.mdifferentiableAt (by simp))
      rw [h4] at h5
      rw [ExactField.gradient_dotProduct, h5] at h3
      refine (mul_pos hk h3).trans_eq ?_
      rw [Function.comp_apply, ExactField.gradient_dotProduct, h1]
      exact (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) f' (Ξ p₀ x)) k _).symm)
  obtain ⟨V₁, W, hV₁, hW, hp₀, hDW, h2⟩ := generalized_tube_lemma (isCompact_singleton (x := p₀)) hD
    (isOpen_lt (continuous_const (y := c₁ / 2)) hρ) (by
      rintro ⟨p, y⟩ ⟨rfl : p = p₀, hy⟩
      exact (half_lt_self hc₁).trans_le (h1 y hy))
  obtain ⟨W', hW', hDW', hWW'⟩ := exists_compact_between hD hW hDW
  have h3 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ closure Z ∩ U, Ξ p y ∈ interior W' :=
    hZU.eventually_forall_of_forall_eventually fun y hy =>
      hΞ.continuousAt.eventually (isOpen_interior.mem_nhds (hDW' ⟨y, hy, rfl⟩))
  -- the size of the fields
  obtain ⟨C, hC⟩ := exists_dotProduct_self_lt (hΓ.comp (Continuous.prodMk_right p₀))
  have h4 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ univ, (Γ p).field y ⬝ᵥ (Γ p).field y < C :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (hΓ.dotProduct hΓ).continuousAt.eventually (gt_mem_nhds (hC y))
  refine ⟨_, (hV₁.eventually_mem (hp₀ rfl)).and (h3.and h4), fun γ hγ O hO r hr => ?_⟩
  obtain ⟨f₁, C₁, hf₁, hf₁0, hC₁, hZC₁, hwC₁, hg₁⟩ := h O hO r hr
  obtain ⟨C', hC'⟩ := exists_dotProduct_self_lt (hgc hf₁)
  set R := (|(C + C') / 2| + 1) / (c₁ / 2)
  have hR : 0 < R := by positivity
  have hRf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => R * f' y := contMDiff_const.mul hf'
  have hw0 (y : M) (hy : F.winding y = 0) : y ∉ U := fun h5 => by
    have h6 := hUw y h5
    rw [hy, norm_zero] at h6
    norm_num at h6
  set D := ((closure Z ∪ {y | F.winding y = 0}) ∩ closure Uᶜ) \ interior W'
  have hcl (y : M) (hy : y ∈ closure Z ∪ {y | F.winding y = 0}) (hyU : y ∉ U) : y ∈ D ∪ W' := by
    by_cases h5 : y ∈ interior W'
    · exact .inr (interior_subset h5)
    · exact .inl ⟨⟨hy, subset_closure hyU⟩, h5⟩
  refine ⟨fun y => f₁ y + R * f' y, D ∪ W', hf₁.add hRf, fun j => ?_, ?_, ?_,
    fun y hy => hcl y (.inr hy) (hw0 y hy), ?_⟩
  · filter_upwards [hf₁0 j, hf₀0 j, hf'U _ (hU0 j)] with y h5 h6 h7
    rw [h5, h7, h6, (hf'U _ (hU0 j)).self_of_nhds]
  · exact ((((isClosed_closure.union (isClosed_eq F.contMDiff_winding.continuous
      continuous_const)).inter isClosed_closure).sdiff isOpen_interior).isCompact).union hW'
  · rintro _ ⟨t, x, hx, rfl⟩
    by_cases hxU : x ∈ U
    · exact .inr (interior_subset ((hγ t).2.1 x ⟨subset_closure hx, hxU⟩))
    · rw [hΞU _ x hxU]
      exact hcl x (.inl (subset_closure hx)) hxU
  · rintro x (⟨⟨hx, hxU⟩, hxW⟩ | hx)
    · have hxU' : x ∉ U := fun h5 => by
        have h6 : x ∈ closure Z := hx.resolve_right fun h6 => hw0 x h6 h5
        have h7 : Ξ p₀ x = x := closure_minimal (hΞU p₀)
          (isClosed_eq (Ξ p₀).continuous continuous_id) hxU
        exact hxW (hDW' ⟨x, ⟨h6, h5⟩, h7⟩)
      have h5 : ∀ᶠ y in 𝓝 x, ∀ s, (Γ (γ s)).field y = G.field y ∧
          ∀ k, (Γ (γ s)).frame k y = G.frame k y := by
        filter_upwards [hU.isOpen_compl.mem_nhds hxU'] with y hy s using hΓU _ y hy
      have h6 {C : Set M} (hC : IsCompact C) (hZC : Z ⊆ C) (hwC : ∀ y, F.winding y = 0 → y ∈ C) :
          x ∈ C := hx.elim (fun h => closure_minimal hZC hC.isClosed h) (hwC x)
      exact (((hg₁ x (h6 hC₁ hZC₁ hwC₁)).of_eventually_eq h5).add
        ((((hg₀ x (h6 hC₀ hZC₀ hwC₀)).of_eventually_eq h5).congr (hf'U x hxU')).const_mul hf' hR)
          hf₁ hRf).mono inter_subset_left
    · refine growsAt_of_le (hf₁.add hRf) (fun s => hΓe (γ s)) one_pos ?_
      filter_upwards [hW.mem_nhds (hWW' hx)] with y hy s
      have h5 := h2 (a := (γ s, y)) ⟨(hγ s).1, hy⟩
      have h6 := (hγ s).2.2 y trivial
      have h7 := hC' y
      rw [ExactField.gradient_add hf₁ hRf, ExactField.gradient_const_mul hf', hgr f₁, hgr f',
        add_dotProduct, smul_dotProduct, smul_eq_mul]
      change c₁ / 2 < (Γ p₀).gradient f' y ⬝ᵥ (Γ (γ s)).field y at h5
      set u := (Γ p₀).gradient f₁ y
      set v := (Γ (γ s)).field y
      have h8 : 0 ≤ (u + v) ⬝ᵥ (u + v) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u] at h8
      have h9 : |(C + C') / 2| + 1 ≤ R * ((Γ p₀).gradient f' y ⬝ᵥ v) :=
        (div_mul_cancel₀ _ (half_pos hc₁).ne').symm.le.trans (mul_le_mul_of_nonneg_left h5.le hR.le)
      linarith [le_abs_self ((C + C') / 2)]

end SeibergWitten.HeegaardPlug
