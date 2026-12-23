/-
Short periodic isotopies over the punctured coordinates extend to all coordinates.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fill.Shell
import Mathlib.Topology.Order.IntermediateValue

/-!
# Filling the punctures of a periodic isotopy

The flow which fills one puncture is repeated at every point of the subgroup.  Followed by its
inverse, the isotopy fixes the spheres; as it starts at the identity, along the time no point
crosses a sphere, so outside the balls and inside them glue to a periodic isotopy over all
coordinates, which moves the coordinate by less than six radii.

## Main results

* `Topology.EuclideanFactor.IsPeriodicShort.exists_fill`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology

/-- A continuous function of the time which starts at least at a level and ends below it takes
it. -/
theorem exists_eq_level {d : ℝ → ℝ} (hd : Continuous d) {σ₁ r : ℝ} (h₀ : r ≤ d 0)
    (h₁ : d σ₁ ≤ r) : ∃ σ, d σ = r := by
  obtain ⟨σ, -, hσ⟩ := intermediate_value_uIcc hd.continuousOn
    (show r ∈ uIcc (d 0) (d σ₁) from mem_uIcc.2 (Or.inr ⟨h₁, h₀⟩))
  exact ⟨σ, hσ⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable {P : EuclideanFactor V Y} {J : PartialFamily (ℝ × E) Y} {Γ : AddSubgroup V}
  {p a η h : ℝ}

/-- The coordinate along a path in the domain is continuous. -/
theorem continuous_coord_path {x : ℝ → Y.carrier} (hx : Continuous x) (hm : ∀ σ, x σ ∈ P.domain) :
    Continuous fun σ => P.coord (x σ) :=
  P.continuousOn_coord.comp_continuous hx hm

/-- A family along the time is continuous where it is defined. -/
theorem continuous_family_path (F : PartialFamily (ℝ × E) Y) {e : E} {x : ℝ → Y.carrier}
    (hx : Continuous x) (hm : ∀ σ, ((σ, e), x σ) ∈ F.source) :
    Continuous fun σ => F.fn ((σ, e), x σ) :=
  F.continuousOn_fn.comp_continuous ((continuous_id.prodMk continuous_const).prodMk hx) hm

/-- **Short periodic isotopies over the punctured coordinates extend to all coordinates**: there
is a periodic isotopy over the whole part, short of size `6 a`, the identity from a greater
height on and on the fibres which the isotopy does not move, and equal to the isotopy with bent
time at distance at least `2 a` from the punctures. -/
theorem IsPeriodicShort.exists_fill [ProperSpace V] [FiniteDimensional ℝ E]
    (hJ : P.IsPeriodicShort J Γ a η h) {O : Set Y.carrier} (hIE : IsotopyExtensionIn Y O)
    (hO : P.domain ⊆ O) (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (hη : η ≤ a / 2) (ha : 0 < a)
    (hap : 6 * a < p) {h' : ℝ} (hh : h < h') {K : Set E} (hK : IsCompact K)
    (hJK : ∀ e ∉ K, J.TrivialAt e) :
    ∃ G : PartialFamily (ℝ × E) Y, G.source = univ ×ˢ P.domain ∧ G.target = univ ×ˢ P.domain ∧
      G.StartsAtId ∧
      (∀ z, z.2 ∈ P.domain → G.fn z ∈ P.domain ∧ dist (P.coord (G.fn z)) (P.coord z.2) < 6 * a) ∧
      (∀ z, z.2 ∈ P.domain → h' ≤ P.height z.2 → G.fn z = z.2) ∧
      (∀ e, J.TrivialAt e → G.TrivialAt e) ∧
      (∀ γ ∈ Γ, ∀ z, z.2 ∈ P.domain → G.fn (z.1, P.shift γ z.2) = P.shift γ (G.fn z)) ∧
      ∀ σ e, ∀ y ∈ P.domain, (∀ γ ∈ Γ, 2 * a ≤ dist (P.coord y) γ) →
        G.fn ((σ, e), y) = J.fn ((Real.smoothTransition σ, e), y) := by
  classical
  have hh₁ : h < (h + h') / 2 := by linarith
  obtain ⟨Φ, hΦ, hΦ0, hΦout, hΦtriv, hΦshell⟩ :=
    hJ.exists_shell_flow hIE hO hΓ hη ha hap hh₁ hK hJK
  obtain ⟨Ψ, hΨs, hΨt, hΨin, hΨfar⟩ := exists_translates (P := P) (fun γ : Γ => (γ : V)) (p := p)
    (s := 3 * a) (fun i j hij => by
      rw [dist_eq_norm]
      exact hΓ _ (Γ.sub_mem i.2 j.2) (sub_ne_zero.2 fun h => hij (Subtype.ext h)))
    (by linarith) (a := (0 : V)) hΦ hΦout
  simp only [zero_add] at hΨin hΨfar
  have hΨm : ∀ z, z.2 ∈ P.domain → z ∈ Ψ.source := fun z hz => hΨs ▸ ⟨trivial, hz⟩
  have hΨm' : ∀ z, z.2 ∈ P.domain → z ∈ Ψ.target := fun z hz => hΨt ▸ ⟨trivial, hz⟩
  have hΨd : ∀ z, z.2 ∈ P.domain → Ψ.fn z ∈ P.domain := fun z hz =>
    (hΨt ▸ Ψ.mk_fn_mem_target (hΨm z hz)).2
  have hΨd' : ∀ z, z.2 ∈ P.domain → Ψ.symm.fn z ∈ P.domain := fun z hz =>
    (hΨs ▸ Ψ.mk_symm_fn_mem_source (hΨm' z hz)).2
  -- the sum of translates does not move the fibres at time zero or those which the isotopy fixes
  have hΨid : ∀ z, z.2 ∈ P.domain → (∀ y, Φ.fn (z.1, y) = y) → Ψ.fn z = z.2 := fun z hz hid => by
    by_cases hnear : ∃ γ ∈ Γ, dist (P.coord z.2) γ ≤ 3 * a
    · obtain ⟨γ, hγ, hd⟩ := hnear
      rw [hΨin z hz ⟨γ, hγ⟩ hd, hid, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
    · push Not at hnear
      exact hΨfar z hz fun i => hnear i i.2
  have hΨ0 : ∀ e, ∀ y ∈ P.domain, Ψ.fn ((0, e), y) = y := fun e y hy =>
    hΨid ((0, e), y) hy fun y' => hΦ0 e y' (hΦ.mem_source _)
  have hΨ0' : ∀ e, ∀ y ∈ P.domain, Ψ.symm.fn ((0, e), y) = y := fun e y hy => by
    have h1 := Ψ.symm_fn_fn (hΨm ((0, e), y) hy)
    rwa [hΨ0 e y hy] at h1
  let Jc := J.clamp
  have hJs : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.over (punctured Γ a) → z ∈ Jc.source :=
    fun z hz => hJ.mem_source _ _ _ hz
  have hJt : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.over (punctured Γ a) → z ∈ Jc.target :=
    fun z hz => hJ.mem_target _ _ _ hz
  have hJc0 : ∀ e, ∀ y ∈ P.over (punctured Γ a), Jc.fn ((0, e), y) = y := fun e y hy =>
    hJ.startsAtId.clamp e y (hJs _ hy)
  have hsph : ∀ y ∈ P.domain, ∀ γ ∈ Γ, dist (P.coord y) γ = 2 * a →
      y ∈ P.over (punctured Γ a) := fun y hy γ hγ hd =>
    ⟨hy, mem_punctured_of_dist hΓ hγ (by linarith) (by linarith)⟩
  -- on the spheres the sum of translates is the isotopy
  have hshell : ∀ e, ∀ y ∈ P.domain, ∀ γ ∈ Γ, dist (P.coord y) γ = 2 * a →
      ∀ᶠ w in 𝓝 (e, y), ∀ σ : ℝ, Ψ.fn ((σ, w.1), w.2) = Jc.fn ((σ, w.1), w.2) := by
    intro e y hy γ hγ hd
    have hy₀ : P.shift (-γ) y ∈ P.over (sphere 0 (2 * a)) := ⟨P.shift_mem _ hy, by
      rw [mem_preimage, P.coord_shift _ hy, mem_sphere, dist_zero_right, ← sub_eq_add_neg,
        ← dist_eq_norm, hd]⟩
    have hc : Tendsto (fun w : E × Y.carrier => (w.1, P.shift (-γ) w.2)) (𝓝 (e, y))
        (𝓝 (e, P.shift (-γ) y)) := continuousAt_fst.prodMk
      (ContinuousAt.comp (g := fun u => P.shift (-γ) u) (f := Prod.snd)
        ((P.continuousOn_shift.comp (continuousOn_const.prodMk continuousOn_id) fun u hu =>
          ⟨trivial, hu⟩).continuousAt (P.isOpen_domain.mem_nhds hy)) continuousAt_snd)
    have hN : P.over (punctured Γ a ∩ ball γ (3 * a)) ∈ 𝓝 y :=
      (isOpen_over ((isOpen_punctured hΓ (by linarith)).inter isOpen_ball)).mem_nhds
        ⟨hy, (hsph y hy γ hγ hd).2, mem_ball.2 (by linarith)⟩
    filter_upwards [hc.eventually (hΦshell e _ hy₀), (continuous_snd.tendsto (e, y)).eventually hN]
      with w hw hw' σ
    rw [hΨin ((σ, w.1), w.2) hw'.1 ⟨γ, hγ⟩ (le_of_lt (mem_ball.1 hw'.2.2)), hw σ]
    have hw₀ : P.shift (-γ) w.2 ∈ P.over (punctured Γ a) := ⟨P.shift_mem _ hw'.1, by
      rw [mem_preimage, P.coord_shift _ hw'.1]
      exact add_mem_punctured (Γ.neg_mem hγ) hw'.2.1⟩
    rw [← hJ.fn_shift _ _ γ hγ _ hw₀, P.shift_shift _ _ hw'.1, add_neg_cancel,
      P.shift_zero hw'.1]
    rfl
  let out : Set Y.carrier := P.over {v | ∀ γ ∈ Γ, 2 * a ≤ dist v γ}
  have hout : ∀ y ∈ out, y ∈ P.over (punctured Γ a) := fun y hy =>
    ⟨hy.1, fun γ hγ => by linarith [hy.2 γ hγ]⟩
  -- no point outside crosses a sphere
  have key₁ : ∀ σ e, ∀ y ∈ out, Ψ.symm.fn ((σ, e), Jc.fn ((σ, e), y)) ∈ out := by
    intro σ₁ e y hy
    have hjd : ∀ σ, Jc.fn ((σ, e), y) ∈ P.domain := fun σ => hJ.mem_domain _ _ _ (hout y hy)
    let x : ℝ → Y.carrier := fun σ => Ψ.symm.fn ((σ, e), Jc.fn ((σ, e), y))
    have hxd : ∀ σ, x σ ∈ P.domain := fun σ => hΨd' _ (hjd σ)
    refine ⟨hxd σ₁, fun γ hγ => le_of_not_gt fun hlt => ?_⟩
    have hx : Continuous x := continuous_family_path Ψ.symm
      (continuous_family_path Jc continuous_const fun σ => hJs _ (hout y hy)) fun σ =>
        hΨm' _ (hjd σ)
    have hx0 : x 0 = y := by simp [x, hJc0 e y (hout y hy), hΨ0' e y hy.1]
    obtain ⟨σ, hσ⟩ := exists_eq_level (d := fun σ => dist (P.coord (x σ)) γ)
      ((continuous_coord_path hx hxd).dist continuous_const) (r := 2 * a)
      (hx0.symm ▸ hy.2 γ hγ : 2 * a ≤ dist (P.coord (x 0)) γ) hlt.le
    have h1 := (hshell e (x σ) (hxd σ) γ hγ hσ).self_of_nhds σ
    rw [Ψ.fn_symm_fn (hΨm' ((σ, e), Jc.fn ((σ, e), y)) (hjd σ))] at h1
    have h2 : y = x σ := Jc.eq_of_fn_eq (e := (σ, e)) (hJs _ (hout y hy))
      (hJs _ (hsph _ (hxd σ) γ hγ hσ)) h1
    have h3 := (hshell e y hy.1 γ hγ (h2 ▸ hσ)).self_of_nhds σ₁
    have h4 := Ψ.symm_fn_fn (hΨm ((σ₁, e), y) hy.1)
    rw [h3] at h4
    exact absurd (h4 ▸ hlt) (by rw [h2]; exact fun h => h.ne hσ)
  have key₂ : ∀ σ e, ∀ y ∈ out, Ψ.fn ((σ, e), y) ∈ P.over (punctured Γ a) ∧
      Jc.symm.fn ((σ, e), Ψ.fn ((σ, e), y)) ∈ out := by
    intro σ₁ e y hy
    have hu : ∀ σ, Ψ.fn ((σ, e), y) ∈ P.over (punctured Γ a) := by
      refine fun σ₂ => ⟨hΨd _ hy.1, fun γ hγ => lt_of_not_ge fun hle => ?_⟩
      let w := Ψ.fn ((σ₂, e), y)
      let x : ℝ → Y.carrier := fun σ => Ψ.symm.fn ((σ, e), w)
      have hwd : w ∈ P.domain := hΨd _ hy.1
      have hxd : ∀ σ, x σ ∈ P.domain := fun σ => hΨd' _ hwd
      have hx : Continuous x :=
        continuous_family_path Ψ.symm continuous_const fun σ => hΨm' _ hwd
      have hx0 : x 0 = w := hΨ0' e w hwd
      have hx2 : x σ₂ = y := Ψ.symm_fn_fn (hΨm ((σ₂, e), y) hy.1)
      obtain ⟨σ, hσ⟩ := exists_eq_level (d := fun σ => -dist (P.coord (x σ)) γ)
        ((continuous_coord_path hx hxd).dist continuous_const).neg (r := -(2 * a))
        (σ₁ := σ₂) (by rw [hx0]; linarith) (by rw [hx2]; linarith [hy.2 γ hγ])
      have hσ' : dist (P.coord (x σ)) γ = 2 * a := by linarith
      have h1 := (hshell e (x σ) (hxd σ) γ hγ hσ').self_of_nhds σ
      rw [Ψ.fn_symm_fn (hΨm' ((σ, e), w) hwd)] at h1
      have h2 : dist (P.coord w) (P.coord (x σ)) < η := by
        rw [show w = Jc.fn ((σ, e), x σ) from h1]
        exact hJ.dist_lt _ _ _ (hsph _ (hxd σ) γ hγ hσ')
      linarith [dist_triangle_left (P.coord (x σ)) γ (P.coord w), dist_comm (P.coord w) (P.coord (x σ))]
    refine ⟨hu σ₁, ?_⟩
    let x : ℝ → Y.carrier := fun σ => Jc.symm.fn ((σ, e), Ψ.fn ((σ, e), y))
    have hxd : ∀ σ, x σ ∈ P.domain := fun σ => hJ.symm_mem_domain _ _ _ (hu σ)
    refine ⟨hxd σ₁, fun γ hγ => le_of_not_gt fun hlt => ?_⟩
    have hx : Continuous x := continuous_family_path Jc.symm
      (continuous_family_path Ψ continuous_const fun σ => hΨm _ hy.1) fun σ => hJt _ (hu σ)
    have hx0 : x 0 = y := by
      have h1 := Jc.symm_fn_fn (hJs ((0, e), y) (hout y hy))
      rw [hJc0 e y (hout y hy)] at h1
      simp [x, hΨ0 e y hy.1, h1]
    obtain ⟨σ, hσ⟩ := exists_eq_level (d := fun σ => dist (P.coord (x σ)) γ)
      ((continuous_coord_path hx hxd).dist continuous_const) (r := 2 * a)
      (hx0.symm ▸ hy.2 γ hγ : 2 * a ≤ dist (P.coord (x 0)) γ) hlt.le
    have h1 := (hshell e (x σ) (hxd σ) γ hγ hσ).self_of_nhds σ
    rw [Jc.fn_symm_fn (hJt ((σ, e), Ψ.fn ((σ, e), y)) (hu σ))] at h1
    have h2 : x σ = y := Ψ.eq_of_fn_eq (e := (σ, e)) (hΨm _ (hxd σ)) (hΨm _ hy.1) h1
    rw [h2] at hσ
    have h3 := (hshell e y hy.1 γ hγ hσ).self_of_nhds σ₁
    have h4 := Jc.symm_fn_fn (hJs ((σ₁, e), y) (hout y hy))
    rw [← h3] at h4
    simp only [h4] at hlt
    linarith
  -- the isotopy followed by the inverse of the sum, outside the balls
  let f : (ℝ × E) × Y.carrier → Y.carrier := fun z =>
    if z.2 ∈ out then Ψ.symm.fn (z.1, Jc.fn z) else z.2
  let g : (ℝ × E) × Y.carrier → Y.carrier := fun z =>
    if z.2 ∈ out then Jc.symm.fn (z.1, Ψ.fn z) else z.2
  have hfg : ∀ z ∈ (univ : Set (ℝ × E)) ×ˢ P.domain,
      (z.1, f z) ∈ univ ×ˢ P.domain ∧ g (z.1, f z) = z.2 := by
    rintro ⟨⟨σ, e⟩, y⟩ ⟨-, hy⟩
    by_cases hyo : y ∈ out
    · simp only [f, g, if_pos hyo, if_pos (key₁ σ e y hyo)]
      refine ⟨⟨trivial, (key₁ σ e y hyo).1⟩, ?_⟩
      rw [Ψ.fn_symm_fn (hΨm' ((σ, e), Jc.fn ((σ, e), y)) (hJ.mem_domain _ _ _ (hout y hyo)))]
      exact Jc.symm_fn_fn (hJs ((σ, e), y) (hout y hyo))
    · simp only [f, g, if_neg hyo]
      exact ⟨⟨trivial, hy⟩, trivial⟩
  have hgf : ∀ z ∈ (univ : Set (ℝ × E)) ×ˢ P.domain,
      (z.1, g z) ∈ univ ×ˢ P.domain ∧ f (z.1, g z) = z.2 := by
    rintro ⟨⟨σ, e⟩, y⟩ ⟨-, hy⟩
    by_cases hyo : y ∈ out
    · obtain ⟨hu, hx⟩ := key₂ σ e y hyo
      simp only [f, g, if_pos hyo, if_pos hx]
      refine ⟨⟨trivial, hx.1⟩, ?_⟩
      rw [Jc.fn_symm_fn (hJt ((σ, e), Ψ.fn ((σ, e), y)) hu)]
      exact Ψ.symm_fn_fn (hΨm _ hy)
    · simp only [f, g, if_neg hyo]
      exact ⟨⟨trivial, hy⟩, trivial⟩
  -- near every point the two maps are composites or the identity
  have hloc : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain →
      (f =ᶠ[𝓝 z] Prod.snd ∧ g =ᶠ[𝓝 z] Prod.snd) ∨
      ((univ : Set (ℝ × E)) ×ˢ P.over (punctured Γ (2 * a)) ∈ 𝓝 z) := by
    intro z hz
    by_cases hin : ∃ γ ∈ Γ, dist (P.coord z.2) γ < 2 * a
    · obtain ⟨γ, hγ, hd⟩ := hin
      have hev : ∀ᶠ w in 𝓝 z, w.2 ∉ out := by
        filter_upwards [(continuous_snd.tendsto z).eventually ((isOpen_over isOpen_ball).mem_nhds
          (show z.2 ∈ P.over (ball γ (2 * a)) from ⟨hz, mem_ball.2 hd⟩))] with w hw hwo
        linarith [hwo.2 γ hγ, mem_ball.1 hw.2]
      exact Or.inl ⟨hev.mono fun w hw => if_neg hw, hev.mono fun w hw => if_neg hw⟩
    push Not at hin
    by_cases hon : ∃ γ ∈ Γ, dist (P.coord z.2) γ = 2 * a
    · obtain ⟨γ, hγ, hd⟩ := hon
      have hc : Tendsto (fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (𝓝 z) (𝓝 (z.1.2, z.2)) :=
        (by fun_prop : Continuous _).tendsto' _ _ rfl
      have hev := hc.eventually (hshell z.1.2 z.2 hz γ hγ hd)
      have hevd := (continuous_snd.tendsto z).eventually (P.isOpen_domain.mem_nhds hz)
      refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [hev, hevd] with w hw hwd
        by_cases hwo : w.2 ∈ out
        · show (if w.2 ∈ out then _ else _) = _
          rw [if_pos hwo, ← hw w.1.1]
          exact Ψ.symm_fn_fn (hΨm w hwd)
        · exact if_neg hwo
      · filter_upwards [hev] with w hw
        by_cases hwo : w.2 ∈ out
        · show (if w.2 ∈ out then _ else _) = _
          rw [if_pos hwo, hw w.1.1]
          exact Jc.symm_fn_fn (hJs w (hout _ hwo))
        · exact if_neg hwo
    · push Not at hon
      exact Or.inr ((isOpen_univ.prod (isOpen_over (isOpen_punctured hΓ (by linarith)))).mem_nhds
        ⟨trivial, hz, fun γ hγ => lt_of_le_of_ne (hin γ hγ) (hon γ hγ).symm⟩)
  have hout' : ∀ z : (ℝ × E) × Y.carrier, z ∈ univ ×ˢ P.over (punctured Γ (2 * a)) → z.2 ∈ out :=
    fun z hz => ⟨hz.2.1, fun γ hγ => (hz.2.2 γ hγ).le⟩
  have hf₂ : EqOn f (Jc.trans Ψ.symm).fn (univ ×ˢ P.over (punctured Γ (2 * a))) := fun z hz =>
    (if_pos (hout' z hz)).trans (PartialFamily.fn_trans (hJs z (hout _ (hout' z hz)))).symm
  have hg₂ : EqOn g (Ψ.trans Jc.symm).fn (univ ×ˢ P.over (punctured Γ (2 * a))) := fun z hz =>
    (if_pos (hout' z hz)).trans (PartialFamily.fn_trans (hΨm z hz.2.1)).symm
  have hf₂s : (univ : Set (ℝ × E)) ×ˢ P.over (punctured Γ (2 * a)) ⊆ (Jc.trans Ψ.symm).source :=
    fun z hz => PartialFamily.mem_trans_source.2 ⟨hJs z (hout _ (hout' z hz)),
      hΨm' _ (hJ.mem_domain _ _ _ (hout _ (hout' z hz)))⟩
  have hg₂s : (univ : Set (ℝ × E)) ×ˢ P.over (punctured Γ (2 * a)) ⊆ (Ψ.trans Jc.symm).source :=
    fun z hz => PartialFamily.mem_trans_source.2 ⟨hΨm z hz.2.1,
      hJt _ (key₂ z.1.1 z.1.2 z.2 (hout' z hz)).1⟩
  let R : PartialFamily (ℝ × E) Y := PartialFamily.ofMaps f g (univ ×ˢ P.domain)
    (univ ×ˢ P.domain) (isOpen_univ.prod P.isOpen_domain) (isOpen_univ.prod P.isOpen_domain)
    hfg hgf
    (fun z hz => ((hloc z hz.2).elim (fun h => continuousAt_snd.congr h.1.symm) fun h =>
      (((Jc.trans Ψ.symm).continuousOn_fn.mono hf₂s).continuousAt h).congr
        (hf₂.eventuallyEq_of_mem h).symm).continuousWithinAt)
    (fun z hz => ((hloc z hz.2).elim (fun h => continuousAt_snd.congr h.2.symm) fun h =>
      (((Ψ.trans Jc.symm).continuousOn_fn.mono hg₂s).continuousAt h).congr
        (hg₂.eventuallyEq_of_mem h).symm).continuousWithinAt)
    (.of_eventuallyEq fun z hz => (hloc z hz.2).elim
      (fun h => ⟨_, _, h.1, fun _ hw => hw, isConicallySmoothFamilyOn_snd _⟩)
      fun h => ⟨_, _, h, hf₂, (Jc.trans Ψ.symm).smooth.mono hf₂s⟩)
    (.of_eventuallyEq fun z hz => (hloc z hz.2).elim
      (fun h => ⟨_, _, h.2, fun _ hw => hw, isConicallySmoothFamilyOn_snd _⟩)
      fun h => ⟨_, _, h, hg₂, (Ψ.trans Jc.symm).smooth.mono hg₂s⟩)
  -- the filled isotopy
  have hfn : ∀ z, z.2 ∈ P.domain → (R.trans Ψ).fn z = if z.2 ∈ out then Jc.fn z else Ψ.fn z := by
    intro z hz
    rw [PartialFamily.fn_trans (show z ∈ R.source from ⟨trivial, hz⟩), show R.fn z = f z from rfl]
    by_cases hzo : z.2 ∈ out
    · simp only [f, if_pos hzo]
      exact Ψ.fn_symm_fn (hΨm' (z.1, Jc.fn z) (hJ.mem_domain _ _ _ (hout _ hzo)))
    · simp only [f, if_neg hzo]
  have hs : (R.trans Ψ).source = univ ×ˢ P.domain := by
    ext z
    exact PartialFamily.mem_trans_source.trans
      ⟨fun hz => hz.1, fun hz => ⟨hz, hΨm _ (hfg z hz).1.2⟩⟩
  have ht : (R.trans Ψ).target = univ ×ˢ P.domain := by
    ext z
    change z ∈ (Ψ.symm.trans R.symm).source ↔ _
    rw [PartialFamily.mem_trans_source]
    exact ⟨fun hz => hΨt ▸ hz.1, fun hz => ⟨hΨm' z hz.2, trivial, hΨd' z hz.2⟩⟩
  refine ⟨R.trans Ψ, hs, ht, fun e y hy => ?_, fun z hz => ?_, fun z hz hzh => ?_,
    fun e he σ y hy => ?_, fun γ hγ z hz => ?_, fun σ e y hy hfar => ?_⟩
  · have hy' : y ∈ P.domain := (hs ▸ hy).2
    rw [hfn _ hy']
    by_cases hyo : y ∈ out
    · exact (if_pos hyo).trans (hJc0 e y (hout y hyo))
    · exact (if_neg hyo).trans (hΨ0 e y hy')
  · rw [hfn z hz]
    by_cases hzo : z.2 ∈ out
    · rw [if_pos hzo]
      exact ⟨hJ.mem_domain _ _ _ (hout _ hzo),
        (hJ.dist_lt _ _ _ (hout _ hzo)).trans_le (by linarith)⟩
    rw [if_neg hzo]
    refine ⟨hΨd z hz, ?_⟩
    have hex : ∃ γ ∈ Γ, dist (P.coord z.2) γ < 2 * a := by
      by_contra hcon
      push Not at hcon
      exact hzo ⟨hz, hcon⟩
    obtain ⟨γ, hγ, hd⟩ := hex
    rw [hΨin z hz ⟨γ, hγ⟩ (by linarith)]
    by_cases hb : P.shift (-γ) z.2 ∈ P.block (closedBall 0 (3 * a)) ((h + h') / 2)
    · have him := ((hΦ.mk_fn_mem_iff (W := univ ×ˢ P.block (closedBall 0 (3 * a)) ((h + h') / 2))
        (fun w hw => hΦout w fun hw' => hw ⟨trivial, hw'⟩) (z.1, P.shift (-γ) z.2)).2
          ⟨trivial, hb⟩).2
      rw [P.coord_shift _ him.1, dist_eq_norm]
      have h1 := mem_closedBall_zero_iff.1 him.2.1
      rw [dist_eq_norm] at hd
      calc _ = ‖P.coord (Φ.fn (z.1, P.shift (-γ) z.2)) - (P.coord z.2 - γ)‖ := by
            rw [show P.coord (Φ.fn (z.1, P.shift (-γ) z.2)) + γ - P.coord z.2 =
              P.coord (Φ.fn (z.1, P.shift (-γ) z.2)) - (P.coord z.2 - γ) by abel]
        _ ≤ _ := norm_sub_le _ _
        _ < 6 * a := by linarith
    · rw [hΦout _ hb, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz, dist_self]
      linarith
  · rw [hfn z hz]
    by_cases hzo : z.2 ∈ out
    · exact (if_pos hzo).trans (hJ.eq_of_le_height _ _ _ (hout _ hzo) (hh.le.trans hzh))
    rw [if_neg hzo]
    by_cases hnear : ∃ γ ∈ Γ, dist (P.coord z.2) γ ≤ 3 * a
    · obtain ⟨γ, hγ, hd⟩ := hnear
      have hnot : P.shift (-γ) z.2 ∉ P.block (closedBall 0 (3 * a)) ((h + h') / 2) := fun hb => by
        have h1 := hb.2.2
        rw [P.height_shift _ hz] at h1
        linarith
      rw [hΨin z hz ⟨γ, hγ⟩ hd, hΦout _ hnot, P.shift_shift _ _ hz, add_neg_cancel,
        P.shift_zero hz]
    · push Not at hnear
      exact hΨfar z hz fun i => hnear i i.2
  · have hy' : y ∈ P.domain := (hs ▸ hy).2
    rw [hfn _ hy']
    by_cases hyo : y ∈ out
    · exact (if_pos hyo).trans (he _ y (hJs ((σ, e), y) (hout y hyo)))
    · exact (if_neg hyo).trans (hΨid _ hy' fun y' => hΦtriv e he σ y' (hΦ.mem_source _))
  · have hz' : P.shift γ z.2 ∈ P.domain := P.shift_mem _ hz
    rw [hfn z hz, hfn _ hz']
    have hiff : P.shift γ z.2 ∈ out ↔ z.2 ∈ out := by
      refine ⟨fun h => ⟨hz, fun γ' hγ' => ?_⟩, fun h => ⟨hz', fun γ' hγ' => ?_⟩⟩
      · have h1 := h.2 (γ' + γ) (Γ.add_mem hγ' hγ)
        rwa [P.coord_shift _ hz, dist_add_right] at h1
      · have h1 := h.2 (γ' - γ) (Γ.sub_mem hγ' hγ)
        rw [P.coord_shift _ hz]
        rwa [← dist_add_right _ (γ' - γ) γ, sub_add_cancel] at h1
    by_cases hzo : z.2 ∈ out
    · rw [if_pos hzo, if_pos (hiff.2 hzo)]
      exact hJ.fn_shift _ _ γ hγ _ (hout _ hzo)
    rw [if_neg hzo, if_neg (hiff.not.2 hzo)]
    have hex : ∃ γ' ∈ Γ, dist (P.coord z.2) γ' < 2 * a := by
      by_contra hcon
      push Not at hcon
      exact hzo ⟨hz, hcon⟩
    obtain ⟨γ', hγ', hd⟩ := hex
    rw [hΨin z hz ⟨γ', hγ'⟩ (by linarith),
      hΨin (z.1, P.shift γ z.2) hz' ⟨γ' + γ, Γ.add_mem hγ' hγ⟩
        (by rw [P.coord_shift _ hz, dist_add_right]; linarith)]
    simp only
    rw [P.shift_shift _ _ hz, show -(γ' + γ) + γ = -γ' by abel]
    have hm : Φ.fn (z.1, P.shift (-γ') z.2) ∈ P.domain := by
      by_cases hb : P.shift (-γ') z.2 ∈ P.block (closedBall 0 (3 * a)) ((h + h') / 2)
      · exact ((hΦ.mk_fn_mem_iff (W := univ ×ˢ P.block (closedBall 0 (3 * a)) ((h + h') / 2))
          (fun w hw => hΦout w fun hw' => hw ⟨trivial, hw'⟩) (z.1, P.shift (-γ') z.2)).2
            ⟨trivial, hb⟩).2.1
      · rw [hΦout _ hb]
        exact P.shift_mem _ hz
    rw [P.shift_shift _ _ hm, add_comm γ γ']
  · rw [hfn _ hy, if_pos (show y ∈ out from ⟨hy, hfar⟩)]
    rfl

end EuclideanFactor

end Topology
