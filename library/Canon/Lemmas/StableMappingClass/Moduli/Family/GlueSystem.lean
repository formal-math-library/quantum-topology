/-
Functions glued from fibred discs, depending on a parameter.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Montel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Gluing systems of fibred discs

A gluing system over a space of parameters `P` has finitely many discs and relations: on an open
set of pairs (point, parameter) the function of one disc is a holomorphic multiple of the function
of another disc at a holomorphically varying point.  The fibres of a holomorphic family of curves
in finitely many fibred charts are such systems.

## Main definitions

* `StableMappingClass.Moduli.GlueSystem`, `GlueSystem.Holds`, `GlueSystem.Solves`

## Main results

* `StableMappingClass.Moduli.GlueSystem.exists_cover`: uniform bounds for the relations.
* `StableMappingClass.Moduli.GlueSystem.exists_limit`: limits of approximate solutions.
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable (ι : Type*) (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Discs indexed by `ι` with relations depending holomorphically on a parameter in `P`, which
for the parameter zero carry each closed disc of radius `3/4` into the discs of radius `1/2`. -/
structure GlueSystem where
  /-- The relations. -/
  rel : Type*
  /-- The disc of the left side. -/
  src : rel → ι
  /-- The disc of the right side. -/
  tgt : rel → ι
  /-- Where a relation holds. -/
  dom : rel → Set (ℂ × P)
  isOpen_dom : ∀ k, IsOpen (dom k)
  /-- The change of coordinate. -/
  map : rel → ℂ × P → ℂ
  /-- The factor. -/
  coef : rel → ℂ × P → ℂ
  differentiableOn_map : ∀ k, DifferentiableOn ℂ (map k) (dom k)
  differentiableOn_coef : ∀ k, DifferentiableOn ℂ (coef k) (dom k)
  cover : ∀ α, ∀ z ∈ closedBall (0 : ℂ) (3 / 4),
    ∃ k, src k = α ∧ (z, 0) ∈ dom k ∧ map k (z, 0) ∈ ball (0 : ℂ) (1 / 2)

namespace GlueSystem

variable {ι P} (S : GlueSystem ι P)

/-- Functions on the discs of radius `ρ` satisfying the relations at `b` with right sides `e`. -/
def Holds (ρ : ℝ) (b : P) (H : ι → ℂ → ℂ) (e : S.rel → ℂ → ℂ) : Prop :=
  (∀ α, DifferentiableOn ℂ (H α) (ball 0 ρ)) ∧
    ∀ k z, (z, b) ∈ S.dom k → z ∈ ball (0 : ℂ) ρ → S.map k (z, b) ∈ ball (0 : ℂ) ρ →
      H (S.src k) z = S.coef k (z, b) * H (S.tgt k) (S.map k (z, b)) + e k z

/-- The homogeneous relations. -/
def Solves (ρ : ℝ) (b : P) (H : ι → ℂ → ℂ) : Prop :=
  S.Holds ρ b H fun _ _ => 0

variable {S} {ρ r : ℝ} {b : P} {H H' : ι → ℂ → ℂ} {e e' : S.rel → ℂ → ℂ}

theorem Holds.mono (h : S.Holds ρ b H e) (hr : r ≤ ρ) : S.Holds r b H e :=
  ⟨fun α => (h.1 α).mono (ball_subset_ball hr), fun k z hk hz hm =>
    h.2 k z hk (ball_subset_ball hr hz) (ball_subset_ball hr hm)⟩

theorem Holds.add (h : S.Holds ρ b H e) (h' : S.Holds ρ b H' e') :
    S.Holds ρ b (fun α z => H α z + H' α z) fun k z => e k z + e' k z :=
  ⟨fun α => (h.1 α).add (h'.1 α), fun k z hk hz hm => by
    dsimp only
    rw [h.2 k z hk hz hm, h'.2 k z hk hz hm]; ring⟩

theorem Holds.const_mul (h : S.Holds ρ b H e) (a : ℂ) :
    S.Holds ρ b (fun α z => a * H α z) fun k z => a * e k z :=
  ⟨fun α => (h.1 α).const_mul a, fun k z hk hz hm => by
    dsimp only
    rw [h.2 k z hk hz hm]; ring⟩

theorem Holds.solves_sub (h : S.Holds ρ b H e) (h' : S.Holds ρ b H' e) :
    S.Solves ρ b fun α z => H α z - H' α z :=
  ⟨fun α => (h.1 α).sub (h'.1 α), fun k z hk hz hm => by
    dsimp only
    rw [h.2 k z hk hz hm, h'.2 k z hk hz hm]; ring⟩

variable (S) [FiniteDimensional ℂ P]

/-- Near the parameter zero the relations of the cover are bounded and Lipschitz. -/
theorem exists_cover [Finite ι] : ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ b ∈ closedBall (0 : P) δ,
    ∀ α, ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ∃ k, S.src k = α ∧ ∀ b' ∈ closedBall (0 : P) δ,
      (z, b') ∈ S.dom k ∧ S.map k (z, b') ∈ ball (0 : ℂ) (1 / 2) ∧ ‖S.coef k (z, b')‖ ≤ C ∧
      ‖S.map k (z, b') - S.map k (z, b)‖ ≤ C * ‖b' - b‖ ∧
      ‖S.coef k (z, b') - S.coef k (z, b)‖ ≤ C * ‖b' - b‖ := by
  have := FiniteDimensional.proper ℂ P
  have hloc : ∀ p : ι × closedBall (0 : ℂ) (3 / 4), ∃ k, S.src k = p.1 ∧ ∃ r > (0 : ℝ),
      ∃ C ≥ (0 : ℝ),
      ∀ x ∈ closedBall ((p.2 : ℂ), (0 : P)) r, x ∈ S.dom k ∧ S.map k x ∈ ball (0 : ℂ) (1 / 2) ∧
        ‖S.coef k x‖ ≤ C ∧ ‖fderiv ℂ (S.map k) x‖ ≤ C ∧ ‖fderiv ℂ (S.coef k) x‖ ≤ C := by
    rintro ⟨α, z, hz⟩
    obtain ⟨k, hk, hd, hm⟩ := S.cover α z hz
    refine ⟨k, hk, ?_⟩
    have ho : IsOpen (S.dom k ∩ S.map k ⁻¹' ball (0 : ℂ) (1 / 2)) :=
      (S.differentiableOn_map k).continuousOn.isOpen_inter_preimage (S.isOpen_dom k) isOpen_ball
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨hd, hm⟩)
    have hsub : closedBall (z, (0 : P)) r ⊆ S.dom k := hrs.trans inter_subset_left
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall _ r).exists_bound_of_continuousOn
      ((S.differentiableOn_coef k).continuousOn.mono hsub)
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall _ r).exists_bound_of_continuousOn
      ((differentiableOn_fderiv (S.isOpen_dom k) (S.differentiableOn_map k)).continuousOn.mono hsub)
    obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall _ r).exists_bound_of_continuousOn
      ((differentiableOn_fderiv (S.isOpen_dom k) (S.differentiableOn_coef k)).continuousOn.mono
        hsub)
    refine ⟨r, hr, max (max C₁ C₂) (max C₃ 0), le_max_of_le_right (le_max_right _ _),
      fun x hx => ⟨hsub hx, (hrs hx).2, ?_, ?_, ?_⟩⟩
    · exact (hC₁ x hx).trans (le_max_of_le_left (le_max_left _ _))
    · exact (hC₂ x hx).trans (le_max_of_le_left (le_max_right _ _))
    · exact (hC₃ x hx).trans (le_max_of_le_right (le_max_left _ _))
  choose k hk r hr C hC hB using hloc
  have hfin : ∀ α, ∃ t : Finset (closedBall (0 : ℂ) (3 / 4)),
      closedBall (0 : ℂ) (3 / 4) ⊆ ⋃ w ∈ t, ball (w : ℂ) (r (α, w)) := fun α =>
    (isCompact_closedBall (0 : ℂ) (3 / 4)).elim_finite_subcover
      (fun w : closedBall (0 : ℂ) (3 / 4) => ball (w : ℂ) (r (α, w))) (fun _ => isOpen_ball)
      fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩
  choose t ht using hfin
  classical
  cases nonempty_fintype ι
  let T : Finset (ι × closedBall (0 : ℂ) (3 / 4)) :=
    Finset.univ.biUnion fun α => (t α).image (Prod.mk α)
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ > (0 : ℝ), ∀ p ∈ T, δ ≤ r p := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨T.inf' h r, (Finset.lt_inf'_iff h).2 fun p _ => hr p, fun p hp => Finset.inf'_le r hp⟩
  refine ⟨δ, hδ, ∑ p ∈ T, C p, Finset.sum_nonneg fun p _ => hC p, fun b hb α z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht α hz)
  have hpT : (α, w) ∈ T :=
    Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, Finset.mem_image_of_mem _ hw⟩
  have hle : C (α, w) ≤ ∑ p ∈ T, C p := Finset.single_le_sum (fun p _ => hC p) hpT
  have hin : ∀ b' ∈ closedBall (0 : P) δ,
      (z, b') ∈ closedBall ((w : ℂ), (0 : P)) (r (α, w)) := fun b' hb' => by
    rw [← closedBall_prod_same]
    exact ⟨ball_subset_closedBall hzw, closedBall_subset_closedBall (hδT _ hpT) hb'⟩
  refine ⟨k (α, w), hk _, fun b' hb' => ?_⟩
  obtain ⟨h1, h2, h3, -, -⟩ := hB (α, w) _ (hin b' hb')
  have hlip : ∀ f : ℂ × P → ℂ, DifferentiableOn ℂ f (S.dom (k (α, w))) →
      (∀ x ∈ closedBall ((w : ℂ), (0 : P)) (r (α, w)), ‖fderiv ℂ f x‖ ≤ C (α, w)) →
      ‖f (z, b') - f (z, b)‖ ≤ (∑ p ∈ T, C p) * ‖b' - b‖ := fun f hf hfb => by
    refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf x (hB _ x hx).1).differentiableAt
        ((S.isOpen_dom _).mem_nhds (hB _ x hx).1)) hfb (hin b hb) (hin b' hb')).trans ?_
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    gcongr
  exact ⟨h1, h2, h3.trans hle, hlip _ (S.differentiableOn_map _) fun x hx => (hB _ x hx).2.2.2.1,
    hlip _ (S.differentiableOn_coef _) fun x hx => (hB _ x hx).2.2.2.2⟩

omit [FiniteDimensional ℂ P] in
/-- Limits along a subsequence of bounded functions satisfying the relations approximately. -/
theorem exists_limit [Finite ι] {bn : ℕ → P} (hbn : Tendsto bn atTop (𝓝 b))
    {Hn : ℕ → ι → ℂ → ℂ} {M : ℝ} (hr : r < ρ)
    (hd : ∀ n α, DifferentiableOn ℂ (Hn n α) (ball 0 ρ))
    (hM : ∀ n α, ∀ z ∈ ball (0 : ℂ) ρ, ‖Hn n α z‖ ≤ M)
    (he : ∀ k z, (z, b) ∈ S.dom k → z ∈ ball (0 : ℂ) r → S.map k (z, b) ∈ ball (0 : ℂ) r →
      Tendsto (fun n => Hn n (S.src k) z -
        S.coef k (z, bn n) * Hn n (S.tgt k) (S.map k (z, bn n))) atTop (𝓝 (e k z))) :
    ∃ (σ : ℕ → ℕ) (G : ι → ℂ → ℂ), StrictMono σ ∧ S.Holds r b G e ∧
      ∀ α, ContinuousOn (G α) (closedBall 0 r) ∧
        TendstoUniformlyOn (fun n => Hn (σ n) α) (G α) atTop (closedBall 0 r) := by
  obtain ⟨σ, G, hσ, hG⟩ := exists_common_subseq hr hd hM
  refine ⟨σ, G, hσ, ⟨fun α => (hG α).1, fun k z hk hz hm => ?_⟩, fun α => (hG α).2⟩
  have hb' : Tendsto (fun n => ((z, bn (σ n)) : ℂ × P)) atTop (𝓝 (z, b)) :=
    tendsto_const_nhds.prodMk_nhds (hbn.comp hσ.tendsto_atTop)
  have hmap : Tendsto (fun n => S.map k (z, bn (σ n))) atTop (𝓝 (S.map k (z, b))) :=
    ((S.differentiableOn_map k).continuousOn.continuousAt
      ((S.isOpen_dom k).mem_nhds hk)).tendsto.comp hb'
  have hcoef : Tendsto (fun n => S.coef k (z, bn (σ n))) atTop (𝓝 (S.coef k (z, b))) :=
    ((S.differentiableOn_coef k).continuousOn.continuousAt
      ((S.isOpen_dom k).mem_nhds hk)).tendsto.comp hb'
  have hval : ∀ α {w : ℕ → ℂ} {w₀ : ℂ}, w₀ ∈ ball (0 : ℂ) r → Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun n => Hn (σ n) α (w n)) atTop (𝓝 (G α w₀)) := fun α w w₀ h₀ hw =>
    ((hG α).2.2.mono ball_subset_closedBall).tendsto_comp
      (((hG α).1.continuousOn) w₀ h₀)
      (tendsto_nhdsWithin_iff.2 ⟨hw, hw (isOpen_ball.mem_nhds h₀)⟩)
  have h := ((hval (S.src k) hz tendsto_const_nhds).sub
    (hcoef.mul (hval (S.tgt k) hm hmap)))
  have := tendsto_nhds_unique h ((he k z hk hz hm).comp hσ.tendsto_atTop)
  rw [← this]
  ring

end GlueSystem

end StableMappingClass.Moduli
