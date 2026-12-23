import Canon.Lemmas.Port.Topology.Plane.CrosscutSides
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# A closed disc that only finitely many crosscuts enter

For a family of disjoint crosscuts of the closed disc whose diameters tend to zero, the part of
the disc on the side of a central disc of every crosscut avoiding it is a Jordan domain. In a
parametrisation of it the finitely many crosscuts that meet the central disc are straight chords,
and no other crosscut enters it.
-/

noncomputable section

open Complex Set Metric Function Bornology
open scoped Topology

namespace Port

variable {ι : Type*} {e : ι → ℝ → ℂ} {g : ι → ℂ → ℝ} {r : ι → ℂ → ℂ}

/-- The identity of a circle about zero has no continuous logarithm. -/
lemma not_hasLogOn_smul {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ HasLogOn (fun z : ℂ ↦ (ρ : ℂ) * z) (sphere 0 1) := by
  rintro ⟨θ, hθ, hexp⟩
  have hmem : ∀ t : ℝ, exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t ↦ by
    simp [Complex.norm_exp_ofReal_mul_I]
  have h1 : ∀ t : ℝ, exp (θ (exp (t * I))) = exp ((Real.log ρ : ℂ) + t * I) := fun t ↦ by
    rw [hexp _ (hmem t), exp_add, ← ofReal_exp, Real.exp_log hρ]
  obtain ⟨n, hn, hn'⟩ := exists_int_sub_eq (S := (univ : Set ℝ))
    (θ := fun t : ℝ ↦ θ (exp (t * I))) (η := fun t : ℝ ↦ (Real.log ρ : ℂ) + t * I)
    (hθ.comp_continuous (by fun_prop) hmem).continuousOn (by fun_prop) fun t _ ↦ h1 t
  have hc := isPreconnected_univ.constant hn (mem_univ 0) (mem_univ (2 * Real.pi))
  have e0 := hn' 0 (mem_univ _)
  have e1 := hn' (2 * Real.pi) (mem_univ _)
  rw [show exp (((2 * Real.pi : ℝ) : ℂ) * I) = exp (((0 : ℝ) : ℂ) * I) by simp [exp_two_pi_mul_I],
    e0, ← hc] at e1
  simp [Real.pi_ne_zero] at e1

/-- The closed far side of a crosscut. -/
def farSide (g : ℂ → ℝ) : Set ℂ := closedBall 0 1 ∩ {z | g z ≤ 0}

/-- The far side of a side datum is closed. -/
lemma isClosed_farSide {c : ℝ → ℂ} {f : ℂ → ℝ} {q : ℂ → ℂ} (h : IsSideData c f q) :
    IsClosed (farSide f) :=
  h.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic

/-- A set of sign-constant points of a closure. -/
lemma le_of_mem_closure {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) {S : Set ℂ}
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1 ∧ f z ≤ 0) {x : ℂ} (hx : x ∈ closure S) : ‖x‖ ≤ 1 ∧ f x ≤ 0 := by
  have hsub := closure_minimal (t := closedBall 0 1 ∩ f ⁻¹' Iic 0)
    (fun z hz ↦ ⟨mem_closedBall_zero_iff.2 (hS z hz).1, (hS z hz).2⟩)
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) hx
  exact ⟨mem_closedBall_zero_iff.1 hsub.1, hsub.2⟩

/-- Being in the closed disc with non-negative value passes to the closure. -/
lemma ge_of_mem_closure {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) {S : Set ℂ}
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1 ∧ 0 ≤ f z) {x : ℂ} (hx : x ∈ closure S) : ‖x‖ ≤ 1 ∧ 0 ≤ f x := by
  have := le_of_mem_closure (f := fun z ↦ -f z) hf.neg
    (S := S) (fun z hz ↦ ⟨(hS z hz).1, by linarith [(hS z hz).2]⟩) hx
  exact ⟨this.1, by linarith [this.2]⟩

/-- A crosscut of small diameter has a small far side. -/
lemma IsSideData.dist_le {c : ℝ → ℂ} {f : ℂ → ℝ} {q : ℂ → ℂ} (hc : IsCrosscut c)
    (h : IsSideData c f q) (hd : diam (c '' Icc 0 1) < 1) {x y : ℂ} (hx : x ∈ farSide f)
    (hy : y ∈ farSide f) : dist x y ≤ 2 * diam (c '' Icc 0 1) := by
  set R := diam (c '' Icc 0 1)
  have hb : IsBounded (c '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hc.continuousOn).isBounded
  obtain ⟨a, ha, ha1, hside⟩ := h.exists_short
  have hfr : ∀ (σ : ℝ), σ ≠ 0 → ∀ x ∈ frontier {z | ‖z‖ < 1 ∧ 0 < σ * f z},
      x ∈ c '' Icc 0 1 ∨ (‖x‖ = 1 ∧ 0 ≤ σ * f x) := fun σ hσ x hx ↦ by
    have hcl := ge_of_mem_closure (f := fun z ↦ σ * f z) (continuousOn_const.mul h.continuousOn)
      (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩) hx.1
    rcases lt_or_eq_of_le hcl.1 with h1 | h1
    · refine Or.inl (image_mono Ioo_subset_Icc_self ((h.eq_zero_iff x h1).1 ?_))
      by_contra hne
      refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
      have hca : ContinuousAt (fun z ↦ σ * f z) x :=
        (continuousOn_const.mul h.continuousOn).continuousAt
          (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 h1))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1),
        hca.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < σ * f x from
          lt_of_le_of_ne hcl.2 (Ne.symm (mul_ne_zero hσ hne))))] with z hz hz'
      exact ⟨mem_ball_zero_iff.1 hz, hz'⟩
    · exact Or.inr ⟨h1, hcl.2⟩
  have hopen : ∀ σ : ℝ, IsOpen {z | ‖z‖ < 1 ∧ 0 < σ * f z} := fun σ ↦ by
    have := ((continuousOn_const (c := σ)).mul h.continuousOn).mono ball_subset_closedBall
    convert this.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext z
    simp
  have hsmall : ∀ σ : ℝ, σ ≠ 0 →
      (∀ z, ‖z‖ = 1 → 0 ≤ σ * f z → dist z a ≤ R) →
      closure {z | ‖z‖ < 1 ∧ 0 < σ * f z} ⊆ closedBall a R := fun σ hσ hz ↦ by
    refine closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall a R) (hopen σ)
      (isBounded_ball.subset fun z hz ↦ mem_ball_zero_iff.2 hz.1) fun x hx ↦ ?_
    rcases hfr σ hσ x hx with hx | hx
    · exact mem_closedBall.2 (dist_le_diam_of_mem hb hx ha)
    · exact mem_closedBall.2 (hz x hx.1 hx.2)
  rcases hside with hs | hs
  · have hsub : farSide f ⊆ closedBall a R := fun z hz ↦ by
      refine hsmall (-1) (by norm_num) (fun w hw hfw ↦ hs w hw (by linarith)) ?_
      have := h.mem_closure_neg z (mem_closedBall_zero_iff.1 hz.1) hz.2
      refine closure_mono ?_ this
      rintro w ⟨hw1, hw2⟩
      exact ⟨hw1, by linarith⟩
    calc dist x y ≤ dist x a + dist y a := dist_triangle_right x y a
      _ ≤ 2 * R := by linarith [mem_closedBall.1 (hsub hx), mem_closedBall.1 (hsub hy)]
  · have h0 : (0 : ℂ) ∈ closedBall a R := by
      refine hsmall 1 one_ne_zero (fun w hw hfw ↦ hs w hw (by linarith)) (subset_closure ?_)
      exact ⟨by simp, by linarith [h.pos_zero]⟩
    rw [mem_closedBall, dist_zero_left, ha1] at h0
    linarith

/-- Two far sides are nested or meet only in common ends. -/
lemma IsSideData.trichotomy {i j : ι} (hi : IsSideData (e i) (g i) (r i))
    (hj : IsSideData (e j) (g j) (r j)) (hei : IsCrosscut (e i)) (hej : IsCrosscut (e j))
    (hd : Disjoint (e i '' Ioo 0 1) (e j '' Ioo 0 1)) :
    (farSide (g i) ⊆ farSide (g j) ∧ ¬ farSide (g j) ⊆ farSide (g i)) ∨
    (farSide (g j) ⊆ farSide (g i) ∧ ¬ farSide (g i) ⊆ farSide (g j)) ∨
    ((∀ x ∈ farSide (g i) ∩ farSide (g j), ‖x‖ = 1 ∧ g i x = 0 ∧ g j x = 0) ∧
      ¬ farSide (g i) ⊆ farSide (g j) ∧ ¬ farSide (g j) ⊆ farSide (g i)) := by
  have hmem : ∀ {k : ι} {x : ℂ}, IsCrosscut (e k) → x ∈ e k '' Ioo 0 1 → ‖x‖ < 1 := by
    rintro k _ hk ⟨t, ht, rfl⟩
    exact hk.norm_lt t ht
  have hsign : ∀ {k l : ι}, IsSideData (e l) (g l) (r l) → IsCrosscut (e k) →
      Disjoint (e k '' Ioo 0 1) (e l '' Ioo 0 1) →
      (∀ x ∈ e k '' Ioo 0 1, 0 < g l x) ∨ ∀ x ∈ e k '' Ioo 0 1, g l x < 0 := fun {k l} hl hk hkl ↦
    forall_sign_of_isPreconnected hk.isPreconnected_image_Ioo
      (hl.continuousOn.mono fun x hx ↦ mem_closedBall_zero_iff.2 (hmem hk hx).le)
      fun x hx h0 ↦ disjoint_left.1 hkl hx ((hl.eq_zero_iff x (hmem hk hx)).1 h0)
  have hpt : ∀ {k : ι}, IsCrosscut (e k) → ∃ x, x ∈ e k '' Ioo 0 1 :=
    fun {k} _ ↦ ⟨_, mem_image_of_mem _ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩
  have hfar : ∀ {k : ι} {x : ℂ}, IsSideData (e k) (g k) (r k) → IsCrosscut (e k) →
      x ∈ e k '' Ioo 0 1 → x ∈ farSide (g k) := fun {k x} hk hek hx ↦
    ⟨mem_closedBall_zero_iff.2 (hmem hek hx).le, ((hk.eq_zero_iff x (hmem hek hx)).2 hx).le⟩
  -- the negative side of `k` when the other crosscut lies on the positive side of it
  have hneg : ∀ {k l : ι}, IsSideData (e k) (g k) (r k) → IsSideData (e l) (g l) (r l) →
      IsCrosscut (e k) → IsCrosscut (e l) → (∀ x ∈ e l '' Ioo 0 1, 0 < g k x) →
      ((∀ x ∈ e k '' Ioo 0 1, g l x < 0) → farSide (g k) ⊆ farSide (g l)) ∧
      ((∀ x ∈ e k '' Ioo 0 1, 0 < g l x) → ∀ x ∈ farSide (g k), 0 ≤ g l x) := by
    intro k l hk hl hek hel hpos
    have hN : ∀ x ∈ {z | ‖z‖ < 1 ∧ g k z < 0}, g l x ≠ 0 := fun x hx h0 ↦ by
      linarith [hpos x ((hl.eq_zero_iff x hx.1).1 h0), hx.2]
    have hcase := forall_sign_of_isPreconnected hk.isPreconnected_neg
      (hl.continuousOn.mono fun x hx ↦ mem_closedBall_zero_iff.2 hx.1.le) hN
    obtain ⟨x₀, hx₀⟩ := hpt hek
    have hx₀cl := hk.mem_closure_neg x₀ (hmem hek hx₀).le (hfar hk hek hx₀).2
    refine ⟨fun hlt x hx ↦ ⟨hx.1, ?_⟩, fun hgt x hx ↦ ?_⟩
    · rcases hcase with h | h
      · have := (ge_of_mem_closure hl.continuousOn (fun z hz ↦ ⟨hz.1.le, (h z hz).le⟩) hx₀cl).2
        linarith [hlt x₀ hx₀]
      · exact (le_of_mem_closure hl.continuousOn (fun z hz ↦ ⟨hz.1.le, (h z hz).le⟩)
          (hk.mem_closure_neg x (mem_closedBall_zero_iff.1 hx.1) hx.2)).2
    · rcases hcase with h | h
      · exact (ge_of_mem_closure hl.continuousOn (fun z hz ↦ ⟨hz.1.le, (h z hz).le⟩)
          (hk.mem_closure_neg x (mem_closedBall_zero_iff.1 hx.1) hx.2)).2
      · have := (le_of_mem_closure hl.continuousOn (fun z hz ↦ ⟨hz.1.le, (h z hz).le⟩) hx₀cl).2
        linarith [hgt x₀ hx₀]
  have hnot : ∀ {k l : ι}, IsSideData (e l) (g l) (r l) → IsCrosscut (e l) →
      (∀ x ∈ e l '' Ioo 0 1, 0 < g k x) → ¬ farSide (g l) ⊆ farSide (g k) := by
    intro k l hl hel h hsub
    obtain ⟨x, hx⟩ := hpt hel
    have : g k x ≤ 0 := (hsub (hfar hl hel hx)).2
    linarith [h x hx]
  obtain ⟨xi, hxi⟩ := hpt hei
  rcases hsign hj hei hd with hij | hij <;> rcases hsign hi hej hd.symm with hji | hji
  · refine Or.inr (Or.inr ⟨fun x hx ↦ ?_, hnot hi hei hij, hnot hj hej hji⟩)
    have h1 := (hneg hi hj hei hej hji).2 hij x hx.1
    have h2 := (hneg hj hi hej hei hij).2 hji x hx.2
    have e1 : g j x = 0 := le_antisymm hx.2.2 h1
    have e2 : g i x = 0 := le_antisymm hx.1.2 h2
    refine ⟨(mem_closedBall_zero_iff.1 hx.1.1).antisymm (not_lt.1 fun hlt ↦ ?_), e2, e1⟩
    exact disjoint_left.1 hd ((hi.eq_zero_iff x hlt).1 e2) ((hj.eq_zero_iff x hlt).1 e1)
  · exact Or.inr (Or.inl ⟨(hneg hj hi hej hei hij).1 hji, hnot hi hei hij⟩)
  · exact Or.inl ⟨(hneg hi hj hei hej hji).1 hij, hnot hj hej hji⟩
  · -- each crosscut beyond the other is impossible, as both see the centre on their near side
    exfalso
    have hP : ∀ x ∈ {z | ‖z‖ < 1 ∧ 0 < g i z}, g j x ≠ 0 := fun x hx h0 ↦ by
      linarith [hji x ((hj.eq_zero_iff x hx.1).1 h0), hx.2]
    rcases forall_sign_of_isPreconnected hi.isPreconnected_pos
      (hj.continuousOn.mono fun x hx ↦ mem_closedBall_zero_iff.2 hx.1.le) hP with h | h
    · have hxcl := hi.mem_closure_pos xi (hmem hei hxi).le
        ((hi.eq_zero_iff xi (hmem hei hxi)).2 hxi).ge
      have := (ge_of_mem_closure hj.continuousOn (fun z hz ↦ ⟨hz.1.le, (h z hz).le⟩) hxcl).2
      linarith [hij xi hxi]
    · have := h 0 ⟨by simp, hi.pos_zero⟩
      linarith [hj.pos_zero]

open Classical in
/-- The map that retracts the far sides of a set of crosscuts and fixes everything else. -/
def pushIn (g : ι → ℂ → ℝ) (r : ι → ℂ → ℂ) (M : Set ι) (x : ℂ) : ℂ :=
  if h : ∃ i ∈ M, x ∈ farSide (g i) then r h.choose x else x

/-- Pushing in fixes the points outside all far sides. -/
lemma pushIn_of_forall_notMem {M : Set ι} {x : ℂ} (h : ∀ i ∈ M, x ∉ farSide (g i)) :
    pushIn g r M x = x :=
  dif_neg fun ⟨i, hi, hx⟩ ↦ h i hi hx

/-- Crosscut families whose far sides meet only in common ends. -/
def IsSeparated (g : ι → ℂ → ℝ) (M : Set ι) : Prop :=
  M.Pairwise fun i j ↦ ∀ x ∈ farSide (g i) ∩ farSide (g j), ‖x‖ = 1 ∧ g i x = 0 ∧ g j x = 0

/-- A subfamily of a separated family is separated. -/
lemma IsSeparated.mono {M S : Set ι} (hM : IsSeparated g M) (hS : S ⊆ M) : IsSeparated g S :=
  Set.Pairwise.mono hS hM

/-- On a far side of a separated family pushing in is that retraction. -/
lemma IsSeparated.pushIn_eq {M : Set ι} (hM : IsSeparated g M)
    (hs : ∀ i ∈ M, IsSideData (e i) (g i) (r i)) {i : ι} (hi : i ∈ M) {x : ℂ}
    (hx : x ∈ farSide (g i)) : pushIn g r M x = r i x := by
  have hex : ∃ j ∈ M, x ∈ farSide (g j) := ⟨i, hi, hx⟩
  rw [pushIn, dif_pos hex]
  obtain ⟨hj, hxj⟩ := hex.choose_spec
  by_cases hji : hex.choose = i
  · rw [hji]
  · obtain ⟨h1, e1, e2⟩ := hM hj hi hji x ⟨hxj, hx⟩
    rw [(hs _ hj).retraction_eq x h1.le e1, (hs i hi).retraction_eq x h1.le e2]

/-- Pushing in fixes the points on no strictly far side. -/
lemma IsSeparated.pushIn_eq_self {M : Set ι} (hM : IsSeparated g M)
    (hs : ∀ i ∈ M, IsSideData (e i) (g i) (r i)) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (h : ∀ i ∈ M, 0 ≤ g i x) : pushIn g r M x = x := by
  by_cases hex : ∃ i ∈ M, x ∈ farSide (g i)
  · obtain ⟨i, hi, hxi⟩ := hex
    rw [hM.pushIn_eq hs hi hxi, (hs i hi).retraction_eq x hx (le_antisymm hxi.2 (h i hi))]
  · exact dif_neg hex

/-- Pushing in along a finite separated family is continuous. -/
lemma IsSeparated.continuousOn_pushIn_finite {M : Set ι} (hM : IsSeparated g M)
    (hs : ∀ i ∈ M, IsSideData (e i) (g i) (r i)) (hfin : M.Finite) :
    ContinuousOn (pushIn g r M) (closedBall 0 1) := by
  have := hfin.to_subtype
  let S : Option M → Set ℂ := fun o ↦
    o.elim (closedBall 0 1 ∩ ⋂ i : M, closedBall (0 : ℂ) 1 ∩ g i ⁻¹' Ici 0)
      fun i ↦ farSide (g i)
  have hcover : closedBall (0 : ℂ) 1 = ⋃ o, S o := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun o ↦ ?_)
    · by_cases h : ∃ i ∈ M, g i z ≤ 0
      · obtain ⟨i, hi, hz'⟩ := h
        exact mem_iUnion.2 ⟨some ⟨i, hi⟩, hz, hz'⟩
      · push Not at h
        exact mem_iUnion.2 ⟨none, hz, mem_iInter.2 fun i ↦ ⟨hz, (h i i.2).le⟩⟩
    · cases o with
      | none => exact inter_subset_left
      | some i => exact inter_subset_left
  rw [hcover]
  refine (locallyFinite_of_finite S).continuousOn_iUnion (fun o ↦ ?_) fun o ↦ ?_
  · cases o with
    | none =>
      exact isClosed_closedBall.inter (isClosed_iInter fun i ↦
        (hs i i.2).continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
    | some i => exact isClosed_farSide (hs i i.2)
  · cases o with
    | none =>
      exact continuousOn_id.congr fun z hz ↦ hM.pushIn_eq_self hs
        (mem_closedBall_zero_iff.1 hz.1) fun i hi ↦ (mem_iInter.1 hz.2 ⟨i, hi⟩).2
    | some i => exact (hs i i.2).continuousOn_retraction.congr fun z hz ↦ hM.pushIn_eq hs i.2 hz

/-- Pushing in along a separated null family is continuous. -/
lemma IsSeparated.continuousOn_pushIn {M : Set ι} (hM : IsSeparated g M)
    (hs : ∀ i ∈ M, IsSideData (e i) (g i) (r i))
    (hnull : ∀ ε > 0, {i ∈ M | ∃ x ∈ farSide (g i), ∃ y ∈ farSide (g i), ε < dist x y}.Finite) :
    ContinuousOn (pushIn g r M) (closedBall 0 1) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set S := {i ∈ M | ∃ x ∈ farSide (g i), ∃ y ∈ farSide (g i), ε / 2 < dist x y}
  have hSM : S ⊆ M := fun i hi ↦ hi.1
  refine ⟨pushIn g r S, (hM.mono hSM).continuousOn_pushIn_finite (fun i hi ↦ hs i (hSM hi))
    (hnull _ (half_pos hε)), fun x hx ↦ hεu ?_⟩
  by_cases hS : ∃ i ∈ S, x ∈ farSide (g i)
  · obtain ⟨i, hi, hxi⟩ := hS
    rw [hM.pushIn_eq hs (hSM hi) hxi,
      IsSeparated.pushIn_eq (hM.mono hSM) (fun j hj ↦ hs j (hSM hj)) hi hxi, dist_self]
    exact hε
  push Not at hS
  rw [pushIn_of_forall_notMem hS]
  by_cases hM' : ∃ i ∈ M, x ∈ farSide (g i)
  · obtain ⟨i, hi, hxi⟩ := hM'
    rw [hM.pushIn_eq hs hi hxi]
    obtain ⟨h1, h2⟩ := (hs i hi).retraction_mem x (mem_closedBall_zero_iff.1 hxi.1) hxi.2
    have hri : r i x ∈ farSide (g i) := ⟨mem_closedBall_zero_iff.2 h1, h2.le⟩
    by_contra hlt
    exact hS i ⟨hi, _, hri, _, hxi, by linarith⟩ hxi
  · push Not at hM'
    rw [pushIn_of_forall_notMem hM', dist_self]
    exact hε

/-- **Few crosscuts**: for disjoint crosscuts of diameters tending to zero, some embedded closed
disc in the closed disc contains a given smaller concentric disc in its interior, and pulls the
crosscuts back to finitely many straight chords. -/
theorem exists_disc_of_crosscuts (he : ∀ i, IsCrosscut (e i))
    (hd : Pairwise fun i j ↦ Disjoint (e i '' Ioo 0 1) (e j '' Ioo 0 1))
    (hend : ∀ i j, i ≠ j → ({e i 0, e i 1} : Set ℂ) ≠ {e j 0, e j 1})
    (hnull : ∀ ε > 0, {i | ε < diam (e i '' Icc 0 1)}.Finite) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ (G : ℂ → ℂ) (s : Finset ι) (u v : ι → ℂ), ContinuousOn G (closedBall 0 1) ∧
      InjOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo G (ball 0 1) (ball 0 1) ∧ closedBall 0 ρ ⊆ G '' ball 0 1 ∧
      (∀ i ∈ s, ‖u i‖ = 1 ∧ ‖v i‖ = 1 ∧ u i ≠ v i) ∧
      (s : Set ι).PairwiseDisjoint (fun i ↦ openSegment ℝ (u i) (v i)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (∃ i, G z ∈ e i '' Ioo 0 1) ↔ ∃ i ∈ s, z ∈ openSegment ℝ (u i) (v i) := by
  classical
  set F := {i | ∃ x ∈ e i '' Ioo 0 1, ‖x‖ ≤ ρ}
  have hFfin : F.Finite := (hnull ((1 - ρ) / 2) (by linarith)).subset fun i ⟨x, hx, hxρ⟩ ↦ by
    have hb := (isCompact_Icc.image_of_continuousOn (he i).continuousOn).isBounded
    have := dist_le_diam_of_mem hb (mem_image_of_mem (e i) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp))
      (image_mono Ioo_subset_Icc_self hx)
    have h2 : 1 - ρ ≤ dist (e i 0) x := by
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le (e i 0) x, (he i).norm_zero]
    rw [mem_ofPred_eq]
    linarith
  have hex : ∀ i, ∃ g r, i ∉ F → IsSideData (e i) g r := fun i ↦ by
    by_cases h : i ∈ F
    · exact ⟨0, id, fun h' ↦ absurd h h'⟩
    · obtain ⟨g, r, hgr⟩ := (he i).exists_sideData fun h0 ↦ h ⟨0, h0, by simp [hρ0.le]⟩
      exact ⟨g, r, fun _ ↦ hgr⟩
  choose g r hgr using hex
  set D : ι → Set ℂ := fun i ↦ farSide (g i)
  have hbig : ∀ ε > 0, {i | i ∉ F ∧ ∃ x ∈ D i, ∃ y ∈ D i, ε < dist x y}.Finite := fun ε hε ↦ by
    refine (hnull (min (ε / 2) (1 / 2)) (by positivity)).subset ?_
    rintro i ⟨hi, x, hx, y, hy, hxy⟩
    rw [mem_ofPred_eq]
    by_contra! hle
    have h1 : diam (e i '' Icc 0 1) < 1 := by linarith [min_le_right (ε / 2) (1 / 2)]
    linarith [(hgr i hi).dist_le (he i) h1 hx hy, min_le_left (ε / 2) (1 / 2)]
  set M := {i | i ∉ F ∧ ∀ j ∉ F, D i ⊆ D j → j = i}
  have hMF : ∀ i ∈ M, i ∉ F := fun i hi ↦ hi.1
  have hs : ∀ i ∈ M, IsSideData (e i) (g i) (r i) := fun i hi ↦ hgr i hi.1
  have hsep : IsSeparated g M := fun i hi j hj hij ↦ by
    rcases (hgr i hi.1).trichotomy (hgr j hj.1) (he i) (he j) (hd hij) with h | h | h
    · exact absurd (hi.2 j hj.1 h.1).symm hij
    · exact absurd (hj.2 i hi.1 h.1) hij
    · exact h.1
  have hmax : ∀ i ∉ F, ∃ m ∈ M, D i ⊆ D m := fun i hi ↦ by
    have hJ : {j | j ∉ F ∧ D i ⊆ D j}.Finite := by
      have h0 : 0 < dist (e i 0) (e i 1) := dist_pos.2 (he i).ne
      refine (hbig (dist (e i 0) (e i 1) / 2) (half_pos h0)).subset fun j ⟨hj, hsub⟩ ↦ ?_
      have hends : ∀ t, t = 0 ∨ t = 1 → e i t ∈ D i := fun t ht ↦ by
        have hcl : e i t ∈ closure (e i '' Ioo 0 1) := by
          refine ContinuousWithinAt.mem_closure_image
            (((he i).continuousOn t ?_).mono Ioo_subset_Icc_self) ?_
          · rcases ht with rfl | rfl <;> simp
          · rw [closure_Ioo zero_ne_one]; rcases ht with rfl | rfl <;> simp
        refine closure_minimal ?_ (isClosed_farSide (hgr i hi)) hcl
        rintro _ ⟨s, hs', rfl⟩
        exact ⟨mem_closedBall_zero_iff.2 ((he i).norm_lt s hs').le,
          (((hgr i hi).eq_zero_iff _ ((he i).norm_lt s hs')).2 (mem_image_of_mem _ hs')).le⟩
      exact ⟨hj, e i 0, hsub (hends 0 (Or.inl rfl)), e i 1, hsub (hends 1 (Or.inr rfl)),
        by linarith⟩
    obtain ⟨m, hm, hm'⟩ := hJ.exists_maximalFor D _ ⟨i, hi, Subset.rfl⟩
    refine ⟨m, ⟨hm.1, fun j hj hsub ↦ ?_⟩, hm.2⟩
    by_contra hne
    have hback := hm' ⟨hj, hm.2.trans hsub⟩ hsub
    rcases (hgr m hm.1).trichotomy (hgr j hj) (he m) (he j) (hd (Ne.symm hne)) with h | h | h
    · exact h.2 hback
    · exact h.2 hsub
    · exact h.2.1 hsub
  have hball0 : ∀ i ∈ M, ∀ x, ‖x‖ ≤ ρ → 0 < g i x := fun i hi x hx ↦ by
    rcases forall_sign_of_isPreconnected (convex_closedBall (0 : ℂ) ρ).isPreconnected
      ((hs i hi).continuousOn.mono (closedBall_subset_closedBall hρ1.le)) (fun y hy h0 ↦
        hi.1 ⟨y, ((hs i hi).eq_zero_iff y ((mem_closedBall_zero_iff.1 hy).trans_lt hρ1)).1 h0,
          mem_closedBall_zero_iff.1 hy⟩) with h | h
    · exact h x (mem_closedBall_zero_iff.2 hx)
    · linarith [h 0 (mem_closedBall_self hρ0.le), (hs i hi).pos_zero]
  set Φ := pushIn g r M
  have hΦ : ContinuousOn Φ (closedBall 0 1) := hsep.continuousOn_pushIn hs fun ε hε ↦
    (hbig ε hε).subset fun i hi ↦ ⟨hi.1.1, hi.2⟩
  have hΦρ : ∀ x, ‖x‖ ≤ ρ → Φ x = x := fun x hx ↦
    hsep.pushIn_eq_self hs (hx.trans hρ1.le) fun i hi ↦ (hball0 i hi x hx).le
  have hΦ0 : ∀ x, ‖x‖ ≤ 1 → Φ x = 0 → x = 0 := fun x hx h0 ↦ by
    by_cases hex : ∃ i ∈ M, x ∈ farSide (g i)
    · obtain ⟨i, hi, hxi⟩ := hex
      have := ((hs i hi).retraction_mem x hx hxi.2).2
      rw [← hsep.pushIn_eq hs hi hxi, show pushIn g r M x = 0 from h0] at this
      linarith [(hs i hi).pos_zero]
    · push Not at hex
      rwa [show Φ x = x from pushIn_of_forall_notMem hex] at h0
  have hclass : ∀ x, ‖x‖ = 1 → (∃ i ∈ M, g i x < 0 ∧ Φ x = r i x ∧ Φ x ∈ e i '' Ioo 0 1) ∨
      Φ x = x := fun x hx ↦ by
    by_cases hex : ∃ i ∈ M, g i x < 0
    · obtain ⟨i, hi, hlt⟩ := hex
      have := hsep.pushIn_eq hs hi ⟨mem_closedBall_zero_iff.2 hx.le, hlt.le⟩
      exact Or.inl ⟨i, hi, hlt, this, by
        rw [show Φ x = r i x from this]; exact (hs i hi).retraction_arc x hx hlt⟩
    · push Not at hex
      exact Or.inr (hsep.pushIn_eq_self hs hx.le hex)
  have hlt1 : ∀ i x, x ∈ e i '' Ioo 0 1 → ‖x‖ < 1 := by
    rintro i _ ⟨t, ht, rfl⟩
    exact (he i).norm_lt t ht
  have hcirc : ∀ u : Circle, ‖(u : ℂ)‖ = 1 := Circle.norm_coe
  set γ : Circle → ℂ := fun u ↦ Φ u
  have hγc : Continuous γ := hΦ.comp_continuous continuous_subtype_val fun u ↦
    mem_closedBall_zero_iff.2 (hcirc u).le
  have hγi : Injective γ := fun u v h ↦ by
    refine Circle.ext ?_
    rcases hclass u (hcirc u) with ⟨i, hi, hgi, hri, hui⟩ | hu <;>
      rcases hclass v (hcirc v) with ⟨j, hj, hgj, hrj, hvj⟩ | hv
    · obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hd hne) hui ((show Φ u = Φ v from h) ▸ hvj)
      exact (hs i hi).injOn_retraction ⟨hcirc u, hgi⟩ ⟨hcirc v, hgj⟩
        (by rw [← hri, ← hrj]; exact h)
    · have := hlt1 i _ hui
      rw [show Φ u = Φ v from h, hv] at this
      exact absurd (hcirc v) this.ne
    · have := hlt1 j _ hvj
      rw [← show Φ u = Φ v from h, hu] at this
      exact absurd (hcirc u) this.ne
    · rw [← hu, ← hv]; exact h
  have hcutγ : ∀ i ∈ M, e i '' Ioo 0 1 ⊆ range γ := fun i hi y hy ↦ by
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (hs i hi).surjOn_retraction hy
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx1⟩,
      hsep.pushIn_eq hs hi ⟨mem_closedBall_zero_iff.2 hx1.le, hx2.le⟩⟩
  have hγle : ∀ y ∈ range γ, ‖y‖ ≤ 1 ∧ ρ < ‖y‖ := by
    rintro _ ⟨u, rfl⟩
    rcases hclass u (hcirc u) with ⟨i, hi, -, -, hui⟩ | hu
    · refine ⟨(hlt1 i _ hui).le, not_le.1 fun h ↦ hi.1 ⟨_, hui, h⟩⟩
    · rw [show γ u = u from hu, hcirc u]
      exact ⟨le_rfl, hρ1⟩
  obtain ⟨J, hJc, hJi, hJS, hJo, hJb, hJcc, hJfr⟩ := exists_jordan_disc hγc hγi
  set W := J '' ball 0 1
  have hWp : IsPreconnected W :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hJc.mono ball_subset_closedBall)
  have hJmem : ∀ y ∈ J '' closedBall 0 1, y ∈ W ∨ y ∈ range γ := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h | h
    · exact Or.inl (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
    · exact Or.inr (hJS ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))
  have hWcl : closure W ⊆ closedBall 0 1 := closure_subset_of_frontier_subset isBounded_closedBall
    (isPreconnected_compl_closedBall 0 1) hJo hJb fun y hy ↦
      mem_closedBall_zero_iff.2 (hγle y (hJfr ▸ hy)).1
  have hWball : W ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal (subset_closure.trans hWcl) hJo
  have h0W : (0 : ℂ) ∈ W := by
    by_contra h0
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, J z ≠ 0 := fun z hz hz0 ↦ by
      rcases hJmem _ (mem_image_of_mem J hz) with h | h <;> rw [hz0] at h
      · exact h0 h
      · have := (hγle 0 h).2
        simp at this
        linarith
    obtain ⟨θ, hθ, hθe⟩ := hasLogOn_of_convex (convex_closedBall (0 : ℂ) 1) hJc hne
    have hmapsγ : ∀ x ∈ sphere (0 : ℂ) 1, Φ x ∈ J '' closedBall 0 1 := fun x hx ↦ by
      refine image_mono sphere_subset_closedBall ?_
      rw [hJS]
      exact ⟨⟨x, hx⟩, rfl⟩
    have hstart : HasLogOn Φ (sphere 0 1) := ⟨fun x ↦ θ (invFunOn J (closedBall 0 1) (Φ x)),
      hθ.comp ((continuousOn_invFunOn (isCompact_closedBall _ _) hJc hJi).comp
        (hΦ.mono sphere_subset_closedBall) hmapsγ) fun x hx ↦ invFunOn_mem (hmapsγ x hx),
      fun x hx ↦ by rw [hθe _ (invFunOn_mem (hmapsγ x hx)), invFunOn_eq (hmapsγ x hx)]⟩
    have hsc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t + t * ρ ∧ 1 - t + t * ρ ≤ 1 := fun t ht ↦ by
      constructor <;> nlinarith [ht.1, ht.2]
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ) 1,
        ‖((1 - t + t * ρ : ℝ) : ℂ) * x‖ ≤ 1 := fun t ht x hx ↦ by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 hx, norm_real, Real.norm_of_nonneg (hsc t ht).1.le,
        mul_one]
      exact (hsc t ht).2
    have hend' := hasLogOn_of_homotopy (S := sphere (0 : ℂ) 1)
      (fun p : ℝ × ℂ ↦ Φ (((1 - p.1 + p.1 * ρ : ℝ) : ℂ) * p.2))
      (hΦ.comp (by fun_prop) fun p hp ↦ mem_closedBall_zero_iff.2 (hmem _ hp.1 _ hp.2))
      (fun t ht x hx h ↦ by
        have := hΦ0 _ (hmem t ht x hx) h
        rw [mul_eq_zero, ofReal_eq_zero] at this
        rcases this with h' | h'
        · exact (hsc t ht).1.ne' h'
        · simp [h'] at hx)
      (hstart.congr fun x _ ↦ by simp)
    refine not_hasLogOn_smul hρ0 (hend'.congr fun x hx ↦ ?_)
    simp only [sub_self, zero_add, one_mul]
    exact hΦρ _ (by rw [norm_mul, mem_sphere_zero_iff_norm.1 hx, norm_real,
      Real.norm_of_nonneg hρ0.le, mul_one])
  have hsplit : ∀ S : Set ℂ, Disjoint S (range γ) → S ⊆ W ∪ (closure W)ᶜ := fun S hS y hy ↦ by
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact disjoint_left.1 hS hy (hJfr ▸ ⟨h.2, hJo.interior_eq.symm ▸ h.1⟩)
  have hinW : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (range γ) → (S ∩ W).Nonempty → S ⊆ W :=
    fun S hS hSd hne ↦ hS.subset_left_of_subset_union hJo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (hsplit S hSd) hne
  have hρW : closedBall (0 : ℂ) ρ ⊆ W := hinW _ (convex_closedBall (0 : ℂ) ρ).isPreconnected
    (disjoint_left.2 fun y hy hy' ↦ (hγle y hy').2.not_ge (mem_closedBall_zero_iff.1 hy))
    ⟨0, mem_closedBall_self hρ0.le, h0W⟩
  have hWpos : ∀ i ∈ M, ∀ x ∈ W, 0 < g i x := fun i hi x hx ↦ by
    rcases forall_sign_of_isPreconnected hWp
      ((hs i hi).continuousOn.mono (hWball.trans ball_subset_closedBall)) (fun y hy h0 ↦ by
        have := hcutγ i hi (((hs i hi).eq_zero_iff y (mem_ball_zero_iff.1 (hWball hy))).1 h0)
        rw [← hJfr, hJo.frontier_eq] at this
        exact this.2 hy) with h | h
    · exact h x hx
    · linarith [h 0 h0W, (hs i hi).pos_zero]
  have hnonF : ∀ i ∉ F, Disjoint (e i '' Ioo 0 1) W := fun i hi ↦ disjoint_left.2 fun y hy hyW ↦ by
    obtain ⟨m, hm, hsub⟩ := hmax i hi
    have hyi : y ∈ D i := ⟨mem_closedBall_zero_iff.2 (hlt1 i y hy).le,
      (((hgr i hi).eq_zero_iff y (hlt1 i y hy)).2 hy).le⟩
    have h2 : g m y ≤ 0 := (hsub hyi).2
    linarith [hWpos m hm y hyW]
  have hFW : ∀ i ∈ F, e i '' Ioo 0 1 ⊆ W := fun i hi ↦ by
    refine hinW _ (he i).isPreconnected_image_Ioo (disjoint_left.2 ?_) ?_
    · rintro y hy ⟨u, rfl⟩
      rcases hclass u (hcirc u) with ⟨j, hj, -, -, huj⟩ | hu
      · exact disjoint_left.1 (hd fun h ↦ hj.1 (by rw [← h]; exact hi)) hy huj
      · exact (hlt1 i _ hy).ne (by rw [show γ u = u from hu, hcirc u])
    · obtain ⟨x, hx, hxρ⟩ := hi
      exact ⟨x, hx, hρW (mem_closedBall_zero_iff.2 hxρ)⟩
  have hJW : closure W ⊆ J '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hJc).isClosed
  set K := invFunOn J (closedBall 0 1)
  have hKc : ContinuousOn K (J '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hJc hJi
  set s := hFfin.toFinset
  set c : ι → ℝ → ℂ := fun i ↦ K ∘ e i
  have hemem : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, e i t ∈ J '' closedBall 0 1 := fun i hi t ht ↦ by
    refine hJW (closure_mono (hFW i (hFfin.mem_toFinset.1 hi)) ?_)
    refine ContinuousWithinAt.mem_closure_image (((he i).continuousOn t ht).mono
      Ioo_subset_Icc_self) ?_
    rwa [closure_Ioo zero_ne_one]
  have hcint : ∀ i ∈ s, ∀ t ∈ Ioo (0 : ℝ) 1, ‖c i t‖ < 1 := fun i hi t ht ↦ by
    obtain ⟨z, hz, hze⟩ := hFW i (hFfin.mem_toFinset.1 hi) (mem_image_of_mem _ ht)
    simp only [c, comp_apply, ← hze, K, hJi.leftInvOn_invFunOn (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have hcend : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖e i t‖ = 1 → ‖c i t‖ = 1 := fun i hi t ht h1 ↦ by
    refine (mem_closedBall_zero_iff.1 (invFunOn_mem (hemem i hi t ht))).antisymm (not_lt.1 ?_)
    intro hlt
    have hmemW : J (c i t) ∈ W := mem_image_of_mem _ (mem_ball_zero_iff.2 hlt)
    rw [show J (c i t) = e i t from invFunOn_eq (hemem i hi t ht)] at hmemW
    exact (mem_ball_zero_iff.1 (hWball hmemW)).ne h1
  have hcross : ∀ i ∈ s, IsCrosscut (c i) := fun i hi ↦
  { continuousOn := hKc.comp (he i).continuousOn (hemem i hi)
    injOn := fun a ha b hb h ↦ (he i).injOn ha hb <| by
      rw [← invFunOn_eq (hemem i hi a ha), ← invFunOn_eq (hemem i hi b hb)]
      exact congrArg J h
    norm_zero := hcend i hi 0 (by simp) (he i).norm_zero
    norm_one := hcend i hi 1 (by simp) (he i).norm_one
    norm_lt := hcint i hi }
  have hJc' : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, J (c i t) = e i t := fun i hi t ht ↦
    invFunOn_eq (hemem i hi t ht)
  have hcd : (s : Set ι).PairwiseDisjoint fun i ↦ c i '' Ioo 0 1 := fun i hi j hj hij ↦
    disjoint_left.2 <| by
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      refine disjoint_left.1 (hd hij) (mem_image_of_mem _ ha) ⟨b, hb, ?_⟩
      rw [← hJc' i hi a (Ioo_subset_Icc_self ha), ← hJc' j hj b (Ioo_subset_Icc_self hb), hab]
  have hcend' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({c i 0, c i 1} : Set ℂ) ≠ {c j 0, c j 1} :=
    fun i hi j hj hij h ↦ hend i j hij <| by
      have := congrArg (fun S ↦ J '' S) h
      simp only [image_pair] at this
      rwa [hJc' i hi 0 (by simp), hJc' i hi 1 (by simp), hJc' j hj 0 (by simp),
        hJc' j hj 1 (by simp)] at this
  obtain ⟨A, hA, hAs⟩ := exists_straighten_crosscuts s hcross hcd hcend'
  refine ⟨J ∘ A, s, fun i ↦ c i 0, fun i ↦ c i 1, hJc.comp hA.continuousOn hA.mapsTo,
    hJi.comp hA.injOn hA.mapsTo, fun z hz ↦ ?_, fun z hz ↦ ?_, fun y hy ↦ ?_,
    fun i hi ↦ ⟨(hcross i hi).norm_zero, (hcross i hi).norm_one, (hcross i hi).ne⟩,
    fun i hi j hj hij ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hJmem _ (mem_image_of_mem J (hA.mapsTo hz)) with h | h
    · exact ball_subset_closedBall (hWball h)
    · exact mem_closedBall_zero_iff.2 (hγle _ h).1
  · exact hWball (mem_image_of_mem J (mem_ball_zero_iff.2
      (hA.norm_lt_one (mem_ball_zero_iff.1 hz))))
  · obtain ⟨z, hz, rfl⟩ := hρW hy
    rw [mem_ball_zero_iff] at hz
    exact ⟨invFunOn A (closedBall 0 1) z, mem_ball_zero_iff.2 (hA.symm.norm_lt_one hz),
      by rw [comp_apply, hA.apply_symm hz.le]⟩
  · refine disjoint_left.2 fun z hz hz' ↦ ?_
    have h1 := mem_image_of_mem A hz
    have h2 := mem_image_of_mem A hz'
    rw [hAs i hi] at h1
    rw [hAs j hj] at h2
    exact disjoint_left.1 (hcd hi hj hij) h1 h2
  · rw [mem_ball_zero_iff] at hz
    constructor
    · rintro ⟨i, t, ht, hti⟩
      have hzW : J (A z) ∈ W := mem_image_of_mem J (mem_ball_zero_iff.2 (hA.norm_lt_one hz))
      have hi : i ∈ s := hFfin.mem_toFinset.2 <| by
        by_contra hiF
        exact disjoint_left.1 (hnonF i hiF) ⟨t, ht, rfl⟩ (hti ▸ hzW)
      refine ⟨i, hi, ?_⟩
      have hAz : A z = c i t := by
        refine (hJi.leftInvOn_invFunOn (mem_closedBall_zero_iff.2
          (hA.norm_lt_one hz).le)).symm.trans ?_
        simp only [c, comp_apply, K, hti]
      obtain ⟨w, hw, hwz⟩ : A z ∈ A '' openSegment ℝ (c i 0) (c i 1) :=
        (hAs i hi).symm ▸ ⟨t, ht, hAz.symm⟩
      have hw1 := ((mem_openSegment_iff_sideLine (hcross i hi).norm_zero (hcross i hi).norm_one
        (hcross i hi).ne).1 hw).1
      rwa [← hA.injOn (mem_closedBall_zero_iff.2 hw1.le) (mem_closedBall_zero_iff.2 hz.le) hwz]
    · rintro ⟨i, hi, hzi⟩
      obtain ⟨t, ht, hti⟩ : A z ∈ c i '' Ioo 0 1 := hAs i hi ▸ mem_image_of_mem A hzi
      exact ⟨i, t, ht, by rw [comp_apply, ← hti, hJc' i hi t (Ioo_subset_Icc_self ht)]⟩

end Port

end
