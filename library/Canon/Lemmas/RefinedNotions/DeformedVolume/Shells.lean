/-
The volumes of the shells about the axes of a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Axes
import Canon.Lemmas.RefinedNotions.DeformedVolume.Contraction
import Canon.Lemmas.RefinedNotions.DeformedVolume.Inward

/-!
# Shells about the singular locus

The metric of a cone manifold need not be a length metric, so the distance from the singular locus
is measured in the completed universal cover of the smooth part.  In a cone metric of small angle a
shell about the singular locus has little of the volume: moving inward carries the shells farther
out onto it without increasing small distances.

## Main definitions

* `RefinedNotions.shell`.

## Main results

* `RefinedNotions.mul_measure_shell_le`: **a shell has little of the volume**.
-/

open Set Metric MeasureTheory Topology
open UniformSpace (Completion)
open scoped ENNReal

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {π : E → Y}
  (h : IsLiftCover π)

/-- The distance of a point of the cover from the singular set. -/
def depth (p : LiftedSpace h) : ℝ := infDist (p : Completion (LiftedSpace h)) (singularSet h)

/-- The smooth points whose distance from the singular locus lies in `I`. -/
def shell (I : Set ℝ) : Set Y := base '' {p : LiftedSpace h | depth h p ∈ I}

variable {h}

/-- Near each point the cover has an isometric section. -/
theorem exists_section (p : LiftedSpace h) : ∃ ε > 0, ∃ s : Y → LiftedSpace h,
    s (base p) = p ∧ (∀ y ∈ ball (base p) ε, base (s y) = y) ∧
      ∀ y ∈ ball (base p) ε, ∀ y' ∈ ball (base p) ε, dist (s y) (s y') = dist y y' := by
  classical
  obtain ⟨ε, hε, U, -, hpU, himg, hinj, -, hiso⟩ := exists_sheet h p
  have hex : ∀ y ∈ ball (base p) ε, ∃ q : LiftedSpace h, q ∈ U ∧ base q = y := fun y hy =>
    (himg ▸ hy : y ∈ π '' U)
  have : Nonempty (LiftedSpace h) := ⟨p⟩
  choose! s hsU hs using hex
  have hp : base p ∈ ball (base p) ε := mem_ball_self hε
  refine ⟨ε / 2, half_pos hε, s, hinj (hsU _ hp) hpU (hs _ hp),
    fun y hy => hs y (ball_subset_ball (by linarith) hy), fun y hy y' hy' => ?_⟩
  have h1 := hs y (ball_subset_ball (by linarith) hy)
  have h2 := hs y' (ball_subset_ball (by linarith) hy')
  have h3 := hiso _ (hsU y (ball_subset_ball (by linarith) hy)) _
    (hsU y' (ball_subset_ball (by linarith) hy')) (by
      show dist (base (s y)) (base p) + dist (base p) (base (s y')) < ε
      rw [h1, h2, dist_comm _ y']
      linarith [mem_ball.1 hy, mem_ball.1 hy'])
  rw [dist_edist, edist_eq, h3, dist_edist]
  exact congrArg ENNReal.toReal (congrArg₂ edist h1 h2)

/-- A shell over an open set is open. -/
theorem isOpen_shell {I : Set ℝ} (hI : IsOpen I) : IsOpen (shell h I) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ε, hε, s, hsp, hs, hd⟩ := exists_section p
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hI _ hp
  filter_upwards [ball_mem_nhds _ (lt_min hε hδ)] with y hy
  have hyε : y ∈ ball (base p) ε := ball_subset_ball (min_le_left _ _) hy
  refine ⟨s y, hδI ?_, hs y hyε⟩
  have h1 := hd y hyε _ (mem_ball_self hε)
  rw [hsp, ← Completion.dist_eq] at h1
  rw [mem_ball, Real.dist_eq]
  refine (abs_le.2 ⟨?_, ?_⟩ : _ ≤ dist y (base p)).trans_lt (hy.trans_le (min_le_right _ _))
  · have := infDist_le_infDist_add_dist (x := (p : Completion (LiftedSpace h))) (y := (s y))
      (s := singularSet h)
    rw [dist_comm, h1] at this
    rw [depth, depth]
    linarith
  · have := infDist_le_infDist_add_dist (x := (s y : Completion (LiftedSpace h))) (y := p)
      (s := singularSet h)
    rw [h1] at this
    rw [depth, depth]
    linarith

variable [CompleteSpace Y] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [CompleteSpace Y] in
/-- Two points of a fibre are carried to each other by a deck transformation. -/
theorem exists_deckAction_coe_eq {p q : LiftedSpace h} (hpq : base p = base q) :
    ∃ φ, deckAction h φ (p : Completion (LiftedSpace h)) = q :=
  (exists_deck_apply_eq h (e := p) (e' := q) hpq.symm).imp fun φ hφ =>
    (deckAction_coe φ p).trans (congrArg ((↑) : LiftedSpace h → Completion (LiftedSpace h)) hφ)

variable (hrange : range π = Singᶜ)
include hrange

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The distance from the singular set is invariant. -/
theorem infDist_deckAction (φ : deckTransformations π) (x : Completion (LiftedSpace h)) :
    infDist (deckAction h φ x) (singularSet h) = infDist x (singularSet h) := by
  conv_lhs => rw [← image_deckAction_singularSet hrange φ]
  exact infDist_image (deckAction h φ).isometry

/-- The points of a shell are those whose lifts have a distance in the set. -/
theorem base_mem_shell_iff {I : Set ℝ} {p : LiftedSpace h} :
    base p ∈ shell h I ↔ depth h p ∈ I := by
  refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := exists_deckAction_coe_eq hqp
  rwa [depth, ← hφ, infDist_deckAction hrange]

/-- Shells are measurable. -/
theorem measurableSet_shell [MeasurableSpace Y] [BorelSpace Y] (a b : ℝ) :
    MeasurableSet (shell h (Ico a b)) := by
  have : shell h (Ico a b) = shell h (Iio b) \ shell h (Iio a) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_sdiff, base_mem_shell_iff hrange, base_mem_shell_iff hrange]
      exact ⟨hp.2, hp.1.not_gt⟩
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      rw [base_mem_shell_iff hrange] at hy ⊢
      exact ⟨not_lt.1 hy, hp⟩
  rw [this]
  exact (isOpen_shell isOpen_Iio).measurableSet.diff (isOpen_shell isOpen_Iio).measurableSet

variable (hcompact : IsCompact Sing) {θ R : ℝ}
  (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, C.angle = θ ∧ MeridianFree C π) (hR : 10000 ≤ R)
  (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10)
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
include hcompact hS hR hθ0 hθ

/-- **Moving inward** carries a shell onto one of at most its volume. -/
theorem measure_shell_le {r r' c : ℝ} (hc : 0 ≤ c) (hcr : c < r) (hr' : r' + c ≤ R) :
    (μHE[3] : Measure Y) (shell h (Ico r r')) ≤ μHE[3] (shell h (Ico (r + c) (r' + c))) := by
  have hS' : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π := fun y hy =>
    (hS y hy).imp fun C hC => hC.2
  rcases (singularSet h).eq_empty_or_nonempty with he | hne
  · have h0 : shell h (Ico r r') = ∅ := eq_empty_of_forall_notMem fun y ⟨p, hp, _⟩ => by
      have h1 : r ≤ depth h p := hp.1
      rw [depth, he, infDist_empty] at h1
      linarith
    rw [h0, measure_empty]
    exact zero_le
  obtain ⟨dev, hdev⟩ := exists_dev h
  have hX := isHypBall_completion (h := h) hrange hS'
  obtain ⟨En, t₁, hEn, hcar, hrad⟩ := exists_isEndSystem hrange hcompact hS hR hθ0 hθ hdev
  have hsub : ∀ K, (En K).carrier ⊆ singularSet h := fun K => by
    obtain ⟨x, -, hx⟩ := K.2
    rw [hcar, ← hx]
    exact connectedComponentIn_subset _ _
  have hline : ∀ K, ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      LiftedSpace.extend dev '' (En K).carrier =
        range fun t => g (ConeModel.fermiPolar 0 0 t) := fun K => by
    obtain ⟨x, hx, hxK⟩ := K.2
    obtain ⟨Ψ, r, g, M⟩ := exists_isAxisModel hrange hS' hdev x hx
    rw [hcar, ← hxK]
    exact ⟨g, image_component hX isOpen_range_coe.isClosed_compl
      (exists_isAxisModel hrange hS' hdev) M⟩
  have hsmooth : ∀ {x : Completion (LiftedSpace h)}, 0 < infDist x (singularSet h) →
      ∃ q : LiftedSpace h, (q : Completion (LiftedSpace h)) = x := fun hx =>
    notMem_compl_iff.1 fun hxS => hx.ne' (infDist_zero_of_mem hxS)
  refine measure_le_of_contracting
    (G := fun y w => ∃ x z : Completion (LiftedSpace h), proj x = y ∧ proj z = w ∧
      IsInward (singularSet h) c x z) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hp1 : r ≤ depth h p := hp.1
    have hp2 : depth h p < r' := hp.2
    obtain ⟨x, hx⟩ := exists_isInward_of_lt hEn hX hrad hsub hne hline hc (hcr.trans_le hp1)
      (show depth h p + c < R by linarith)
    obtain ⟨q, rfl⟩ := hsmooth (x := x) (by
      rw [← hx.2]
      exact add_pos_of_pos_of_nonneg (show 0 < depth h p by linarith) hc)
    have hq : depth h p + c = depth h q := hx.2
    exact ⟨base q, ⟨q, ⟨by linarith, by linarith⟩, rfl⟩, q, p, proj_coe q, proj_coe p, hx⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp1 : r + c ≤ depth h p := hp.1
    have hp2 : depth h p < r' + c := hp.2
    obtain ⟨ε₁, hε₁, hloc⟩ := exists_ball_dist_inward_le hEn hX hrad hsub hne hline hc
      (show c < depth h p by linarith) (show depth h p < R by linarith)
    obtain ⟨ε₂, hε₂, s, hsp, hs, hd⟩ := exists_section p
    have hb : ∀ {y}, y ∈ ball (base p) (min ε₁ ε₂) → y ∈ ball (base p) ε₂ := fun hy =>
      ball_subset_ball (min_le_right _ _) hy
    have key : ∀ {y w}, y ∈ ball (base p) (min ε₁ ε₂) → y ∈ shell h (Ico (r + c) (r' + c)) →
        (∃ x z : Completion (LiftedSpace h), proj x = y ∧ proj z = w ∧
          IsInward (singularSet h) c x z) →
        (s y : Completion (LiftedSpace h)) ∈ ball (p : Completion (LiftedSpace h)) ε₁ ∧
          ∃ z : Completion (LiftedSpace h), proj z = w ∧ IsInward (singularSet h) c (s y) z := by
      rintro y w hy ⟨q, -, rfl⟩ ⟨x, z, hx, hz, hxz⟩
      obtain ⟨x, rfl⟩ : x ∈ range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) := by
        rw [range_coe, mem_preimage, hx]
        exact mem_range_self (f := π) q
      rw [proj_coe] at hx
      obtain ⟨φ, hφ⟩ := exists_deckAction_coe_eq (hx.trans (hs _ (hb hy)).symm)
      refine ⟨?_, deckAction h φ z, by rw [proj_deckAction, hz], ?_, ?_⟩
      · have h1 := hd _ (hb hy) _ (mem_ball_self hε₂)
        rw [hsp, ← Completion.dist_eq] at h1
        rw [mem_ball, h1]
        exact (mem_ball.1 hy).trans_le (min_le_left _ _)
      · rw [← hφ, IsometryEquiv.dist_eq, hxz.1]
      · rw [← hφ, infDist_deckAction hrange, infDist_deckAction hrange, hxz.2]
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy y' hy' w w' hw hw' => ?_⟩
    obtain ⟨hsy, z, rfl, hz⟩ := key hy.2 hy.1 hw
    obtain ⟨hsy', z', rfl, hz'⟩ := key hy'.2 hy'.1 hw'
    refine (dist_proj_le z z').trans ((hloc _ hsy _ hsy' _ _ hz hz').trans_eq ?_)
    rw [Completion.dist_eq, hd _ (hb hy.2) _ (hb hy'.2)]

/-- **A shell has little of the volume**: at most one `n`-th of what lies farther out, if there is
room for `n` more shells in the tubes. -/
theorem mul_measure_shell_le {r c : ℝ} (hc : 0 < c) (hcr : c < r) (n : ℕ)
    (hn : r + (n + 1) * c ≤ R) :
    n * (μHE[3] : Measure Y) (shell h (Ico r (r + c))) ≤ μHE[3] (shell h (Ici (r + c))) := by
  set A : ℕ → Set Y := fun k => shell h (Ico (r + k * c) (r + k * c + c))
  have hA : ∀ k ≤ n, (μHE[3] : Measure Y) (shell h (Ico r (r + c))) ≤ μHE[3] (A k) := fun k => by
    induction k with
    | zero => intro _; simp [A]
    | succ k ih =>
      intro hk
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have hk0 : 0 ≤ (k : ℝ) * c := by positivity
      refine (ih (by lia)).trans ((measure_shell_le hrange hcompact hS hR hθ0 hθ hc.le
        (by linarith) (by nlinarith)).trans_eq ?_)
      simp only [A, Nat.cast_add, Nat.cast_one]
      rw [show r + (k + 1) * c = r + k * c + c by ring]
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hj
    have hj' := (base_mem_shell_iff hrange).1 hj
    have h1 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith [hp.1, hj'.2]) hc.le
    have h2 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (by linarith [hp.2, hj'.1]) hc.le
    norm_cast at h1 h2
    lia
  calc n * (μHE[3] : Measure Y) (shell h (Ico r (r + c)))
      = ∑ _k ∈ Finset.range n, μHE[3] (shell h (Ico r (r + c))) := by simp
    _ ≤ ∑ k ∈ Finset.range n, μHE[3] (A (k + 1)) :=
        Finset.sum_le_sum fun k hk => hA _ (Finset.mem_range.1 hk)
    _ = μHE[3] (⋃ k ∈ Finset.range n, A (k + 1)) :=
        (measure_biUnion_finset (fun i _ j _ hij => hdisj (by lia))
          fun k _ => measurableSet_shell hrange _ _).symm
    _ ≤ μHE[3] (shell h (Ici (r + c))) := measure_mono <| iUnion₂_subset fun k _ => by
        rintro _ ⟨p, hp, rfl⟩
        have h1 : r + ((k + 1 : ℕ) : ℝ) * c ≤ depth h p := hp.1
        refine ⟨p, show r + c ≤ depth h p from ?_, rfl⟩
        push_cast at h1
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc.le]

end RefinedNotions
