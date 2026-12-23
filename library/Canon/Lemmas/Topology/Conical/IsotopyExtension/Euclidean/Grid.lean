/-
Short extension along a Euclidean factor from short extension over balls.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.Step
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Short extension from balls to compact sets

If short isotopies extend from balls to smaller balls along every Euclidean factor on a part,
they extend along any of them over compact sets of coordinates, fixing what they fix.  The compact
set is covered by the cells of a fine cubical grid; the cells are solved by increasing dimension,
each of them inside its neighbourhood by short extension over balls of the normal coordinates.
The time is first cut off in the parameters, so that the isotopy stands still at those where
nothing is known about it.

## Main results

* `Topology.EuclideanFactor.gridExtendable_of_absoluteExtension`.
* `Topology.EuclideanFactor.shortExtension_of_absoluteExtension`.
-/

open Set Filter

noncomputable section

namespace Topology.EuclideanFactor

open CubicalGrid

variable {m : ℕ} {Y : ConicallySmoothStratifiedSpace} {P : EuclideanFactor (Fin m → ℝ) Y}

/-- Short isotopies have grid solutions near finitely many cells which contain their faces. -/
theorem gridExtendable_of_absoluteExtension
    (hP : ∀ (n : ℕ) (Q : EuclideanFactor (Fin n → ℝ) Y), Q.domain = P.domain →
      Q.AbsoluteExtension)
    {a : ℝ} (ha : 0 < a) {B : Set (Fin m → ℝ)} (S : Finset (Fin m → ℤ))
    (hface : ∀ z ∈ S, ∀ f, IsFace f z → f ∈ S) (hB : ∀ z ∈ S, box a z (a / 2) ⊆ B) :
    P.GridExtendable a B (S : Set (Fin m → ℤ)) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using P.gridExtendable_empty ha B
    · obtain ⟨z, hz, hmax⟩ := S.exists_max_image dim hne
      have htop : ∀ f ∈ S.erase z, ¬IsFace z f := fun f hf h =>
        (hmax f (Finset.mem_of_mem_erase hf)).not_gt (h.dim_lt (Finset.ne_of_mem_erase hf).symm)
      have hrec := ih (S.erase z) (Finset.erase_ssubset hz)
        (fun w hw f hf => Finset.mem_erase.2
          ⟨fun h => htop w hw (h ▸ hf), hface w (Finset.mem_of_mem_erase hw) f hf⟩)
        fun w hw => hB w (Finset.mem_of_mem_erase hw)
      have h := hrec.insert ha (fun _ _ => hP _ _ rfl)
        (fun f hf hfz => Finset.mem_erase.2 ⟨hfz, hface z hz f hf⟩) htop (hB z hz)
      rwa [← Finset.coe_insert, Finset.insert_erase hz] at h

/-- **Short extension from balls to compact sets.**  If short extension over balls holds for all
Euclidean factors on the part of `P`, then short isotopies extend shortly along `P`. -/
theorem shortExtension_of_absoluteExtension
    (hP : ∀ (n : ℕ) (Q : EuclideanFactor (Fin n → ℝ) Y), Q.domain = P.domain →
      Q.AbsoluteExtension) :
    P.ShortExtension := by
  intro C B h h' ρ ε hC hB hCB hh' hρ hε
  obtain ⟨η, hη, hηB⟩ := hC.exists_cthickening_subset_open hB hCB
  obtain ⟨a, ha, haε, haρ, haη⟩ : ∃ a > 0, 4 * a ≤ ε ∧ 7 * a ≤ ρ ∧ 4 * a ≤ η :=
    ⟨min (ε / 4) (min (ρ / 7) (η / 4)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      by linarith [min_le_left (ε / 4) (min (ρ / 7) (η / 4))],
      by linarith [min_le_right (ε / 4) (min (ρ / 7) (η / 4)), min_le_left (ρ / 7) (η / 4)],
      by linarith [min_le_right (ε / 4) (min (ρ / 7) (η / 4)), min_le_right (ρ / 7) (η / 4)]⟩
  set B' := Metric.thickening η C
  have hB' : B' ⊆ B := (Metric.thickening_subset_cthickening η C).trans hηB
  set S : Set (Fin m → ℤ) :=
    {z | ∃ w, (∀ i, Odd (w i)) ∧ IsFace z w ∧ ∃ c ∈ C, dist (fun i => a * w i) c ≤ a}
  have hnear : ∀ z ∈ S, ∃ c ∈ C, ∀ i, |a * z i - c i| ≤ 2 * a := by
    rintro z ⟨w, -, hzw, c, hc, hd⟩
    refine ⟨c, hc, fun i => ?_⟩
    have h1 := (dist_le_pi_dist (fun i => a * w i) c i).trans hd
    have h2 : |a * z i - a * w i| ≤ a := by
      rw [← mul_sub, abs_mul, abs_of_pos ha, ← Int.cast_sub, ← Int.cast_abs]
      exact mul_le_of_le_one_right ha.le (by exact_mod_cast (hzw i).1)
    rw [Real.dist_eq, abs_le] at h1
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  have hfin : S.Finite := by
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    refine (finite_setOf_abs_le ha (R + 2 * a)).subset fun z hz i => ?_
    obtain ⟨c, hc, hzc⟩ := hnear z hz
    have h1 : |c i| ≤ R := (norm_le_pi_norm c i).trans (hR c hc)
    have h2 := hzc i
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hbox : ∀ z ∈ S, box a z (a / 2) ⊆ B' := fun z hz x hx => by
    obtain ⟨c, hc, hzc⟩ := hnear z hz
    refine Metric.mem_thickening_iff.2 ⟨c, hc, (dist_pi_lt_iff hη).2 fun i => ?_⟩
    have h1 := hx i
    have h2 := hzc i
    have h3 := halfWidth_le ha.le (z i)
    rw [Real.dist_eq]
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at h2
    constructor <;> linarith
  have hext : P.GridExtendable a B' S := by
    simpa using gridExtendable_of_absoluteExtension hP ha hfin.toFinset
      (fun z hz f hf => by
        obtain ⟨w, hw, hzw, hc⟩ := hfin.mem_toFinset.1 hz
        exact hfin.mem_toFinset.2 ⟨w, hw, hf.trans hzw, hc⟩)
      (fun z hz => hbox z (hfin.mem_toFinset.1 hz))
  obtain ⟨r, hr, hra, hext⟩ := hext h h' hh'
  obtain ⟨δ, hδ, hext⟩ := hext ε hε
  refine ⟨δ, hδ, fun E _ _ _ H U K A₀ hU hK hKU hs => ?_⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨χ, hχ₁, hχ₀, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) hK₁.isClosed hK₁K₂
  -- the isotopy with its time cut off outside `K₂`
  obtain ⟨H', hH'⟩ : ∃ H' : PartialFamily (ℝ × E) Y, ∀ p y,
      H'.fn (p, y) = H.fn ((p.1 * χ p.2, p.2), y) ∧
        ((p, y) ∈ H'.source ↔ ((p.1 * χ p.2, p.2), y) ∈ H.source) :=
    ⟨H.pullback (fun p => (p.1 * χ p.2, p.2))
      ((contDiff_fst.mul (χ.contMDiff.contDiff.comp contDiff_snd)).prodMk contDiff_snd),
      fun _ _ => ⟨rfl, Iff.rfl⟩⟩
  have htime : ∀ {τ : ℝ} (e : E), τ ∈ Icc (0 : ℝ) 1 → τ * χ e ∈ Icc (0 : ℝ) 1 := fun e hτ =>
    ⟨mul_nonneg hτ.1 (hχI e).1, mul_le_one₀ hτ.2 (hχI e).1 (hχI e).2⟩
  have htriv : ∀ e, (H.TrivialAt e ∨ e ∉ K₂) → H'.TrivialAt e := by
    intro e he τ y hy
    rw [(hH' _ _).1]
    rw [(hH' _ _).2] at hy
    rcases he with he | he
    · exact he _ y hy
    · rw [hχ₀ e he, mul_zero] at hy ⊢
      exact hs.startsAtId e y hy
  obtain ⟨Ψ, hΨ⟩ := hext E H' U K₁ hU hK₁ hK₁U
    ⟨fun e y hy => by
        rw [(hH' _ _).2] at hy
        rw [(hH' _ _).1]
        rw [zero_mul] at hy ⊢
        exact hs.startsAtId e y hy,
      fun τ hτ e he y hy =>
        (hH' _ _).2.2 (hs.mem_source _ (htime e hτ) e he y (over_mono hB' hy)),
      fun τ hτ e he y hy => by
        rw [(hH' _ _).1]
        exact hs.mem_domain _ (htime e hτ) e he y (over_mono hB' hy),
      fun τ hτ e he y hy => by
        rw [(hH' _ _).1]
        exact hs.dist_lt _ (htime e hτ) e he y (over_mono hB' hy),
      fun τ hτ e he y hy hy' => by
        rw [(hH' _ _).1]
        exact hs.eq_of_le_height _ (htime e hτ) e he y (over_mono hB' hy) hy',
      fun _ hz => hz.elim⟩
  -- near a fixed point the isotopy cut off stands still over a cell
  have hfix : ∀ e x, (e, x) ∈ A₀ → ∀ w : Fin m → ℤ, (∀ i, |x i - a * w i| ≤ a) →
      ∀ᶠ e' in 𝓝 e, H'.TrivialAt e' ∨ P.IsStill H' a B' w e' := by
    intro e x hex w hw
    by_cases he : e ∈ K₂
    · have hQ := P.isCompact_block (Metric.cthickening η C ∩ Metric.closedBall x (3 * a))
        (hC.cthickening.inter_right Metric.isClosed_closedBall) h
      filter_upwards [hU.mem_nhds (hK₂U he), hQ.eventually_forall_of_forall_eventually
        (P := fun e' y => ∀ τ ∈ Icc (0 : ℝ) 1, H.fn ((τ, e'), y) = y) fun y hy =>
          hs.eventually_eq (e, x) hex (hK₂U he) y ⟨hy.1, hηB hy.2.1.1⟩
            ((Metric.mem_closedBall.1 hy.2.1.2).trans_lt (by linarith))] with e' he' hstill
      refine Or.inr fun τ hτ y hy => (hH' _ _).1.trans ?_
      rcases le_total (P.height y) h with hh | hh
      · refine hstill y ⟨hy.1, ⟨Metric.thickening_subset_cthickening η C hy.2.1,
          Metric.mem_closedBall.2 ((dist_pi_le_iff (by linarith)).2 fun i => ?_)⟩, hh⟩ _
          (htime e' hτ)
        have h1 := hy.2.2 i
        have h2 := hw i
        have h3 := halfWidth_le ha.le (w i)
        rw [Real.dist_eq]
        rw [abs_lt] at h1
        rw [abs_le] at h2 ⊢
        constructor <;> linarith
      · exact hs.eq_of_le_height _ (htime e' hτ) e' he' y ⟨hy.1, hB' hy.2.1⟩ hh
    · filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds he] with e' he'
      exact Or.inl (htriv e' (Or.inr he'))
  have hbox' : ∀ (y : Y.carrier), y ∈ P.domain → ∃ w : Fin m → ℤ, (∀ i, Odd (w i)) ∧
      (∀ i, |P.coord y i - a * w i| ≤ a) ∧ P.over (box a w r) ∈ 𝓝 y := fun y hy => by
    obtain ⟨w, hw, hyw⟩ := exists_odd_near ha (P.coord y)
    refine ⟨w, hw, hyw, (isOpen_over (isOpen_box w)).mem_nhds ⟨hy, fun i => ?_⟩⟩
    rw [halfWidth_odd (hw i)]
    exact (hyw i).trans_lt (by linarith)
  refine ⟨Ψ, ⟨hΨ.isMove, ?_,
    fun z hz => hΨ.eq_self z.1 z.2 fun h => hz ⟨trivial, over_mono hB' h.1, h.2⟩, ?_,
    fun e he => hΨ.trivial e (htriv e (Or.inl he))⟩,
    fun e y hy => (dist_pi_lt_iff hε).2 fun i => ?_⟩
  · rintro ⟨e, y⟩ ⟨he, hy, hyC⟩
    obtain ⟨w, hw, hyw, hnhds⟩ := hbox' y hy
    have hwS : w ∈ S := ⟨w, hw, IsFace.refl w, P.coord y, hyC,
      (dist_pi_le_iff ha.le).2 fun i => by
        rw [Real.dist_eq, abs_sub_comm]
        exact hyw i⟩
    filter_upwards [prod_mem_nhds (isOpen_interior.mem_nhds (hKK₁ he)) hnhds] with p hp
    refine ⟨hs.mem_source 1 (right_mem_Icc.2 zero_le_one) p.1 (hK₁U (interior_subset hp.1)) p.2
      (over_mono ((box_mono hra).trans ((hbox w hwS).trans hB')) hp.2), ?_⟩
    rw [hΨ.exact_near p.1 (interior_subset hp.1) w hwS (hbox w hwS) p.2 hp.2, (hH' _ _).1,
      hχ₁.self_of_nhdsSet p.1 (interior_subset hp.1), mul_one]
  · rintro ⟨e, y⟩ ⟨hy, hyA⟩
    obtain ⟨w, -, hyw, hnhds⟩ := hbox' y hy
    filter_upwards [prod_mem_nhds (hfix e _ hyA w hyw) hnhds] with p hp
    exact hp.1.elim (fun h => hΨ.trivial p.1 h p.2) fun h => hΨ.skip p.1 w h p.2 hp.2
  · rw [Real.dist_eq, abs_sub_comm]
    exact ((hΨ.close e y hy i).lt hr).trans_le (max_le le_rfl (by linarith))

end Topology.EuclideanFactor
