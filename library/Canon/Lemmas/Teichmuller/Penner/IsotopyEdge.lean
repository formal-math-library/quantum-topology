/-
The edges of an ideal triangulation of a punctured surface are essential arcs between punctures.
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Edges as essential arcs

An edge of an ideal triangulation of a punctured surface is an embedded line whose two ends run
into punctures, and the closed curve that it makes when the two punctures coincide bounds no disc
free of punctures.  When the two ends differ the closed edge is an interval, which no circle
fills; when they agree a disc bounded by it would be an unpunctured monogon.

## Main results

* `Surface.IdealTriangulation.exists_embedding_edgeSet`
* `Surface.IdealTriangulation.not_exists_disc_edgeSet`
-/

open Filter Topology Set
open scoped Manifold unitInterval

/-- A continuous injective map of the circle does not go into an interval. -/
theorem Complex.not_injective_of_sphere_to_real
    {f : Metric.sphere (0 : ℂ) 1 → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 <| isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) 0 1
  let neg : Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 := fun z => ⟨-z, by simp⟩
  have hg : Continuous fun z => f z - f (neg z) :=
    hf.sub (hf.comp (continuous_subtype_val.neg.subtype_mk _))
  let o : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  have hnn : neg (neg o) = o := Subtype.ext (neg_neg _)
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range fun z => f z - f (neg z) := by
    rcases le_total (f o) (f (neg o)) with h | h
    · exact intermediate_value_univ o (neg o) hg ⟨by linarith, by rw [hnn]; linarith⟩
    · exact intermediate_value_univ (neg o) o hg ⟨by rw [hnn]; linarith, by linarith⟩
  have hz' := congrArg Subtype.val (hinj (sub_eq_zero.1 hz))
  have h1 : ‖(z : ℂ)‖ = 1 := by simp
  have hz'' : (z : ℂ) = -(z : ℂ) := hz'
  have h0 : (z : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * hz''
  simp [h0] at h1

namespace Surface.IdealTriangulation

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F ι : Type*}

/-- An edge of an ideal triangulation of a punctured surface is an embedded line whose ends run
into punctures. -/
theorem exists_embedding_edgeSet (hS : IsPuncturedSurface j g k) (T : IdealTriangulation S F ι)
    (i : ι) :
    ∃ a : C(ℝ, S), IsEmbedding a ∧ range a = T.edgeSet i ∧
      (∃ q, q ∉ range j ∧ Tendsto (fun t => j (a t)) atBot (𝓝 q)) ∧
      (∃ q, q ∉ range j ∧ Tendsto (fun t => j (a t)) atTop (𝓝 q)) := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  obtain ⟨f, l, rfl⟩ := T.side_surjective i
  let e : S ≃ₜ {x : Sbar // x ∉ (range j)ᶜ} :=
    hS.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (t := {x | x ∉ (range j)ᶜ})
      (by ext; simp))
  obtain ⟨γ, hγ, -, h0, h1, -, hint⟩ := (T.congr e).exists_path_closure_edgeArc hS.2.2.1 f l
  let θ : ℝ → Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid t, Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hθ : IsEmbedding θ := IsEmbedding.of_comp (continuous_sigmoid.subtype_mk _)
    FareySet.continuous_toUnitInterval
    (by simpa [Function.comp_def, FareySet.toUnitInterval, θ] using! isEmbedding_sigmoid)
  have hsurj : Function.Surjective θ := fun s => by
    have hs : FareySet.toUnitInterval s ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact s.2
    obtain ⟨t, ht⟩ := hs
    exact ⟨t, Subtype.ext (congrArg Subtype.val ht :)⟩
  have hemb := (FareySet.isClosedEmbedding_edgeArc T f l).isEmbedding.comp hθ
  have hj : ∀ t, j (FareySet.edgeArc T f l (θ t)) = γ (FareySet.toUnitInterval (θ t)) := fun t => by
    rw [hint _ (FareySet.toUnitInterval_ne_zero _) (FareySet.toUnitInterval_ne_one _)]
    rfl
  have hsig : (fun t => FareySet.toUnitInterval (θ t)) = unitInterval.sigmoid := rfl
  refine ⟨⟨_, hemb.continuous⟩, hemb, ?_, ⟨γ 0, h0, ?_⟩, ⟨γ 1, h1, ?_⟩⟩
  · rw [← FareySet.range_edgeArc]
    exact hsurj.range_comp (FareySet.edgeArc T f l)
  · exact ((hγ.tendsto 0).comp
      (hsig ▸ unitInterval.tendsto_sigmoid_atBot)).congr fun t => (hj t).symm
  · exact ((hγ.tendsto 1).comp
      (hsig ▸ unitInterval.tendsto_sigmoid_atTop)).congr fun t => (hj t).symm

/-- An edge of an ideal triangulation of a punctured surface bounds no disc free of punctures. -/
theorem not_exists_disc_edgeSet (hS : IsPuncturedSurface j g k) (T : IdealTriangulation S F ι)
    (i : ι) :
    ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = closure (j '' T.edgeSet i) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range j := by
  rintro ⟨d, hd, hcirc, hint⟩
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  obtain ⟨hc⟩ := hS.1.nonempty_chartedSpace
  have := T.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  let P : Set Sbar := (range j)ᶜ
  let e : S ≃ₜ {x : Sbar // x ∉ P} :=
    hS.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (t := {x | x ∉ P})
      (by ext; simp [P]))
  have hP : P.Finite := hS.2.2.1
  have hS' : IsOfType {x : Sbar // x ∉ P} g 0 k := hS.isOfType.of_homeomorph e
  let T' := (T.reindexBoth ε.symm (Equiv.refl ι)).congr e
  have hedge : Subtype.val '' T'.edgeSet i = j '' T.edgeSet i := by
    rw [Surface.IdealTriangulation.congr_edgeSet, reindexBoth_edgeSet, image_image]
    rfl
  rw [← hedge] at hcirc
  obtain ⟨f, l, hfl⟩ := T'.side_surjective i
  obtain ⟨γ, hγ, hr, h0, h1, hinj, hγu⟩ := T'.exists_path_closure_edgeArc hP f l
  rw [hfl] at hr
  by_cases h01 : γ 0 = γ 1
  · -- the disc turned so that the puncture is at the vertex `1`
    obtain ⟨z₀, hz₀, hz₀'⟩ : γ 0 ∈ d '' {z | ‖(z : ℂ)‖ = 1} := hcirc ▸ hr ▸ mem_range_self 0
    have hz₀n : ‖(z₀ : ℂ)‖ = 1 := hz₀
    have hz₀ne : (z₀ : ℂ) ≠ 0 := fun h => by simp [h] at hz₀n
    let rot : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z =>
      ⟨(z₀ : ℂ) * z, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, hz₀n, one_mul]
        exact mem_closedBall_zero_iff.1 z.2)⟩
    have hrinj : Function.Injective rot := fun z w h => Subtype.ext
      (mul_left_cancel₀ hz₀ne (congrArg Subtype.val h :))
    have hrsph : rot '' {z | (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1} =
        ({z | ‖(z : ℂ)‖ = 1} : Set (Metric.closedBall (0 : ℂ) 1)) := by
      refine Subset.antisymm ?_ fun w hw => ⟨⟨(w : ℂ) / z₀, mem_closedBall_zero_iff.2 (by
        rw [norm_div, hz₀n, div_one]
        exact mem_closedBall_zero_iff.1 w.2)⟩, ?_, Subtype.ext (mul_div_cancel₀ _ hz₀ne)⟩
      · rintro _ ⟨z, hz, rfl⟩
        simpa [rot, hz₀n] using hz
      · have hw' : ‖(w : ℂ)‖ = 1 := hw
        simp [hz₀n, hw']
    have := hS'.connectedSpace
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, U, π, hπ, hL⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface T'
    have := U.isFareyAction
    refine MarkedSurface.not_exists_disc_bounded_by_edge U hπ hL hP (i := i) ?_
      (fun z => d (rot z))
      (d.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk
        _)) (fun z w h => Or.inl (hrinj (hd.injective h))) (fun z hz => Or.inl ?_) ?_ ?_
    · rw [← hfl]
      rintro ⟨q, hq, huniq⟩
      exact T'.not_isBoundarySide_of_isOfType hS' q.1 q.2 fun r hr => huniq r (hr.trans hq)
    · have hzn : ‖(rot z : ℂ)‖ = 1 :=
        ((mem_closedBall_zero_iff.1 (rot z).2).lt_or_eq).resolve_left fun hlt =>
          hz (hint ⟨_, hlt, rfl⟩)
      obtain ⟨t, ht⟩ : d (rot z) ∈ range γ := hr ▸ hcirc ▸ mem_image_of_mem d hzn
      have ht01 : t = 0 ∨ t = 1 := by
        by_contra hne
        push Not at hne
        change d (rot z) ∈ P at hz
        rw [← ht, hγu t hne.1 hne.2] at hz
        exact (FareySet.edgeArc T' f l _).2 hz
      have hd' : d (rot z) = d z₀ := by
        rcases ht01 with rfl | rfl
        · rw [hz₀', ← ht]
        · rw [hz₀', ← ht, h01]
      have := congrArg Subtype.val (hd.injective hd')
      simp only [rot] at this
      exact mul_left_cancel₀ hz₀ne (this.trans (mul_one _).symm)
    · rw [show (fun z => d (rot z)) = d ∘ rot from rfl, image_comp, hrsph, hcirc]
    · rw [show (fun z => d (rot z)) = d ∘ rot from rfl, image_comp, hrsph, hcirc]
      exact subset_union_left
  · -- a circle does not fill an interval
    have hγinj : Function.Injective γ := fun s t h => by
      rcases hinj s t h with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'
      · exact absurd h h01
      · exact absurd h.symm h01
    let u := (hγ.isClosedEmbedding hγinj).isEmbedding.toHomeomorph
    let m : Metric.sphere (0 : ℂ) 1 → range γ := fun z =>
      ⟨d ⟨z, Metric.sphere_subset_closedBall z.2⟩, hr ▸ hcirc ▸
        mem_image_of_mem d (show ‖(z : ℂ)‖ = 1 by simp)⟩
    refine Complex.not_injective_of_sphere_to_real (f := fun z => (u.symm (m z) : ℝ))
      (continuous_subtype_val.comp (u.symm.continuous.comp
        ((d.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))) fun z w h => ?_
    have h' := congrArg Subtype.val (u.symm.injective (Subtype.ext h))
    exact Subtype.ext (congrArg (fun y : Metric.closedBall (0 : ℂ) 1 => (y : ℂ))
      (hd.injective h') :)

end Surface.IdealTriangulation
