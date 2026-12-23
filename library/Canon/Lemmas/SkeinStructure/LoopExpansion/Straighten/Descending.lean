/-
A knot diagram becomes a diagram of the unknot by changing the kinds of some crossings.
-/
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Knot.OneBridge
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.DepthChange
import Canon.Lemmas.Tangle.IsolatedCrossings
import Canon.Lemmas.Tangle.MorseBridge

/-!
# Descending kinds of crossings

The depth of a drawn knot is replaced by a function with one maximum and one minimum that
falls until all crossings have been passed.  The diagram with the kinds of crossings of the new
knot is then a diagram of the unknot.

## Main results

* `SkeinStructure.LoopExpansion.exists_isMorseWord_of_draws`: a drawn tangle has a word.
* `SkeinStructure.LoopExpansion.exists_draws_withPos_unknot`: some kinds of crossings make a
  knot diagram a diagram of the unknot.
-/

open Set TangleB Autonomous.WordCat
open scoped ContDiff Manifold

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k}

/-- A drawn tangle is in general position with respect to the height. -/
theorem exists_isMorseWord_of_draws {T : TangleB 0 k} (hT : D.Draws T) :
    ∃ w, T.IsMorseWord w := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  set n := D.levels.length
  have hjet : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hanti : ∀ i ≤ n, z n ≤ z i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact ih.trans (hz j hj).le
  have hlow : ∀ d, d ≤ n → ∃ w, T.IsWordIn 0 T.width (z n - 1) (z (n - d)) [] w := by
    intro d
    induction d with
    | zero =>
      refine fun _ => ⟨[], [], [], List.Pairwise.nil, by simp, .nil, rfl, fun y hy _ =>
        ⟨T.exists_isLevelWord_of_alone fun j hj hjz => ?_,
          fun _ h => absurd h List.not_mem_nil⟩⟩
      exact absurd (hjz ▸ (hout _ (hjet j hj)).1) (not_lt.2 hy.2)
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hd)
      have hj : n - (d + 1) < n := by omega
      have h := (hlev ⟨n - (d + 1), hj⟩).2.1
      rw [show n - (d + 1) + 1 = n - d by omega] at h
      have h1 := hz (n - (d + 1)) hj
      rw [show n - (d + 1) + 1 = n - d by omega] at h1
      exact ⟨_, hw.append ((sub_one_lt (z n)).le.trans (hanti _ (by omega))) h1.le h⟩
  obtain ⟨w, hw⟩ := hlow n le_rfl
  rw [Nat.sub_self] at hw
  refine ⟨w, hw.rewindow (fun p hp _ _ => ?_) (fun p hp _ _ => ?_) (by simp)⟩
  · rw [carrier_eq_image_jets] at hp
    obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hp
    · exact i.elim0
    · exact ⟨(T.circle_mem_openBox i t).2.2.2.2.1, (T.circle_mem_openBox i t).2.2.2.2.2⟩
  · exact ⟨((sub_one_lt _).trans (hout p hp).1).le, (hout p hp).2.le⟩

/-- **Descending kinds of crossings.** A knot diagram has kinds of crossings with which it is
drawn by an unknotted closed tangle; the other data of the diagram are kept. -/
theorem exists_draws_withPos_unknot {D : ParenthesizedDiagram 1} {T : TangleB 0 1}
    (hT : D.Draws T) :
    ∃ (b : ℕ → Bool) (T' : TangleB 0 1), (withPos D b).Draws T' ∧ T'.width = T.width ∧
      T'.height = T.height ∧ (∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ)) ∧
      (circleLink3 T').IsotopicB Knot.unknot := by
  have hπ := Real.pi_pos
  obtain ⟨w, hw⟩ := exists_isMorseWord_of_draws hT
  have hgen := hw.hasGenericProjection
  have hcar : ∀ σ, T.circle 0 σ ∈ T.carrier := fun σ => Or.inr (mem_iUnion.2 ⟨0, σ, rfl⟩)
  -- the parameters of the double points
  have hfib : ∀ q ∈ T.crossings,
      {σ : ℝ | σ ∈ Ico 0 1 ∧ proj (T.circle 0 σ) = q}.Finite := by
    rintro q ⟨a, ha, a', ha', hne, hqa, hqa'⟩
    refine Set.Finite.of_finite_image (f := T.circle 0) ((toFinite {a, a'}).subset ?_)
      fun σ hσ σ' hσ' e => (T.circle_injective 0 0 σ hσ.1 σ' hσ'.1 e).2
    rintro _ ⟨σ, ⟨-, hσ⟩, rfl⟩
    rcases hgen.2.2 a ha _ (hcar σ) a' ha' (hqa.trans hσ.symm) (hσ.trans hqa'.symm) with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr h
    · exact absurd h hne
  have hfin : (insert (1 / 2 : ℝ)
      {σ : ℝ | σ ∈ Ico 0 1 ∧ proj (T.circle 0 σ) ∈ T.crossings}).Finite := by
    refine (((finite_crossings_of_hasGenericProjection hgen).biUnion hfib).subset ?_).insert _
    rintro σ ⟨hσ, hq⟩
    exact mem_biUnion hq ⟨hσ, rfl⟩
  obtain ⟨q₀, hq₀, hmax⟩ := exists_max_image _ id hfin ⟨_, mem_insert _ _⟩
  have hq₀pos : 0 < q₀ :=
    lt_of_lt_of_le (by norm_num) (hmax _ (mem_insert (1 / 2 : ℝ) _))
  have hq₀lt : q₀ < 1 := by
    rcases hq₀ with rfl | h
    · norm_num
    · exact h.1.2
  -- the new depth
  obtain ⟨ζ, hζ, hper, hfall, hrise, -⟩ :=
    CircleArc.exists_contDiff_periodic_two_arcs (p := 0) (q := 2 * Real.pi * q₀)
      (by positivity) (by nlinarith)
  obtain ⟨M, hM⟩ := (hper.compact_of_continuous (by positivity) hζ.continuous).bddAbove
  obtain ⟨m, hm⟩ := (hper.compact_of_continuous (by positivity) hζ.continuous).bddBelow
  set A := |M| + |m| + 1 with hA
  have hApos : 0 < A := by positivity
  have hbound : ∀ t, |ζ t / A| < 1 := by
    intro t
    rw [abs_div, abs_of_pos hApos, div_lt_one hApos, abs_lt]
    have h1 := hM (mem_range_self t)
    have h2 := hm (mem_range_self t)
    constructor <;> linarith [le_abs_self M, neg_abs_le m, abs_nonneg M, abs_nonneg m]
  set f : ℝ → ℝ := fun σ => ζ (2 * Real.pi * σ) / A with hf
  have hfc : ContDiff ℝ ∞ f :=
    (hζ.comp (contDiff_const.mul contDiff_id)).div_const A
  have hfp : Function.Periodic f 1 := fun σ => by
    simp only [hf, mul_add, mul_one, hper (2 * Real.pi * σ)]
  have hanti : StrictAntiOn ζ (Icc 0 (2 * Real.pi * q₀)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hζ.continuous.continuousOn
      (by rw [interior_Icc]; exact hfall)
  set γ : Fin 1 → ℝ → ℝ × ℝ × ℝ :=
    fun c σ => ((T.circle c σ).1, f σ, (T.circle c σ).2.2) with hγ
  have hγd : ∀ c, ContDiff ℝ ∞ (γ c) := fun c =>
    (contDiff_fst.comp (T.circle_contDiff c)).prodMk
      (hfc.prodMk (contDiff_snd.comp (contDiff_snd.comp (T.circle_contDiff c))))
  have hinj : ∀ c c', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      γ c t = γ c' t' → c = c' ∧ t = t' := by
    intro c c' t ht t' ht' e
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : c' = 0 := Subsingleton.elim _ _
    simp only [hγ, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hp : proj (T.circle 0 t) = proj (T.circle 0 t') := Prod.ext e1 e3
    by_cases he : T.circle 0 t = T.circle 0 t'
    · exact T.circle_injective 0 0 t ht t' ht' he
    · have hmem : ∀ u ∈ Ico (0 : ℝ) 1, proj (T.circle 0 u) = proj (T.circle 0 t) →
          2 * Real.pi * u ∈ Icc 0 (2 * Real.pi * q₀) := by
        intro u hu hpu
        have hle : u ≤ q₀ := hmax u (mem_insert_of_mem _ ⟨hu,
          _, hcar t, _, hcar t', he, hpu.symm, hp.symm.trans hpu.symm⟩)
        exact ⟨by nlinarith [hu.1], by nlinarith⟩
      have e' : ζ (2 * Real.pi * t) = ζ (2 * Real.pi * t') := by
        simp only [hf] at e2
        field_simp at e2
        linarith
      have := hanti.injOn (hmem t ht rfl) (hmem t' ht' hp.symm) e'
      exact ⟨rfl, by nlinarith⟩
  have hreg : ∀ c σ, deriv (γ c) σ ≠ 0 := by
    intro c σ h0
    have hg : DifferentiableAt ℝ (γ c) σ := (hγd c).differentiable (by simp) σ
    have ht : DifferentiableAt ℝ (T.circle c) σ := (T.circle_contDiff c).differentiable (by simp) σ
    have hv : proj (deriv (γ c) σ) = proj (deriv (T.circle c) σ) := by
      rw [proj_deriv hg, proj_deriv ht]
    exact hgen.1 _ (Or.inr ⟨c, σ, rfl⟩) (hv.symm.trans (by rw [h0]; rfl))
  let T' : TangleB 0 1 :=
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := T.arc
      circle := γ
      arc_contDiff := T.arc_contDiff
      circle_contDiff := hγd
      circle_periodic := fun c σ => by simp only [hγ, T.circle_periodic c σ, hfp σ]
      arc_deriv_ne_zero := T.arc_deriv_ne_zero
      circle_deriv_ne_zero := hreg
      arc_injective := T.arc_injective
      circle_injective := hinj
      arc_ne_circle := fun i => i.elim0
      arc_mem_openBox := T.arc_mem_openBox
      circle_mem_openBox := fun c σ => by
        obtain ⟨h1, h2, -, -, h5, h6⟩ := T.circle_mem_openBox c σ
        exact ⟨h1, h2, (abs_lt.1 (hbound _)).1, (abs_lt.1 (hbound _)).2, h5, h6⟩
      arc_zero_mem := T.arc_zero_mem
      arc_one_mem := T.arc_one_mem }
  obtain ⟨b, hb⟩ := exists_draws_withPos hT (T' := T') rfl fun c σ => rfl
  refine ⟨b, T', hb, rfl, rfl, fun c σ => rfl, ?_⟩
  -- turn the depth into the height
  set K := circleLink3 T' with hKdef
  have hy : ∀ t, K 0 t 1 = ζ t / A := by
    intro t
    rw [hKdef, circleLink3_apply, ofBoxSpace_apply]
    show ζ (2 * Real.pi * (t / (2 * Real.pi))) / A = ζ t / A
    rw [mul_div_cancel₀ t (by positivity)]
  set θ : ℝ → ℝ := fun u => u * (Real.pi / 2) with hθ
  have hθc : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.1 := contDiff_fst.mul contDiff_const
  have hco : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => K 0 p.2 j := fun j =>
    (Knot.OneBridge.contDiff_coord K j).comp contDiff_snd
  have hd : ∀ (j : Fin 3) t, HasDerivAt (fun s => K 0 s j) (deriv (fun s => K 0 s j) t) t :=
    fun j t => ((Knot.OneBridge.contDiff_coord K j).differentiable (by simp) t).hasDerivAt
  obtain ⟨K', hKK', hK'⟩ := Knot.OneBridge.exists_isotopic_of_coordFamily K
    (fun _ t => K 0 t 0)
    (fun u t => Real.cos (θ u) * K 0 t 1 - Real.sin (θ u) * K 0 t 2)
    (fun u t => Real.sin (θ u) * K 0 t 1 + Real.cos (θ u) * K 0 t 2)
    (hco 0) (((Real.contDiff_cos.comp hθc).mul (hco 1)).sub
      ((Real.contDiff_sin.comp hθc).mul (hco 2)))
    (((Real.contDiff_sin.comp hθc).mul (hco 1)).add ((Real.contDiff_cos.comp hθc).mul (hco 2)))
    (fun _ _ => Knot.OneBridge.periodic_coord K 0)
    (fun u _ t => by simp only [K.periodic 0 t]) (fun u _ t => by simp only [K.periodic 0 t])
    (fun u _ t hx hy' hz' => by
      rw [(((hd 1 t).const_mul _).fun_sub ((hd 2 t).const_mul _)).deriv] at hy'
      rw [(((hd 1 t).const_mul _).fun_add ((hd 2 t).const_mul _)).deriv] at hz'
      have hcs := Real.cos_sq_add_sin_sq (θ u)
      refine Knot.OneBridge.deriv_coord_ne_zero K t hx ?_ ?_
      · linear_combination Real.cos (θ u) * hy' + Real.sin (θ u) * hz' -
          deriv (fun s => K 0 s 1) t * hcs
      · linear_combination -Real.sin (θ u) * hy' + Real.cos (θ u) * hz' -
          deriv (fun s => K 0 s 2) t * hcs)
    (fun u _ s t hx hy' hz' => by
      have hcs := Real.cos_sq_add_sin_sq (θ u)
      refine Knot.OneBridge.injective_coord K hx ?_ ?_
      · linear_combination Real.cos (θ u) * hy' + Real.sin (θ u) * hz' -
          (K 0 s 1 - K 0 t 1) * hcs
      · linear_combination -Real.sin (θ u) * hy' + Real.cos (θ u) * hz' -
          (K 0 s 2 - K 0 t 2) * hcs)
    (fun t => by ext j; fin_cases j <;> simp [hθ])
  have hz : (fun s => K' 0 s 2) = fun s => ζ s / A := by
    funext s
    rw [hK' s, ← hy s]
    simp [hθ]
  have hderiv : ∀ t, deriv (fun s => K' 0 s 2) t = deriv ζ t / A := fun t => by
    rw [hz, deriv_div_const]
  refine hKK'.trans (Knot.OneBridge.isotopic_unknot_of_arcs K'
    (a := 2 * Real.pi * q₀) (b := 2 * Real.pi) (by nlinarith) (by nlinarith) ?_ ?_)
  · intro t ht
    rw [hderiv]
    exact div_pos (hrise t ⟨ht.1, by linarith [ht.2]⟩) hApos
  · intro t ht
    rw [hderiv]
    have e : deriv ζ (t - 2 * Real.pi) = deriv ζ t := by
      rw [← deriv_comp_sub_const]
      congr 1
      funext s
      exact hper.sub_eq s
    rw [← e]
    exact div_neg_of_neg_of_pos (hfall _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hApos

end SkeinStructure.LoopExpansion
