/-
With many poles the forms and the gluing conditions are independent.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Existence

/-!
# Independence with many poles

When sharp orders are attained in large degree and every component has many of the points `p j`,
a holomorphic form vanishing at all of them is zero, for a function may be given a single pole
more, and the values at finitely many further points can be prescribed, for a function may vanish
at all of them but one.  So the dimension of the functions on the glued surface is then exact.

## Main results

* `StableMappingClass.Moduli.formValues_injective`,
  `StableMappingClass.Moduli.nodeDifferences_surjective`.
* `StableMappingClass.Moduli.finrank_polarFunctions_eq_of_hasSharpSeries`.
-/

open Filter Set Topology RiemannSurface Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι κ : Type*} [Fintype ι] {node : κ → X × X} {p : ι → X} {c : ℤ}

/-- A function with simple poles vanishing at given further points and at one more point either
not vanishing or, if that is one of the poles, with a residue. -/
theorem exists_sharp_polarFunction (hX : HasSharpSeries X c) {T : Finset X}
    (hT : ∀ t ∈ T, t ∉ range p) {x : X} (hxT : x ∉ T)
    (hdeg : c + T.card ≤ ((range p ∩ connectedComponent x).ncard : ℤ)) :
    ∃ F : polarFunctions (κ := Empty) Empty.elim p, (∀ t ∈ T, (F : X → ℂ) t = 0) ∧
      (∀ j, p j = x → residueMap Empty.elim p F j ≠ 0) ∧
      (x ∉ range p → (F : X → ℂ) x ≠ 0) := by
  classical
  set P := Finset.univ.image p
  have hP : (P : Set X) = range p := by simp [P]
  have hmemP : ∀ y, y ∈ P ↔ y ∈ range p := fun y => by rw [← hP, Finset.mem_coe]
  have hdeg' := le_componentDegree_testDivisor P T x 0
  rw [hP] at hdeg'
  obtain ⟨f, hf, hfD, hfx⟩ := hX x (testDivisor P T x 0) (by omega)
  obtain ⟨g, hgo, hgm, hgd, -⟩ := exists_holomorphic_representative hf
  have hD : ∀ y, testDivisor P T x 0 y = (if y ∈ P then 1 else 0) - if y ∈ T then 1 else 0 :=
    fun y => by simp [testDivisor_apply]
  have hoff : ∀ y ∉ range p, 0 ≤ RiemannSurface.order f y := fun y hy => by
    refine le_trans ?_ (hfD y)
    rw [hD, if_neg (mt (hmemP y).1 hy)]
    exact WithTop.coe_le_coe.2 (by split <;> simp)
  have hpole : ∀ j, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order g (p j) := fun j => by
    rw [hgo]
    refine le_trans ?_ (hfD (p j))
    rw [hD, if_pos ((hmemP _).2 ⟨j, rfl⟩), if_neg fun h => hT _ h ⟨j, rfl⟩]
    exact WithTop.coe_le_coe.2 (by simp)
  choose L hL hL0 using fun j => exists_residue (hgm (p j)) (hpole j)
  obtain ⟨h, hres⟩ := indicator_mem_polarFunctions (p := p) (f := g) (a := L)
    (fun y hy => hgd y (hoff y hy)) hL
  refine ⟨⟨_, h⟩, fun t ht => ?_, fun j hj => ?_, fun hx => ?_⟩
  · rw [Subtype.coe_mk, indicator_of_mem (show t ∈ (range p)ᶜ from hT t ht)]
    refine apply_eq_zero_of_order_pos (hgd t (hoff t (hT t ht))) ?_
    rw [hgo]
    refine lt_of_lt_of_le ?_ (hfD t)
    rw [hD, if_neg (mt (hmemP t).1 (hT t ht)), if_pos ht]
    exact WithTop.coe_lt_coe.2 (by simp)
  · rw [hres]
    refine hL0 j ((hgo (p j)).trans ?_)
    rw [hj, hfx, hD, if_pos ((hmemP x).2 ⟨j, hj⟩), if_neg hxT]
    simp
  · rw [Subtype.coe_mk, indicator_of_mem (show x ∈ (range p)ᶜ from hx)]
    have hxs := mem_chart_source ℂ x
    have ha : AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      analyticAt_chart hxs (eventually_of_mem
        ((finite_range p).isClosed.isOpen_compl.mem_nhds hx) fun y hy => hgd y (hoff y hy))
    have h0 : RiemannSurface.order g x = 0 := by
      rw [hgo, hfx, hD, if_neg (mt (hmemP x).1 hx), if_neg hxT]
      simp
    have h1 := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1 h0
    rwa [Function.comp_apply, (chartAt ℂ x).left_inv hxs] at h1

variable [CompactSpace X]

/-- **Forms vanishing at many points vanish.** -/
theorem formValues_injective (hX : HasSharpSeries X c) (hp : Function.Injective p)
    (hmany : ∀ x, c ≤ ((range p ∩ connectedComponent x).ncard : ℤ)) :
    Function.Injective (formValues p) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun θ hθ =>
    Subtype.ext (funext fun e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target
  swap; · exact (θ.2 e e).2.1 hz
  set x := e.1.symm z
  have hxe : x ∈ e.1.source := e.1.map_target hz
  set e' : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  suffices h : (θ : atlas ℂ X → ℂ → ℂ) e' (chartAt ℂ x x) = 0 by
    have hsrc : z ∈ (e.1.symm.trans e'.1).source := ⟨hz, mem_chart_source ℂ x⟩
    rw [(θ.2 e' e).2.2 z hsrc]
    simp only [OpenPartialHomeomorph.trans_apply]
    exact mul_eq_zero_of_left h _
  by_cases hx : x ∈ range p
  · have hval : ∀ y ∈ range p,
        (θ : atlas ℂ X → ℂ → ℂ) ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y) = 0 := by
      rintro _ ⟨j, rfl⟩
      exact congrFun hθ j
    exact hval x hx
  let q : Option ι → X := fun o => o.elim x p
  have hq : Function.Injective q := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hx ⟨j, h.symm⟩).elim
    · exact (hx ⟨i, h⟩).elim
    · exact congrArg some (hp h)
  have hsub : range p ∩ connectedComponent x ⊆ range q ∩ connectedComponent x :=
    inter_subset_inter_left _ (range_subset_iff.2 fun j => ⟨some j, rfl⟩)
  have hcard : (range p ∩ connectedComponent x).ncard ≤ (range q ∩ connectedComponent x).ncard :=
    ncard_le_ncard hsub ((finite_range q).subset inter_subset_left)
  obtain ⟨F, -, hres, -⟩ := exists_sharp_polarFunction (p := q) hX (T := ∅) (x := x)
    (by simp) (by simp) (by
      have := hmany x
      rw [Finset.card_empty]
      omega)
  have h := sum_residue_mul_formValues_eq_zero hq F θ
  rw [Fintype.sum_option, Finset.sum_eq_zero fun j _ => ?_, add_zero, mul_eq_zero] at h
  · exact h.resolve_left (hres none rfl)
  · exact mul_eq_zero_of_right _ (congrFun hθ j)

variable [Fintype κ]

omit [CompactSpace X] in
/-- **The conditions at the pairs are independent.** -/
theorem nodeDifferences_surjective (hX : HasSharpSeries X c)
    (hb : Function.Injective fun q : κ × Bool => if q.2 then (node q.1).2 else (node q.1).1)
    (hbp : ∀ k, (node k).1 ∉ range p ∧ (node k).2 ∉ range p)
    (hmany : ∀ x, c + 2 * Fintype.card κ ≤ ((range p ∩ connectedComponent x).ncard : ℤ)) :
    Function.Surjective (nodeDifferences node p) := by
  classical
  set b : κ × Bool → X := fun q => if q.2 then (node q.1).2 else (node q.1).1
  have hbp' : ∀ q, b q ∉ range p := fun q => by
    rcases q with ⟨k, _ | _⟩ <;> simp [b, hbp k]
  have hF : ∀ k, ∃ F : polarFunctions (κ := Empty) Empty.elim p,
      (∀ q ≠ (k, false), (F : X → ℂ) (b q) = 0) ∧ (F : X → ℂ) (b (k, false)) ≠ 0 := fun k => by
    obtain ⟨F, hF0, -, hFx⟩ := exists_sharp_polarFunction (p := p) hX
      (T := (Finset.univ.erase (k, false)).image b) (x := b (k, false))
      (fun t ht => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
        exact hbp' q)
      (fun h => by
        obtain ⟨q, hq, he⟩ := Finset.mem_image.1 h
        exact Finset.ne_of_mem_erase hq (hb he))
      (by
        have h1 := Finset.card_image_le (s := Finset.univ.erase (k, false)) (f := b)
        have h2 := Finset.card_erase_le (s := (Finset.univ : Finset (κ × Bool))) (a := (k, false))
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h2
        have h3 := hmany (b (k, false))
        omega)
    exact ⟨F, fun q hq => hF0 _ (Finset.mem_image_of_mem b
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)), hFx (hbp' _)⟩
  choose F hF0 hF1 using hF
  intro v
  refine ⟨∑ k, (v k / (F k : X → ℂ) (b (k, false))) • F k, funext fun l => ?_⟩
  have hdiff : ∀ k, nodeDifferences node p (F k) l =
      if k = l then (F k : X → ℂ) (b (k, false)) else 0 := fun k => by
    show (F k : X → ℂ) (b (l, false)) - (F k : X → ℂ) (b (l, true)) = _
    rw [hF0 k (l, true) (by simp), sub_zero]
    split_ifs with h
    · rw [h]
    · exact hF0 k (l, false) fun he => h (congrArg Prod.fst he).symm
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hdiff, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact div_mul_cancel₀ _ (hF1 l)

/-- **The dimension with many poles.** -/
theorem finrank_polarFunctions_eq_of_hasSharpSeries
    (hX : HasSharpSeries X c) (hp : Function.Injective p)
    (hb : Function.Injective fun q : κ × Bool => if q.2 then (node q.1).2 else (node q.1).1)
    (hbp : ∀ k, (node k).1 ∉ range p ∧ (node k).2 ∉ range p)
    (hmany : ∀ x, c + 2 * Fintype.card κ ≤ ((range p ∩ connectedComponent x).ncard : ℤ)) :
    finrank ℂ (polarFunctions node p) + finrank ℂ (holomorphicOneForms X) + Fintype.card κ =
      Fintype.card ι + Nat.card (ConnectedComponents X) :=
  finrank_polarFunctions_eq hp
    (formValues_injective hX hp fun x => le_trans (by omega) (hmany x))
    (nodeDifferences_surjective hX hb hbp hmany)

end StableMappingClass.Moduli
