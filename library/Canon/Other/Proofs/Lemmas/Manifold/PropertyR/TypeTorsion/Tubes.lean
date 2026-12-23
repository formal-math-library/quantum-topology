import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tubes about the arcs of a knot in a simply connected side

Let the tube of a knot meet an open simply connected set so that the core meets it in finitely
many open arcs, with the open unit discs over them inside. The set less the knot is a space of the
kind in `Canon.not_allTypes_of_faces`, the meridians being small circles about the arcs.

## Main results

* `Canon.not_allTypes_of_knot_arcs`
-/

noncomputable section

open Topology Filter Set Metric

namespace Canon

/-- An affine map after a homeomorphism of the line onto the interval `(-1, 1)`, with image
`(a, b)`. -/
private def intervalMap (a b : ℝ) (s : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * (Homeomorph.unitBall (E := ℝ) s : ℝ)

private theorem intervalMap_isOpenEmbedding {a b : ℝ} (h : a < b) :
    IsOpenEmbedding (intervalMap a b) :=
  ((Homeomorph.addLeft ((a + b) / 2)).isOpenEmbedding.comp
    (Homeomorph.mulLeft₀ _ (by linarith : (b - a) / 2 ≠ 0)).isOpenEmbedding).comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp (Homeomorph.unitBall (E := ℝ)).isOpenEmbedding)

private theorem range_intervalMap {a b : ℝ} (h : a < b) : range (intervalMap a b) = Ioo a b := by
  refine Subset.antisymm (range_subset_iff.2 fun s => ?_) fun x hx => ?_
  · have hs := mem_ball_zero_iff.1 (Homeomorph.unitBall (E := ℝ) s).2
    rw [Real.norm_eq_abs, abs_lt] at hs
    constructor <;> simp only [intervalMap] <;> nlinarith
  · have hu : (2 * x - (a + b)) / (b - a) ∈ ball (0 : ℝ) 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.2 h),
        div_lt_one (sub_pos.2 h), abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨Homeomorph.unitBall.symm ⟨_, hu⟩, ?_⟩
    simp only [intervalMap, Homeomorph.apply_symm_apply]
    field_simp [(sub_pos.2 h).ne']
    ring

/-- The open unit disc as the image of the plane. -/
private def discMap (w : ℂ) : ℂ := (Homeomorph.unitBall (E := ℂ) w : ℂ)

private theorem discMap_isOpenEmbedding : IsOpenEmbedding discMap :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp (Homeomorph.unitBall (E := ℂ)).isOpenEmbedding

private theorem discMap_zero : discMap 0 = 0 := Homeomorph.coe_unitBall_apply_zero

private theorem norm_discMap_lt (w : ℂ) : ‖discMap w‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall w).2

private theorem discMap_circle (u : Circle) : discMap u = ((Real.sqrt 2)⁻¹ : ℝ) * (u : ℂ) := by
  show (OpenPartialHomeomorph.univUnitBall (u : ℂ)) = _
  rw [OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe, Complex.real_smul]
  norm_num

open Classical in
/-- Surfaces in a simply connected open set less the core of a tube, which is a finite union of
arcs there, each surface crossed at least twice in all by the meridians of the arcs, do not
represent all types. -/
theorem not_allTypes_of_knot_arcs {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] {T J : Type*} [Fintype T] [Fintype J] {f : Circle × ℂ → M}
    (hf : IsOpenEmbedding f) {X : Set M} (hX : IsOpen X) (hXs : IsSimplyConnected X)
    (a b : J → ℝ) (hab : ∀ i, a i < b i) (hlen : ∀ i, b i ≤ a i + 2 * Real.pi)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 → f (Circle.exp s, w) ∈ X)
    (hcore : ∀ u : Circle, f (u, 0) ∈ X → ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    {U : T → Set ↥(X \ range fun u : Circle => f (u, 0))}
    {d : T → ↥(X \ range fun u : Circle => f (u, 0)) → ℝ} (hU : ∀ t, IsOpen (U t))
    (hd : ∀ t, ContinuousOn (d t) (U t)) (hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}))
    (hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t')
    (hS : ∀ t, IsPreconnected (U t ∩ d t ⁻¹' {0}))
    (z : J → ℝ) (hz : ∀ i, z i ∈ Ioo (a i) (b i)) (ρ : J → ℝ) (hρ : ∀ i, ρ i ∈ Ioo 0 1)
    (γ : J → C(ℝ, ↥(X \ range fun u : Circle => f (u, 0))))
    (hγ : ∀ i θ, (γ i θ : M) = f (Circle.exp (z i), (ρ i : ℂ) * Circle.exp θ))
    {r : T → J → ℤ}
    (hmer : ∀ i, (LocalGauges.crossingGauges hU hd hcl hsep).monodromy (γ i) =
      Multiplicative.ofAdd fun t => r t i)
    (hnorm : ∀ t, 2 ≤ ∑ i, |r t i|) :
    ¬ ∀ τ : J → ℤˣ, ∃ t, (∀ i, 0 ≤ (τ i : ℤ) * r t i) ∨ ∀ i, (τ i : ℤ) * r t i ≤ 0 := by
  set K : Set M := range fun u : Circle => f (u, 0)
  have hK : IsClosed K := (isCompact_range (hf.continuous.comp (by fun_prop))).isClosed
  have : SimplyConnectedSpace X := hXs.simplyConnectedSpace
  have : LocallyPathConnectedSpace X := hX.locallyPathConnectedSpace
  have hj : IsOpenEmbedding (inclusion (sdiff_subset (s := X) (t := K))) :=
    IsOpenEmbedding.of_comp _ hX.isOpenEmbedding_subtypeVal
      (hX.sdiff hK).isOpenEmbedding_subtypeVal
  have hm : ∀ i s, intervalMap (a i) (b i) s ∈ Ioo (a i) (b i) := fun i s =>
    range_intervalMap (hab i) ▸ mem_range_self s
  -- the tube about an arc
  let g : J → ℂ × ℝ → M := fun i p => f (Circle.exp (intervalMap (a i) (b i) p.2), discMap p.1)
  have hgX : ∀ i p, g i p ∈ X := fun i p => hin i _ (hm i _) _ (norm_discMap_lt _)
  let σ : J → ℂ × ℝ → X := fun i p => ⟨g i p, hgX i p⟩
  have hexp : ∀ i, IsOpenEmbedding fun s => Circle.exp (intervalMap (a i) (b i) s) := fun i =>
    .of_continuous_injective_isOpenMap
      (Circle.exp.continuous.comp (intervalMap_isOpenEmbedding (hab i)).continuous)
      (fun s t h => (intervalMap_isOpenEmbedding (hab i)).injective (by
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
        have h₁ := hm i s
        have h₂ := hm i t
        have : (n : ℝ) = 0 := by
          have hlt : |(n : ℝ)| < 1 := by
            rw [abs_lt]
            constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, hlen i, Real.pi_pos]
          exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        simpa [this] using hn))
      (Circle.isCoveringMap_exp.isOpenMap.comp (intervalMap_isOpenEmbedding (hab i)).isOpenMap)
  have hσ : ∀ i, IsOpenEmbedding (σ i) := fun i => by
    have h₁ : IsOpenEmbedding
        (Prod.map (fun s => Circle.exp (intervalMap (a i) (b i) s)) discMap ∘ Prod.swap) :=
      ((hexp i).prodMap discMap_isOpenEmbedding).comp (Homeomorph.prodComm ℂ ℝ).isOpenEmbedding
    have h₂ : IsOpenEmbedding (g i) := hf.comp h₁
    exact IsOpenEmbedding.of_comp (g := Subtype.val) (σ i) hX.isOpenEmbedding_subtypeVal h₂
  have hoff : ∀ i (p : {p : ℂ × ℝ // p.1 ≠ 0}), g i p.1 ∈ X \ K := fun i p =>
    ⟨hgX i _, fun ⟨u, hu⟩ => p.2 (discMap_isOpenEmbedding.injective
      (((congrArg Prod.snd (hf.injective hu)).symm).trans discMap_zero.symm))⟩
  let e : J → C({p : ℂ × ℝ // p.1 ≠ 0}, ↥(X \ K)) := fun i =>
    ⟨fun p => ⟨g i p.1, hoff i p⟩,
      ((continuous_subtype_val.comp (hσ i).continuous).comp continuous_subtype_val).subtype_mk _⟩
  let γ' : J → C(ℝ, ↥(X \ K)) := fun i =>
    ⟨fun θ => e i ⟨((Circle.exp θ : ℂ), 0), Circle.coe_ne_zero _⟩, by fun_prop⟩
  refine not_allTypes_of_faces hU hd hcl hsep hS hj hσ (fun i k hik => ?_) ?_ ?_ e
    (fun i p => rfl) γ' (fun i θ => rfl) (fun i => ?_) hnorm
  · exact disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hdisj hik)
      (mem_image_of_mem _ (hm i p.2)) ⟨_, hm k q.2, congrArg Prod.fst
        (hf.injective (congrArg Subtype.val (hq.trans hp.symm)))⟩
  · rintro ⟨x, hx⟩
    by_cases hxK : x ∈ K
    · obtain ⟨u, rfl⟩ := hxK
      obtain ⟨i, s, hs, rfl⟩ := hcore u hx
      obtain ⟨t, rfl⟩ : s ∈ range (intervalMap (a i) (b i)) := by rwa [range_intervalMap (hab i)]
      exact .inr ⟨i, t, Subtype.ext (by simp [σ, g, discMap_zero])⟩
    · exact .inl ⟨⟨x, hx, hxK⟩, rfl⟩
  · rintro i s ⟨y, hy⟩
    have h' : (y : M) = g i (0, s) := congrArg Subtype.val hy
    exact y.2.2 ⟨Circle.exp (intervalMap (a i) (b i) s), by simp [h', g, discMap_zero]⟩
  · -- the meridian slides along the arc and shrinks
    rw [← hmer i]
    let p : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hp : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
    let pos : ℝ → ℝ := fun t => (1 - p t) * intervalMap (a i) (b i) 0 + p t * z i
    let rad : ℝ → ℝ := fun t => (1 - p t) * (Real.sqrt 2)⁻¹ + p t * ρ i
    have hpos : ∀ t, pos t ∈ Ioo (a i) (b i) := fun t =>
      (convex_Ioo (a i) (b i)) (hm i 0) (hz i) (sub_nonneg.2 (hp t).2) (hp t).1 (sub_add_cancel _ _)
    have hs2 : (Real.sqrt 2)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))⟩
    have hrad : ∀ t, rad t ∈ Ioo (0 : ℝ) 1 := fun t =>
      (convex_Ioo (0 : ℝ) 1) hs2 (hρ i) (sub_nonneg.2 (hp t).2) (hp t).1 (sub_add_cancel _ _)
    have hmem : ∀ y : ℝ × ℝ, f (Circle.exp (pos y.2), (rad y.2 : ℂ) * Circle.exp y.1) ∈ X \ K :=
      fun y => ⟨hin i _ (hpos _) _ (by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hrad y.2).1]
          exact (hrad y.2).2),
        fun ⟨u, hu⟩ => mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad y.2).1.ne')
          (Circle.coe_ne_zero _) (congrArg Prod.snd (hf.injective hu)).symm⟩
    have hc : Continuous fun y : ℝ × ℝ =>
        f (Circle.exp (pos y.2), (rad y.2 : ℂ) * Circle.exp y.1) :=
      hf.continuous.comp (by fun_prop)
    refine LocalGauges.monodromy_congr_homotopy ⟨_, hc.subtype_mk hmem⟩
      (fun t u => Subtype.ext (by simp [Circle.exp_add, -Circle.coe_exp])) (a := 0) (b := 1)
      (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
    · simp [γ', e, g, pos, rad, p, discMap_circle, -Circle.coe_exp]
    · simp [hγ, pos, rad, p, -Circle.coe_exp]

end Canon
