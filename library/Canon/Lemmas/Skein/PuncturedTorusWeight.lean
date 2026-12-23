/-
A curve of the once-punctured torus against the simple diagrams of weight at most one.
-/
import Canon.Lemmas.Skein.TorusEvenSign
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Surface.PuncturedTorusParity
import Canon.Lemmas.Surface.TorusMeridianLoops

/-!
# The curve `Circle × {-1}` of the once-punctured torus and the diagrams of small weight

The once-punctured torus is cut into two ideal triangles by the arcs of the meridian, of the
longitude and of the diagonal, and the weight of a simple diagram is the sum of its geometric
intersection numbers with the three arcs.  The sign character of the skein algebra for the
coordinate of the first factor (`Skein.SkeinAlgebra.sqrtSignChar`, at a parameter with
`A + A⁻¹ = 1`) is `1` on the class of every simple diagram of weight at most `1`, for the
winding numbers of the curves of such a diagram around the first factor have an even sum, and
it is `-1` on the class of the curve `Circle × {-1}`, of weight `2`.  So the class of this curve
is not a combination of classes of simple diagrams of weight at most `1` when `2 ≠ 0`.  The
file contains lemmas only.

## Main results

* `Skein.PuncturedTorusWeight.sqrtSign_fst_eq_one_of_weight_le_one`: the vertical link over a
  simple diagram of weight at most `1` has sign `1` for the coordinate of the first factor.
* `Skein.PuncturedTorusWeight.sqrtSign_fst_neg_meridian`: the vertical link over the curve
  `Circle × {-1}` has sign `-1`.
* `Skein.PuncturedTorusWeight.curveClass_neg_meridian_notMem_span_of_weight_le_one`: the class
  of the curve `Circle × {-1}` is not in the span of the classes of the simple diagrams of
  weight at most `1`, when `A + A⁻¹ = 1` and `2 ≠ 0`.
* `Skein.PuncturedTorusWeight.skeinAlgebra_one_ne_zero`: the skein algebra of the
  once-punctured torus is not zero when `A + A⁻¹ = 1` over a non-zero ring.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace PuncturedTorusWeight

/-- The sign of a simple closed curve `γ` of a Hausdorff space for a map `ψ` to the unit circle
is `1` if `ψ ∘ γ` has an even degree, and `-1` otherwise. -/
theorem pieceSign_range_comp {X : Type*} [TopologicalSpace X] [T2Space X] (ψ : C(X, Circle))
    (γ : C(Circle, X)) (hγ : Injective γ) :
    (Even (Circle.degree (ψ.comp γ)) →
        pieceSign (fun x : X => ((ψ x : Circle) : ℂ)) (range γ) = 1) ∧
      (¬ Even (Circle.degree (ψ.comp γ)) →
        pieceSign (fun x : X => ((ψ x : Circle) : ℂ)) (range γ) = -1) := by
  have h := hasSqrtOn_range_iff_even_degree ψ γ hγ
  exact ⟨fun he => pieceSign_of_hasSqrtOn (h.2 he),
    fun he => pieceSign_of_not_hasSqrtOn fun hs => he (h.1 hs)⟩

/-- **Simple diagrams of weight at most one have sign `1`.**  A framed link of the thickened
once-punctured torus whose underlying set is the product of the segment of heights `[-1, 1]`
with a simple diagram whose geometric intersection numbers with the arcs of the meridian, of
the longitude and of the diagonal add up to at most `1` has sign `1` for the coordinate of the
first factor. -/
theorem sqrtSign_fst_eq_one_of_weight_le_one {α : Set Surface.puncturedTorus}
    (hα : Surface.IsMulticurve α)
    (hw : Surface.geometricIntersection α
          {x : Surface.puncturedTorus | (x : Circle × Circle).2 = 1} +
        Surface.geometricIntersection α
          {x : Surface.puncturedTorus | (x : Circle × Circle).1 = 1} +
        Surface.geometricIntersection α
          {x : Surface.puncturedTorus | (x : Circle × Circle).1 = (x : Circle × Circle).2} ≤ 1)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ))
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => (((p.1 : Circle × Circle).1 : Circle) : ℂ)) = 1 := by
  obtain ⟨n, c, hc, hdisj, rfl⟩ := hα
  choose γ₀ hγ₀ using fun i => (hc i).1
  let γ : Fin n → C(Circle, Surface.puncturedTorus) := fun i => ⟨γ₀ i, (hγ₀ i).1.continuous⟩
  have hr : ∀ i, range (γ i) = c i := fun i => (hγ₀ i).2
  have hinj : ∀ i, Injective (γ i) := fun i => (hγ₀ i).1.injective
  have hdisj' : Pairwise (onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    show Disjoint (range (γ i)) (range (γ j))
    rw [hr i, hr j]
    exact hdisj hij
  have hU : (⋃ i, range (γ i)) = ⋃ i, c i := iUnion_congr hr
  rw [← hU] at hw hL
  have hsum := Surface.even_sum_degree_puncturedTorus_of_weight_le_one hinj hdisj' hw
  show L.sqrtSign (fun p => ((Surface.puncturedTorusFst p.1 : Circle) : ℂ)) = 1
  rw [FramedLink.sqrtSign_eq_prod_range
    (fun x : Surface.puncturedTorus => ((Surface.puncturedTorusFst x : Circle) : ℂ)) hdisj' L hL,
    prod_sign_eq_one_of_even_sum Finset.univ
      (fun i => Circle.degree (Surface.puncturedTorusFst.comp (γ i))) _
      fun i _ => pieceSign_range_comp Surface.puncturedTorusFst (γ i) (hinj i), if_pos hsum]

/-- The straight line of slope `(1, 0)` covers the curve `Circle × {-1}` of the punctured
torus. -/
theorem pSet_slopeLoop_one_zero :
    Punctured.pSet ![Punctured.slopeLoop (1, 0)] =
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} := by
  have hval : ∀ s : ℝ, (Punctured.proj (Punctured.slopeLoop (1, 0) s) : Circle × Circle) =
      (Circle.exp (2 * Real.pi * s), -1) := fun s => by
    have h1 : (Punctured.slopeLoop (1, 0) s).1 = s := by simp [Punctured.slopeLoop]
    have h2 : (Punctured.slopeLoop (1, 0) s).2 = 1 / 2 := by simp [Punctured.slopeLoop]
    have hp : Punctured.pexp (Punctured.slopeLoop (1, 0) s) =
        (Circle.exp (2 * Real.pi * s), -1) := by
      show ((Circle.exp (2 * Real.pi * (Punctured.slopeLoop (1, 0) s).1),
        Circle.exp (2 * Real.pi * (Punctured.slopeLoop (1, 0) s).2)) : Circle × Circle) = _
      rw [h1, h2, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Surface.TorusMeridian.exp_pi]
    have hmem : Punctured.pexp (Punctured.slopeLoop (1, 0) s) ∈ Surface.puncturedTorus := by
      rw [hp]
      exact fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)
    unfold Punctured.proj
    rw [dif_pos hmem]
    exact hp
  ext x
  simp only [Punctured.pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨_, s, rfl⟩
    show (Punctured.proj (Punctured.slopeLoop (1, 0) s) : Circle × Circle).2 = -1
    rw [hval]
  · intro hx
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (x : Circle × Circle).1
    refine ⟨0, θ / (2 * Real.pi), Subtype.ext ?_⟩
    rw [hval]
    refine Prod.ext ?_ hx.symm
    show Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    exact hθ

/-- The product of the curve `Circle × {-1}` of the once-punctured torus with the segment of
heights `[-1, 1]` is a framed link of the thickened punctured torus. -/
theorem exists_framedLink_neg_meridian :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      (L : Set (Surface.puncturedTorus × ℝ)) =
        {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ×ˢ Icc (-1 : ℝ) 1 := by
  have h := Punctured.exists_framedLink_pSet
    (Punctured.isPMulti_single (Punctured.isPLoop_slopeLoop (u := (1, 0)) isCoprime_one_left))
  rwa [pSet_slopeLoop_one_zero] at h

/-- The curve `Circle × {-1}` of the once-punctured torus winds once around the first factor: a
framed link whose underlying set is the product of this curve with the segment of heights
`[-1, 1]` has sign `-1` for the coordinate of the first factor. -/
theorem sqrtSign_fst_neg_meridian
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ))
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) =
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => (((p.1 : Circle × Circle).1 : Circle) : ℂ)) = -1 := by
  have hmem : ∀ z : Circle, ((z, -1) : Circle × Circle) ∈ Surface.puncturedTorus := fun z h =>
    Circle.neg_ne_self 1 (congrArg Prod.snd h)
  let γ : Fin 1 → C(Circle, Surface.puncturedTorus) := fun _ =>
    ⟨fun z => ⟨(z, -1), hmem z⟩, Continuous.subtype_mk (by fun_prop) hmem⟩
  have hinj : Injective (γ 0) := fun z w h =>
    congrArg (fun x : Surface.puncturedTorus => (x : Circle × Circle).1) h
  have hrange : range (γ 0) = {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x : Circle × Circle).1, Subtype.ext (Prod.ext rfl (Eq.symm hx))⟩
  have hL' : (L : Set (Surface.puncturedTorus × ℝ)) =
      (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hL, ← hrange]
    show _ = (⋃ _ : Fin 1, range (γ 0)) ×ˢ Icc (-1 : ℝ) 1
    rw [iUnion_const]
  show L.sqrtSign (fun p => ((Surface.puncturedTorusFst p.1 : Circle) : ℂ)) = -1
  rw [FramedLink.sqrtSign_eq_prod_range
    (fun x : Surface.puncturedTorus => ((Surface.puncturedTorusFst x : Circle) : ℂ))
    (fun i j hij => absurd (Subsingleton.elim i j) hij) L hL', Fin.prod_univ_one]
  refine (pieceSign_range_comp Surface.puncturedTorusFst (γ 0) hinj).2 ?_
  have e : Surface.puncturedTorusFst.comp (γ 0) = ContinuousMap.id Circle := rfl
  rw [e, Circle.degree_id]
  decide

/-- **The curve `Circle × {-1}` against the diagrams of weight at most one.**  Let
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients.  The class of the curve `Circle × {-1}`
in the skein algebra of the once-punctured torus is not a linear combination of classes of
simple diagrams whose geometric intersection numbers with the arcs of the meridian, of the
longitude and of the diagonal add up to at most `1`: the sign character for the coordinate of
the first factor and the sign character for the constant function `1` agree on the class of
every such diagram, and they differ on the class of the curve. -/
theorem curveClass_neg_meridian_notMem_span_of_weight_le_one
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass o' R A {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ∉
      Submodule.span R (curveClass o' R A ''
        {α | Surface.IsMulticurve α ∧
          Surface.geometricIntersection α
              {x : Surface.puncturedTorus | (x : Circle × Circle).2 = 1} +
            Surface.geometricIntersection α
              {x : Surface.puncturedTorus | (x : Circle × Circle).1 = 1} +
            Surface.geometricIntersection α
              {x : Surface.puncturedTorus |
                (x : Circle × Circle).1 = (x : Circle × Circle).2} ≤ 1}) := by
  have hcont : Continuous fun x : Surface.puncturedTorus =>
      (((x : Circle × Circle).1 : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hne : ∀ x : Surface.puncturedTorus, (((x : Circle × Circle).1 : Circle) : ℂ) ≠ 0 :=
    fun x => Circle.coe_ne_zero _
  have hker : ∀ x ∈ Submodule.span R (curveClass o' R A ''
        {α | Surface.IsMulticurve α ∧
          Surface.geometricIntersection α
              {x : Surface.puncturedTorus | (x : Circle × Circle).2 = 1} +
            Surface.geometricIntersection α
              {x : Surface.puncturedTorus | (x : Circle × Circle).1 = 1} +
            Surface.geometricIntersection α
              {x : Surface.puncturedTorus |
                (x : Circle × Circle).1 = (x : Circle × Circle).2} ≤ 1}),
      SkeinAlgebra.sqrtSignChar o' R A
          (fun x : Surface.puncturedTorus => (((x : Circle × Circle).1 : Circle) : ℂ))
          hcont hne hA x =
        SkeinAlgebra.sqrtSignChar o' R A
          (fun _ : Surface.puncturedTorus => (1 : ℂ)) continuous_const
          (fun _ => one_ne_zero) hA x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, ⟨hα, hw⟩, rfl⟩
      rw [curveClass_of_boundaryless]
      rw [SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk, FramedLink.sqrtSign_one]
      congr 1
      by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ),
          IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
      · exact sqrtSign_fst_eq_one_of_weight_le_one hα hw _ (FramedLink.coe_ofSet h)
      · have e : FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (α ×ˢ Icc (-1 : ℝ) 1) =
            ∅ := by
          unfold FramedLink.ofSet
          rw [dif_neg h]
        rw [e, FramedLink.sqrtSign_empty]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, hx]
  intro hmem
  have h := hker _ hmem
  obtain ⟨L, hL⟩ := exists_framedLink_neg_meridian
  have hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧
        {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} ×ˢ Icc (-1 : ℝ) 1 =
          bandSet b := by
    rw [← hL]
    exact L.exists_bands
  rw [curveClass_of_boundaryless] at h
  rw [SkeinAlgebra.sqrtSignChar_mk, SkeinAlgebra.sqrtSignChar_mk, FramedLink.sqrtSign_one,
    sqrtSign_fst_neg_meridian _ (FramedLink.coe_ofSet hex)] at h
  apply h2
  push_cast at h
  linear_combination -h

/-- When `A + A⁻¹ = 1` over a ring which is not zero, the skein algebra of the once-punctured
torus is not zero: a sign character sends its unit to `1`. -/
theorem skeinAlgebra_one_ne_zero
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    {R : Type*} [CommRing R] [Nontrivial R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    (1 : SkeinAlgebra o' R A) ≠ 0 := by
  intro h
  have h1 := map_one (SkeinAlgebra.sqrtSignChar o' R A
    (fun _ : Surface.puncturedTorus => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end PuncturedTorusWeight

end Skein
