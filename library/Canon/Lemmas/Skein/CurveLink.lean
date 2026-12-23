/-
Framed links standing vertically over links of a surface, and their classes in the skein algebra.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.StackDisjoint
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Vertical links over the curves of a surface

A link `K` of a surface `F` (finitely many disjoint smooth simple closed curves, `Knot.Link`)
lying in the interior of `F` gives framed links of the thickened surface `F × ℝ`: the sets
`K.carrier ×ˢ Icc a b`, for `a < b`, whose bands stand vertically over the curves.

## Main results

* `Skein.exists_framedLink_carrier_prod_Icc`: the set `K.carrier ×ˢ Icc a b` is a framed link.
* `Skein.FramedLink.bandIsotopic_of_carrier_prod_Icc`: up to isotopy it does not depend on the
  interval of heights.
* `Skein.FramedLink.bandIsotopic_of_link_family`: a smooth isotopy of links of the surface gives
  an isotopy of the vertical links.
* `Skein.SkeinAlgebra.mk_mul_mk_of_above`: in the skein algebra, the product of the classes of
  two framed links, the first above the second wherever both lie over the same point of the
  surface, is the class of their union; `Skein.SkeinAlgebra.commute_mk_of_disjoint`: the classes
  of framed links over disjoint parts of the surface commute.
* `Skein.FramedLink.ofSet_singleton_prod_Icc`: the set over a single point is not a framed link.
* `Skein.thickChart`, `Skein.SkeinModule.mk_ofSet_circle_chart`: the vertical framed link over a
  curve bounding a coordinate disc of the surface has the class `-(A² + A⁻²) [∅]`.
* `Skein.SkeinModule.mk_ofSet_carrier_prod_Icc`, `Skein.SkeinModule.mk_ofSet_eq_of_link_family`,
  `Skein.SkeinModule.mk_ofSet_core_prod_Icc`, `Skein.SkeinAlgebra.mk_ofSet_union_prod`: the same
  facts for the classes of the framed links `FramedLink.ofSet (C ×ˢ Icc c d)`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### The components of a link, with period one -/

/-- The `i`-th component of a link, run through with period `1` instead of `2π`. -/
def unitCurve (K : Knot.Link I F n) (i : Fin n) (t : ℝ) : F :=
  K i (2 * Real.pi * t)

/-- The components of a link with period `1` are smooth curves. -/
theorem contMDiff_unitCurve (K : Knot.Link I F n) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (unitCurve K i) :=
  (K.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff

/-- The components of a link with period `1` have period `1`. -/
theorem periodic_unitCurve (K : Knot.Link I F n) (i : Fin n) :
    Function.Periodic (unitCurve K i) 1 := by
  intro t
  simp only [unitCurve]
  rw [mul_add, mul_one]
  exact K.periodic i _

/-- The differential of a component of a link with period `1` vanishes nowhere. -/
theorem mfderiv_unitCurve_ne_zero (K : Knot.Link I F n) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (unitCurve K i) t ≠ 0 := by
  have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine Knot.Link.mfderiv_comp_reparam_ne_zero (K.contMDiff i)
    (contDiff_const.mul contDiff_id) ?_ (K.mfderiv_ne_zero i _)
  have hd' : deriv (fun s : ℝ => 2 * Real.pi * id s) t = 2 * Real.pi := hd.deriv
  rw [hd']
  exact (mul_pos two_pos Real.pi_pos).ne'

/-- Two parameters of the components of a link with period `1` have the same image only on the
same component and up to an integer. -/
theorem unitCurve_eq_imp (K : Knot.Link I F n) {i j : Fin n} {t t' : ℝ}
    (h : unitCurve K i t = unitCurve K j t') : i = j ∧ ∃ k : ℤ, t' = t + k := by
  obtain ⟨hij, k, hk⟩ := K.injective h
  refine ⟨hij, -k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have h1 : 2 * Real.pi * (t - t' - k) = 0 := by linarith
  have h2 : t - t' - k = 0 := (mul_eq_zero.1 h1).resolve_left hpi
  push_cast
  linarith

/-- A component of a link with period `1` has the same image as the component. -/
theorem range_unitCurve (K : Knot.Link I F n) (i : Fin n) :
    range (unitCurve K i) = range (K i) := by
  have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / (2 * Real.pi), ?_⟩
    simp only [unitCurve]
    rw [mul_div_cancel₀ _ hpi]

/-- The components of a link with period `1` sweep out the image of the link. -/
theorem iUnion_range_unitCurve (K : Knot.Link I F n) :
    ⋃ i, range (unitCurve K i) = K.carrier := by
  simp only [Knot.Link.carrier, range_unitCurve]

/-! ### Vertical links -/

/-- For a link `K` of the surface `F` lying in the interior of `F`, the set
`K.carrier ×ˢ Icc a b` of the thickened surface is swept out by a family of bands. -/
theorem exists_isBandFamily_carrier_prod_Icc (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) {a b : ℝ} (hab : a < b) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      K.carrier ×ˢ Icc a b = bandSet β := by
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (γ := unitCurve K)
    (a := fun _ => a) (b := fun _ => b) (fun _ => hab) (contMDiff_unitCurve K)
    (periodic_unitCurve K) (mfderiv_unitCurve_ne_zero K)
    (fun i t t' h => (unitCurve_eq_imp K h).2)
    (fun i j hij ⟨t, t', h⟩ => (hij (unitCurve_eq_imp K h).1).elim) (fun i t => hint i _)
  refine ⟨k, β, hβ, ?_⟩
  rw [← hset, ← iUnion_range_unitCurve, iUnion_prod_const]

/-- For a link `K` of the surface `F` lying in the interior of `F`, the set
`K.carrier ×ˢ Icc a b` is a framed link of the thickened surface. -/
theorem exists_framedLink_carrier_prod_Icc [T2Space F] [IsManifold I ∞ F] (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) {a b : ℝ} (hab : a < b) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = K.carrier ×ˢ Icc a b :=
  ⟨⟨_, exists_isBandFamily_carrier_prod_Icc K hint hab⟩, rfl⟩

/-- Two vertical framed links over the same link of the surface, with any two intervals of
heights, are joined by an isotopy of bands. -/
theorem FramedLink.bandIsotopic_of_carrier_prod_Icc
    {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (hL : (L : Set (F × ℝ)) = K.carrier ×ˢ Icc a b)
    (hL' : (L' : Set (F × ℝ)) = K.carrier ×ˢ Icc a' b') : L.BandIsotopic L' := by
  refine FramedLink.bandIsotopic_of_iUnion_prod_Icc (γ := unitCurve K)
    (a := fun _ => a) (b := fun _ => b) (a' := fun _ => a') (b' := fun _ => b')
    (fun _ => hab) (fun _ => hab') (contMDiff_unitCurve K)
    (periodic_unitCurve K) (mfderiv_unitCurve_ne_zero K)
    (fun i t t' h => (unitCurve_eq_imp K h).2)
    (fun i j hij ⟨t, t', h⟩ => (hij (unitCurve_eq_imp K h).1).elim) (fun i t => hint i _) ?_ ?_
  · rw [hL, ← iUnion_range_unitCurve, iUnion_prod_const]
  · rw [hL', ← iUnion_range_unitCurve, iUnion_prod_const]

/-- A smooth family `Φ u` of links of the surface `F`, lying in the interior of `F` for
`u ∈ [0, 1]`, gives an isotopy of bands between the vertical framed links over `Φ 0` and over
`Φ 1`. -/
theorem FramedLink.bandIsotopic_of_link_family {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {Φ : ℝ → Knot.Link I F n}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (Φ u i t)) {a b : ℝ} (hab : a < b)
    (hL : (L : Set (F × ℝ)) = (Φ 0).carrier ×ˢ Icc a b)
    (hL' : (L' : Set (F × ℝ)) = (Φ 1).carrier ×ˢ Icc a b) : L.BandIsotopic L' := by
  refine FramedLink.bandIsotopic_of_curve_family (γ := fun u => unitCurve (Φ u)) hab
    (fun i => ?_) (fun u => periodic_unitCurve (Φ u))
    (fun u _ => mfderiv_unitCurve_ne_zero (Φ u))
    (fun u _ i j t t' h => unitCurve_eq_imp (Φ u) h) (fun u hu i t => hint u hu i _) ?_ ?_
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2 := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hΦ i
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × ℝ => (q.1, 2 * Real.pi * q.2) :=
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
    exact h1.comp h2
  · rw [hL, ← iUnion_range_unitCurve]
  · rw [hL', ← iUnion_range_unitCurve]

/-! ### A point is not a curve -/

/-- A map of the plane into `F × ℝ` whose first component is constant near a point does not have
an injective differential at that point. -/
theorem not_injective_mfderiv_of_fst_eventuallyEq_const {b : ℝ × ℝ → F × ℝ} {p : ℝ × ℝ} {x : F}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b p)
    (h : ∀ᶠ q in nhds p, (b q).1 = x) :
    ¬ Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b p) := by
  intro hinj
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => (b q).1) p = 0 := by
    have heq : (fun q => (b q).1) =ᶠ[nhds p] fun _ => x := h
    rw [heq.mfderiv_eq]
    exact mfderiv_const
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ b) p =
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst (b p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b p) :=
    mfderiv_comp p mdifferentiableAt_fst hb
  have h3 : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b p v).1 = (0 : E) := by
    intro v
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ b) p v = (0 : E) := by
      have h5 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ b) p = 0 := h1
      rw [h5]
      rfl
    rw [h2, mfderiv_fst] at h4
    exact h4
  set D : ℝ × ℝ →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b p with hD
  replace h3 : ∀ v : ℝ × ℝ, (D v).1 = 0 := h3
  have hz : D ((D (0, 1)).2, -(D (1, 0)).2) = 0 := by
    have hv : (((D (0, 1)).2, -(D (1, 0)).2) : ℝ × ℝ) =
        (D (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) + (-(D (1, 0)).2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    refine Prod.ext ?_ ?_
    · show ((D (0, 1)).2 • D (1, 0) + (-(D (1, 0)).2) • D (0, 1)).1 = 0
      rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h3, h3, smul_zero, smul_zero, add_zero]
    · show ((D (0, 1)).2 • D (1, 0) + (-(D (1, 0)).2) • D (0, 1)).2 = 0
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      ring
  have h0 : (((D (0, 1)).2, -(D (1, 0)).2) : ℝ × ℝ) = 0 := hinj (hz.trans (map_zero D).symm)
  have ha : (D (1, 0)).2 = 0 := by
    have h5 : -(D (1, 0)).2 = 0 := congrArg Prod.snd h0
    exact neg_eq_zero.1 h5
  have h10 : D (1, 0) = 0 := Prod.ext (h3 _) ha
  have h6 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (h10.trans (map_zero D).symm)
  exact one_ne_zero (congrArg Prod.fst h6)

/-- A family of bands of `F × ℝ` that sweeps out a set lying over a single point of `F` is
empty. -/
theorem eq_zero_of_isBandFamily_of_singleton_prod {x : F} {T : Set ℝ} {k : ℕ}
    {b : Fin k → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (h : ({x} : Set F) ×ˢ T = bandSet b) : k = 0 := by
  by_contra hk
  have i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  refine not_injective_mfderiv_of_fst_eventuallyEq_const (x := x)
    ((hb.1 i).mdifferentiableAt (by simp)) ?_ (hb.2.2.1 i 0 0 (by simp))
  have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  filter_upwards [hopen.mem_nhds (show |((0 : ℝ), (0 : ℝ)).2| < 1 by simp)] with q hq
  have hmem : b i q ∈ ({x} : Set F) ×ˢ T := by
    rw [h]
    exact ⟨i, q.1, q.2, le_of_lt hq, rfl⟩
  exact hmem.1

/-- The set of the points of `F × ℝ` over a single point of `F` with heights in a given interval
is not a framed link: the framed link with this underlying set is the empty one. -/
theorem FramedLink.ofSet_singleton_prod_Icc [T2Space F] [IsManifold I ∞ F] (x : F) (a b : ℝ) :
    FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (({x} : Set F) ×ˢ Icc a b) = ∅ := by
  by_cases hS : ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      ({x} : Set F) ×ˢ Icc a b = bandSet β
  · obtain ⟨k, β, hβ, hset⟩ := hS
    have hk := eq_zero_of_isBandFamily_of_singleton_prod hβ hset
    subst hk
    have hempty : ({x} : Set F) ×ˢ Icc a b = ∅ := by
      rw [hset]
      ext y
      simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      exact i.elim0
    rw [hempty]
    exact FramedLink.ofSet_empty
  · unfold FramedLink.ofSet
    rw [dif_neg hS]

/-! ### The coordinate ball over a coordinate square of the surface -/

/-- The projection of `ℝ³` onto the plane of the first two coordinates. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLpLin 2 2 (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ))

/-- The projection of `ℝ³` onto the plane sends `(x, y, z)` to `(x, y)`. -/
theorem planePart_apply (p : EuclideanSpace ℝ (Fin 3)) : planePart p = !₂[p 0, p 1] := by
  ext k
  fin_cases k <;>
    simp [planePart, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The coordinate ball of the thickened surface `F × ℝ` given by a coordinate square `ψ` of the
surface: the point `(x, y, z)` goes to `(ψ (x, y), 2 z)`. -/
def thickChart (ψ : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (ψ (planePart p), 2 * p 2)

/-- The coordinate ball of the thickened surface given by a smooth map of the plane is smooth. -/
theorem contMDiff_thickChart {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) :
    ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ (thickChart ψ) := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2 := contDiff_const.mul h1
  exact (hψ.comp planePart.contDiff.contMDiff).prodMk h2.contMDiff

omit [TopologicalSpace F] in
/-- The coordinate ball of the thickened surface given by a coordinate square that is injective on
the square `[-3, 3]²` is injective on the standard cube. -/
theorem injOn_thickChart {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hinj : InjOn ψ {x | ∀ k, |x k| ≤ 3}) : InjOn (thickChart ψ) standardBall := by
  intro p hp q hq hpq
  have h1 : ψ (planePart p) = ψ (planePart q) := congrArg Prod.fst hpq
  have h2 : 2 * p 2 = 2 * q 2 := congrArg Prod.snd hpq
  have hmem : ∀ x ∈ standardBall, planePart x ∈ {x : EuclideanSpace ℝ (Fin 2) | ∀ k, |x k| ≤ 3} := by
    intro x hx k
    rw [planePart_apply]
    fin_cases k
    · simpa using hx 0
    · simpa using hx 1
  have h3 := hinj (hmem p hp) (hmem q hq) h1
  rw [planePart_apply, planePart_apply] at h3
  have h30 : p 0 = q 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
  have h31 : p 1 = q 1 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
  ext k
  fin_cases k
  · exact h30
  · exact h31
  · show p 2 = q 2
    linarith

/-- A linear bijection `D` of the plane onto a vector space `E` gives the linear bijection
`(x, y, z) ↦ (D (x, y), 2 z)` of `ℝ³` onto `E × ℝ`. -/
theorem bijective_comp_planePart_prod {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hD : Function.Bijective D) :
    Function.Bijective ((D.comp planePart).prod
      ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) := by
  constructor
  · intro v w hvw
    have h1 : D (planePart v) = D (planePart w) := congrArg Prod.fst hvw
    have h2 : (2 : ℝ) * v 2 = 2 * w 2 := congrArg Prod.snd hvw
    have h3 : planePart v = planePart w := hD.1 h1
    rw [planePart_apply, planePart_apply] at h3
    have h30 : v 0 = w 0 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h3
    have h31 : v 1 = w 1 := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h3
    ext k
    fin_cases k
    · exact h30
    · exact h31
    · show v 2 = w 2
      linarith
  · rintro ⟨a, s⟩
    obtain ⟨u, hu⟩ := hD.2 a
    refine ⟨!₂[u 0, u 1, s / 2], ?_⟩
    have h1 : planePart !₂[u 0, u 1, s / 2] = u := by
      rw [planePart_apply]
      ext k
      fin_cases k <;> simp
    refine Prod.ext ?_ ?_
    · show D (planePart !₂[u 0, u 1, s / 2]) = a
      rw [h1, hu]
    · show (2 : ℝ) * (!₂[u 0, u 1, s / 2] : EuclideanSpace ℝ (Fin 3)) 2 = s
      simp
      ring

/-- The differential of the coordinate ball of the thickened surface given by a coordinate square
with invertible differential is invertible. -/
theorem bijective_mfderiv_thickChart {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) (thickChart ψ) x) := by
  have hd1 : HasMFDerivAt (𝓡 3) I (fun p => ψ (planePart p)) x
      ((mfderiv (𝓡 2) I ψ (planePart x)).comp (planePart : _ →L[ℝ] _)) :=
    HasMFDerivAt.comp x (hψ.mdifferentiableAt (by simp)).hasMFDerivAt
      planePart.hasFDerivAt.hasMFDerivAt
  have hd2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2) x
      ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) := by
    have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 2)
        ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    exact h.hasMFDerivAt
  have hd : mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) (thickChart ψ) x =
      ((mfderiv (𝓡 2) I ψ (planePart x)).comp (planePart : _ →L[ℝ] _)).prod
        ((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) :=
    (hd1.prodMk hd2).mfderiv
  rw [hd]
  exact bijective_comp_planePart_prod (E := E) (D := mfderiv (𝓡 2) I ψ (planePart x))
    (hbij (planePart x))

/-- A point of the plane lies on the circle of radius `3/2` about the origin exactly when the sum
of the squares of its coordinates is `9/4`. -/
theorem mem_sphere_three_halves_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ↔ x 0 * x 0 + x 1 * x 1 = 9 / 4 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  constructor
  · intro h
    have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
    rw [h] at h2
    nlinarith
  · intro h
    have h2 : x 0 ^ 2 + x 1 ^ 2 = (3 / 2) ^ 2 := by nlinarith
    rw [h2]
    exact Real.sqrt_sq (by norm_num)

omit [TopologicalSpace F] in
/-- The vertical cylinder `Skein.tiltedBand (π / 2)`, carried into the thickened surface by the
coordinate ball of a coordinate square `ψ`, sweeps out the product of the image under `ψ` of the
circle of radius `3/2` with the interval `[-1, 1]` of heights. -/
theorem bandSet_thickChart_tiltedBand (ψ : EuclideanSpace ℝ (Fin 2) → F) :
    bandSet (fun _ : Fin 1 => fun p => thickChart ψ (tiltedBand (Real.pi / 2) p)) =
      (ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) ×ˢ Icc (-1 : ℝ) 1 := by
  have hpt : ∀ s t : ℝ, thickChart ψ (tiltedBand (Real.pi / 2) (s, t)) =
      (ψ !₂[3 / 2 * Real.cos (2 * Real.pi * s), 3 / 2 * Real.sin (2 * Real.pi * s)], t) := by
    intro s t
    rw [tiltedBand_pi_div_two, thickChart, planePart_apply]
    refine Prod.ext ?_ ?_
    · simp
    · simp
      ring
  ext q
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    beta_reduce
    rw [hpt]
    refine ⟨⟨_, ?_, rfl⟩, abs_le.1 ht⟩
    rw [mem_sphere_three_halves_iff]
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · rintro ⟨⟨x, hx, hxq⟩, ht⟩
    rw [mem_sphere_three_halves_iff] at hx
    set z : ℂ := ⟨x 0, x 1⟩ with hz
    have hn : ‖z‖ ^ 2 = 9 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      exact hx
    have hn1 : ‖z‖ = 3 / 2 := by
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    have hpi := Real.pi_pos
    have harg : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
      field_simp
    refine ⟨0, Complex.arg z / (2 * Real.pi), q.2, abs_le.2 ht, ?_⟩
    show thickChart ψ (tiltedBand (Real.pi / 2) (Complex.arg z / (2 * Real.pi), q.2)) = q
    rw [hpt, harg]
    refine Prod.ext ?_ rfl
    show ψ _ = q.1
    rw [← hxq]
    congr 1
    ext k
    fin_cases k
    · show 3 / 2 * Real.cos (Complex.arg z) = x 0
      rw [Complex.cos_arg hz0, hn1]
      show 3 / 2 * (x 0 / (3 / 2)) = x 0
      field_simp
    · show 3 / 2 * Real.sin (Complex.arg z) = x 1
      rw [Complex.sin_arg, hn1]
      show 3 / 2 * (x 1 / (3 / 2)) = x 1
      field_simp

/-! ### Classes in the skein algebra -/

section Algebra

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinAlgebra

/-- In the skein algebra of a surface, the product of the classes of two framed links `L₁`, `L₂`
of the thickened surface, with `L₁` above `L₂` wherever both lie over the same point of the
surface, is the class of their union. -/
theorem mk_mul_mk_of_above [T2Space F] {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2)
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    SkeinModule.mk (thickenedOrientation o) R A L₁ *
        SkeinModule.mk (thickenedOrientation o) R A L₂ =
      SkeinModule.mk (thickenedOrientation o) R A U := by
  rw [mk_mul_mk]
  exact SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.bandIsotopic_stack_union_of_above hd (FramedLink.coe_stack L₁ L₂) hU).isotopic

/-- In the skein algebra of a surface, the product of the classes of two framed links lying over
disjoint parts of the surface is the class of their union. -/
theorem mk_mul_mk_of_disjoint [T2Space F] {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ))))
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    SkeinModule.mk (thickenedOrientation o) R A L₁ *
        SkeinModule.mk (thickenedOrientation o) R A L₂ =
      SkeinModule.mk (thickenedOrientation o) R A U :=
  mk_mul_mk_of_above o R A
    (fun p hp q hq h => (Set.disjoint_left.1 hd ⟨p, hp, rfl⟩ ⟨q, hq, h.symm⟩).elim) hU

/-- In the skein algebra of a surface, the classes of two framed links lying over disjoint parts
of the surface commute. -/
theorem commute_mk_of_disjoint [T2Space F] {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    Commute (SkeinModule.mk (thickenedOrientation o) R A L₁)
      (SkeinModule.mk (thickenedOrientation o) R A L₂) := by
  have hdisj := LinkClass.disjoint_of_disjoint_fst hd
  have h1 := mk_mul_mk_of_disjoint o R A hd (FramedLink.coe_union hdisj)
  have h2 := mk_mul_mk_of_disjoint o R A hd.symm (U := L₁.union L₂)
    (by rw [FramedLink.coe_union hdisj, Set.union_comm])
  exact h1.trans h2.symm

/-- In the skein algebra of a surface, the classes of the framed links with underlying sets
`C₁ ×ˢ T₁` and `C₂ ×ˢ T₂` (the empty link, if such a set is not a framed link) commute when `C₁`
and `C₂` are disjoint subsets of the surface. -/
theorem commute_mk_ofSet_prod [T2Space F] {C₁ C₂ : Set F} (T₁ T₂ : Set ℝ) (hd : Disjoint C₁ C₂) :
    Commute
      (SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₁ ×ˢ T₁)))
      (SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₂ ×ˢ T₂))) := by
  refine commute_mk_of_disjoint o R A (hd.mono ?_ ?_)
  · exact (image_mono (FramedLink.coe_ofSet_subset _)).trans (fst_image_prod_subset _ _)
  · exact (image_mono (FramedLink.coe_ofSet_subset _)).trans (fst_image_prod_subset _ _)

/-- In the skein algebra of a surface, let `C₁` and `C₂` be disjoint subsets of the surface such
that `C₁ ×ˢ T` and `C₂ ×ˢ T` are framed links of the thickened surface.  Then the class of the
framed link `(C₁ ∪ C₂) ×ˢ T` is the product of the classes of `C₁ ×ˢ T` and `C₂ ×ˢ T`. -/
theorem mk_ofSet_union_prod [T2Space F] {C₁ C₂ : Set F} {T : Set ℝ}
    (h₁ : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = C₁ ×ˢ T)
    (h₂ : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = C₂ ×ˢ T)
    (hd : Disjoint C₁ C₂) :
    SkeinModule.mk (thickenedOrientation o) R A
        (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((C₁ ∪ C₂) ×ˢ T)) =
      SkeinModule.mk (thickenedOrientation o) R A
          (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₁ ×ˢ T)) *
        SkeinModule.mk (thickenedOrientation o) R A
          (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₂ ×ˢ T)) := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  have hfst : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ))) := by
    rw [hL₁, hL₂]
    exact hd.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _)
  have hdisj := LinkClass.disjoint_of_disjoint_fst hfst
  have hU : ((L₁.union L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      (C₁ ∪ C₂) ×ˢ T := by
    rw [FramedLink.coe_union hdisj, hL₁, hL₂, union_prod]
  have e1 : FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₁ ×ˢ T) = L₁ := by
    rw [← hL₁, FramedLink.ofSet_coe]
  have e2 : FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C₂ ×ˢ T) = L₂ := by
    rw [← hL₂, FramedLink.ofSet_coe]
  have eU : FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((C₁ ∪ C₂) ×ˢ T) = L₁.union L₂ := by
    rw [← hU, FramedLink.ofSet_coe]
  rw [e1, e2, eU]
  exact (mk_mul_mk_of_disjoint o R A hfst (FramedLink.coe_union hdisj)).symm

end SkeinAlgebra

end Algebra

/-! ### Maps of surfaces -/

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- A smooth injective orientation-preserving map `f : F → F'` of surfaces, thickened to
`f × id : F × ℝ → F' × ℝ`, sends the class of a framed link with underlying set `C ×ˢ T` to the
class of the framed link with underlying set `f '' C ×ˢ T`. -/
theorem SkeinAlgebra.map_mk_ofSet_prod [T2Space F] [T2Space F'] (o : Manifold.Orientation I F)
    (o' : Manifold.Orientation I' F') (R : Type*) [CommRing R] (A : Rˣ) {f : F → F'}
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f) (ho : o.Preserves o' f)
    {C : Set F} {T : Set ℝ}
    (hC : ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = C ×ˢ T) :
    SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
        (SkeinModule.mk (thickenedOrientation o) R A
          (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ T))) =
      SkeinModule.mk (thickenedOrientation o') R A
        (FramedLink.ofSet (I'.prod 𝓘(ℝ, ℝ)) ((f '' C) ×ˢ T)) := by
  obtain ⟨L, hL⟩ := hC
  have hfid : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  have hinj' : Function.Injective (Prod.map f (id : ℝ → ℝ)) :=
    hinj.prodMap Function.injective_id
  have ho' : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map f (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho (Manifold.Orientation.Preserves.id _)
      (hf.mdifferentiable (by simp)) mdifferentiable_id
  have e1 : FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (C ×ˢ T) = L := by
    rw [← hL, FramedLink.ofSet_coe]
  have e2 : FramedLink.ofSet (I'.prod 𝓘(ℝ, ℝ)) ((f '' C) ×ˢ T) = L.map (Prod.map f id) := by
    unfold FramedLink.map
    rw [hL, prodMap_image_prod, image_id]
  rw [e1, e2]
  exact SkeinModule.map_mk hfid hinj' ho' L

end Map

/-! ### Classes of the framed links with a given underlying set -/

section OfSet

variable [IsManifold I ∞ F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
  (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinModule

/-- The class of the vertical framed link over a link of the surface does not depend on the
interval of heights: the framed link with underlying set `K.carrier ×ˢ Icc c d` has the class of
any framed link with underlying set `K.carrier ×ˢ Icc a b`. -/
theorem mk_ofSet_carrier_prod_Icc [T2Space F] (K : Knot.Link I F n)
    (hint : ∀ i t, I.IsInteriorPoint (K i t)) {a b c d : ℝ} (hcd : c < d) (hab : a < b)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = K.carrier ×ˢ Icc a b) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (K.carrier ×ˢ Icc c d)) = mk o R A L :=
  mk_eq_of_isotopic o R A (FramedLink.bandIsotopic_of_carrier_prod_Icc K hint hcd hab
    (FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc K hint hcd)) hL).isotopic

/-- The class of the vertical framed link over a link of the surface is unchanged along a smooth
family of links lying in the interior of the surface. -/
theorem mk_ofSet_eq_of_link_family [T2Space F] {Φ : ℝ → Knot.Link I F n}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (Φ u i t)) {a b : ℝ} (hab : a < b) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Φ 0).carrier ×ˢ Icc a b)) =
      mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) ((Φ 1).carrier ×ˢ Icc a b)) :=
  mk_eq_of_isotopic o R A (FramedLink.bandIsotopic_of_link_family hΦ hint hab
    (FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc (Φ 0)
      (hint 0 (left_mem_Icc.2 zero_le_one)) hab))
    (FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc (Φ 1)
      (hint 1 (right_mem_Icc.2 zero_le_one)) hab))).isotopic

/-- **Blackboard framing.**  Let `τ` be a family of bands in the surface `F`, and `L` the framed
link of `F × ℝ` made of these bands at height `0`.  The vertical framed link over the core curves
`t ↦ τ i (t, 0)` of the bands has the class of `L`. -/
theorem mk_ofSet_core_prod_Icc [T2Space F] {k : ℕ} {τ : Fin k → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = bandSet τ ×ˢ {0}) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
      ((⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1)) = mk o R A L := by
  have hex : ∃ (m : ℕ) (β : Fin m → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1 = bandSet β :=
    ⟨k, fun i => tilt (τ i) (Real.pi / 2), isBandFamily_tilt hτ _,
      (bandSet_tilt_pi_div_two τ).symm⟩
  exact (mk_eq_of_isotopic o R A
    (FramedLink.bandIsotopic_flat_vertical hτ hL (FramedLink.coe_ofSet hex)).isotopic).symm

omit [IsManifold I ∞ F] in
/-- The image of the circle of radius `3/2` under a coordinate square `ψ` of the surface, with
invertible differential and injective on the square `[-3, 3]²`, gives a vertical framed link of
the thickened surface. -/
theorem exists_isBandFamily_circle_chart {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    ∃ (m : ℕ) (β : Fin m → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      (ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) ×ˢ Icc (-1 : ℝ) 1 =
        bandSet β :=
  ⟨1, _, isBandFamily_comp_tiltedBand_of_bijective (contMDiff_thickChart hψ)
    (bijective_mfderiv_thickChart hψ hbij) (injOn_thickChart hinj) (Real.pi / 2),
    (bandSet_thickChart_tiltedBand ψ).symm⟩

/-- **A curve bounding a disc.**  Let `ψ` be a coordinate square of the surface: a smooth map of
the plane into `F` with invertible differential which is injective on the square `[-3, 3]²`.
The vertical framed link over the image of the circle of radius `3/2` has the class
`-(A² + A⁻²) [∅]`, for any orientation of the thickened surface. -/
theorem mk_ofSet_circle_chart [T2Space F] {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
        ((ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) ×ˢ Icc (-1 : ℝ) 1)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o R A ∅) :=
  mk_tiltedBand_of_bijective o R A (contMDiff_thickChart hψ)
    (bijective_mfderiv_thickChart hψ hbij) (injOn_thickChart hinj) (Real.pi / 2)
    (by rw [FramedLink.coe_ofSet (exists_isBandFamily_circle_chart hψ hbij hinj),
      bandSet_thickChart_tiltedBand])

/-- For `A ^ 4 = -1`, the coefficient of the empty link vanishes on the class of the vertical
framed link over a link of the surface with at least one component. -/
theorem emptyIndicator_mk_ofSet_carrier_prod_Icc [T2Space F] (hA : (A : R) ^ 4 = -1)
    (K : Knot.Link I F (n + 1)) (hint : ∀ i t, I.IsInteriorPoint (K i t)) {c d : ℝ}
    (hcd : c < d) :
    emptyIndicator o R A hA
      (mk o R A (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (K.carrier ×ˢ Icc c d))) = 0 := by
  refine emptyIndicator_mk_of_nonempty o R A hA ?_
  rw [FramedLink.coe_ofSet (exists_isBandFamily_carrier_prod_Icc K hint hcd)]
  exact ⟨(K 0 0, c), mem_iUnion.2 ⟨0, mem_range_self 0⟩, left_mem_Icc.2 hcd.le⟩

end SkeinModule

end OfSet


end Skein
