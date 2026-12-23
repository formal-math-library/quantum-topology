/-
The links of the torus and of the once-punctured torus labelled by pairs of integers: their
components and their classes in the skein algebras.
-/
import Canon.Skein.TorusMulticurve
import Canon.Lemmas.Skein.TorusMulticurveLines
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.Punctured.Independent
import Canon.Lemmas.Skein.Punctured.Span
import Canon.Lemmas.Skein.Punctured.Peripheral
import Canon.Lemmas.Skein.Punctured.Central
import Canon.Lemmas.Skein.Punctured.RelatorSign

/-!
# The links labelled by pairs of integers, in the skein algebras

For a pair of integers `v` with greatest common divisor `g`, the link `Skein.torusMulticurve v`
of the torus is made of `g` pairwise disjoint translates of the curve of the reduced slope
`v / g`, and its class in the skein algebra of the torus is the `g`-th power of the class of that
curve.  The classes of these links, one for each pair up to sign, form a basis of the skein
algebra of the torus.  In the once-punctured torus the same holds with the powers of the class
of the loop round the puncture as further factors.

## Main results

* `Skein.exists_torusMulticurve_eq_iUnion`: the link is a union of pairwise disjoint translates
  of a slope curve.
* `Skein.curveClass_torusMulticurve`: its class is a power of the class of a slope curve.
* `Skein.linearIndepOn_curveClass_torusMulticurve`,
  `Skein.span_range_curveClass_torusMulticurve`: the classes of the labelled links form a basis
  of the skein algebra of the torus.
* `Skein.exists_isPeripheralLoop_basis_puncturedTorusMulticurve`: the products of the powers of
  the class of a loop round the puncture and of the classes of the labelled links form a basis
  of the skein algebra of the once-punctured torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Set TorusProductToSum Punctured

/-! ### The sets of points -/

/-- The pair `(0, 0)` labels the empty link. -/
theorem torusMulticurve_zero : torusMulticurve 0 = ∅ := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, Prod.snd_zero, Prod.fst_zero, zpow_zero,
    mem_empty_iff_false, iff_false]
  exact fun h => Torus.neg_one_ne_one h.symm

/-- The pairs `v` and `-v` label the same link. -/
theorem torusMulticurve_neg (v : ℤ × ℤ) : torusMulticurve (-v) = torusMulticurve v := by
  ext x
  simp only [torusMulticurve, mem_ofPred_eq, Prod.snd_neg, Prod.fst_neg, zpow_neg]
  rw [← inv_neg, inv_inj]

/-- No labelled link passes through the point `(1, 1)` of the torus. -/
theorem one_notMem_torusMulticurve (v : ℤ × ℤ) : (1 : Circle × Circle) ∉ torusMulticurve v :=
  fun h => one_zpow_ne_neg_one_zpow v.2 v.1 h

/-- A pair of integers other than `(0, 0)` is its greatest common divisor times a pair of
coprime integers. -/
theorem gcd_pos_and_isCoprime_div_gcd {v : ℤ × ℤ} (hv : v ≠ 0) :
    0 < Int.gcd v.1 v.2 ∧
      IsCoprime (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ)) ∧
      (Int.gcd v.1 v.2 : ℤ) * (v.1 / (Int.gcd v.1 v.2 : ℤ)) = v.1 ∧
      (Int.gcd v.1 v.2 : ℤ) * (v.2 / (Int.gcd v.1 v.2 : ℤ)) = v.2 := by
  have hpos : 0 < Int.gcd v.1 v.2 := by
    rw [Int.gcd_pos_iff]
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hv (Prod.ext hcon.1 hcon.2)
  exact ⟨hpos, Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hpos),
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _), Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)⟩

/-- The link labelled by a pair `v ≠ (0, 0)`, in terms of the greatest common divisor `g` of
`v` and of the reduced pair `u = v / g`. -/
theorem torusMulticurve_eq_setOf_div_gcd {v : ℤ × ℤ} (hv : v ≠ 0) :
    torusMulticurve v = {y : Circle × Circle |
      y.1 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.2 / (Int.gcd v.1 v.2 : ℤ))) =
        -y.2 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.1 / (Int.gcd v.1 v.2 : ℤ)))} := by
  obtain ⟨-, -, h1, h2⟩ := gcd_pos_and_isCoprime_div_gcd hv
  rw [h1, h2]
  rfl

/-- **The components of a labelled link.**  The link of the torus labelled by a pair
`v ≠ (0, 0)` with greatest common divisor `g` is the union of `g` pairwise disjoint translates
of the curve of the reduced slope `v / g`. -/
theorem exists_torusMulticurve_eq_iUnion {v : ℤ × ℤ} (hv : v ≠ 0) :
    ∃ α β : Fin (Int.gcd v.1 v.2) → ℝ,
      torusMulticurve v =
          ⋃ k, (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ)) ∧
        Pairwise (Function.onFun Disjoint fun k =>
          (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ))) := by
  obtain ⟨hpos, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
  obtain ⟨α, β, h1, h2⟩ := exists_setOf_zpow_eq_neg_zpow_eq_iUnion
    (u := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))) hco hpos
  exact ⟨α, β, (torusMulticurve_eq_setOf_div_gcd hv).trans h1, h2⟩

/-- The link labelled by a pair of coprime integers is a translate of the curve of that
slope. -/
theorem exists_torusMulticurve_eq_image_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    ∃ α β : ℝ, torusMulticurve (p, q) =
      (fun x : Circle × Circle => (Circle.exp α * x.1, Circle.exp β * x.2)) '' torusCurve p q := by
  obtain ⟨α, β, h1, -⟩ := exists_setOf_zpow_eq_neg_zpow_eq_iUnion (u := (p, q)) h one_pos
  refine ⟨α 0, β 0, ?_⟩
  have h2 : (⋃ k : Fin 1, (fun x : Circle × Circle =>
      (Circle.exp (α k) * x.1, Circle.exp (β k) * x.2)) '' torusCurve p q) =
      (fun x : Circle × Circle => (Circle.exp (α 0) * x.1, Circle.exp (β 0) * x.2)) ''
        torusCurve p q := by
    ext y
    simp only [mem_iUnion, Fin.exists_fin_one]
  rw [← h2, ← h1]
  simp only [torusMulticurve, Nat.cast_one, one_mul]

/-- A subset of the torus is isotopic to each of its translates. -/
theorem isotopicB_image_torus_translate (C : Set (Circle × Circle)) (α β : ℝ) :
    Surface.IsotopicB C
      ((fun x : Circle × Circle => (Circle.exp α * x.1, Circle.exp β * x.2)) '' C) := by
  refine ⟨fun q => (Circle.exp (q.1 * α) * q.2.1.1, Circle.exp (q.1 * β) * q.2.1.2), ?_,
    fun t => ?_, fun x => ?_, ?_⟩
  · have h1 : Continuous fun q : unitInterval × C => Circle.exp ((q.1 : ℝ) * α) :=
      Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have h2 : Continuous fun q : unitInterval × C => Circle.exp ((q.1 : ℝ) * β) :=
      Circle.exp.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact (h1.mul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (h2.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  · exact (((Homeomorph.mulLeft (Circle.exp ((t : ℝ) * α))).prodCongr
      (Homeomorph.mulLeft (Circle.exp ((t : ℝ) * β)))).isEmbedding.comp
        Topology.IsEmbedding.subtypeVal)
  · simp
  · ext y
    simp only [mem_range, mem_image, Subtype.exists, exists_prop, Set.Icc.coe_one, one_mul]

/-! ### The classes in the skein algebra of the torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a labelled link of the torus.**  In the skein algebra of the torus, with any
orientation, the class of the link labelled by a pair `v` with greatest common divisor `g` is
the `g`-th power of the class of the curve of the reduced slope `v / g`.  For `v = (0, 0)` it is
the unit. -/
theorem curveClass_torusMulticurve
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (v : ℤ × ℤ) :
    curveClass o R A (torusMulticurve v) =
      curveClass o R A
        (torusCurve (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ))) ^
          Int.gcd v.1 v.2 := by
  by_cases hv : v = 0
  · subst hv
    rw [torusMulticurve_zero, curveClass_of_boundaryless, empty_prod, FramedLink.ofSet_empty]
    simp only [Prod.fst_zero, Prod.snd_zero, Int.gcd_self, Int.natAbs_zero, pow_zero]
    rfl
  · obtain ⟨hpos, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
    rw [torusMulticurve_eq_setOf_div_gcd hv]
    exact curveClass_torus_zpow_eq_neg_zpow R A o
      (u := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))) hco hpos

/-- The class of the link labelled by a pair of coprime integers is the class of the curve of
that slope. -/
theorem curveClass_torusMulticurve_of_isCoprime
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {p q : ℤ}
    (h : IsCoprime p q) :
    curveClass o R A (torusMulticurve (p, q)) = curveClass o R A (torusCurve p q) := by
  have hg : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 h
  rw [curveClass_torusMulticurve]
  simp only [hg, Nat.cast_one, Int.ediv_one, pow_one]

/-- The class of a labelled link of the torus is the member of the basis of powers of the slope
curves with the same label. -/
theorem torusPower_eq_curveClass_torusMulticurve (i : Option {v : ℤ × ℤ // IsRep v}) :
    torusPower R A i =
      curveClass Surface.torusOrientation R A (torusMulticurve (repIndex i)) := by
  rcases i with _ | v
  · show (1 : SkeinAlgebra Surface.torusOrientation R A) = _
    rw [show repIndex (none : Option {v : ℤ × ℤ // IsRep v}) = 0 from rfl, torusMulticurve_zero,
      curveClass_of_boundaryless, empty_prod, FramedLink.ofSet_empty]
    rfl
  · exact (curveClass_torusMulticurve R A Surface.torusOrientation v.1).symm

/-- A pair in the closed half-plane `0 < p`, or `p = 0` and `0 ≤ q`, other than `(0, 0)`, is a
representative. -/
theorem isRep_of_mem_halfPlane {v : ℤ × ℤ} (h : 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)) (hv : v ≠ 0) :
    IsRep v := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun h0 => hv (Prod.ext h1 h0.symm)⟩

open Classical in
/-- **The labelled links are linearly independent.**  The classes of the links of the torus
labelled by the pairs `(p, q)` with `0 < p`, or `p = 0` and `0 ≤ q`, one pair from each pair
`v`, `-v`, are linearly independent in the skein algebra of the torus. -/
theorem linearIndepOn_curveClass_torusMulticurve :
    LinearIndepOn R
      (fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v))
      {v | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  set e : {v : ℤ × ℤ | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} → Option {v : ℤ × ℤ // IsRep v} :=
    fun x => if h : x.1 = 0 then none else some ⟨x.1, isRep_of_mem_halfPlane x.2 h⟩ with he
  have hidx : ∀ x, repIndex (e x) = x.1 := by
    intro x
    by_cases h : x.1 = 0
    · simp only [he, dif_pos h]
      exact h.symm
    · simp only [he, dif_neg h]
      rfl
  have hinj : Function.Injective e := fun x y hxy =>
    Subtype.ext (by rw [← hidx x, ← hidx y, hxy])
  have hfam : (fun x : {v : ℤ × ℤ | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
      curveClass Surface.torusOrientation R A (torusMulticurve x.1)) = b ∘ e := by
    funext x
    rw [Function.comp_apply, hb, torusPower_eq_curveClass_torusMulticurve, hidx]
  show LinearIndependent R fun x : {v : ℤ × ℤ | 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
    curveClass Surface.torusOrientation R A (torusMulticurve x.1)
  rw [hfam]
  exact b.linearIndependent.comp e hinj

/-- **The labelled links span the skein algebra of the torus.** -/
theorem span_range_curveClass_torusMulticurve :
    Submodule.span R (range fun v : ℤ × ℤ =>
      curveClass Surface.torusOrientation R A (torusMulticurve v)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  rw [eq_top_iff, ← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨repIndex i, by rw [hb, torusPower_eq_curveClass_torusMulticurve]⟩

/-- **The product of two labelled curves of the torus crossing once.**  For pairs `u`, `w` with
`det (u, w) = 1`, in the skein algebra of the torus with its standard orientation the product of
the classes of the links labelled `u` and `w` is `A` times the class of the link labelled
`u + w` plus `A⁻¹` times the class of the link labelled `u - w`. -/
theorem curveClass_torusMulticurve_mul_of_det_eq_one {u w : ℤ × ℤ}
    (h : u.1 * w.2 - u.2 * w.1 = 1) :
    curveClass Surface.torusOrientation R A (torusMulticurve u) *
        curveClass Surface.torusOrientation R A (torusMulticurve w) =
      (A : R) • curveClass Surface.torusOrientation R A (torusMulticurve (u + w)) +
        ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusMulticurve (u - w)) := by
  have h1 : IsCoprime u.1 u.2 := ⟨w.2, -w.1, by linarith⟩
  have h2 : IsCoprime w.1 w.2 := ⟨-u.2, u.1, by linarith⟩
  have h3 : IsCoprime (u + w).1 (u + w).2 :=
    ⟨w.2, -w.1, by simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
  have h4 : IsCoprime (u - w).1 (u - w).2 :=
    ⟨w.2, -w.1, by simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩
  rw [show u = (u.1, u.2) from rfl, show w = (w.1, w.2) from rfl,
    curveClass_torusMulticurve_of_isCoprime R A _ h1,
    curveClass_torusMulticurve_of_isCoprime R A _ h2,
    show (u.1, u.2) + (w.1, w.2) = ((u + w).1, (u + w).2) from rfl,
    show (u.1, u.2) - (w.1, w.2) = ((u - w).1, (u - w).2) from rfl,
    curveClass_torusMulticurve_of_isCoprime R A _ h3,
    curveClass_torusMulticurve_of_isCoprime R A _ h4]
  exact curveClass_torusCurve_mul_of_det_eq_one R A h

end Torus

/-! ### The once-punctured torus -/

section PuncturedTorus

/-- Filling in the puncture carries the link of the punctured torus labelled by `v` onto the link
of the torus labelled by `v`. -/
theorem image_val_puncturedTorusMulticurve (v : ℤ × ℤ) :
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) '' puncturedTorusMulticurve v =
      torusMulticurve v := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⟨y, ?_⟩, hy, rfl⟩
    rintro rfl
    exact one_notMem_torusMulticurve v hy

/-- The pair `(0, 0)` labels the empty link of the punctured torus. -/
theorem puncturedTorusMulticurve_zero : puncturedTorusMulticurve 0 = ∅ := by
  ext x
  simp [puncturedTorusMulticurve, torusMulticurve_zero]

/-- The pairs `v` and `-v` label the same link of the punctured torus. -/
theorem puncturedTorusMulticurve_neg (v : ℤ × ℤ) :
    puncturedTorusMulticurve (-v) = puncturedTorusMulticurve v := by
  unfold puncturedTorusMulticurve
  rw [torusMulticurve_neg]

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The class of a labelled link of the punctured torus.**  In the skein algebra of the
once-punctured torus the class of the link labelled by a pair `v` with greatest common divisor
`g` is the `g`-th power of the class of the curve of the reduced slope `v / g`. -/
theorem curveClass_puncturedTorusMulticurve (v : ℤ × ℤ) :
    curveClass o' R A (puncturedTorusMulticurve v) =
      slopeClass o' R A (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)) ^
        Int.gcd v.1 v.2 := by
  by_cases hv : v = 0
  · subst hv
    rw [puncturedTorusMulticurve_zero, curveClass_of_boundaryless, empty_prod,
      FramedLink.ofSet_empty]
    simp only [Prod.fst_zero, Prod.snd_zero, Int.gcd_self, Int.natAbs_zero, pow_zero]
    rfl
  · obtain ⟨hpos, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
    have hset : puncturedTorusMulticurve v = {x : Surface.puncturedTorus |
        (x : Circle × Circle).1 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.2 / (Int.gcd v.1 v.2 : ℤ))) =
          -(x : Circle × Circle).2 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.1 / (Int.gcd v.1 v.2 : ℤ)))} := by
      unfold puncturedTorusMulticurve
      rw [torusMulticurve_eq_setOf_div_gcd hv]
      rfl
    rw [hset]
    exact curveClass_puncturedTorus_zpow_eq_neg_zpow o' R A
      (u := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))) hco hpos

/-- The class of the link of the punctured torus labelled by a pair of coprime integers is the
class of the curve of that slope. -/
theorem curveClass_puncturedTorusMulticurve_of_isCoprime {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    curveClass o' R A (puncturedTorusMulticurve u) = slopeClass o' R A u := by
  have hg : Int.gcd u.1 u.2 = 1 := Int.isCoprime_iff_gcd_eq_one.1 hu
  rw [curveClass_puncturedTorusMulticurve]
  simp only [hg, Nat.cast_one, Int.ediv_one, pow_one]

/-- **Parallel copies in the punctured torus.**  The class of the link of the punctured torus
labelled by `g` times a pair of coprime integers `u` is the `g`-th power of the class of the
link labelled by `u`. -/
theorem curveClass_puncturedTorusMulticurve_smul {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (g : ℕ) :
    curveClass o' R A (puncturedTorusMulticurve ((g : ℤ) • u)) =
      curveClass o' R A (puncturedTorusMulticurve u) ^ g := by
  rw [curveClass_puncturedTorusMulticurve_of_isCoprime o' R A hu,
    curveClass_puncturedTorusMulticurve]
  have hgcd : Int.gcd ((g : ℤ) • u).1 ((g : ℤ) • u).2 = g := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.1 hu, Int.natAbs_natCast, mul_one]
  rw [hgcd]
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, pow_zero, pow_zero]
  · have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      Int.mul_ediv_cancel_left _ hg', Int.mul_ediv_cancel_left _ hg']

/-- The vertical band over a labelled link of the punctured torus is a framed link. -/
theorem exists_framedLink_puncturedTorusMulticurve (v : ℤ × ℤ) :
    ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      (L : Set (Surface.puncturedTorus × ℝ)) = puncturedTorusMulticurve v ×ˢ Icc (-1 : ℝ) 1 := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨FramedLink.ofSet _ ∅, ?_⟩
    rw [puncturedTorusMulticurve_zero, empty_prod, FramedLink.ofSet_empty]
    rfl
  · obtain ⟨hpos, hco, -, -⟩ := gcd_pos_and_isCoprime_div_gcd hv
    have hset : puncturedTorusMulticurve v = {x : Surface.puncturedTorus |
        (x : Circle × Circle).1 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.2 / (Int.gcd v.1 v.2 : ℤ))) =
          -(x : Circle × Circle).2 ^ ((Int.gcd v.1 v.2 : ℤ) * (v.1 / (Int.gcd v.1 v.2 : ℤ)))} := by
      unfold puncturedTorusMulticurve
      rw [torusMulticurve_eq_setOf_div_gcd hv]
      rfl
    rw [hset, ← pSet_lineBase
      (u := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))) hco hpos]
    exact exists_framedLink_pSet (isPMulti_lineBase hco _)

/-- **Filling in the puncture.**  The homomorphism of skein modules induced by the inclusion of
the thickened punctured torus into the thickened torus sends the class of the link of the
punctured torus labelled by `v` to the class of the link of the torus labelled by `v`. -/
theorem map_curveClass_puncturedTorusMulticurve
    {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle)) (v : ℤ × ℤ) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
        (Prod.map Subtype.val id) (curveClass o' R A (puncturedTorusMulticurve v)) =
      curveClass o R A (torusMulticurve v) := by
  have h := mapAlgHom_val_curveClass o' R A ho (exists_framedLink_puncturedTorusMulticurve v)
  rw [image_val_puncturedTorusMulticurve] at h
  exact h

/-- **The product of two labelled curves of the punctured torus crossing once.**  Let the
inclusion of the punctured torus into the torus carry the orientation to the standard
orientation of the torus.  For pairs `u`, `w` with `det (u, w) = 1`, the product of the classes
of the links labelled `u` and `w` is `A` times the class of the link labelled `u + w` plus `A⁻¹`
times the class of the link labelled `u - w`. -/
theorem curveClass_puncturedTorusMulticurve_mul_of_det_eq_one
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u w : ℤ × ℤ} (h : u.1 * w.2 - u.2 * w.1 = 1) :
    curveClass o' R A (puncturedTorusMulticurve u) *
        curveClass o' R A (puncturedTorusMulticurve w) =
      (A : R) • curveClass o' R A (puncturedTorusMulticurve (u + w)) +
        ((A⁻¹ : Rˣ) : R) • curveClass o' R A (puncturedTorusMulticurve (u - w)) := by
  have h1 : IsCoprime u.1 u.2 := ⟨w.2, -w.1, by linarith⟩
  have h2 : IsCoprime w.1 w.2 := ⟨-u.2, u.1, by linarith⟩
  have h3 : IsCoprime (u + w).1 (u + w).2 :=
    ⟨w.2, -w.1, by simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
  have h4 : IsCoprime (u - w).1 (u - w).2 :=
    ⟨w.2, -w.1, by simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩
  rw [curveClass_puncturedTorusMulticurve_of_isCoprime o' R A h1,
    curveClass_puncturedTorusMulticurve_of_isCoprime o' R A h2,
    curveClass_puncturedTorusMulticurve_of_isCoprime o' R A h3,
    curveClass_puncturedTorusMulticurve_of_isCoprime o' R A h4]
  exact slopeClass_mul_slopeClass_of_preserves R A hp h

/-- The index of a monomial of the basis of the skein algebra of the punctured torus: the
exponent of the loop round the puncture and the label of the link. -/
def monoLabel (q : ℕ × Option (ℕ × Slope)) : ℕ × ℤ × ℤ :=
  (q.1, q.2.elim 0 fun w => ((w.1 + 1 : ℕ) : ℤ) • w.2.1)

/-- The monomials of the basis of the skein algebra of the punctured torus are the products of
the powers of the class of the loop round the puncture and of the classes of the labelled
links. -/
theorem mono_eq_pow_mul_curveClass_puncturedTorusMulticurve (q : ℕ × Option (ℕ × Slope)) :
    mono o' R A q = curveClass o' R A (pSet ![punctureLoop]) ^ (monoLabel q).1 *
      curveClass o' R A (puncturedTorusMulticurve (monoLabel q).2) := by
  obtain ⟨m, _ | ⟨k, u⟩⟩ := q
  · show punctureClass o' R A ^ m * 1 = punctureClass o' R A ^ m *
      curveClass o' R A (puncturedTorusMulticurve 0)
    rw [puncturedTorusMulticurve_zero, curveClass_of_boundaryless, empty_prod,
      FramedLink.ofSet_empty]
    rfl
  · show punctureClass o' R A ^ m * slopeClass o' R A u.1 ^ (k + 1) = punctureClass o' R A ^ m *
      curveClass o' R A (puncturedTorusMulticurve (((k + 1 : ℕ) : ℤ) • u.1))
    rw [curveClass_puncturedTorusMulticurve_smul o' R A u.2.1,
      curveClass_puncturedTorusMulticurve_of_isCoprime o' R A u.2.1]

/-- Every pair of an exponent and a label in the closed half-plane `0 < p`, or `p = 0` and
`0 ≤ q`, is the index of a monomial. -/
theorem exists_monoLabel_eq {x : ℕ × ℤ × ℤ} (hx : 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)) :
    ∃ q, monoLabel q = x := by
  obtain ⟨m, v⟩ := x
  by_cases hv : v = 0
  · exact ⟨(m, none), by rw [hv]; rfl⟩
  · obtain ⟨hpos, hco, h1, h2⟩ := gcd_pos_and_isCoprime_div_gcd hv
    refine ⟨(m, some (Int.gcd v.1 v.2 - 1,
      ⟨(v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)), hco,
        (isRep_of_mem_halfPlane hx hv).div_gcd⟩)), ?_⟩
    show (m, ((Int.gcd v.1 v.2 - 1 + 1 : ℕ) : ℤ) •
      (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))) = (m, v)
    rw [Nat.sub_add_cancel hpos]
    exact Prod.ext rfl (Prod.ext h1 h2)

/-- **The basis of the skein algebra of the once-punctured torus by labelled links.**  There is
a loop `C` round the puncture whose class is central in the skein algebra of the once-punctured
torus, and such that the products of the powers of the class of `C` and of the classes of the
links labelled by the pairs `(p, q)` with `0 < p`, or `p = 0` and `0 ≤ q`, are linearly
independent and span the skein algebra. -/
theorem exists_isPeripheralLoop_basis_puncturedTorusMulticurve :
    ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
      curveClass o' R A C ∈ Subalgebra.center R (SkeinAlgebra o' R A) ∧
      LinearIndepOn R
        (fun x : ℕ × ℤ × ℤ =>
          curveClass o' R A C ^ x.1 * curveClass o' R A (puncturedTorusMulticurve x.2))
        {x | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} ∧
      Submodule.span R (range fun x : ℕ × ℤ × ℤ =>
        curveClass o' R A C ^ x.1 * curveClass o' R A (puncturedTorusMulticurve x.2)) = ⊤ := by
  refine ⟨pSet ![punctureLoop], isPeripheralLoop_pSet_punctureLoop,
    punctureClass_mem_center o' R A, ?_, ?_⟩
  · choose σ hσ using fun x : {x : ℕ × ℤ × ℤ | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} =>
      exists_monoLabel_eq x.2
    have hinj : Function.Injective σ := fun x y hxy =>
      Subtype.ext (by rw [← hσ x, ← hσ y, hxy])
    have hfam : (fun x : {x : ℕ × ℤ × ℤ | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} =>
        curveClass o' R A (pSet ![punctureLoop]) ^ x.1.1 *
          curveClass o' R A (puncturedTorusMulticurve x.1.2)) = mono o' R A ∘ σ := by
      funext x
      rw [Function.comp_apply, mono_eq_pow_mul_curveClass_puncturedTorusMulticurve, hσ]
    show LinearIndependent R fun x : {x : ℕ × ℤ × ℤ | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} =>
      curveClass o' R A (pSet ![punctureLoop]) ^ x.1.1 *
        curveClass o' R A (puncturedTorusMulticurve x.1.2)
    rw [hfam]
    exact (linearIndependent_mono o' R A).comp σ hinj
  · rw [eq_top_iff, ← span_range_mono o' R A]
    refine Submodule.span_mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨monoLabel q, (mono_eq_pow_mul_curveClass_puncturedTorusMulticurve o' R A q).symm⟩

/-- **The loop round the puncture is not a labelled link.**  Over a nontrivial ring there is a
loop round the puncture whose class differs from the classes of all the links of the punctured
torus labelled by pairs of integers. -/
theorem exists_isPeripheralLoop_curveClass_ne [Nontrivial R] :
    ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
      ∀ v : ℤ × ℤ, curveClass o' R A (puncturedTorusMulticurve v) ≠ curveClass o' R A C := by
  refine ⟨pSet ![punctureLoop], isPeripheralLoop_pSet_punctureLoop, fun v hv => ?_⟩
  have hinj := (linearIndependent_mono o' R A).injective
  -- a pair of `v`, `-v` in the closed half-plane
  obtain ⟨w, hw, hvw⟩ : ∃ w : ℤ × ℤ, (0 < w.1 ∨ (w.1 = 0 ∧ 0 ≤ w.2)) ∧
      puncturedTorusMulticurve w = puncturedTorusMulticurve v := by
    rcases lt_trichotomy v.1 0 with h | h | h
    · exact ⟨-v, Or.inl (by simpa using h), puncturedTorusMulticurve_neg v⟩
    · rcases le_total 0 v.2 with h2 | h2
      · exact ⟨v, Or.inr ⟨h, h2⟩, rfl⟩
      · exact ⟨-v, Or.inr ⟨by simpa using h, by simpa using h2⟩, puncturedTorusMulticurve_neg v⟩
    · exact ⟨v, Or.inl h, rfl⟩
  obtain ⟨q, hq⟩ := exists_monoLabel_eq (x := (0, w)) hw
  have h1 : mono o' R A q = curveClass o' R A (puncturedTorusMulticurve v) := by
    rw [mono_eq_pow_mul_curveClass_puncturedTorusMulticurve, hq, pow_zero, one_mul, hvw]
  have h2 : mono o' R A (1, none) = curveClass o' R A (pSet ![punctureLoop]) := by
    rw [mono_eq_pow_mul_curveClass_puncturedTorusMulticurve]
    show curveClass o' R A (pSet ![punctureLoop]) ^ 1 *
      curveClass o' R A (puncturedTorusMulticurve 0) = _
    rw [pow_one, puncturedTorusMulticurve_zero, curveClass_of_boundaryless o' R A ∅, empty_prod,
      FramedLink.ofSet_empty]
    exact mul_one _
  have h3 : q = (1, none) := hinj (by rw [h1, h2, hv])
  rw [h3] at hq
  have h4 : (1 : ℕ) = 0 := congrArg Prod.fst hq
  exact one_ne_zero h4

end PuncturedTorus

end Skein
