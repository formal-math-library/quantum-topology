/-
The filtration of the skein algebra of the once-punctured torus associated to the edges of its
ideal triangulation: a product of the classes of two curves crossing once.
-/
import Canon.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.IntersectionFiltrationPuncturedTorus
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Lemmas.Skein.Punctured.RelatorSign
import Canon.Lemmas.Skein.ClosedDegreeFiltration
import Canon.Lemmas.Surface.Curve

/-!
# A product in the filtration of the ideal triangulation of the once-punctured torus

In the once-punctured torus the graph `x₁ = f x₂` of a continuous map `f` of the circle with
`f 1 ≠ 1` is a simple diagram, and it meets the three edges of the ideal triangulation
`Surface.IdealTriangulation.puncturedTorus`, the arcs `x₂ = 1`, `x₁ = 1` and `x₁ = x₂`, in the
points `(f z, z)` with `z = 1`, with `f z = 1` and with `f z = z`.  So the curves
`{-1} × Circle`, `x₁ = -x₂` and `x₁ = -x₂⁻¹` have coordinates adding up to at most `2`, `2`
and `4`.  The product of the classes of the curves `Circle × {-1}` and `{-1} × Circle`, which
cross once, is a combination of the classes of the last two curves, and so lies in the term
`F_4` of the filtration associated to the three edges.

## Main results

* `Surface.isMulticurve_puncturedTorus_graph`: the graph is a simple diagram.
* `Surface.sum_geometricIntersection_puncturedTorus_graph_le`: the bound for the sum of its
  intersection numbers with the three edges.
* `Skein.curveClass_neg_meridian_mul_neg_longitude_mem_intersectionFiltration_four`: the product
  lies in `F_4`.
-/

open scoped Manifold ContDiff

open Set Surface Topology

namespace Surface

/-- The graph `x₁ = f x₂` of a continuous map `f` of the circle to itself with `f 1 ≠ 1` is a
simple diagram of the punctured torus: a simple closed curve which is not contractible, the
second coordinate mapping it identically onto the circle. -/
theorem isMulticurve_puncturedTorus_graph (f : C(Circle, Circle)) (hf : f 1 ≠ 1) :
    IsMulticurve {x : puncturedTorus | (x : Circle × Circle).1 = f (x : Circle × Circle).2} := by
  have hmem : ∀ z : Circle, ((f z, z) : Circle × Circle) ∈ puncturedTorus := fun z h => by
    have h2 : z = 1 := congrArg Prod.snd h
    have h1 : f z = 1 := congrArg Prod.fst h
    rw [h2] at h1
    exact hf h1
  let γ : C(Circle, puncturedTorus) :=
    ⟨fun z => ⟨(f z, z), hmem z⟩, Continuous.subtype_mk (by fun_prop) hmem⟩
  let r : C(puncturedTorus, Circle) :=
    ⟨fun x => (x : Circle × Circle).2, continuous_snd.comp continuous_subtype_val⟩
  have hγ : IsEmbedding γ :=
    Function.LeftInverse.isEmbedding (f := r) (fun _ => rfl) r.continuous γ.continuous
  have hr : range γ =
      {x : puncturedTorus | (x : Circle × Circle).1 = f (x : Circle × Circle).2} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x : Circle × Circle).2, Subtype.ext (Prod.ext (Eq.symm hx) rfl)⟩
  rw [← hr]
  refine IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve ⟨γ, hγ, rfl⟩ ?_
  exact not_isContractibleCurve_of_retraction γ hγ r fun _ => rfl

/-- In the punctured torus, the graph `x₁ = f x₂` meets the set of the points `x` with `P x`
in the points `(f z, z)` with `P (f z, z)`: the geometric intersection number of the two sets is
at most the number of these `z`. -/
theorem geometricIntersection_puncturedTorus_graph_le (f : Circle → Circle)
    (P : Circle × Circle → Prop) :
    geometricIntersection
        {x : puncturedTorus | (x : Circle × Circle).1 = f (x : Circle × Circle).2}
        {x : puncturedTorus | P (x : Circle × Circle)} ≤
      {z : Circle | P (f z, z)}.encard := by
  refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
  have hinj : InjOn (fun x : puncturedTorus => (x : Circle × Circle).2)
      ({x : puncturedTorus | (x : Circle × Circle).1 = f (x : Circle × Circle).2} ∩
        {x : puncturedTorus | P (x : Circle × Circle)}) := by
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    have hx' : (x : Circle × Circle).1 = f (x : Circle × Circle).2 := hx
    have hy' : (y : Circle × Circle).1 = f (y : Circle × Circle).2 := hy
    have hxy' : (x : Circle × Circle).2 = (y : Circle × Circle).2 := hxy
    exact Subtype.ext (Prod.ext (by rw [hx', hy', hxy']) hxy')
  rw [← hinj.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨x, ⟨hx, hP⟩, rfl⟩
  have hx' : (x : Circle × Circle).1 = f (x : Circle × Circle).2 := hx
  show P (f (x : Circle × Circle).2, (x : Circle × Circle).2)
  rw [← hx']
  exact hP

open Classical in
/-- In the punctured torus, the intersection numbers of the graph `x₁ = f x₂` with the three
edges of the ideal triangulation add up to at most `1 + m + n`, if `f z = 1` has at most `m`
solutions and `f z = z` has at most `n` solutions: the graph meets the arc of the meridian at
most once. -/
theorem sum_geometricIntersection_puncturedTorus_graph_le (f : Circle → Circle) {m n : ℕ}
    (hm : {z : Circle | f z = 1}.encard ≤ m) (hn : {z : Circle | f z = z}.encard ≤ n) :
    ∑ a ∈ Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet,
        geometricIntersection
          {x : puncturedTorus | (x : Circle × Circle).1 = f (x : Circle × Circle).2} a ≤
      ((1 + m + n : ℕ) : ℕ∞) := by
  rw [IdealTriangulation.sum_image_edgeSet, Fin.sum_univ_three,
    IdealTriangulation.puncturedTorus_edgeSet_zero, IdealTriangulation.puncturedTorus_edgeSet_one,
    IdealTriangulation.puncturedTorus_edgeSet_two]
  have h0 := geometricIntersection_puncturedTorus_graph_le f fun p => p.2 = 1
  have h1 := geometricIntersection_puncturedTorus_graph_le f fun p => p.1 = 1
  have h2 := geometricIntersection_puncturedTorus_graph_le f fun p => p.1 = p.2
  have h0' : {z : Circle | (fun p : Circle × Circle => p.2 = 1) (f z, z)}.encard ≤ 1 := by
    have : {z : Circle | (fun p : Circle × Circle => p.2 = 1) (f z, z)} = {1} := by
      ext z
      simp
    rw [this, encard_singleton]
  push_cast
  exact add_le_add (add_le_add (h0.trans h0') (h1.trans hm)) (h2.trans hn)

end Surface

namespace Skein

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The link of the punctured torus labelled `(0, 1)` is the circle `x₁ = -1`. -/
theorem puncturedTorusMulticurve_zero_one :
    puncturedTorusMulticurve (0, 1) = {x : puncturedTorus | (x : Circle × Circle).1 = -1} := by
  ext x
  show (x : Circle × Circle).1 ^ (1 : ℤ) = -(x : Circle × Circle).2 ^ (0 : ℤ) ↔ _
  rw [zpow_one, zpow_zero]
  rfl

/-- The link of the punctured torus labelled `(1, 1)` is the curve `x₁ = -x₂`. -/
theorem puncturedTorusMulticurve_one_one :
    puncturedTorusMulticurve (1, 1) =
      {x : puncturedTorus | (x : Circle × Circle).1 = -(x : Circle × Circle).2} := by
  ext x
  show (x : Circle × Circle).1 ^ (1 : ℤ) = -(x : Circle × Circle).2 ^ (1 : ℤ) ↔ _
  rw [zpow_one, zpow_one]
  rfl

/-- The link of the punctured torus labelled `(1, -1)` is the curve `x₁ = -x₂⁻¹`. -/
theorem puncturedTorusMulticurve_one_neg_one :
    puncturedTorusMulticurve (1, -1) =
      {x : puncturedTorus | (x : Circle × Circle).1 = -(x : Circle × Circle).2⁻¹} := by
  ext x
  show (x : Circle × Circle).1 ^ (-1 : ℤ) = -(x : Circle × Circle).2 ^ (1 : ℤ) ↔
    (x : Circle × Circle).1 = -(x : Circle × Circle).2⁻¹
  rw [zpow_neg_one, zpow_one]
  constructor
  · intro h
    rw [← inv_inv (x : Circle × Circle).1, h, inv_neg]
  · intro h
    rw [h, inv_neg, inv_inv]

open Classical in
/-- The class of the curve `{-1} × Circle` of the once-punctured torus, of coordinates
`1`, `0`, `1`, lies in the term `F_2` of the filtration associated to the three edges of the
ideal triangulation. -/
theorem curveClass_neg_longitude_mem_intersectionFiltration_two :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).1 = -1} ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 := by
  refine Submodule.subset_span ⟨_, ⟨isMulticurve_puncturedTorus_graph
    (ContinuousMap.const Circle (-1 : Circle)) (Circle.neg_ne_self 1), ?_⟩, rfl⟩
  refine sum_geometricIntersection_puncturedTorus_graph_le (fun _ => (-1 : Circle))
    (m := 0) (n := 1) ?_ ?_
  · have : {z : Circle | (-1 : Circle) = 1} = ∅ := by
      ext z
      simpa using Circle.neg_ne_self 1
    rw [this, encard_empty]
    exact zero_le
  · have : {z : Circle | (-1 : Circle) = z} = {-1} := by
      ext z
      simp [eq_comm]
    rw [this, encard_singleton]
    rfl

open Classical in
/-- The class of the curve `x₁ = -x₂` of the once-punctured torus, of coordinates `1`, `1`, `0`,
lies in the term `F_2` of the filtration associated to the three edges of the ideal
triangulation. -/
theorem curveClass_puncturedTorusMulticurve_one_one_mem_intersectionFiltration_two :
    curveClass o R A (puncturedTorusMulticurve (1, 1)) ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 := by
  rw [puncturedTorusMulticurve_one_one]
  refine Submodule.subset_span ⟨_, ⟨isMulticurve_puncturedTorus_graph
    ⟨fun z : Circle => -z, continuous_neg⟩ (Circle.neg_ne_self 1), ?_⟩, rfl⟩
  refine sum_geometricIntersection_puncturedTorus_graph_le (fun z : Circle => -z)
    (m := 1) (n := 0) ?_ ?_
  · have : {z : Circle | -z = 1} = {-1} := by
      ext z
      simp [neg_eq_iff_eq_neg]
    rw [this, encard_singleton]
    rfl
  · have : {z : Circle | -z = z} = ∅ := by
      ext z
      simpa using Circle.neg_ne_self z
    rw [this, encard_empty]
    exact zero_le

open Classical in
/-- The class of the curve `x₁ = -x₂⁻¹` of the once-punctured torus, of coordinates `1`, `1`,
`2`, lies in the term `F_4` of the filtration associated to the three edges of the ideal
triangulation. -/
theorem curveClass_puncturedTorusMulticurve_one_neg_one_mem_intersectionFiltration_four :
    curveClass o R A (puncturedTorusMulticurve (1, -1)) ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 4 := by
  rw [puncturedTorusMulticurve_one_neg_one]
  refine Submodule.subset_span ⟨_, ⟨isMulticurve_puncturedTorus_graph
    ⟨fun z : Circle => -z⁻¹, by fun_prop⟩ ?_, ?_⟩, rfl⟩
  · show -(1 : Circle)⁻¹ ≠ 1
    rw [inv_one]
    exact Circle.neg_ne_self 1
  refine sum_geometricIntersection_puncturedTorus_graph_le (fun z : Circle => -z⁻¹)
    (m := 1) (n := 2) ?_ ?_
  · have : {z : Circle | -z⁻¹ = 1} = {-1} := by
      ext z
      constructor
      · intro h
        have h' : -z⁻¹ = 1 := h
        rw [neg_eq_iff_eq_neg] at h'
        show z = -1
        rw [← inv_inv z, h', inv_neg, inv_one]
      · intro h
        have h' : z = -1 := h
        show -z⁻¹ = 1
        rw [h', inv_neg, inv_one, neg_neg]
    rw [this, encard_singleton]
    rfl
  · refine (encard_le_encard ?_).trans (encard_zpow_eq_neg_one_le 2)
    intro z hz
    have hz' : -z⁻¹ = z := hz
    have h2 : z * z = -1 := by
      nth_rewrite 1 [← hz']
      rw [neg_mul, inv_mul_cancel]
    show z ^ (2 : ℤ) = -1
    rw [zpow_ofNat, pow_two, h2]

open Classical in
/-- **A product in the filtration of the ideal triangulation.**  In the skein algebra of the
once-punctured torus, for every orientation, the product of the classes of the curves
`Circle × {-1}` and `{-1} × Circle`, which lie in the term `F_2` of the filtration associated
to the three edges of the ideal triangulation, lies in the term `F_4`: it is a combination of
the classes of the curves `x₁ = -x₂` and `x₁ = -x₂⁻¹` obtained by resolving the crossing. -/
theorem curveClass_neg_meridian_mul_neg_longitude_mem_intersectionFiltration_four :
    curveClass o R A {x : puncturedTorus | (x : Circle × Circle).2 = -1} *
        curveClass o R A {x : puncturedTorus | (x : Circle × Circle).1 = -1} ∈
      intersectionFiltration o R A
        (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 4 := by
  have h10 : puncturedTorusMulticurve (1, 0) =
      {x : puncturedTorus | (x : Circle × Circle).2 = -1} := by
    ext x
    show (x : Circle × Circle).1 ^ (0 : ℤ) = -(x : Circle × Circle).2 ^ (1 : ℤ) ↔
      (x : Circle × Circle).2 = -1
    rw [zpow_zero, zpow_one]
    constructor
    · intro h
      rw [← neg_neg (x : Circle × Circle).2, ← h]
    · intro h
      rw [h, neg_neg]
  have hplus := curveClass_puncturedTorusMulticurve_one_one_mem_intersectionFiltration_two o R A
  have hminus :=
    curveClass_puncturedTorusMulticurve_one_neg_one_mem_intersectionFiltration_four o R A
  have hmono : intersectionFiltration o R A
      (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 2 ≤
        intersectionFiltration o R A
          (Finset.univ.image IdealTriangulation.puncturedTorus.edgeSet) 4 := by
    refine Submodule.span_mono (image_mono ?_)
    rintro α ⟨hα, h⟩
    exact ⟨hα, h.trans (by norm_num)⟩
  obtain ⟨ε, hε⟩ := Punctured.exists_isSignOf (o' := o)
  obtain ⟨c, hmul, -⟩ := Punctured.exists_unit_slopeClass_relations_of_sign R A hε
  have h := hmul (1, 0) (0, 1) (by norm_num)
  rw [← h10, ← puncturedTorusMulticurve_zero_one,
    curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (1, 0)) isCoprime_one_left,
    curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (0, 1)) isCoprime_one_right, h]
  rcases hε.eq_one_or_eq_neg_one with rfl | rfl
  · have e1 : ((1 : ℤ), (0 : ℤ)) + (1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, 1) := by simp
    have e2 : ((1 : ℤ), (0 : ℤ)) - (1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, -1) := by simp
    rw [e1, e2,
      ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (1, 1)) isCoprime_one_left,
      ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (1, -1)) isCoprime_one_left]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmono hplus))
      (Submodule.smul_mem _ _ hminus)
  · have e1 : ((1 : ℤ), (0 : ℤ)) + (-1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, -1) := by simp
    have e2 : ((1 : ℤ), (0 : ℤ)) - (-1 : ℤ) • ((0 : ℤ), (1 : ℤ)) = (1, 1) := by simp
    rw [e1, e2,
      ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (1, 1)) isCoprime_one_left,
      ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A (u := (1, -1)) isCoprime_one_left]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hminus)
      (Submodule.smul_mem _ _ (hmono hplus))

end Skein
