/-
The signs of the tetrahedra of an ordered triangulation across the face pairings.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Ptolemy.InteriorEquivalence
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Canon.Ptolemy.Signs

/-!
# The signs are opposite across a face pairing

Let an ordered gluing be mapped injectively, off its vertices, into an oriented 3-manifold. Near
the centre of a common face two tetrahedra are parametrised by one map, the coordinates of the
second being an affine function of those of the first on the far side of the face; this map is
injective, so its local sign is constant, and the affine function has determinant
`-(-1) ^ (a + b)` for the face `a` glued to the face `b`, the vertex map being increasing.

## Main results

* `Ptolemy.HasSigns.eq_one_or_neg_one`: the signs are `1` and `-1`.
* `Ptolemy.HasSigns.partner_eq_neg`, `Ptolemy.HasSigns.partner_eq_neg_complementMap`: the induced
  signs of two paired faces are opposite.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold

universe u v

namespace Ptolemy

/-- The multiple of the coordinate at `a` added to the coordinate at `c` when a point is
reflected in the face `a`. -/
def reflectShear (a c : Fin 4) : ℤ :=
  if c = a then -2 else if c = a + 1 then 2 else 0

/-- The linear part of `reflectThrough` in the coordinates at the labels `1, 2, 3`. -/
def reflectMatrix (σ : Equiv.Perm (Fin 4)) (a : Fin 4) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (if σ.symm i.succ = j.succ then 1 else if σ.symm i.succ = 0 then -1 else 0) +
      reflectShear a (σ.symm i.succ) * (if a = j.succ then 1 else if a = 0 then -1 else 0)

lemma det_reflectMatrix : ∀ (σ : Equiv.Perm (Fin 4)) (a : Fin 4),
    (∀ b c, b ≠ a → c ≠ a → b < c → σ b < σ c) →
      (reflectMatrix σ a).det = -(-1) ^ ((a : ℕ) + (σ a : ℕ)) := by
  simp only [Matrix.det_fin_three]
  decide +kernel

/-- The coordinates in the partner tetrahedron of a point with coordinates `x`, reflected in the
face `a` and relabelled by `σ`. -/
def reflectCoord (σ : Equiv.Perm (Fin 4)) (a : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => x (σ.symm i) + reflectShear a (σ.symm i) * x a

/-- The affine map `reflectCoord` in the coordinates at the labels `1, 2, 3`. -/
def reflectThrough (σ : Equiv.Perm (Fin 4)) (a : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => reflectCoord σ a (simplexPoint y) i.succ

variable {σ : Equiv.Perm (Fin 4)} {a : Fin 4}

lemma reflectCoord_apply (x : Fin 4 → ℝ) (c : Fin 4) :
    reflectCoord σ a x (σ c) = x c + reflectShear a c * x a := by
  simp [reflectCoord]

lemma reflectCoord_self (x : Fin 4 → ℝ) : reflectCoord σ a x (σ a) = -x a := by
  rw [reflectCoord_apply, reflectShear, if_pos rfl]
  push_cast
  ring

lemma reflectCoord_of_eq_zero {x : Fin 4 → ℝ} (h : x a = 0) :
    reflectCoord σ a x = x ∘ σ.symm :=
  funext fun i => by simp [reflectCoord, h]

lemma reflectCoord_injective : Function.Injective (reflectCoord σ a) := fun x z h => by
  have ha : x a = z a := by
    have := congrFun h (σ a)
    rwa [reflectCoord_self, reflectCoord_self, neg_inj] at this
  funext c
  have := congrFun h (σ c)
  rw [reflectCoord_apply, reflectCoord_apply, ha] at this
  exact add_right_cancel this

lemma sum_simplexPoint (y : EuclideanSpace ℝ (Fin 3)) : ∑ i, simplexPoint y i = 1 := by
  simp [simplexPoint, Fin.sum_univ_succ]

lemma sum_reflectCoord (x : Fin 4 → ℝ) : ∑ i, reflectCoord σ a x i = ∑ i, x i := by
  have h : ∑ c, reflectShear a c = 0 :=
    (by decide : ∀ b : Fin 4, ∑ c, reflectShear b c = 0) a
  rw [← Equiv.sum_comp σ (reflectCoord σ a x)]
  simp only [reflectCoord_apply]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul,
    add_zero]

lemma simplexPoint_toLp {x : Fin 4 → ℝ} (h : ∑ i, x i = 1) :
    simplexPoint (WithLp.toLp 2 fun i => x i.succ) = x := by
  funext c
  refine Fin.cases ?_ (fun j => ?_) c
  · rw [Fin.sum_univ_succ] at h
    show 1 - ∑ i : Fin 3, x i.succ = x 0
    linarith
  · simp [simplexPoint]

lemma simplexPoint_reflectThrough (y : EuclideanSpace ℝ (Fin 3)) :
    simplexPoint (reflectThrough σ a y) = reflectCoord σ a (simplexPoint y) :=
  simplexPoint_toLp (by rw [sum_reflectCoord, sum_simplexPoint])

lemma simplexPoint_injective : Function.Injective simplexPoint := fun y z h => by
  ext i
  simpa [simplexPoint] using congrFun h i.succ

lemma simplexPoint_apply (y : EuclideanSpace ℝ (Fin 3)) (c : Fin 4) :
    simplexPoint y c = (if c = 0 then 1 else 0) +
      ∑ j : Fin 3, ((if c = j.succ then 1 else if c = 0 then -1 else 0 : ℤ) : ℝ) * y j := by
  refine Fin.cases ?_ (fun i => ?_) c
  · simp [simplexPoint, (Fin.succ_ne_zero _).symm, sub_eq_add_neg]
  · simp [simplexPoint]

lemma continuous_simplexPoint : Continuous simplexPoint := by
  unfold simplexPoint
  fun_prop

lemma simplexPoint_combination (y z : EuclideanSpace ℝ (Fin 3)) {r s : ℝ} (h : r + s = 1)
    (c : Fin 4) :
    simplexPoint (r • y + s • z) c = r * simplexPoint y c + s * simplexPoint z c := by
  refine Fin.cases ?_ (fun j => ?_) c
  · simp [simplexPoint, Fin.sum_univ_three]
    linear_combination (-1 : ℝ) * h
  · simp [simplexPoint]

/-- The linear part of `reflectThrough`. -/
def reflectLinear (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) ((reflectMatrix σ a).map (Int.castRingHom ℝ))

lemma reflectThrough_eq (y : EuclideanSpace ℝ (Fin 3)) :
    reflectThrough σ a y = reflectLinear σ a y + reflectThrough σ a 0 := by
  ext i
  simp only [reflectThrough, reflectLinear, PiLp.add_apply,
    Matrix.ofLp_toEuclideanCLM, reflectCoord, simplexPoint_apply, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct, Matrix.map_apply, reflectMatrix,
    Matrix.of_apply, map_add, map_mul, eq_intCast]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

lemma det_reflectLinear :
    (reflectLinear σ a).det = ((reflectMatrix σ a).det : ℝ) := by
  rw [reflectLinear, Matrix.det_toEuclideanCLM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- The open tetrahedron. -/
def openTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i, 0 < simplexPoint y i}

/-- A convex neighbourhood of the centre of the face `a`. -/
def faceNhd (a : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | -(1 / 24) < simplexPoint y a ∧ simplexPoint y a < 1 / 24 ∧
    ∀ c, c ≠ a → 1 / 6 < simplexPoint y c}

lemma isOpen_openTetrahedron : IsOpen openTetrahedron := by
  simp only [openTetrahedron, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_simplexPoint)

lemma convex_openTetrahedron : Convex ℝ openTetrahedron := by
  intro y hy z hz r s hr hs hrs i
  rw [simplexPoint_combination _ _ hrs]
  exact convex_Ioi (0 : ℝ) (hy i) (hz i) hr hs hrs

lemma isOpen_faceNhd : IsOpen (faceNhd a) := by
  simp only [faceNhd, ofPred_and, ofPred_forall]
  have h : ∀ c, Continuous fun y => simplexPoint y c :=
    fun c => (continuous_apply c).comp continuous_simplexPoint
  exact (isOpen_lt continuous_const (h a)).inter ((isOpen_lt (h a) continuous_const).inter
    (isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (h c)))

lemma convex_faceNhd : Convex ℝ (faceNhd a) := by
  intro y ⟨hy1, hy2, hy3⟩ z ⟨hz1, hz2, hz3⟩ r s hr hs hrs
  simp only [faceNhd, mem_ofPred_eq, simplexPoint_combination _ _ hrs]
  exact ⟨convex_Ioi (-(1 / 24) : ℝ) (x := simplexPoint y a) hy1
      (y := simplexPoint z a) hz1 hr hs hrs,
    convex_Iio (1 / 24 : ℝ) (x := simplexPoint y a) hy2 (y := simplexPoint z a) hz2 hr hs hrs,
    fun c hc => convex_Ioi (1 / 6 : ℝ) (x := simplexPoint y c) (hy3 c hc)
      (y := simplexPoint z c) (hz3 c hc) hr hs hrs⟩

/-- The point of the segment through the centre of the face `a` with coordinate `s` at `a`. -/
def nearFacePoint (a : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => if i.succ = a then s else (1 - s) / 3

lemma simplexPoint_nearFacePoint (s : ℝ) :
    simplexPoint (nearFacePoint a s) = fun c => if c = a then s else (1 - s) / 3 :=
  simplexPoint_toLp (x := fun c => if c = a then s else (1 - s) / 3)
    (by fin_cases a <;> simp [Fin.sum_univ_four] <;> ring)

lemma nearFacePoint_mem {s : ℝ} (h : -(1 / 24) < s) (h' : s < 1 / 24) :
    nearFacePoint a s ∈ faceNhd a := by
  simp only [faceNhd, mem_ofPred_eq, simplexPoint_nearFacePoint, if_true]
  exact ⟨h, h', fun c hc => by rw [if_neg hc]; linarith⟩

/-- The map of a tetrahedron is defined by `ι` on the closed tetrahedron less its vertices. -/
lemma mem_stdSimplex_ne_one {x : Fin 4 → ℝ} (h : ∑ i, x i = 1) (h0 : ∀ i, 0 ≤ x i)
    (h2 : ∀ i, ∃ j, j ≠ i ∧ 0 < x j) : x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, x i ≠ 1 := by
  refine ⟨⟨h0, h⟩, fun i hi => ?_⟩
  obtain ⟨j, hj, hpos⟩ := h2 i
  have := Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) h0
  rw [Finset.sum_pair hj.symm, h, hi] at this
  linarith

lemma exists_ne_of_forall_ne {x : Fin 4 → ℝ} {b : Fin 4} (h : ∀ c, c ≠ b → 0 < x c) (i : Fin 4) :
    ∃ j, j ≠ i ∧ 0 < x j := by
  obtain ⟨j, hj, hjb⟩ :=
    (by decide : ∀ i b : Fin 4, ∃ j : Fin 4, j ≠ i ∧ j ≠ b) i b
  exact ⟨j, hj, h j hjb⟩

lemma mem_domain_of_mem_openTetrahedron {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ openTetrahedron) :
    simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1 :=
  mem_stdSimplex_ne_one (sum_simplexPoint y) (fun i => (hy i).le)
    (exists_ne_of_forall_ne (b := 0) fun c _ => hy c)

lemma mem_domain_of_nonneg {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ faceNhd a)
    (h : 0 ≤ simplexPoint y a) :
    simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1 := by
  refine mem_stdSimplex_ne_one (sum_simplexPoint y) (fun c => ?_)
    (exists_ne_of_forall_ne (b := a) fun c hc => lt_trans (by norm_num) (hy.2.2 c hc))
  rcases eq_or_ne c a with rfl | hc
  · exact h
  · exact le_trans (by norm_num) (hy.2.2 c hc).le

/-- Near the centre of the face the reflected coordinates at the three other labels are
positive, away from `0`. -/
lemma lt_reflectCoord {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ faceNhd a) {c : Fin 4}
    (hc : c ≠ a) : 1 / 24 < reflectCoord σ a (simplexPoint y) (σ c) := by
  obtain ⟨h1, h2, h3⟩ := hy
  have := h3 c hc
  rw [reflectCoord_apply, reflectShear, if_neg hc]
  split_ifs <;> push_cast <;> linarith

lemma mem_domain_reflectThrough {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ faceNhd a)
    (h : simplexPoint y a ≤ 0) :
    simplexPoint (reflectThrough σ a y) ∈ stdSimplex ℝ (Fin 4) ∧
      ∀ i, simplexPoint (reflectThrough σ a y) i ≠ 1 := by
  refine mem_stdSimplex_ne_one (sum_simplexPoint _) (fun i => ?_)
    (exists_ne_of_forall_ne (b := σ a) fun i hi => ?_)
  · obtain ⟨c, rfl⟩ := σ.surjective i
    rw [simplexPoint_reflectThrough]
    rcases eq_or_ne c a with rfl | hc
    · rw [reflectCoord_self]; linarith
    · exact le_trans (by norm_num) (lt_reflectCoord hy hc).le
  · obtain ⟨c, rfl⟩ := σ.surjective i
    rw [simplexPoint_reflectThrough]
    exact lt_trans (by norm_num) (lt_reflectCoord hy fun e => hi (by rw [e]))

lemma reflectThrough_mem_openTetrahedron {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ faceNhd a)
    (h : simplexPoint y a < 0) : reflectThrough σ a y ∈ openTetrahedron := fun i => by
  obtain ⟨c, rfl⟩ := σ.surjective i
  rw [simplexPoint_reflectThrough]
  rcases eq_or_ne c a with rfl | hc
  · rw [reflectCoord_self]; linarith
  · exact lt_trans (by norm_num) (lt_reflectCoord hy hc)

variable {M : Type u} [TopologicalSpace M] {τ : Type v} (g : TetrahedralGluing τ)
  (ι : C(↥(g.idealVerticesᶜ), M))

lemma tetrahedronMap_of_mem {t : τ} {y : EuclideanSpace ℝ (Fin 3)}
    (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1) :
    tetrahedronMap g ι t y = ι ⟨Quot.mk _ ⟨t, ⟨simplexPoint y, h.1⟩⟩,
      TetrahedralGluing.not_mem_idealVertices g h.2⟩ := by
  rw [tetrahedronMap, dif_pos h]

lemma continuousOn_tetrahedronMap (t : τ) : ContinuousOn (tetrahedronMap g ι t)
    {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let K := {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1}
  let e : K → ↥(g.idealVerticesᶜ) := fun y => ⟨Quot.mk _ ⟨t, ⟨simplexPoint y, y.2.1⟩⟩,
    TetrahedralGluing.not_mem_idealVertices g y.2.2⟩
  have he : Continuous e := Continuous.subtype_mk (continuous_quot_mk.comp
    ((continuous_sigmaMk (i := t) (σ := fun _ : τ => ↥(stdSimplex ℝ (Fin 4)))).comp
      ((continuous_simplexPoint.comp continuous_subtype_val).subtype_mk fun y : K => y.2.1)))
    fun y => TetrahedralGluing.not_mem_idealVertices g y.2.2
  exact (ι.continuous.comp he).congr fun y => (tetrahedronMap_of_mem g ι y.2).symm

variable {g ι} (hι : Function.Injective ι)
include hι

lemma mk_eq_of_tetrahedronMap_eq {t t' : τ} {y y' : EuclideanSpace ℝ (Fin 3)}
    (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1)
    (h' : simplexPoint y' ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y' i ≠ 1)
    (e : tetrahedronMap g ι t y = tetrahedronMap g ι t' y') :
    (Quot.mk _ ⟨t, ⟨simplexPoint y, h.1⟩⟩ : g.space) =
      Quot.mk _ ⟨t', ⟨simplexPoint y', h'.1⟩⟩ := by
  rw [tetrahedronMap_of_mem g ι h, tetrahedronMap_of_mem g ι h'] at e
  exact congrArg Subtype.val (hι e)

/-- A point of an open tetrahedron has the image of no other point. -/
lemma eq_of_tetrahedronMap_eq {t t' : τ} {y y' : EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i, simplexPoint y i ≠ 0)
    (h : simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1)
    (h' : simplexPoint y' ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y' i ≠ 1)
    (e : tetrahedronMap g ι t y = tetrahedronMap g ι t' y') : t = t' ∧ y = y' := by
  have h1 := TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨t, ⟨simplexPoint y, h.1⟩⟩) hy
    (mk_eq_of_tetrahedronMap_eq hι h h' e)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
  exact ⟨rfl, simplexPoint_injective (congrArg Subtype.val (eq_of_heq h2))⟩

lemma injOn_tetrahedronMap (t : τ) : InjOn (tetrahedronMap g ι t) openTetrahedron :=
  fun _ hy _ hz e => (eq_of_tetrahedronMap_eq hι (fun i => (hy i).ne')
    (mem_domain_of_mem_openTetrahedron hy) (mem_domain_of_mem_openTetrahedron hz) e).2

omit hι in
variable (g ι) in
/-- The two tetrahedra at a face in the coordinates of the first. -/
def pairMap (f : τ × Fin 4) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if 0 ≤ simplexPoint y f.2 then tetrahedronMap g ι f.1 y
  else tetrahedronMap g ι (g.partner f).1 (reflectThrough (g.vertexMap f) f.2 y)

omit hι in
lemma continuousOn_pairMap (f : τ × Fin 4) : ContinuousOn (pairMap g ι f) (faceNhd f.2) := by
  have hx : Continuous fun y => simplexPoint y f.2 :=
    (continuous_apply _).comp continuous_simplexPoint
  refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
  · have h0 : simplexPoint y f.2 = 0 :=
      ((frontier_le_subset_eq continuous_const hx) hy.2).symm
    have h' := mem_domain_reflectThrough (σ := g.vertexMap f) hy.1 h0.le
    rw [tetrahedronMap_of_mem g ι (mem_domain_of_nonneg hy.1 h0.ge),
      tetrahedronMap_of_mem g ι h']
    refine congrArg ι (Subtype.ext (Quot.sound ⟨f.2, h0, rfl, fun c => ?_⟩))
    show simplexPoint (reflectThrough (g.vertexMap f) f.2 y) (g.vertexMap f c) = _
    rw [simplexPoint_reflectThrough, reflectCoord_of_eq_zero h0]
    exact congrArg _ ((g.vertexMap f).symm_apply_apply c)
  · refine (continuousOn_tetrahedronMap g ι f.1).mono fun y hy => ?_
    exact mem_domain_of_nonneg hy.1 ((isClosed_le continuous_const hx).closure_subset hy.2)
  · refine (continuousOn_tetrahedronMap g ι _).comp ?_ fun y hy => ?_
    · exact (((reflectLinear (g.vertexMap f) f.2).continuous.add continuous_const).congr
        fun y => (reflectThrough_eq y).symm).continuousOn
    · refine mem_domain_reflectThrough hy.1 ?_
      have hsub : closure {z | ¬0 ≤ simplexPoint z f.2} ⊆ {z | simplexPoint z f.2 ≤ 0} :=
        closure_minimal (fun z hz => le_of_not_ge hz) (isClosed_le hx continuous_const)
      exact hsub hy.2

lemma injOn_pairMap (f : τ × Fin 4) : InjOn (pairMap g ι f) (faceNhd f.2) := by
  intro y hy z hz e
  have key : ∀ y z : EuclideanSpace ℝ (Fin 3), y ∈ faceNhd f.2 → z ∈ faceNhd f.2 →
      0 ≤ simplexPoint y f.2 → simplexPoint z f.2 < 0 →
      tetrahedronMap g ι f.1 y ≠
        tetrahedronMap g ι (g.partner f).1 (reflectThrough (g.vertexMap f) f.2 z) := by
    intro y z hy hz hy0 hz0 e
    have hR := reflectThrough_mem_openTetrahedron (σ := g.vertexMap f) hz hz0
    obtain ⟨ht, hy'⟩ := eq_of_tetrahedronMap_eq hι (fun i => (hR i).ne')
      (mem_domain_of_mem_openTetrahedron hR) (mem_domain_of_nonneg hy hy0) e.symm
    obtain ⟨c, hc⟩ := (g.vertexMap f).surjective f.2
    have hca : c ≠ f.2 := fun hca => g.partner_ne f (Prod.ext ht
      ((g.vertexMap_self f).symm.trans (hca ▸ hc)))
    have h1 := lt_reflectCoord (σ := g.vertexMap f) hz hca
    rw [← simplexPoint_reflectThrough, hc, hy'] at h1
    linarith [hy.2.1]
  unfold pairMap at e
  split_ifs at e with hy0 hz0 hz0
  · have hy' := mem_domain_of_nonneg hy hy0
    have hz' := mem_domain_of_nonneg hz hz0
    by_cases hy1 : simplexPoint y f.2 = 0
    · by_cases hz1 : simplexPoint z f.2 = 0
      · refine simplexPoint_injective (congrArg Subtype.val
          (TetrahedralGluing.eq_of_mk_eq_of_face (x := ⟨_, hy'.1⟩) (y := ⟨_, hz'.1⟩)
            (a := f.2) (fun c => ⟨fun h0 => ?_, fun hc => hc ▸ hy1⟩) hz1
            (mk_eq_of_tetrahedronMap_eq hι hy' hz' e)))
        by_contra hc
        exact absurd h0 (ne_of_gt (lt_trans (by norm_num) (hy.2.2 c hc)))
      · refine ((eq_of_tetrahedronMap_eq hι (fun c => ?_) hz' hy' e.symm).2).symm
        rcases eq_or_ne c f.2 with rfl | hc
        · exact hz1
        · exact ne_of_gt (lt_trans (by norm_num) (hz.2.2 c hc))
    · refine (eq_of_tetrahedronMap_eq hι (fun c => ?_) hy' hz' e).2
      rcases eq_or_ne c f.2 with rfl | hc
      · exact hy1
      · exact ne_of_gt (lt_trans (by norm_num) (hy.2.2 c hc))
  · exact absurd e (key y z hy hz hy0 (not_le.1 hz0))
  · exact absurd e.symm (key z y hz hy hz0 (not_le.1 hy0))
  · have hy' := reflectThrough_mem_openTetrahedron (σ := g.vertexMap f) hy (not_le.1 hy0)
    have hz' := reflectThrough_mem_openTetrahedron (σ := g.vertexMap f) hz (not_le.1 hz0)
    have h1 := congrArg simplexPoint (injOn_tetrahedronMap hι _ hy' hz' e)
    rw [simplexPoint_reflectThrough, simplexPoint_reflectThrough] at h1
    exact simplexPoint_injective (reflectCoord_injective h1)

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {ε : τ → ℤ}

omit hι in
/-- The signs of the tetrahedra are `1` and `-1`. -/
theorem HasSigns.eq_one_or_neg_one (hε : HasSigns o g ι ε) (t : τ) : ε t = 1 ∨ ε t = -1 :=
  (hε.sign t).eq_one_or_neg_one

/-- The sign of a tetrahedron is the sign at each point of the open tetrahedron. -/
lemma HasSigns.hasLocalSign (hε : HasSigns o g ι ε) (t : τ) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ openTetrahedron) : o.HasLocalSign (tetrahedronMap g ι t) y (ε t) :=
  (hε.sign t).of_isPreconnected (by norm_num) isOpen_openTetrahedron
    ((continuousOn_tetrahedronMap g ι t).mono fun _ => mem_domain_of_mem_openTetrahedron)
    (injOn_tetrahedronMap hι t) convex_openTetrahedron.isPreconnected subset_rfl
    (fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i) hy

/-- Two faces that are glued have opposite induced signs. -/
theorem HasSigns.partner_eq_neg (hord : g.IsOrdered) (hε : HasSigns o g ι ε) (f : τ × Fin 4) :
    ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) := by
  set σ := g.vertexMap f with hσ
  have hdet := det_reflectMatrix σ f.2 (hord f)
  rw [g.vertexMap_self f] at hdet
  set a := f.2 with ha
  set D := reflectLinear σ a with hD
  have hD' : D.det = ((-(-1) ^ ((a : ℕ) + ((g.partner f).2 : ℕ)) : ℤ) : ℝ) := by
    rw [hD, det_reflectLinear, hdet]
  set d : ℤ := -(-1) ^ ((a : ℕ) + ((g.partner f).2 : ℕ)) with hd
  have hd1 : d = 1 ∨ d = -1 := by
    rcases neg_one_pow_eq_or ℤ ((a : ℕ) + ((g.partner f).2 : ℕ)) with h | h <;> simp [d, h]
  have hne : D.det ≠ 0 := by
    rw [hD']
    rcases hd1 with h | h <;> norm_num [h]
  let L := D.toContinuousLinearEquivOfDetNeZero hne
  -- the sign on the far side
  set q := nearFacePoint a (-(1 / 48)) with hq
  have hqN : q ∈ faceNhd a := nearFacePoint_mem (by norm_num) (by norm_num)
  have hqa : simplexPoint q a = -(1 / 48) := by simp [hq, simplexPoint_nearFacePoint]
  have hfar := hε.hasLocalSign hι (g.partner f).1
    (reflectThrough_mem_openTetrahedron (σ := σ) hqN (by rw [hqa]; norm_num))
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign (pairMap g ι f) q (d * ε (g.partner f).1) := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add (d := d) L _ ?_ hfar).congr ?_
    · have e : LinearMap.det L.toLinearEquiv.toLinearMap = (d : ℝ) := hD'
      rcases hd1 with h | h
      · exact Or.inl ⟨h, by rw [e, h]; norm_num⟩
      · exact Or.inr ⟨h, by rw [e, h]; norm_num⟩
    · have hev : ∀ᶠ w in 𝓝 q, simplexPoint w a < 0 :=
        ((continuous_apply a).comp continuous_simplexPoint).continuousAt.eventually
          (gt_mem_nhds (by show simplexPoint q a < 0; rw [hqa]; norm_num))
      filter_upwards [hev] with w hw
      rw [pairMap, ← ha, if_neg hw.not_ge, ← hσ, reflectThrough_eq w]
      rfl
  -- the sign on the near side
  set p := nearFacePoint a (1 / 48) with hp
  have hpN : p ∈ faceNhd a := nearFacePoint_mem (by norm_num) (by norm_num)
  have hpT : p ∈ openTetrahedron := fun i => by
    rw [hp, simplexPoint_nearFacePoint]
    dsimp only
    split_ifs <;> norm_num
  have hsp : o.HasLocalSign (pairMap g ι f) p (ε f.1) := by
    refine (hε.hasLocalSign hι f.1 hpT).congr ?_
    filter_upwards [isOpen_openTetrahedron.mem_nhds hpT] with w hw
    rw [pairMap, if_pos (hw _).le]
  have hkey := hsp.unique isOpen_faceNhd (continuousOn_pairMap f) (injOn_pairMap hι f) hpN
    (hsq.of_isPreconnected (by norm_num) isOpen_faceNhd (continuousOn_pairMap f)
      (injOn_pairMap hι f) convex_faceNhd.isPreconnected subset_rfl hqN hpN)
  rw [hkey, hd, pow_add]
  have hsq1 : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
  linear_combination (-ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ)) * hsq1

omit hι in
/-- Two faces that are glued have opposite induced signs, for a triangulation of a manifold with
collapsed boundary. -/
theorem HasSigns.partner_eq_neg_complementMap {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    {o' : Manifold.Orientation (𝓡∂ 3) N} {g' : TetrahedralGluing τ} (hord : g'.IsOrdered)
    {h : g'.space ≃ₜ BoundaryCollapse N}
    {hcone : BoundaryCollapse.conePoints N ⊆ h '' g'.idealVertices}
    (hε : HasSigns o' g' (g'.complementMap h hcone) ε) (f : τ × Fin 4) :
    ε (g'.partner f).1 * (-1) ^ ((g'.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) :=
  hε.partner_eq_neg (g'.isEmbedding_complementMap h hcone).injective hord f

end Ptolemy

end
