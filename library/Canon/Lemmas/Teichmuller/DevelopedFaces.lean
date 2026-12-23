/-
A developing map glued from developed faces.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Teichmuller.KleinFace
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# Developing maps glued from developed faces

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles in which no
edge is a side three times: in the applications, the family of the lifted faces of an ideal
triangulation in a covering space.  Suppose that every triangle `p` is mapped to the hyperbolic
plane by a map `face p`, that for every side `k` a Möbius transformation `nrm p k` turns `face p`
into a parametrisation of the standard ideal triangle which sends the side `k` to the half-line
from `0` to `∞`, that the maps of two triangles agree at the glued points of their sides, and
that the normal positions of two triangles glued along a side differ by `z ↦ - x / z`, for a
positive number `x` attached to the edge (`Teichmuller.IsDevelopedFamily`).

Then the maps `face p` glue to a continuous map of the glued space to the hyperbolic plane which
is injective near every point: the two triangles next to an edge are developed on the two sides
of a geodesic.  In the normal position of a triangle at one of its sides, the triangle glued to
it along this side is developed onto the ideal triangle with vertices `0`, `x`, `∞`.

## Main definitions and statements

* `Teichmuller.IsDevelopedFamily side face nrm x`: the hypotheses on the developed faces.
* `Teichmuller.IsDevelopedFamily.dev`: the glued map; `continuous_dev`, `exists_injOn_dev`.
* `Teichmuller.IsDevelopedFamily.isStandardFace_dev`,
  `Teichmuller.IsDevelopedFamily.range_dev_adjacent`: the normal positions of a triangle and of
  its neighbour across a side.
* `Teichmuller.IsDevelopedFamily.developedFaces`: the two conditions on the lifted faces of an
  ideal triangulation covered by the glued space.
* `Teichmuller.isStandardFace_triNorm_smul`, `Teichmuller.range_triNorm_smul_adjacent`: the
  normal positions of an ideal triangle given by three vectors of the plane, in its
  parametrisation by quadratic forms, and of a second one across a side.
* `Teichmuller.isDevelopedFamily_kleinFace`: a family of developed faces from vectors.
-/

open UpperHalfPlane Topology Surface Surface.IdealRealization
open scoped MatrixGroups

namespace Teichmuller

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A family of developed faces, for a labelling `side` of the sides of a family of ideal
triangles: every triangle `p` has a continuous map `face p` to the hyperbolic plane; for every
side `k` the Möbius transformation `nrm p k` turns it into a parametrisation of the standard
ideal triangle which puts the vertex `k` at `0` and the vertex `k + 1` at `∞`, and only the points
of the side `k` go to the half-line from `0` to `∞`; when the side `k` of `p` and the side `l` of
`q` are two different sides with the same label, the number `x` of this label is positive and
the normal positions differ by `z ↦ - x / z`; and the maps agree on glued points. -/
structure IsDevelopedFamily (side : F → Fin 3 → E) (face : F → idealTriangle → ℍ)
    (nrm : F → Fin 3 → SL(2, ℝ)) (x : E → ℝ) : Prop where
  continuous : ∀ p, Continuous (face p)
  standard : ∀ p k, IsStandardFace (fun y => nrm p k • face p y) k
  side_of_re : ∀ p k (y : idealTriangle), ((nrm p k • face p y : ℍ) : ℂ).re = 0 →
    (y : Fin 3 → ℝ) (k + 2) = 0
  transition : ∀ p k q l, (p, k) ≠ (q, l) → side p k = side q l → 0 < x (side p k) ∧
    ∀ z : ℍ, ((nrm p k • z : ℍ) : ℂ) = -(x (side p k) : ℂ) / ((nrm q l • z : ℍ) : ℂ)
  glue : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → face p.1 p.2 = face q.1 q.2

namespace IsDevelopedFamily

variable {face : F → idealTriangle → ℍ} {nrm : F → Fin 3 → SL(2, ℝ)} {x : E → ℝ}

/-- The map of the glued space to the hyperbolic plane glued from the developed faces. -/
def dev (h : IsDevelopedFamily side face nrm x) : IdealRealization side → ℍ :=
  lift face h.glue

/-- The glued map on the copy `p` of the triangle is the developed face `p`. -/
@[simp] theorem dev_mk (h : IsDevelopedFamily side face nrm x) (p : F) (y : idealTriangle) :
    h.dev (IdealRealization.mk side p y) = face p y :=
  rfl

/-- The glued map is continuous. -/
theorem continuous_dev (h : IsDevelopedFamily side face nrm x) : Continuous h.dev :=
  continuous_lift _ h.continuous

/-- The map of every triangle is injective. -/
theorem injective_face (h : IsDevelopedFamily side face nrm x) (p : F) :
    Function.Injective (face p) := by
  intro y y' hy
  exact (h.standard p 0).1 (by simp only [hy])

/-- In the normal position of a triangle at a side, the points of the triangle have non-positive
real part. -/
theorem re_nonpos (h : IsDevelopedFamily side face nrm x) (p : F) (k : Fin 3) (y : idealTriangle) :
    ((nrm p k • face p y : ℍ) : ℂ).re ≤ 0 := by
  have hm : nrm p k • face p y ∈ standardTriangle := by
    rw [← (h.standard p k).2.1]
    exact Set.mem_range_self y
  exact hm.2.1

/-- Two points of two triangles glued along a side which have the same image are glued. -/
theorem mk_eq_mk_of_adjacent (h : IsDevelopedFamily side face nrm x) {p q : F} {k l : Fin 3}
    (hne : (p, k) ≠ (q, l)) (hs : side p k = side q l) {y y' : idealTriangle}
    (hyy : face p y = face q y') :
    IdealRealization.mk side p y = IdealRealization.mk side q y' := by
  obtain ⟨hx, htr⟩ := h.transition p k q l hne hs
  have h1 := h.re_nonpos p k y
  have h2 := h.re_nonpos q l y'
  have e := htr (face p y)
  rw [hyy] at e h1
  have hn : 0 < Complex.normSq ((nrm q l • face q y' : ℍ) : ℂ) :=
    Complex.normSq_pos.2 (UpperHalfPlane.ne_zero _)
  have hre : ((nrm p k • face q y' : ℍ) : ℂ).re =
      -x (side p k) * ((nrm q l • face q y' : ℍ) : ℂ).re /
        Complex.normSq ((nrm q l • face q y' : ℍ) : ℂ) := by
    rw [e, Complex.div_re]
    simp
  have h3 : 0 ≤ -x (side p k) * ((nrm q l • face q y' : ℍ) : ℂ).re /
      Complex.normSq ((nrm q l • face q y' : ℍ) : ℂ) :=
    div_nonneg (by nlinarith) hn.le
  have z1 : ((nrm p k • face q y' : ℍ) : ℂ).re = 0 := le_antisymm h1 (hre ▸ h3)
  have z2 : ((nrm q l • face q y' : ℍ) : ℂ).re = 0 := by
    rw [z1] at hre
    have := hre.symm
    rw [div_eq_zero_iff] at this
    rcases this with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · exact h''
    · exact absurd h' hn.ne'
  -- the two points lie on the glued sides
  have s1 : (y : Fin 3 → ℝ) (k + 2) = 0 := h.side_of_re p k y (hyy ▸ z1)
  have s2 : (y' : Fin 3 → ℝ) (l + 2) = 0 := h.side_of_re q l y' z2
  obtain ⟨a0, a1⟩ := idealTriangle_pos_of_side y.2 s1
  have hsum := idealTriangle_sum y.2 k
  have hm : sideAt l ((y : Fin 3 → ℝ) k) ∈ idealTriangle :=
    sideAt_mem l a0 (by linarith)
  have hg : SideGlued side ⟨p, y⟩ ⟨q, ⟨_, hm⟩⟩ := by
    refine ⟨k, l, hne, hs, s1, sideAt_add_two l _, ?_, sideAt_add_one l _⟩
    change sideAt l ((y : Fin 3 → ℝ) k) l = (y : Fin 3 → ℝ) (k + 1)
    rw [sideAt_self]
    linarith
  have e2 : face q ⟨_, hm⟩ = face q y' := (h.glue _ _ hg).symm.trans hyy
  rw [← h.injective_face q e2]
  exact Quot.sound hg

/-- The glued map is injective near every point: on the interior of a triangle, and on the
neighbourhood of an edge formed by the points near the sides with this label. -/
theorem exists_injOn_dev (h : IsDevelopedFamily side face nrm x) (hs : SideLeTwo side)
    (a : IdealRealization side) : ∃ U ∈ 𝓝 a, Set.InjOn h.dev U := by
  obtain ⟨p, y, rfl⟩ := exists_rep a
  by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
  · refine ⟨faceNhd side p, (isOpen_faceNhd hs p).mem_nhds ⟨y, rfl, hpos⟩, ?_⟩
    rintro - ⟨y₁, rfl, -⟩ - ⟨y₂, rfl, -⟩ h12
    rw [dev_mk, dev_mk] at h12
    rw [h.injective_face p h12]
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (y : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg y.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    refine ⟨edgeNhd side (side p k),
      (isOpen_edgeNhd hs _).mem_nhds ⟨p, y, k, rfl, nearSide_of_side y.2 hk, rfl⟩, ?_⟩
    rintro - ⟨p₁, y₁, j₁, rfl, -, e₁⟩ - ⟨p₂, y₂, j₂, rfl, -, e₂⟩ h12
    rw [dev_mk, dev_mk] at h12
    by_cases hpj : (p₁, j₁) = (p₂, j₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hpj
      rw [h.injective_face p₁ h12]
    · exact h.mk_eq_mk_of_adjacent hpj (e₁.trans e₂.symm) h12

/-- The normal position of a triangle at its side `k`. -/
theorem isStandardFace_dev (h : IsDevelopedFamily side face nrm x) (p : F) (k : Fin 3) :
    IsStandardFace (fun y => nrm p k • h.dev (IdealRealization.mk side p y)) k :=
  h.standard p k

/-- In the normal position of a triangle at a side, the triangle glued to it along this side is
developed onto the ideal triangle with vertices `0`, `x`, `∞`, where `x` is the number of the
edge. -/
theorem range_dev_adjacent (h : IsDevelopedFamily side face nrm x) {p q : F} {k l : Fin 3}
    (hne : (p, k) ≠ (q, l)) (hs : side p k = side q l) :
    Set.range (fun y => nrm p k • h.dev (IdealRealization.mk side q y)) =
      shearedTriangle (x (side p k)) := by
  obtain ⟨hx, htr⟩ := h.transition p k q l hne hs
  have e : (fun y => nrm p k • h.dev (IdealRealization.mk side q y)) =
      fun y => shearInversion (x (side p k)) • (nrm q l • face q y) := by
    funext y
    apply UpperHalfPlane.ext
    rw [dev_mk, htr, shearInversion_smul_coe hx]
  rw [e]
  exact range_shearInversion_smul hx (h.standard q l).2.1

/-- **Shear parameters of a glued development.**  Let the glued space of a family of developed
faces cover a surface with an ideal triangulation `T`, the triangle `p` of the family lying over
the face `φ p` of `T`, and let the glued map be a developing map.  Choose a triangle `p₀ f` over
every face `f`, and suppose that whenever two different sides of faces of `T` lie on the same
edge, the triangle chosen over the first face is glued along its side to a triangle over the
second one, and the number of the glued edge is the number `x₀` of the edge of `T`.  Then the
developing map sends every lifted face of `T` onto an ideal triangle, and two lifted faces that
meet along an edge `e` onto two ideal triangles in the relative position given by `x₀ e`: these
are the two conditions on the lifted faces in the definition of the shear parameters. -/
theorem developedFaces {S F₀ E₀ : Type*} [TopologicalSpace S]
    (h : IsDevelopedFamily side face nrm x) {T : IdealTriangulation S F₀ E₀}
    {π : IdealRealization side → S} (hdev : IsDevelopment π h.dev) {φ : F → F₀}
    (hπ : ∀ p y, π (IdealRealization.mk side p y) = T.faceMap (φ p) y)
    (p₀ : F₀ → F) (hp₀ : ∀ f, φ (p₀ f) = f) {x₀ : E₀ → ℝ}
    (hadj : ∀ f f' k k', (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∃ q, φ q = f' ∧ (p₀ f, k) ≠ (q, k') ∧ side (p₀ f) k = side q k' ∧
        x (side (p₀ f) k) = x₀ (T.side f k)) :
    (∀ (f : F₀) (J : idealTriangle → IdealRealization side), IsFaceLift T π f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • h.dev (J y)) 0) ∧
    ∀ (f f' : F₀) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : idealTriangle → IdealRealization side,
        IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
          (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • h.dev (J y)) k ∧
          Set.range (fun y => g • h.dev (J' y)) = shearedTriangle (x₀ (T.side f k)) := by
  refine developedFaces_of_lifts hdev (fun f => IdealRealization.mk side (p₀ f))
    (fun f => ⟨continuous_mk side (p₀ f), fun y => by rw [hπ, hp₀]⟩)
    (fun f => ⟨nrm (p₀ f) 0, h.isStandardFace_dev (p₀ f) 0⟩) ?_
  intro f f' k k' hne hs
  obtain ⟨q, hq, hne', hs', hx⟩ := hadj f f' k k' hne hs
  have hm : sideAt k (1 / 2) ∈ idealTriangle := sideAt_mem k (by norm_num) (by norm_num)
  have hm' : sideAt k' (1 / 2) ∈ idealTriangle := sideAt_mem k' (by norm_num) (by norm_num)
  have hg : SideGlued side ⟨p₀ f, ⟨_, hm⟩⟩ ⟨q, ⟨_, hm'⟩⟩ := by
    refine ⟨k, k', hne', hs', sideAt_add_two k _, sideAt_add_two k' _, ?_, ?_⟩
    · change sideAt k' (1 / 2) k' = sideAt k (1 / 2) (k + 1)
      rw [sideAt_self, sideAt_add_one]
      norm_num
    · change sideAt k' (1 / 2) (k' + 1) = sideAt k (1 / 2) k
      rw [sideAt_self, sideAt_add_one]
      norm_num
  have hmk : IdealRealization.mk side (p₀ f) ⟨_, hm⟩ = IdealRealization.mk side q ⟨_, hm'⟩ :=
    Quot.sound hg
  have hface : T.faceMap f ⟨_, hm⟩ = T.faceMap f' ⟨_, hm'⟩ := by
    have e := congrArg π hmk
    rwa [hπ, hπ, hp₀, hq] at e
  refine ⟨IdealRealization.mk side q, ⟨_, hm⟩, ⟨_, hm'⟩,
    ⟨continuous_mk side q, fun y => by rw [hπ, hq]⟩, sideAt_add_two k _, sideAt_add_two k' _,
    hface, hmk, nrm (p₀ f) k, h.isStandardFace_dev (p₀ f) k, ?_⟩
  rw [← hx]
  exact h.range_dev_adjacent hne' hs'

end IsDevelopedFamily

/-! ### Faces given by triples of vectors -/

section Klein

/-- The product of the three determinants does not change when the three vectors are permuted
cyclically. -/
theorem vecDet3_rotate (U V W : ℝ × ℝ) : vecDet3 V W U = vecDet3 U V W := by
  unfold vecDet3
  ring

/-- The normalising matrix depends only on the three vectors. -/
theorem triNorm_congr {U V W U' V' W' : ℝ × ℝ} (hU : U = U') (hV : V = V') (hW : W = W')
    (h : 0 < vecDet3 U V W) (h' : 0 < vecDet3 U' V' W') :
    triNorm U V W h = triNorm U' V' W' h' := by
  subst hU hV hW
  rfl

/-- The cross-ratio of the transition between two triangles of forms with a common side is
positive. -/
theorem transition_pos {U V W R : ℝ × ℝ} (h : 0 < vecDet3 U V W) (h' : 0 < vecDet3 V U R) :
    0 < -(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V) := by
  obtain ⟨hUV, hVW, hWU⟩ := vecDet3_ne_zero h
  obtain ⟨hVU, hUR, hRV⟩ := vecDet3_ne_zero h'
  have hVU' : vecDet V U = -vecDet U V := by
    simp only [vecDet]
    ring
  unfold vecDet3 at h h'
  rw [hVU'] at h'
  have hsq : 0 < vecDet U V ^ 2 := by positivity
  have key : 0 < -(vecDet V W * vecDet U R) * (vecDet W U * vecDet R V) := by
    have hp := mul_pos h h'
    have e : vecDet U V * vecDet V W * vecDet W U * (-vecDet U V * vecDet U R * vecDet R V) =
        vecDet U V ^ 2 * (-(vecDet V W * vecDet U R) * (vecDet W U * vecDet R V)) := by ring
    rw [e] at hp
    exact pos_of_mul_pos_right hp hsq.le
  have hden : 0 < (vecDet W U * vecDet R V) ^ 2 := by
    have := mul_ne_zero hWU hRV
    positivity
  have e : -(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V) =
      -(vecDet V W * vecDet U R) * (vecDet W U * vecDet R V) / (vecDet W U * vecDet R V) ^ 2 := by
    field_simp
  rw [e]
  exact div_pos key hden

/-- The weights of the three vertices of the triangle of the vectors `U, V, W` in its normal
position, when `U` is the vector of the vertex `k`: the product of the three determinants divided
by the square of the determinant of the two other vectors. -/
noncomputable def triWeight (U V W : ℝ × ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  cycVec k (vecDet3 U V W / vecDet V W ^ 2) (vecDet3 U V W / vecDet W U ^ 2)
    (vecDet3 U V W / vecDet U V ^ 2)

/-- The weights of a triple of vectors whose points at infinity follow each other counterclockwise
are positive. -/
theorem triWeight_pos {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W) (k i : Fin 3) :
    0 < triWeight U V W k i := by
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero h
  have hk : i = k ∨ i = k + 1 ∨ i = k + 2 := by
    fin_cases i <;> fin_cases k <;> simp
  unfold triWeight
  rcases hk with rfl | rfl | rfl
  · rw [cycVec_self]; positivity
  · rw [cycVec_add_one]; positivity
  · rw [cycVec_add_two]; positivity

/-- A parametrisation of the ideal triangle of the vectors `U, V, W` by quadratic forms, the
vertex `k` being at the point of `U`, is carried by the normalising matrix to the standard
parametrisation with the weights of the three vertices. -/
theorem triNorm_smul_eq_stdFace {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    {c : idealTriangle → ℍ} {k : Fin 3}
    (hc : ∀ y : idealTriangle, (c y : ℂ) = kleinTri U V W ((y : Fin 3 → ℝ) k)
      ((y : Fin 3 → ℝ) (k + 1)) ((y : Fin 3 → ℝ) (k + 2))) (y : idealTriangle) :
    triNorm U V W h • c y = stdFace (triWeight U V W k) (triWeight_pos h k) k y := by
  apply UpperHalfPlane.ext
  have hs := idealTriangle_sum y.2 k
  rw [triNorm_smul_kleinTri h (idealTriangle_nonneg y.2 k) (idealTriangle_nonneg y.2 (k + 1))
    (idealTriangle_nonneg y.2 (k + 2))
    (by have := idealTriangle_lt_one y.2 (k + 2); linarith)
    (by have := idealTriangle_lt_one y.2 k; linarith)
    (by have := idealTriangle_lt_one y.2 (k + 1); linarith) (hc y),
    coe_stdFace, stdFacePoint, triWeight, cycVec_self, cycVec_add_one, cycVec_add_two]

/-- The normalising matrix of the vectors `U, V, W` puts a parametrisation by quadratic forms of
their ideal triangle in normal form: the vertex `k`, at the point of `U`, goes to `0`. -/
theorem isStandardFace_triNorm_smul {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    {c : idealTriangle → ℍ} {k : Fin 3}
    (hc : ∀ y : idealTriangle, (c y : ℂ) = kleinTri U V W ((y : Fin 3 → ℝ) k)
      ((y : Fin 3 → ℝ) (k + 1)) ((y : Fin 3 → ℝ) (k + 2))) :
    IsStandardFace (fun y => triNorm U V W h • c y) k := by
  rw [funext (triNorm_smul_eq_stdFace h hc)]
  exact ⟨stdFace_injective _ k, range_stdFace _ k, tendsto_stdFace_zero _ k,
    tendsto_stdFace_im_atTop _ k, tendsto_stdFace_neg_one _ k⟩

/-- Let the triangle of the vectors `U, V, W` and the triangle of the vectors `V, U, R` lie on
the two sides of the geodesic between the points of `U` and `V`.  In the normal position of the
first one, the second one is the ideal triangle with vertices `0`, `x`, `∞`, where `x` is the
cross-ratio `- det (V, W) det (U, R) / (det (W, U) det (R, V))` of the four vectors. -/
theorem range_triNorm_smul_adjacent {U V W R : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    (h' : 0 < vecDet3 V U R) {c : idealTriangle → ℍ} {l : Fin 3}
    (hc : ∀ y : idealTriangle, (c y : ℂ) = kleinTri V U R ((y : Fin 3 → ℝ) l)
      ((y : Fin 3 → ℝ) (l + 1)) ((y : Fin 3 → ℝ) (l + 2))) :
    Set.range (fun y => triNorm U V W h • c y) =
      shearedTriangle (-(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V)) := by
  have hx := transition_pos h h'
  have e : (fun y => triNorm U V W h • c y) = fun y =>
      shearInversion (-(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V)) •
        (triNorm V U R h' • c y) := by
    funext y
    apply UpperHalfPlane.ext
    rw [triNorm_smul_eq_neg_div h h', shearInversion_smul_coe hx]
  rw [e]
  exact range_shearInversion_smul hx (isStandardFace_triNorm_smul h' hc).2.1

variable (P : F → Fin 3 → ℝ × ℝ)

/-- The three vectors of a triangle, read from any of its vertices, are counterclockwise. -/
theorem vecDet3_cyclic (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (p : F) (k : Fin 3) :
    0 < vecDet3 (P p k) (P p (k + 1)) (P p (k + 2)) := by
  have h := hP p
  fin_cases k
  · exact h
  · change 0 < vecDet3 (P p 1) (P p 2) (P p 0)
    rwa [vecDet3_rotate]
  · change 0 < vecDet3 (P p 2) (P p 0) (P p 1)
    rwa [← vecDet3_rotate]

/-- The point with barycentric coordinates `y` of the ideal triangle given by the three vectors
`P p 0, P p 1, P p 2`, whose points at infinity follow each other counterclockwise. -/
noncomputable def kleinFace (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (p : F)
    (y : idealTriangle) : ℍ :=
  ⟨kleinTri (P p 0) (P p 1) (P p 2) ((y : Fin 3 → ℝ) 0) ((y : Fin 3 → ℝ) 1) ((y : Fin 3 → ℝ) 2),
    kleinTri_im_pos (vecDet3_ne_zero (hP p)).1 (vecDet3_ne_zero (hP p)).2.1
      (vecDet3_ne_zero (hP p)).2.2 (idealTriangle_nonneg y.2 0) (idealTriangle_nonneg y.2 1)
      (idealTriangle_nonneg y.2 2)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 2; linarith)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 0; linarith)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 1; linarith)⟩

variable {P}

/-- The point of a triangle given by three vectors, read from any of its vertices. -/
theorem coe_kleinFace (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (p : F) (k : Fin 3)
    (y : idealTriangle) :
    (kleinFace P hP p y : ℂ) = kleinTri (P p k) (P p (k + 1)) (P p (k + 2)) ((y : Fin 3 → ℝ) k)
      ((y : Fin 3 → ℝ) (k + 1)) ((y : Fin 3 → ℝ) (k + 2)) := by
  fin_cases k
  · rfl
  · exact kleinTri_rotate _ _ _ _ _ _
  · exact (kleinTri_rotate _ _ _ _ _ _).symm

/-- The combination, with the barycentric coordinates `y` as coefficients, of the values of a
function `φ` at the three vectors of the triangle `p`: for `φ v = v.1 ^ 2`, `v.1 * v.2` and
`v.2 ^ 2` these are the three coefficients of the quadratic form of the point `y`. -/
def kleinCoeff (P : F → Fin 3 → ℝ × ℝ) (φ : ℝ × ℝ → ℝ) (p : F) (y : idealTriangle) : ℝ :=
  (y : Fin 3 → ℝ) 0 * φ (P p 0) + (y : Fin 3 → ℝ) 1 * φ (P p 1) + (y : Fin 3 → ℝ) 2 * φ (P p 2)

/-- The combination of the values at the three vectors, read from any of the vertices. -/
theorem kleinCoeff_cyclic (φ : ℝ × ℝ → ℝ) (p : F) (k : Fin 3) (y : idealTriangle) :
    kleinCoeff P φ p y = (y : Fin 3 → ℝ) k * φ (P p k) +
      (y : Fin 3 → ℝ) (k + 1) * φ (P p (k + 1)) + (y : Fin 3 → ℝ) (k + 2) * φ (P p (k + 2)) := by
  fin_cases k
  · rfl
  · change _ = (y : Fin 3 → ℝ) 1 * φ (P p 1) + (y : Fin 3 → ℝ) 2 * φ (P p 2) +
      (y : Fin 3 → ℝ) 0 * φ (P p 0)
    unfold kleinCoeff
    ring
  · change _ = (y : Fin 3 → ℝ) 2 * φ (P p 2) + (y : Fin 3 → ℝ) 0 * φ (P p 0) +
      (y : Fin 3 → ℝ) 1 * φ (P p 1)
    unfold kleinCoeff
    ring

/-- When two triangles glued along a side have the same vectors at the two ends of this side,
the combinations of the values at the vectors agree at glued points: the quadratic forms of the
points of the triangles, and not only their points in the hyperbolic plane, fit together. -/
theorem kleinCoeff_glue
    (hshare : ∀ p k q l, (p, k) ≠ (q, l) → side p k = side q l →
      P q l = P p (k + 1) ∧ P q (l + 1) = P p k) (φ : ℝ × ℝ → ℝ)
    (p q : (_ : F) × idealTriangle) (h : SideGlued side p q) :
    kleinCoeff P φ p.1 p.2 = kleinCoeff P φ q.1 q.2 := by
  obtain ⟨p, y⟩ := p
  obtain ⟨q, y'⟩ := q
  obtain ⟨k, l, hne, hs, hy, hy', h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := hshare p k q l hne hs
  simp only at hy hy' h1 h2
  rw [kleinCoeff_cyclic φ p k y, kleinCoeff_cyclic φ q l y', hy, hy', h1, h2, e1, e2]
  ring

variable (P)

/-- The matrix that moves the triangle `p` to the standard ideal triangle, its vertex `k` going
to `0`, its vertex `k + 1` to `∞` and its vertex `k + 2` to `-1`. -/
noncomputable def kleinNorm (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (p : F) (k : Fin 3) :
    SL(2, ℝ) :=
  triNorm (P p k) (P p (k + 1)) (P p (k + 2)) (vecDet3_cyclic P hP p k)

variable {P}

/-- In its normal position at the side `k`, a triangle given by three vectors is parametrised by
the standard parametrisation with the weights of its vertices. -/
theorem kleinNorm_smul_kleinFace (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (p : F)
    (k : Fin 3) (y : idealTriangle) :
    kleinNorm P hP p k • kleinFace P hP p y =
      stdFace (triWeight (P p k) (P p (k + 1)) (P p (k + 2)) k)
        (triWeight_pos (vecDet3_cyclic P hP p k) k) k y :=
  triNorm_smul_eq_stdFace (vecDet3_cyclic P hP p k) (coe_kleinFace hP p k) y

/-- **Developed faces from vectors.**  Let every triangle `p` of a family be given three vectors
`P p 0, P p 1, P p 2` of the plane whose points at infinity follow each other counterclockwise,
two triangles glued along a side having the same vectors at the two ends of this side, and let
the number `x` of every edge with two sides be the cross-ratio of the four vectors around it.
Then the ideal triangles of the hyperbolic plane with the vertices given by the vectors, in
their parametrisations by quadratic forms, form a family of developed faces. -/
theorem isDevelopedFamily_kleinFace (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2)) (x : E → ℝ)
    (hshare : ∀ p k q l, (p, k) ≠ (q, l) → side p k = side q l →
      P q l = P p (k + 1) ∧ P q (l + 1) = P p k)
    (hx : ∀ p k q l, (p, k) ≠ (q, l) → side p k = side q l →
      x (side p k) = -(vecDet (P p (k + 1)) (P p (k + 2)) * vecDet (P p k) (P q (l + 2))) /
        (vecDet (P p (k + 2)) (P p k) * vecDet (P q (l + 2)) (P p (k + 1)))) :
    IsDevelopedFamily side (kleinFace P hP) (kleinNorm P hP) x where
  continuous p := by
    refine continuous_of_coe _ (continuous_iff_continuousAt.2 fun y => ?_)
    have c : ∀ i : Fin 3, Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    have hC := kleinTri_last_pos (vecDet3_ne_zero (hP p)).1 (vecDet3_ne_zero (hP p)).2.1
      (vecDet3_ne_zero (hP p)).2.2 (idealTriangle_nonneg y.2 0) (idealTriangle_nonneg y.2 1)
      (idealTriangle_nonneg y.2 2)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 2; linarith)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 0; linarith)
      (by have := idealTriangle_sum_three y.2; have := idealTriangle_lt_one y.2 1; linarith)
    exact continuousAt_kleinPoint
      ((((c 0).mul continuous_const).add ((c 1).mul continuous_const)).add
        ((c 2).mul continuous_const)).continuousAt
      ((((c 0).mul continuous_const).add ((c 1).mul continuous_const)).add
        ((c 2).mul continuous_const)).continuousAt
      ((((c 0).mul continuous_const).add ((c 1).mul continuous_const)).add
        ((c 2).mul continuous_const)).continuousAt hC.ne'
  standard p k := isStandardFace_triNorm_smul (vecDet3_cyclic P hP p k) (coe_kleinFace hP p k)
  side_of_re p k y hre := by
    rw [kleinNorm_smul_kleinFace hP p k y] at hre
    obtain ⟨hC, -, -, h2⟩ := stdFace_sideFn (triWeight_pos (vecDet3_cyclic P hP p k) k) k y
    have h0 : sideFn 2 (stdFace (triWeight (P p k) (P p (k + 1)) (P p (k + 2)) k)
        (triWeight_pos (vecDet3_cyclic P hP p k) k) k y : ℂ) = 0 := by
      change -(stdFace (triWeight (P p k) (P p (k + 1)) (P p (k + 2)) k)
        (triWeight_pos (vecDet3_cyclic P hP p k) k) k y : ℂ).re = 0
      rw [hre, neg_zero]
    rw [h0, mul_zero] at h2
    rcases mul_eq_zero.1 h2.symm with h' | h'
    · exact absurd h' (triWeight_pos (vecDet3_cyclic P hP p k) k (k + 2)).ne'
    · exact h'
  transition p k q l hne hs := by
    obtain ⟨e1, e2⟩ := hshare p k q l hne hs
    have h := vecDet3_cyclic P hP p k
    have h' : 0 < vecDet3 (P p (k + 1)) (P p k) (P q (l + 2)) := by
      rw [← e1, ← e2]
      exact vecDet3_cyclic P hP q l
    rw [hx p k q l hne hs]
    refine ⟨transition_pos h h', fun z => ?_⟩
    have ht := triNorm_smul_eq_neg_div h h' z
    rw [kleinNorm, kleinNorm, triNorm_congr e1 e2 rfl (vecDet3_cyclic P hP q l) h']
    exact ht
  glue := by
    rintro ⟨p, y⟩ ⟨q, y'⟩ ⟨k, l, hne, hs, hy, hy', h1, h2⟩
    obtain ⟨e1, e2⟩ := hshare p k q l hne hs
    apply UpperHalfPlane.ext
    change (kleinFace P hP p y : ℂ) = (kleinFace P hP q y' : ℂ)
    simp only at hy hy' h1 h2
    rw [coe_kleinFace hP p k y, coe_kleinFace hP q l y', hy, hy', h1, h2, e1, e2]
    exact kleinTri_side _ _ _ _ _ _

end Klein

end Teichmuller
