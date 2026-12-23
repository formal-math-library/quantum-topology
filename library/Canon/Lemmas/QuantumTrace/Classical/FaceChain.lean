/-
The chain of lifted faces along a lifted cut curve, and the normal forms of its developed
triangles.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Canon.Lemmas.Surface.NormalCurve.StripHomotopy
import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# The chain of developed triangles along a cut curve

Let `π : X → S` be a covering map onto a surface with an ideal triangulation `lam`, and let `γ`
be a closed curve of `S` with a cut structure (`Surface.IdealTriangulation.IsCutStructure`): its
piece `j` runs in the face `f j`, from the side `a j` to the side `b j`.  A continuous lift `κ` of
`γ` to `X` runs through a chain of lifted faces `J j`, two consecutive ones being glued along the
edge that the curve crosses.

When `dev : X → ℍ` has shear parameters `x` (`Teichmuller.IsShearCoordinates`), every lifted
face is developed onto an ideal triangle, and a Möbius transformation `N j` puts the triangle
developed from `J j` in normal form, the side `a j` through which the curve enters going to the
half-line from `0` to `∞`.  The normal forms of two consecutive triangles differ by the rotation
of the standard triangle that brings the exit side to this half-line, followed by the
transformation `z ↦ -x / z` of the shear parameter of the crossed edge; after one period they
differ by the Möbius transformation by which `dev` changes along the curve.

## Main statements

* `Teichmuller.exists_faceLift_chain`: the chain of lifted faces along a lifted cut curve.
* `Teichmuller.IsShearCoordinates.smul_eq_of_adjacent`,
  `Teichmuller.IsShearCoordinates.eq_or_eq_neg_of_adjacent`: the normal forms of two lifted
  faces glued along an edge.
* `Teichmuller.IsShearCoordinates.normaliser_succ`: the normal forms of two consecutive
  triangles of the chain.
* `Teichmuller.exists_dev_faceLift_add_period`, `Teichmuller.eq_or_eq_neg_of_dev_add_one`: the
  Möbius transformation of one period, and its uniqueness up to sign.
* `Teichmuller.IsShearCoordinates.normaliser_add_period`: the normal forms after one period.
-/

open UpperHalfPlane Topology Surface
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A closed curve with a cut structure has period `1`. -/
theorem _root_.Surface.IdealTriangulation.IsCutStructure.periodic
    {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y) :
    Function.Periodic γ 1 := by
  intro s
  obtain ⟨j, hj⟩ := hc.exists_mem_Ico s
  have hj1 : s ∈ Set.Icc (t j) (t (j + 1)) := ⟨hj.1, hj.2.le⟩
  have hj' : s + 1 ∈ Set.Icc (t (j + m)) (t (j + m + 1)) := by
    rw [hc.t_add j, show j + (m : ℤ) + 1 = j + 1 + m by ring, hc.t_add (j + 1)]
    exact ⟨by linarith [hj1.1], by linarith [hj1.2]⟩
  obtain ⟨h1, h2⟩ := hc.lift j s hj1
  obtain ⟨h1', h2'⟩ := hc.lift (j + m) (s + 1) hj'
  rw [← h2, ← h2', hc.f_add j]
  exact IdealTriangulation.faceMap_congr lam (f j) (hc.y_add j s) h1' h1

/-- **The chain of lifted faces along a lifted cut curve.**  Let `κ` be a continuous lift,
through the covering map `π`, of a closed curve with a cut structure.  There are lifts `J j` of
the faces `f j` of the pieces of the curve such that the lift of the piece `j` runs in `J j`,
where it is the image of the path `y j` of the triangle, and such that `J j` and `J (j + 1)`
agree at all the pairs of glued points of the side `b j` of the face `f j` and the side
`a (j + 1)` of the face `f (j + 1)`: the two lifted faces are glued along the lift of the edge
that the curve crosses at the time `t (j + 1)`. -/
theorem exists_faceLift_chain {lam : IdealTriangulation S F E} {π : X → S}
    (hπ : IsCoveringMap π) {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X}
    (hκ : Continuous κ) (hκγ : ∀ s, π (κ s) = γ s) :
    ∃ J : ℤ → idealTriangle → X, (∀ j, IsFaceLift lam π (f j) (J j)) ∧
      (∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)), ∀ h : y j s ∈ idealTriangle,
        J j ⟨y j s, h⟩ = κ s) ∧
      ∀ (j : ℤ) (z z' : idealTriangle), (z : Fin 3 → ℝ) (b j + 2) = 0 →
        (z' : Fin 3 → ℝ) (a (j + 1) + 2) = 0 →
        lam.faceMap (f j) z = lam.faceMap (f (j + 1)) z' → J j z = J (j + 1) z' := by
  have hlt : ∀ j, t j < t (j + 1) := fun j => hc.strictMono (lt_add_one j)
  have hmem : ∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)), y j s ∈ idealTriangle := fun j s hs =>
    (hc.lift j s hs).1
  have hleft : ∀ j, t j ∈ Set.Icc (t j) (t (j + 1)) := fun j => ⟨le_rfl, (hlt j).le⟩
  have hright : ∀ j, t (j + 1) ∈ Set.Icc (t j) (t (j + 1)) := fun j => ⟨(hlt j).le, le_rfl⟩
  have hex : ∀ j, ∃ J : idealTriangle → X, IsFaceLift lam π (f j) J ∧
      J ⟨y j (t j), hmem j _ (hleft j)⟩ = κ (t j) := fun j =>
    exists_isFaceLift lam hπ (f j) ⟨y j (t j), hmem j _ (hleft j)⟩
      ((hκγ (t j)).trans (hc.lift j (t j) (hleft j)).2.symm)
  choose J hJ hJ0 using hex
  have hJκ : ∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)), ∀ h : y j s ∈ idealTriangle,
      J j ⟨y j s, h⟩ = κ s := by
    intro j s hs h
    have : PreconnectedSpace (Set.Icc (t j) (t (j + 1))) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hy : Continuous fun s : Set.Icc (t j) (t (j + 1)) =>
        (⟨y j s, hmem j s s.2⟩ : idealTriangle) :=
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.1 (hc.contDiffOn j).continuousOn) _
    have key : (fun s : Set.Icc (t j) (t (j + 1)) => J j ⟨y j s, hmem j s s.2⟩) =
        fun s : Set.Icc (t j) (t (j + 1)) => κ s :=
      hπ.eq_of_comp_eq ((hJ j).1.comp hy) (hκ.comp continuous_subtype_val)
        (funext fun s => by
          simp only [Function.comp_apply, (hJ j).2, hκγ]
          exact (hc.lift j s s.2).2) ⟨t j, hleft j⟩ (hJ0 j)
    exact congrFun key ⟨s, hs⟩
  refine ⟨J, hJ, hJκ, fun j z z' hz hz' hzz => ?_⟩
  exact IsFaceLift.eq_along_side hπ (hc.side_ne j) (hc.side_eq j) (hJ j) (hJ (j + 1))
    (y₀ := ⟨y j (t (j + 1)), hmem j _ (hright j)⟩)
    (y₀' := ⟨y (j + 1) (t (j + 1)), hmem (j + 1) _ (hleft (j + 1))⟩) (hc.stop j)
    (hc.start (j + 1))
    ((hJκ j _ (hright j) _).trans (hJκ (j + 1) _ (hleft (j + 1)) _).symm) z z' hz hz' hzz

/-- **The normal forms of two adjacent developed triangles.**  Let `dev` have shear parameters
`x`, and let `J`, `J'` be lifts of the faces `f`, `f'` that agree along the lift of an edge, the
side `k` of `f` and the side `k'` of `f'`.  If `N` puts the triangle developed from `J` in normal
form at the corner `k₀`, and `N'` puts the triangle developed from `J'` in normal form at the
corner `k'`, its glued side going to the half-line from `0` to `∞`, then `N'` acts as `N`
followed by the rotation of the standard triangle that brings the corner `k` to `0` and by the
transformation `z ↦ -x / z` of the shear parameter `x` of the edge. -/
theorem IsShearCoordinates.smul_eq_of_adjacent {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {f f' : F} {k₀ k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X}
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f' J')
    (hglue : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {N N' : SL(2, ℝ)} (hN : IsStandardFace (fun y => N • dev (J y)) k₀)
    (hN' : IsStandardFace (fun y => N' • dev (J' y)) k') (z : ℍ) :
    N' • z =
      shearInversion (x (T.side f k)) • standardRotation ^ ((k - k₀ : Fin 3) : ℕ) • N • z := by
  have hx := h.2.2.1 (T.side f k)
  have hR : IsStandardFace
      (fun y => (standardRotation ^ ((k - k₀ : Fin 3) : ℕ) * N) • dev (J y)) k := by
    have := hN.rotate_pow (k - k₀)
    rw [add_sub_cancel] at this
    simpa only [mul_smul] using this
  obtain ⟨g, hg, hgr⟩ := h.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hglue
  obtain ⟨g', hg', hgr'⟩ := h.2.2.2.2.2 f' f k' k (fun e => hne e.symm) hs.symm J' J hJ' hJ
    fun y' y hy' hy hyy => (hglue y y' hy hy' hyy.symm).symm
  have e1 : ∀ w : ℍ, (standardRotation ^ ((k - k₀ : Fin 3) : ℕ) * N) • w = g • w :=
    IsStandardFace.smul_eq_smul hR hg
  have e2 : ∀ w : ℍ, N' • w = g' • w := IsStandardFace.smul_eq_smul hN' hg'
  have hb : Set.range (fun y => (standardRotation ^ ((k - k₀ : Fin 3) : ℕ) * N) • dev (J' y)) =
      shearedTriangle (x (T.side f k)) := by
    simp only [e1]
    exact hgr
  have hd : Set.range (fun y => N' • dev (J y)) = shearedTriangle (x (T.side f k)) := by
    simp only [e2]
    rw [hgr', hs]
  rw [smul_eq_shearInversion_smul_smul hx hR hb hN' hd z, mul_smul]

/-- The normal forms of two adjacent developed triangles, as matrices: they are determined up
to sign. -/
theorem IsShearCoordinates.eq_or_eq_neg_of_adjacent {T : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates T π dev x) {f f' : F} {k₀ k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {J J' : idealTriangle → X}
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f' J')
    (hglue : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {N N' : SL(2, ℝ)} (hN : IsStandardFace (fun y => N • dev (J y)) k₀)
    (hN' : IsStandardFace (fun y => N' • dev (J' y)) k') :
    N' = shearInversion (x (T.side f k)) * standardRotation ^ ((k - k₀ : Fin 3) : ℕ) * N ∨
      N' = -(shearInversion (x (T.side f k)) * standardRotation ^ ((k - k₀ : Fin 3) : ℕ) * N) := by
  refine sl2_mk_eq_mk_iff.1 (sl2_mk_eq_mk_of_forall_smul_eq fun z => ?_)
  rw [h.smul_eq_of_adjacent hne hs hJ hJ' hglue hN hN' z, mul_smul, mul_smul]

/-- **The normal forms of two consecutive triangles of the chain.**  Along a cut curve, let
`J j` and `J (j + 1)` be consecutive lifted faces, glued along the lift of the edge crossed at
the time `t (j + 1)`, and let `N`, `N'` put the triangles developed from them in normal form at
the corners `a j` and `a (j + 1)`, the sides through which the curve enters the two faces.  Then
`N'` is, up to sign, `N` followed by the rotation of the standard triangle that brings the exit
side `b j` to the half-line from `0` to `∞` and by the transformation `z ↦ -x / z` of the shear
parameter of the crossed edge. -/
theorem IsShearCoordinates.normaliser_succ {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates lam π dev x) {γ : ℝ → S} {m : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {J : ℤ → idealTriangle → X}
    (hJ : ∀ j, IsFaceLift lam π (f j) (J j))
    (hglue : ∀ (j : ℤ) (z z' : idealTriangle), (z : Fin 3 → ℝ) (b j + 2) = 0 →
      (z' : Fin 3 → ℝ) (a (j + 1) + 2) = 0 →
      lam.faceMap (f j) z = lam.faceMap (f (j + 1)) z' → J j z = J (j + 1) z')
    (j : ℤ) {N N' : SL(2, ℝ)} (hN : IsStandardFace (fun z => N • dev (J j z)) (a j))
    (hN' : IsStandardFace (fun z => N' • dev (J (j + 1) z)) (a (j + 1))) :
    N' = shearInversion (x (lam.side (f j) (b j))) *
        standardRotation ^ ((b j - a j : Fin 3) : ℕ) * N ∨
      N' = -(shearInversion (x (lam.side (f j) (b j))) *
        standardRotation ^ ((b j - a j : Fin 3) : ℕ) * N) :=
  h.eq_or_eq_neg_of_adjacent (hc.side_ne j) (hc.side_eq j) (hJ j) (hJ (j + 1)) (hglue j) hN hN'

/-- A Möbius transformation that fixes two different points of the upper half-plane acts as the
identity. -/
theorem sl2_smul_eq_of_fix_of_fix {g : SL(2, ℝ)} {P Q : ℍ} (hP : g • P = P) (hQ : g • Q = Q)
    (hPQ : P ≠ Q) (z : ℍ) : g • z = z := by
  have hdet := sl2_det g
  have eqn : ∀ W : ℍ, g • W = W → ((g 1 0 : ℝ) : ℂ) * (W : ℂ) ^ 2 +
      (((g 1 1 : ℝ) : ℂ) - ((g 0 0 : ℝ) : ℂ)) * (W : ℂ) - ((g 0 1 : ℝ) : ℂ) = 0 := by
    intro W hW
    have h1 := sl2_smul_coe g W
    rw [hW, eq_div_iff (sl2_denom_ne_zero g W)] at h1
    linear_combination h1
  have eP := eqn P hP
  have eQ := eqn Q hQ
  have hne : (P : ℂ) - (Q : ℂ) ≠ 0 := sub_ne_zero.2 fun e => hPQ (UpperHalfPlane.ext e)
  have e3 : ((g 1 0 : ℝ) : ℂ) * ((P : ℂ) + (Q : ℂ)) +
      (((g 1 1 : ℝ) : ℂ) - ((g 0 0 : ℝ) : ℂ)) = 0 := by
    have : ((P : ℂ) - (Q : ℂ)) * (((g 1 0 : ℝ) : ℂ) * ((P : ℂ) + (Q : ℂ)) +
        (((g 1 1 : ℝ) : ℂ) - ((g 0 0 : ℝ) : ℂ))) = 0 := by
      linear_combination eP - eQ
    exact (mul_eq_zero.1 this).resolve_left hne
  have hc : g 1 0 = 0 := by
    have h := congrArg Complex.im e3
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.sub_im, sub_self, Complex.zero_im, UpperHalfPlane.coe_im] at h
    have hpos := add_pos P.im_pos Q.im_pos
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hpos.ne'
  have had : g 1 1 = g 0 0 := by
    have h := congrArg Complex.re e3
    simp only [hc, Complex.ofReal_zero, zero_mul, zero_add, Complex.sub_re, Complex.ofReal_re,
      Complex.zero_re] at h
    linarith
  have hb : g 0 1 = 0 := by
    have h := congrArg Complex.re eP
    simp only [hc, had, Complex.ofReal_zero, zero_mul, sub_self, zero_add, Complex.zero_re,
      zero_sub, Complex.neg_re, Complex.ofReal_re, neg_eq_zero] at h
    exact h
  have h00 : g 0 0 ≠ 0 := fun h0 => by
    rw [h0, hb] at hdet
    simp at hdet
  have h00' : ((g 0 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h00
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, hc, hb, had]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ h00']

/-- **The Möbius transformation of one period.**  Let `dev` be a developing map with shear
parameters, `κ` a continuous lift of a closed curve with a cut structure, and `J` the chain of
lifted faces along `κ`.  There is a matrix `A` of `SL(2, ℝ)` by which the development of `κ`
changes after one period, `dev (κ (s + 1)) = A • dev (κ s)`, and the triangle developed from
the lifted face `J (j + m)`, one period later, is the image under `A` of the triangle developed
from `J j`, point by point. -/
theorem exists_dev_faceLift_add_period {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} (hd : IsDevelopment π dev) {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y)
    {κ : ℝ → X} (hκ : Continuous κ) (hκγ : ∀ s, π (κ s) = γ s) {J : ℤ → idealTriangle → X}
    (hJ : ∀ j, IsFaceLift lam π (f j) (J j))
    (hJκ : ∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)), ∀ h : y j s ∈ idealTriangle,
      J j ⟨y j s, h⟩ = κ s) :
    ∃ A : SL(2, ℝ), (∀ s, dev (κ (s + 1)) = A • dev (κ s)) ∧
      ∀ (j : ℤ) (z : idealTriangle), dev (J (j + m) z) = A • dev (J j z) := by
  have hper := hc.periodic
  obtain ⟨φ, A, hφ0, hφπ, hφdev⟩ := hd.2.2.2 (κ 0) (κ (0 + 1)) (by rw [hκγ, hκγ, hper 0])
  have hφκ : (fun s => φ (κ s)) = fun s => κ (s + 1) :=
    hd.1.eq_of_comp_eq (φ.continuous.comp hκ) (hκ.comp (continuous_id.add continuous_const))
      (funext fun s => by simp only [Function.comp_apply, hφπ, hκγ, hper s]) 0 hφ0
  refine ⟨A, fun s => by rw [← hφdev, congrFun hφκ s], fun j z => ?_⟩
  have hj : t j ∈ Set.Icc (t j) (t (j + 1)) := ⟨le_rfl, (hc.strictMono (lt_add_one j)).le⟩
  have hmem := (hc.lift j (t j) hj).1
  have : PreconnectedSpace idealTriangle :=
    Subtype.preconnectedSpace isConnected_idealTriangle.isPreconnected
  have hJm : IsFaceLift lam π (f j) (J (j + m)) := by
    have := hJ (j + m)
    rwa [hc.f_add j] at this
  have key : (fun z => φ (J j z)) = J (j + m) := by
    refine hd.1.eq_of_comp_eq (φ.continuous.comp (hJ j).1) hJm.1
      (funext fun z => by simp only [Function.comp_apply, hφπ, (hJ j).2, hJm.2])
      ⟨y j (t j), hmem⟩ ?_
    have hj' : t j + 1 ∈ Set.Icc (t (j + m)) (t (j + m + 1)) := by
      rw [hc.t_add j, show j + (m : ℤ) + 1 = j + 1 + m by ring, hc.t_add (j + 1)]
      exact ⟨le_rfl, by linarith [hj.2]⟩
    have hmem' : y (j + m) (t j + 1) ∈ idealTriangle := by
      rw [hc.y_add j (t j)]
      exact hmem
    have h2 := hJκ (j + m) (t j + 1) hj' hmem'
    have e : (⟨y (j + m) (t j + 1), hmem'⟩ : idealTriangle) = ⟨y j (t j), hmem⟩ :=
      Subtype.ext (hc.y_add j (t j))
    rw [e] at h2
    change φ (J j ⟨y j (t j), hmem⟩) = J (j + m) ⟨y j (t j), hmem⟩
    rw [hJκ j (t j) hj hmem, h2]
    exact congrFun hφκ (t j)
  rw [← congrFun key z, hφdev]

/-- The matrix by which the development of a lifted cut curve changes after one period is
unique up to sign: the development of a piece of the curve is not a single point. -/
theorem IsShearCoordinates.eq_or_eq_neg_of_dev_add_one {lam : IdealTriangulation S F E}
    {π : X → S} {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates lam π dev x) {γ : ℝ → S}
    {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) {A A' : SL(2, ℝ)} (hA : ∀ s, dev (κ (s + 1)) = A • dev (κ s))
    (hA' : ∀ s, dev (κ (s + 1)) = A' • dev (κ s)) : A' = A ∨ A' = -A := by
  obtain ⟨J, hJ, hJκ, -⟩ := exists_faceLift_chain h.1.2.1 hc hκ hκγ
  obtain ⟨g, hg⟩ := h.2.2.2.2.1 (f 0) (J 0) (hJ 0)
  have hlt : t 0 < t (0 + 1) := hc.strictMono (lt_add_one 0)
  have h0 : t 0 ∈ Set.Icc (t 0) (t (0 + 1)) := ⟨le_rfl, hlt.le⟩
  obtain ⟨s₁, h1⟩ : ∃ s₁, s₁ ∈ Set.Ioo (t 0) (t (0 + 1)) := exists_between hlt
  have hm0 := (hc.lift 0 _ h0).1
  have hm1 := (hc.lift 0 _ (Set.Ioo_subset_Icc_self h1)).1
  have hne : dev (κ (t 0)) ≠ dev (κ s₁) := by
    rw [← hJκ 0 _ h0 hm0, ← hJκ 0 _ (Set.Ioo_subset_Icc_self h1) hm1]
    intro e
    have e' := hg.1 (congrArg (fun w => g • w) e)
    have e'' := congrFun (congrArg Subtype.val e') (a 0 + 2)
    have hpos := hc.pos_of_mem_Ioo 0 _ h1 (a 0 + 2)
    simp only at e''
    rw [hc.start 0] at e''
    exact hpos.ne e''
  have hfix : ∀ s, (A⁻¹ * A') • dev (κ s) = dev (κ s) := fun s => by
    rw [mul_smul, ← hA' s, hA s, inv_smul_smul]
  refine sl2_mk_eq_mk_iff.1 (sl2_mk_eq_mk_of_forall_smul_eq fun z => ?_)
  have := sl2_smul_eq_of_fix_of_fix (hfix _) (hfix _) hne z
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this

/-- **The normal forms after one period.**  Let `A` be a matrix by which the development of the
lifted cut curve `κ` changes after one period.  If `N` puts the triangle developed from the
lifted face `J j` in normal form at the corner `a j`, and `N'` does the same for the lifted face
`J (j + m)`, one period later, then `N' = ± N A⁻¹`. -/
theorem IsShearCoordinates.normaliser_add_period {lam : IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (h : IsShearCoordinates lam π dev x) (hd : IsDevelopment π dev)
    {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) {κ : ℝ → X} (hκ : Continuous κ)
    (hκγ : ∀ s, π (κ s) = γ s) {J : ℤ → idealTriangle → X}
    (hJ : ∀ j, IsFaceLift lam π (f j) (J j))
    (hJκ : ∀ j, ∀ s ∈ Set.Icc (t j) (t (j + 1)), ∀ h : y j s ∈ idealTriangle,
      J j ⟨y j s, h⟩ = κ s)
    {A : SL(2, ℝ)} (hA : ∀ s, dev (κ (s + 1)) = A • dev (κ s)) (j : ℤ) {N N' : SL(2, ℝ)}
    (hN : IsStandardFace (fun z => N • dev (J j z)) (a j))
    (hN' : IsStandardFace (fun z => N' • dev (J (j + m) z)) (a j)) :
    N' = N * A⁻¹ ∨ N' = -(N * A⁻¹) := by
  obtain ⟨A₀, hA₀, hA₀J⟩ := exists_dev_faceLift_add_period hd hc hκ hκγ hJ hJκ
  have hAA : ∀ w : ℍ, A₀ • w = A • w := fun w => by
    rcases h.eq_or_eq_neg_of_dev_add_one hc hκ hκγ hA hA₀ with e | e
    · rw [e]
    · rw [e, neg_smul_eq]
  have hN'' : IsStandardFace (fun z => (N' * A) • dev (J j z)) (a j) := by
    simpa only [hA₀J, hAA, mul_smul] using hN'
  refine sl2_mk_eq_mk_iff.1 (sl2_mk_eq_mk_of_forall_smul_eq fun z => ?_)
  have := IsStandardFace.smul_eq_smul hN'' hN (A⁻¹ • z)
  rw [mul_smul, smul_inv_smul] at this
  rw [this, mul_smul]

end Teichmuller
