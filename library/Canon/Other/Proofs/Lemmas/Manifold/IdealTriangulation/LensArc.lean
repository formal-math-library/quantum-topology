import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeDiamond
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Lens arcs along the sides of the faces

For `0 < c ≤ 1/2` the lens arc of height `c` along a side of a face runs between the ends of the
side through its sector, as a parabola in the diamond chart. The lens arcs of different heights
foliate the sector, so almost every one of them crosses given smooth arcs transversally, and each
is isotopic to its edge.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval
open Set Filter MeasureTheory

namespace Canon

/-- The lens path of height `c` above the `k`-th side of the standard triangle. -/
def lensPath (k : Fin 3) (c s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sidePath k s + (4 * c * s * (1 - s)) •
    (stdTriangleBary - (2 : ℝ)⁻¹ • (stdTriangleVertex k + stdTriangleVertex (k + 1)))

/-- The height of a point of a sector in the foliation by lens paths. -/
def lensLevel (k : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * stdTriangleCoord (k + 2) z /
    (1 - (stdTriangleCoord (k + 1) z - stdTriangleCoord k z) ^ 2)

/-- The coordinates of a point of a lens path. -/
lemma stdTriangleCoord_lensPath (k : Fin 3) (c s : ℝ) :
    stdTriangleCoord k (lensPath k c s) = 1 - s - 4 * c * s * (1 - s) / 6 ∧
      stdTriangleCoord (k + 1) (lensPath k c s) = s - 4 * c * s * (1 - s) / 6 ∧
      stdTriangleCoord (k + 2) (lensPath k c s) = 4 * c * s * (1 - s) / 3 := by
  rw [lensPath, sidePath]
  fin_cases k <;>
    simp [stdTriangleCoord, stdTriangleBary, stdTriangleCombo, stdTriangleVertex, Fin.add_def,
      PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A lens path starts and ends at the ends of the side. -/
lemma lensPath_zero_one (k : Fin 3) (c : ℝ) :
    lensPath k c 0 = stdTriangleVertex k ∧ lensPath k c 1 = stdTriangleVertex (k + 1) := by
  constructor <;> simp [lensPath, sidePath]

/-- A lens path is injective. -/
lemma lensPath_injective (k : Fin 3) (c : ℝ) : Function.Injective (lensPath k c) := by
  intro s t e
  obtain ⟨a, b, -⟩ := stdTriangleCoord_lensPath k c s
  obtain ⟨a', b', -⟩ := stdTriangleCoord_lensPath k c t
  rw [e] at a b
  linarith

/-- A lens path is a parabola in the coordinates of the diamond. -/
lemma lensPath_eq_diamondPoint (k : Fin 3) {c s : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |2 * s - 1| + 4 * c * s * (1 - s) ≤ 1 ∧
      lensPath k c s = diamondPoint k id (2 * s - 1) (4 * c * s * (1 - s)) := by
  have h : |2 * s - 1| + 4 * c * s * (1 - s) ≤ 1 := by
    rcases abs_cases (2 * s - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (sub_nonneg.2 hc.2),
        mul_nonneg hs.1 hs.1, mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hs.2)]
  refine ⟨h, ?_⟩
  obtain ⟨a, b, d⟩ := stdTriangleCoord_lensPath k c s
  have hI := half_mem_Icc h
  obtain ⟨a', b', d'⟩ := stdTriangleCoord_diamondPoint k (θ := id) (x := 2 * s - 1)
    (τ := 4 * c * s * (1 - s)) rfl
  rw [projIcc_of_mem _ hI] at a' b'
  simp only [id] at a' b'
  have hτ : (1 - 4 * c * s * (1 - s)) * ((1 + (2 * s - 1) / (1 - 4 * c * s * (1 - s))) / 2) =
      (1 - 4 * c * s * (1 - s) + (2 * s - 1)) / 2 := by
    rcases eq_or_ne (1 - 4 * c * s * (1 - s)) 0 with e | e
    · have : 2 * s - 1 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      simp [e, this]
    · field_simp
  refine eq_of_stdTriangleCoord_eq fun j => ?_
  rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl <;>
    linarith

/-- The open lens path of height at most one half lies in the open sector, at its height. -/
lemma lensPath_mem_sector (k : Fin 3) {c s : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    lensPath k c s ∈ stdTriangleSector k ∧ lensLevel k (lensPath k c s) = c := by
  obtain ⟨a, b, d⟩ := stdTriangleCoord_lensPath k c s
  obtain ⟨hs₀, hs₁⟩ := hs
  have hp : 0 < 4 * c * s * (1 - s) :=
    mul_pos (mul_pos (mul_pos four_pos hc.1) hs₀) (sub_pos.2 hs₁)
  have h₁ : 4 * c * s * (1 - s) < 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_right hc.2 (mul_nonneg hs₀.le (sub_nonneg.2 hs₁.le)),
      mul_pos hs₀ hs₀]
  have h₂ : 4 * c * s * (1 - s) < 2 * (1 - s) := by
    nlinarith [mul_le_mul_of_nonneg_right hc.2 (mul_nonneg hs₀.le (sub_nonneg.2 hs₁.le)),
      mul_pos (sub_pos.2 hs₁) (sub_pos.2 hs₁)]
  refine ⟨⟨mem_stdTriangleInterior_iff_coord.2 fun j => ?_, by linarith, by linarith⟩, ?_⟩
  · rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with
      rfl | rfl | rfl <;>
      linarith
  · have hw : 1 - (2 * s - 1) ^ 2 ≠ 0 := by nlinarith [mul_pos hs₀ (sub_pos.2 hs₁)]
    rw [lensLevel, a, b, d, show s - 4 * c * s * (1 - s) / 6 - (1 - s - 4 * c * s * (1 - s) / 6)
      = 2 * s - 1 by ring, div_eq_iff hw]
    ring

/-- The height is differentiable on the open sector. -/
lemma differentiableAt_lensLevel {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleSector k) : DifferentiableAt ℝ (lensLevel k) z := by
  have hp := mem_stdTriangleInterior_iff_coord.1 hz.1
  have hd : ∀ j, Differentiable ℝ (stdTriangleCoord j) := fun j => by
    fin_cases j <;> unfold stdTriangleCoord <;> simp <;> fun_prop
  have hsum : stdTriangleCoord k z + stdTriangleCoord (k + 1) z + stdTriangleCoord (k + 2) z =
      1 := by
    have := sum_stdTriangleCoord z
    fin_cases k <;> simp [Fin.add_def] at * <;> linarith
  have h₁ : DifferentiableAt ℝ (fun z => 3 * stdTriangleCoord (k + 2) z) z := (hd _).const_mul 3 z
  have h₂ : DifferentiableAt ℝ
      (fun z => 1 - (stdTriangleCoord (k + 1) z - stdTriangleCoord k z) ^ 2) z :=
    (((hd _).sub (hd _)).pow 2).const_sub 1 z
  unfold lensLevel
  simp only [div_eq_mul_inv]
  refine h₁.mul (h₂.inv ?_)
  nlinarith [hp k, hp (k + 1), hp (k + 2)]

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The inverse of a face map is differentiable in a chart at each interior point. -/
lemma exists_faceInverse (f : Fin T.numFaces) :
    ∃ g : S.carrier → EuclideanSpace ℝ (Fin 2), LeftInvOn g (T.face f) stdTriangleInterior ∧
      ∀ z ∈ stdTriangleInterior,
        MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (T.face f z) := by
  refine ⟨Function.invFunOn (T.face f) stdTriangleInterior,
    (T.face_injOn f).leftInvOn_invFunOn, fun z hz => ?_⟩
  set g := Function.invFunOn (T.face f) stdTriangleInterior
  set e := extChartAt (𝓡∂ 2) (T.face f z) with he
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z :=
    ((T.face_contMDiffOn f).contMDiffAt
      (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)).mdifferentiableAt (by simp)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z) := by
    obtain ⟨W, -, -, hW⟩ := T.face_positive f z hz
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z
    suffices h : Function.Bijective L from h
    suffices h : Function.Injective L.toLinearMap from
      ⟨h, LinearMap.injective_iff_surjective.1 h⟩
    refine (injective_iff_map_eq_zero L.toLinearMap).2 fun x hx => ?_
    set v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)]
    have hli : LinearIndependent ℝ v := by
      have h : LinearIndependent ℝ (v ∘ Fin.cast finrank_euclideanSpace_fin) :=
        by_contra fun h => hW.ne' (W.map_linearDependent _ h)
      exact (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin)).1 h
    have hsum : x 0 • v 0 + x 1 • v 1 = 0 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_smul, ← map_add]
      rw [show x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = x by ext i; fin_cases i <;> simp]
      exact hx
    have := Fintype.linearIndependent_iff.1 hli ![x 0, x 1] (by simpa using hsum)
    ext i
    fin_cases i
    exacts [this 0, this 1]
  have hchart : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e (T.face f z) :=
    contMDiffAt_extChartAt
  have hF : ContDiffAt ℝ ∞ (e ∘ T.face f) z :=
    (((hchart).comp z
      ((T.face_contMDiffOn f).contMDiffAt
        (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)))).contDiffAt
  have hder : fderiv ℝ (e ∘ T.face f) z =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z := by
    rw [hd.mfderiv]
    simp [writtenInExtChartAt, he]
    rfl
  let L := (LinearEquiv.ofBijective (fderiv ℝ (e ∘ T.face f) z).toLinearMap
    (hder ▸ hbij)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (e ∘ T.face f) (L : _ →L[ℝ] _) z :=
    hF.hasStrictFDerivAt' (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hev : ∀ᶠ x in 𝓝 z, (g ∘ e.symm) ((e ∘ T.face f) x) = x := by
    filter_upwards [SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz,
      hd.continuousAt.preimage_mem_nhds
        (show e.source ∈ 𝓝 (T.face f z) from extChartAt_source_mem_nhds _)] with x hx hxs
    simp only [Function.comp_apply, e.left_inv hxs]
    exact (T.face_injOn f).leftInvOn_invFunOn hx
  have hg := (hs.to_local_left_inverse hev).hasFDerivAt.differentiableAt
  have hcomp : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((g ∘ e.symm) ∘ e)
      (T.face f z) :=
    MDifferentiableAt.comp (T.face f z) hg.mdifferentiableAt (hchart.mdifferentiableAt (by simp))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [show e.source ∈ 𝓝 (T.face f z) from extChartAt_source_mem_nhds _] with x hx
  simp [e.left_inv hx]

/-- The star of an edge has no marked point. -/
lemma notMem_marked_of_mem_edgeStar {i : Fin T.numEdges} {x : S.carrier} (hx : x ∈ T.edgeStar i) :
    x ∉ S.marked := by
  rcases hx with ⟨t, ht, rfl⟩ | hx
  · exact (T.edge i).notMem_marked t ht
  · obtain ⟨p, -, z, hz, rfl⟩ := mem_iUnion₂.1 hx
    exact T.notMem_marked _ z hz.1

variable (f : Fin T.numFaces) (k : Fin 3) {c : ℝ}

/-- The lens arc of height `c` along the `k`-th side of the face `f`. -/
def lensArc (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) : IdealArc S where
  toFun s := T.face f (lensPath k c s)
  continuousOn := by
    refine (T.face_continuousOn f).comp (by unfold lensPath sidePath; fun_prop) fun s hs => ?_
    obtain ⟨h, e⟩ := lensPath_eq_diamondPoint k (Ioc_subset_Icc_self hc) hs
    rw [e]
    exact (diamondPoint_mem_closedSector k (bijOn_id _) h
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hc.1.le) hs.1) (sub_nonneg.2 hs.2))).1
  zero_mem := by rw [(lensPath_zero_one k c).1]; exact T.face_vertex_mem_marked f k
  one_mem := by rw [(lensPath_zero_one k c).2]; exact T.face_vertex_mem_marked f (k + 1)
  injOn := (T.face_injOn f).comp (lensPath_injective k c).injOn
    fun s hs => (lensPath_mem_sector k hc hs).1.1
  notMem_marked s hs := T.notMem_marked f _ (lensPath_mem_sector k hc hs).1.1
  contMDiffOn := by
    refine (T.face_contMDiffOn f).comp (ContDiff.contMDiff ?_).contMDiffOn
      fun s hs => (lensPath_mem_sector k hc hs).1.1
    unfold lensPath sidePath
    fun_prop
  immersion s hs := by
    have hin := (lensPath_mem_sector k hc hs).1.1
    have hl : DifferentiableAt ℝ (lensPath k c) s := by unfold lensPath sidePath; fun_prop
    obtain ⟨g, hg, hgd⟩ := T.exists_faceInverse f
    intro h0
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s => T.face f (lensPath k c s)) s :=
      (((T.face_contMDiffOn f).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hin)
        ).mdifferentiableAt (by simp)).comp s hl.mdifferentiableAt
    have hev : (g ∘ fun s => T.face f (lensPath k c s)) =ᶠ[𝓝 s] lensPath k c := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact hg (lensPath_mem_sector k hc ht).1.1
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (lensPath k c) s (1 : ℝ) = 0 := by
      rw [← hev.mfderiv_eq, mfderiv_comp s (hgd _ hin) hd]
      exact (congrArg (fun v => mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g
        (T.face f (lensPath k c s)) v) h0).trans (map_zero _)
    rw [mfderiv_eq_fderiv] at h1
    have key : deriv (fun t => stdTriangleCoord (k + 1) (lensPath k c t) -
        stdTriangleCoord k (lensPath k c t)) s = 2 := by
      have e : (fun t => stdTriangleCoord (k + 1) (lensPath k c t) -
          stdTriangleCoord k (lensPath k c t)) = fun t => 2 * t - 1 := funext fun t => by
        obtain ⟨a, b, -⟩ := stdTriangleCoord_lensPath k c t
        rw [a, b]; ring
      rw [e]; simp
    let Λ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
        stdTriangleCoord (k + 1) z - stdTriangleCoord k z
    have hΛ : DifferentiableAt ℝ Λ (lensPath k c s) := by
      fin_cases k <;> simp only [Λ] <;> unfold stdTriangleCoord <;> simp <;> fun_prop
    have := (hΛ.hasFDerivAt.comp_hasDerivAt s hl.hasDerivAt).deriv
    have key' : deriv (Λ ∘ lensPath k c) s = 2 := key
    have h1' : deriv (lensPath k c) s = 0 := h1
    rw [key', h1', map_zero] at this
    norm_num at this
  interior_or_boundary := .inl fun s hs => T.face_mem_interior f (lensPath_mem_sector k hc hs).1.1

lemma lensArc_inner_subset (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    (T.lensArc f k hc).inner ⊆ T.face f '' stdTriangleSector k := by
  rintro _ ⟨s, hs, rfl⟩
  exact mem_image_of_mem _ (lensPath_mem_sector k hc hs).1

lemma isInterior_lensArc (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) : (T.lensArc f k hc).IsInterior :=
  (T.lensArc_inner_subset f k hc).trans fun _ ⟨_, hz, e⟩ => e ▸ T.face_mem_interior f hz.1

/-- The lens arcs at different heights or along different sides are disjoint. -/
lemma disjoint_lensArc_inner {g : Fin T.numFaces} {l : Fin 3} {d : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (h : (f, k) ≠ (g, l) ∨ c ≠ d) :
    Disjoint (T.lensArc f k hc).inner (T.lensArc g l hd).inner := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  obtain ⟨hs', hsl⟩ := lensPath_mem_sector k hc hs
  obtain ⟨ht', htl⟩ := lensPath_mem_sector l hd ht
  obtain ⟨rfl, e'⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset ht'.1) hs'.1 e
  rw [e'] at ht' htl
  obtain rfl := stdTriangleSector_inj hs' (stdTriangleSector_subset_closedSector _ ht')
  exact h.elim (fun h => h rfl) fun h => h (hsl.symm.trans htl)

/-- Almost every lens arc meets the given arcs in finitely many points away from their ends. -/
theorem exists_null_lensArc_finite {ι : Type*} [Countable ι] (a : ι → IdealArc S) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)), c ∉ N → ∀ i u v,
      Icc u v ⊆ Ioo 0 1 → (Icc u v ∩ a i ⁻¹' (T.lensArc f k hc).inner).Finite := by
  obtain ⟨g, hg, hgd⟩ := T.exists_faceInverse f
  let O : ι → Set ℝ := fun i => Ioo 0 1 ∩ a i ⁻¹' (T.face f '' stdTriangleSector k)
  let q : ι → ℝ → ℝ := fun i s => lensLevel k (g (a i s))
  have hq : ∀ i, ∀ s ∈ O i, DifferentiableAt ℝ (q i) s := by
    rintro i s ⟨hs, z, hz, e⟩
    have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (g ∘ a i) s :=
      (e ▸ hgd z hz.1).comp s
        (((a i).contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))
    refine DifferentiableAt.comp (g := lensLevel k) (f := g ∘ a i) s ?_
      (mdifferentiableAt_iff_differentiableAt.1 h1)
    have : g (a i s) = z := by rw [← e]; exact hg hz.1
    rw [Function.comp_apply, this]; exact differentiableAt_lensLevel hz
  have hnull : ∀ i, volume (q i '' {s | s ∈ O i ∧ HasDerivAt (q i) 0 s}) = 0 := fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => by simpa using ht.2.hasFDerivAt.hasFDerivWithinAt)
      (fun t _ => by simp [ContinuousLinearMap.det])
  refine ⟨⋃ i, q i '' {s | s ∈ O i ∧ HasDerivAt (q i) 0 s}, measure_iUnion_null hnull,
    fun {c} hc hcN i u v huv => ?_⟩
  set L := T.lensArc f k hc
  set C := Icc u v ∩ a i ⁻¹' L.inner with hC
  have hCeq : C = Icc u v ∩ a i ⁻¹' L.image := by
    refine Subset.antisymm (inter_subset_inter_right _ (preimage_mono
      (image_mono Ioo_subset_Icc_self))) ?_
    rintro s ⟨hs, t, ht, e⟩
    refine ⟨hs, t, ?_, e⟩
    have hn := (a i).notMem_marked s (huv hs)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (e ▸ L.zero_mem) hn
    · exact absurd (e ▸ L.one_mem) hn
    · exact h
  have hCc : IsCompact C := by
    have hcl : IsClosed L.image := (isCompact_Icc.image_of_continuousOn L.continuousOn).isClosed
    rw [hCeq]
    exact isCompact_Icc.of_isClosed_subset
      (((a i).continuousOn.mono (huv.trans Ioo_subset_Icc_self)).preimage_isClosed_of_isClosed
        isClosed_Icc hcl) inter_subset_left
  refine hCc.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun s hs => ?_))
  obtain ⟨z, hz, e⟩ := T.lensArc_inner_subset f k hc hs.2
  have hsO : s ∈ O i := ⟨huv hs.1, z, hz, e⟩
  have hval : ∀ t ∈ C, q i t = c := by
    rintro t ⟨-, r, hr, e'⟩
    obtain ⟨h', hl⟩ := lensPath_mem_sector k hc hr
    show lensLevel k (g (a i t)) = c
    rw [← e']
    exact (congrArg _ (hg h'.1)).trans hl
  have hne : deriv (q i) s ≠ 0 := fun h0 =>
    hcN (mem_iUnion.2 ⟨i, s, ⟨hsO, h0 ▸ (hq i s hsO).hasDerivAt⟩, hval s hs⟩)
  refine Filter.inf_principal_eq_bot.2 ?_
  filter_upwards [(hq i s hsO).hasDerivAt.eventually_ne hne (c := c)] with t ht htC
  exact ht (hval t htC)

/-- A lens arc is carried to its edge by an isotopy supported in the star of the edge. -/
theorem exists_lensArc_to_edge (hint : (T.edge (T.side f k)).IsInterior)
    (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ T.edgeStar (T.side f k), φ x = x) ∧
      φ '' (T.lensArc f k hc).inner = (T.edge (T.side f k)).inner := by
  obtain ⟨G, hG, hGi, hGimg, hoff, hup⟩ := T.exists_edgeDiamond hint
  have hfr : ∀ x : ℝ, |x| = 1 → (x : ℂ) ∈ frontier diamond := fun x hx => by
    rw [isCompact_diamond.isClosed.frontier_eq, interior_diamond]
    exact ⟨by simp [diamond, hx], by simp [openDiamond, hx]⟩
  set γ : ℝ → ℂ := fun s => ⟨2 * s - 1, 4 * c * s * (1 - s)⟩ with hγ
  have hγint : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ openDiamond := fun s hs => by
    obtain ⟨h, e⟩ := lensPath_eq_diamondPoint k (Ioc_subset_Icc_self hc) (Ioo_subset_Icc_self hs)
    have hτ : 0 < 4 * c * s * (1 - s) :=
      mul_pos (mul_pos (mul_pos four_pos hc.1) hs.1) (sub_pos.2 hs.2)
    have := (diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩) h hτ).1
      (e ▸ (lensPath_mem_sector k hc hs).1)
    simpa [openDiamond, γ, abs_of_pos hτ] using this
  have hγc : IsConvexCrossCut diamond γ := by
    refine ⟨Continuous.continuousOn ?_, fun s _ t _ h => ?_, ?_, ?_, fun s hs => ?_⟩
    · rw [hγ]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun s : ℝ => ((2 * s - 1 : ℝ), 4 * c * s * (1 - s)))
    · have := congrArg Complex.re h
      simp only [γ] at this
      linarith
    · convert hfr (-1) (by simp) using 1; apply Complex.ext <;> simp [γ]
    · convert hfr 1 (by simp) using 1; apply Complex.ext <;> norm_num [γ]
    · rw [interior_diamond]; exact hγint s hs
  have hseg : openSegment ℝ (γ 0) (γ 1) ⊆ interior diamond := by
    rw [interior_diamond, ← segmentArc_image_Ioo]
    rintro _ ⟨t, ht, rfl⟩
    have : segmentArc (γ 0) (γ 1) t = ((2 * t - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [segmentArc, γ]
      ring
    rw [this]
    simpa [openDiamond] using abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hne : γ 0 ≠ γ 1 := fun h => by
    have := congrArg Complex.re h
    norm_num [γ] at this
  obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_crossCut convex_diamond isCompact_diamond
    interior_diamond_nonempty hγc (isConvexCrossCut_segmentArc hγc.zero_mem hγc.one_mem hne hseg)
    (by simp [segmentArc]) (by simp [segmentArc])
  obtain ⟨H, hH, hb, h0, h1, hout⟩ :=
    exists_alexander_convex convex_diamond isCompact_diamond interior_diamond_nonempty χ hχ
  have hsub : openDiamond ⊆ diamond := interior_diamond ▸ interior_subset
  obtain ⟨φ, hφ, hφo, hφG⟩ := exists_isIsotopicToId_of_supported isCompact_diamond hsub hG hGi
    (hGimg ▸ T.isOpen_edgeStar _) (hGimg ▸ hoff) hH hb h0
    (fun t x hx => hout t x (by rwa [interior_diamond])) fun t z hz hm =>
      absurd hm (T.notMem_marked_of_mem_edgeStar (hGimg ▸ mem_image_of_mem G hz))
  refine ⟨φ, hφ, hGimg ▸ hφo, ?_⟩
  have hγG : ∀ s ∈ Icc (0 : ℝ) 1, T.face f (lensPath k c s) = G (γ s) := fun s hs => by
    obtain ⟨h, e⟩ := lensPath_eq_diamondPoint k (Ioc_subset_Icc_self hc) hs
    have hτ : 0 ≤ 4 * c * s * (1 - s) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hc.1.le) hs.1) (sub_nonneg.2 hs.2)
    rw [e, hup (γ s) (by simpa [diamond, γ, abs_of_nonneg hτ] using h) hτ]
  show φ '' ((fun s => T.face f (lensPath k c s)) '' Ioo 0 1) = _
  rw [image_image]
  have hline : ∀ s ∈ Ioo (0 : ℝ) 1, φ (T.face f (lensPath k c s)) = T.face f (sidePath k s) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hz : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e : segmentArc (γ 0) (γ 1) s = ((2 * s - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [segmentArc, γ]
      ring
    rw [hγG s hs', hφG _ (hsub (hγint s hs)), h1, hχγ s hs', e,
      hup _ (by simpa [diamond] using hz.le) (by simp), Complex.ofReal_re, Complex.ofReal_im,
      diamondPoint_zero k hz.le]
    simp
  rw [image_congr hline, ← image_image (T.face f) (sidePath k), sidePath_image,
    (T.face_side f k).image_eq]

/-- One isotopy carries a lens arc along each interior edge onto that edge. -/
theorem exists_lensArcs_to_edges (d : Fin T.numEdges → Fin T.numFaces × Fin 3)
    (hd : ∀ i, T.side (d i).1 (d i).2 = i) (c : Fin T.numEdges → ℝ)
    (hc : ∀ i, c i ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      ∀ i, (T.edge i).IsInterior →
        φ '' (T.lensArc (d i).1 (d i).2 (hc i)).inner = (T.edge i).inner := by
  classical
  suffices h : ∀ s : Finset (Fin T.numEdges), ∃ φ : S.carrier ≃ₜ S.carrier,
      MarkedSurface.IsIsotopicToId φ ∧ (∀ x, (∀ i ∈ s, x ∉ T.edgeStar i) → φ x = x) ∧
      ∀ i ∈ s, (T.edge i).IsInterior →
        φ '' (T.lensArc (d i).1 (d i).2 (hc i)).inner = (T.edge i).inner by
    obtain ⟨φ, hφ, -, he⟩ := h Finset.univ
    exact ⟨φ, hφ, fun i => he i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Homeomorph.refl _, .refl, fun _ _ => rfl, by simp⟩
  | insert i s his ih =>
    obtain ⟨φ, hφ, hout, he⟩ := ih
    have hlens : ∀ j, (T.lensArc (d j).1 (d j).2 (hc j)).inner ⊆ T.edgeStar j := fun j x hx =>
      .inr (mem_iUnion₂.2 ⟨d j, hd j, T.lensArc_inner_subset _ _ (hc j) hx⟩)
    by_cases hi : (T.edge i).IsInterior
    · obtain ⟨χ, hχ, hχo, hχe⟩ := T.exists_lensArc_to_edge (d i).1 (d i).2
        ((hd i).symm ▸ hi) (hc i)
      rw [hd i] at hχo hχe
      refine ⟨φ.trans χ, hφ.trans hχ, fun x hx => ?_, fun j hj hjint => ?_⟩
      · show χ (φ x) = x
        rw [hout x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
        exact hχo x (hx i (Finset.mem_insert_self i s))
      show (χ ∘ φ) '' _ = _
      rw [image_comp]
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · rw [EqOn.image_eq_self (f := φ) fun x hx => hout x fun k hk hk' => disjoint_left.1
          (T.edgeStar_disjoint (ne_of_mem_of_not_mem hk his).symm) (hlens j hx) hk']
        exact hχe
      · rw [he j hjs hjint]
        exact EqOn.image_eq_self fun x hx => hχo x fun h =>
          disjoint_left.1 (T.edgeStar_disjoint (ne_of_mem_of_not_mem hjs his).symm) h (Or.inl hx)
    · refine ⟨φ, hφ, fun x hx => hout x fun j hj => hx j (Finset.mem_insert_of_mem hj),
        fun j hj hjint => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact absurd hjint hi
      · exact he j hjs hjint

end IdealTriangulation

end Canon
