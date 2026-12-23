/-
Surfaces in the doubled tetrahedron and in a folded tetrahedron, and a normal isotopy.
-/
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Models.DoubledTetrahedron
import Mathlib.Tactic

/-!
# Examples of surfaces in glued tetrahedra

In the doubled tetrahedron the barycentric coordinates are functions on the glued space, so every
equation between them cuts out a subset whose two parts are equal.  The link of a corner is the
double of a triangle, a 2-sphere.  The projective maps that fix the four corners and stretch the
coordinate at one of them give normal isotopies.
-/

open Set Metric NormalSurface
open Canon.Models.DoubledTetrahedron

noncomputable section

namespace TetrahedralGluing

/-- The barycentric coordinates as a function on the doubled tetrahedron. -/
def doubleCoord : doubleGluing.space → stdSimplex ℝ (Fin 4) :=
  Quot.lift (fun p => p.2) fun p q h => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨a, -, -, hc⟩ := h
    refine Subtype.ext (funext fun i => ?_)
    have := hc i
    simp only [doubleGluing, Equiv.Perm.coe_one, id] at this
    exact this.symm

/-- The coordinates are continuous on the double. -/
theorem continuous_doubleCoord : Continuous doubleCoord :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_id)

/-- The subset of the doubled tetrahedron that has the same part `Z` in both tetrahedra. -/
def doubleSet (Z : Set (stdSimplex ℝ (Fin 4))) : Set doubleGluing.space := doubleCoord ⁻¹' Z

/-- Both parts of a doubled set are the set. -/
theorem tetrahedronPart_doubleSet (Z : Set (stdSimplex ℝ (Fin 4))) (t : Fin 2) :
    doubleGluing.tetrahedronPart t (doubleSet Z) = Z := rfl

/-- The double identifies the copies of a point on the boundary. -/
theorem mk_eq_of_zero {x : stdSimplex ℝ (Fin 4)} {a : Fin 4} (h : (x : Fin 4 → ℝ) a = 0)
    (t t' : Fin 2) :
    (Quot.mk doubleGluing.Glued ⟨t, x⟩ : doubleGluing.space) =
      Quot.mk doubleGluing.Glued ⟨t', x⟩ := by
  by_cases htt : t = t'
  · rw [htt]
  refine Quot.sound ⟨a, h, ?_, fun c => rfl⟩
  simp only [doubleGluing]
  fin_cases t <;> fin_cases t' <;> simp at htt ⊢

/-- The two tetrahedra of the double have the same vertices. -/
theorem vertex_double_eq (t : Fin 2) (a : Fin 4) :
    doubleGluing.vertex t a = doubleGluing.vertex 0 a :=
  mk_eq_of_zero (a := a + 1)
    (show (Pi.single a 1 : Fin 4 → ℝ) (a + 1) = 0 from Pi.single_eq_of_ne (by revert a; decide) _)
    t 0

/-- Different corners give different vertices of the double. -/
theorem vertex_double_eq_iff (t : Fin 2) (a b : Fin 4) :
    doubleGluing.vertex t a = doubleGluing.vertex 0 b ↔ a = b := by
  rw [vertex_double_eq]
  exact vertex_zero_injective.eq_iff

/-- The affine function that vanishes where the coordinate at the corner `a` is `1 / k`. -/
def cornerForm (a : Fin 4) (k : ℝ) : Fin 4 → ℝ := Function.update (fun _ => 1) a (1 - k)

/-- The values of the form of a corner. -/
theorem affineValue_cornerForm (a : Fin 4) (k : ℝ) (x : stdSimplex ℝ (Fin 4)) :
    affineValue (cornerForm a k) x = 1 - k * (x : Fin 4 → ℝ) a := by
  have h : ∀ i, cornerForm a k i * (x : Fin 4 → ℝ) i =
      (x : Fin 4 → ℝ) i - if i = a then k * (x : Fin 4 → ℝ) a else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi; simp [cornerForm]; ring
    · simp [cornerForm, Function.update_of_ne hi, hi]
  simp only [affineValue, h, Finset.sum_sub_distrib, coord_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The triangle at the corner `a` where the coordinate there is `1 / k`. -/
def cornerTriangle (a : Fin 4) (k : ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | affineValue (cornerForm a k) x = 0}

/-- The points of the triangle at a corner. -/
theorem mem_cornerTriangle {a : Fin 4} {k : ℝ} {x : stdSimplex ℝ (Fin 4)} :
    x ∈ cornerTriangle a k ↔ k * (x : Fin 4 → ℝ) a = 1 := by
  rw [cornerTriangle, mem_ofPred_eq, affineValue_cornerForm]
  constructor <;> intro h <;> linarith

/-- The triangle at a corner cuts that corner off. -/
theorem isDiscSeparating_cornerTriangle (a : Fin 4) {k : ℝ} (hk : 1 < k) :
    IsDiscSeparating {a} (cornerTriangle a k) := by
  refine ⟨Homeomorph.refl _, cornerForm a k, isFacePreserving_refl, fun i hi => ?_,
    fun i hi => ?_, by simp [cornerTriangle]⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    simp [cornerForm]; linarith
  · rw [Finset.mem_singleton] at hi
    simp [cornerForm, Function.update_of_ne hi]

/-- The triangle at a corner is a normal disc. -/
theorem isNormalDisc_cornerTriangle (a : Fin 4) {k : ℝ} (hk : 1 < k) :
    IsNormalDisc (cornerTriangle a k) :=
  (isDiscSeparating_cornerTriangle a hk).isNormalDisc (Finset.singleton_nonempty a) fun h => by
    have := congrArg Finset.card h
    simp at this

/-- The link of the corner `a` in the doubled tetrahedron. -/
def doubleLink (a : Fin 4) (k : ℝ) : Set doubleGluing.space := doubleSet (cornerTriangle a k)

/-- The doubled triangle is a normal surface. -/
theorem isNormalSurface_doubleLink (a : Fin 4) {k : ℝ} (hk : 1 < k) :
    doubleGluing.IsNormalSurface (doubleLink a k) := fun _ =>
  ⟨{cornerTriangle a k}, finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun _ hD => hD ▸ isNormalDisc_cornerTriangle a hk, by
      simp [doubleLink, tetrahedronPart_doubleSet]⟩

/-- The doubled triangle links its corner. -/
theorem isVertexLink_doubleLink (a : Fin 4) {k : ℝ} (hk : 1 < k) :
    doubleGluing.IsVertexLink (doubleGluing.vertex 0 a) (doubleLink a k) := by
  refine ⟨⟨0, a, rfl⟩, fun t => ⟨fun b => if b = a then cornerTriangle a k else ∅,
    fun b hb => ?_, fun b hb => ?_, fun b b' hbb' => ?_, ?_⟩⟩
  · rw [vertex_double_eq_iff] at hb
    subst hb
    simpa using isDiscSeparating_cornerTriangle b hk
  · rw [ne_eq, vertex_double_eq_iff] at hb
    simp [hb]
  · by_cases hb : b = a
    · have : b' ≠ a := fun e => hbb' (hb.trans e.symm)
      simp [this]
    · simp [hb]
  · rw [doubleLink, tetrahedronPart_doubleSet]
    ext x
    simp [apply_ite (x ∈ ·)]

/-- The three coordinates that follow the corner `0`. -/
def lastCoords (x : stdSimplex ℝ (Fin 4)) : Fin 3 → ℝ := fun i => (x : Fin 4 → ℝ) i.succ

/-- The coordinates away from the corner add up to one half on the triangle. -/
theorem lastCoords_sum {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ cornerTriangle 0 2) :
    lastCoords x 0 + lastCoords x 1 + lastCoords x 2 = 1 / 2 := by
  rw [mem_cornerTriangle] at hx
  have := coord_sum x
  rw [Fin.sum_univ_four] at this
  simp only [lastCoords, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  linarith

/-- The least coordinate away from the corner `0`. -/
def lastCoordsMin (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  min (lastCoords x 0) (min (lastCoords x 1) (lastCoords x 2))

/-- The least of the three coordinates is at most each. -/
theorem lastCoordsMin_le (x : stdSimplex ℝ (Fin 4)) (i : Fin 3) :
    lastCoordsMin x ≤ lastCoords x i := by
  fin_cases i <;> simp [lastCoordsMin]

/-- The least coordinate is not negative. -/
theorem lastCoordsMin_nonneg (x : stdSimplex ℝ (Fin 4)) : 0 ≤ lastCoordsMin x := by
  simp only [lastCoordsMin, le_min_iff]
  exact ⟨coord_nonneg x _, coord_nonneg x _, coord_nonneg x _⟩

/-- The least coordinate is attained. -/
theorem exists_eq_lastCoordsMin (x : stdSimplex ℝ (Fin 4)) :
    ∃ i, lastCoords x i = lastCoordsMin x := by
  unfold lastCoordsMin
  rcases min_choice (lastCoords x 0) (min (lastCoords x 1) (lastCoords x 2)) with h | h
  · exact ⟨0, h.symm⟩
  · rcases min_choice (lastCoords x 1) (lastCoords x 2) with h' | h'
    · exact ⟨1, (h.trans h').symm⟩
    · exact ⟨2, (h.trans h').symm⟩

/-- The three coordinates are continuous. -/
theorem continuous_lastCoords (i : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 4) =>
    lastCoords x i :=
  (continuous_apply i.succ).comp continuous_subtype_val

/-- The unnormalised point of `ℝ³` of a point of the double of the triangle. -/
def linkLift (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![lastCoords p.2 0 - 1 / 6, lastCoords p.2 1 - 1 / 6, sgn p.1 * lastCoordsMin p.2]

/-- The unnormalised image avoids the origin. -/
theorem linkLift_ne_zero (t : Fin 2) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ cornerTriangle 0 2) :
    linkLift ⟨t, x⟩ ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [linkLift] at h0 h1 h2
  have hs := lastCoords_sum hx
  have hm : lastCoordsMin x = 1 / 6 := by
    have e2 : lastCoords x 2 = 1 / 6 := by linarith
    simp [lastCoordsMin, sub_eq_zero.1 h0, sub_eq_zero.1 h1, e2]
  rw [hm] at h2
  fin_cases t <;> simp [sgn] at h2

/-- Identified points have one image. -/
theorem linkLift_glued {p q : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)} (h : doubleGluing.Glued p q)
    (hp : p.2 ∈ cornerTriangle 0 2) : linkLift p = linkLift q := by
  have e : p.2 = q.2 := congrArg id (show doubleCoord (Quot.mk _ p) = doubleCoord (Quot.mk _ q) by
    rw [Quot.sound h])
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  dsimp only at e hp
  subst e
  obtain ⟨a, ha, -, -⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, a = i.succ := by
    refine ⟨_, (Fin.succ_pred a fun e => ?_).symm⟩
    subst e
    rw [mem_cornerTriangle] at hp
    dsimp only at ha
    rw [ha] at hp
    norm_num at hp
  have hm : lastCoordsMin x = 0 := le_antisymm (ha ▸ lastCoordsMin_le x i) (lastCoordsMin_nonneg x)
  simp [linkLift, hm]

/-- The point of the 2-sphere of a point of the double of the triangle. -/
def toLinkSphere (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  ‖linkLift p‖⁻¹ • linkLift p

/-- The points of the doubled triangle. -/
theorem mem_doubleLink_mk (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) (a : Fin 4) (k : ℝ) :
    Quot.mk doubleGluing.Glued p ∈ doubleLink a k ↔ p.2 ∈ cornerTriangle a k := Iff.rfl

open scoped Classical in
/-- The map of the doubled tetrahedron that is `toLinkSphere` on the link of the corner `0`. -/
def linkMap : doubleGluing.space → EuclideanSpace ℝ (Fin 3) :=
  Quot.lift (fun p => if p.2 ∈ cornerTriangle 0 2 then toLinkSphere p else 0) fun p q h => by
    have e : p.2 = q.2 := congrArg id (show doubleCoord (Quot.mk _ p) = doubleCoord (Quot.mk _ q) by
      rw [Quot.sound h])
    by_cases hp : p.2 ∈ cornerTriangle 0 2
    · rw [if_pos hp, if_pos (e ▸ hp), toLinkSphere, toLinkSphere, linkLift_glued h hp]
    · rw [if_neg hp, if_neg (e ▸ hp)]

/-- The map on the doubled triangle. -/
theorem linkMap_mk {p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)} (h : p.2 ∈ cornerTriangle 0 2) :
    linkMap (Quot.mk _ p) = toLinkSphere p := by
  classical
  exact if_pos h

/-- The triangle is closed. -/
theorem isClosed_cornerTriangle (a : Fin 4) (k : ℝ) : IsClosed (cornerTriangle a k) :=
  isClosed_eq (continuous_affineValue _) continuous_const

/-- The doubled tetrahedron is Hausdorff. -/
theorem t2Space_doubleSpace : T2Space doubleGluing.space := kHomeoSphere.symm.t2Space

/-- The map to the sphere is continuous on the link. -/
theorem continuousOn_linkMap : ContinuousOn linkMap (doubleLink 0 2) := by
  have := t2Space_doubleSpace
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  set P := Quot.mk doubleGluing.Glued ⁻¹' doubleLink 0 2 with hP
  have hPc : IsClosed P :=
    ((isClosed_cornerTriangle 0 2).preimage continuous_doubleCoord).preimage continuous_quot_mk
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  let q : P → doubleLink 0 2 := fun p => ⟨Quot.mk _ p.1, p.2⟩
  have hq : Topology.IsQuotientMap q := Topology.IsQuotientMap.of_surjective_continuous
    (fun y => by obtain ⟨p, hp⟩ := Quot.exists_rep y.1; exact
      ⟨⟨p, mem_preimage.2 (by rw [hp]; exact y.2)⟩, Subtype.ext hp⟩)
    (Continuous.subtype_mk (continuous_quot_mk.comp continuous_subtype_val) _)
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have hl0 : Continuous linkLift := by
    refine continuous_sigma fun t => ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hm : Continuous lastCoordsMin :=
      (continuous_lastCoords 0).min ((continuous_lastCoords 1).min (continuous_lastCoords 2))
    have c0 := continuous_lastCoords 0
    have c1 := continuous_lastCoords 1
    fin_cases i <;> simp <;> fun_prop
  have hl : Continuous fun p : P => linkLift p.1 := hl0.comp continuous_subtype_val
  have h : Continuous fun p : P => toLinkSphere p.1 :=
    (hl.norm.inv₀ fun p => norm_ne_zero_iff.2 (linkLift_ne_zero p.1.1 p.2)).smul hl
  exact h.congr fun p => (linkMap_mk p.2).symm

/-- The map to the sphere is injective on the link. -/
theorem linkMap_injOn : InjOn linkMap (doubleLink 0 2) := by
  rintro ⟨⟨t, x⟩⟩ hx ⟨⟨t', y⟩⟩ hy h
  rw [mem_doubleLink_mk] at hx hy
  rw [linkMap_mk hx, linkMap_mk hy, toLinkSphere, toLinkSphere] at h
  have hX := norm_ne_zero_iff.2 (linkLift_ne_zero t hx)
  set l := ‖linkLift ⟨t, x⟩‖ / ‖linkLift ⟨t', y⟩‖ with hl_def
  have hl : 0 < l := div_pos (norm_pos_iff.2 (linkLift_ne_zero t hx))
    (norm_pos_iff.2 (linkLift_ne_zero t' hy))
  have hG : linkLift ⟨t, x⟩ = l • linkLift ⟨t', y⟩ :=
    calc linkLift ⟨t, x⟩ = ‖linkLift ⟨t, x⟩‖ • (‖linkLift ⟨t, x⟩‖⁻¹ • linkLift ⟨t, x⟩) := by
          rw [smul_smul, mul_inv_cancel₀ hX, one_smul]
      _ = l • linkLift ⟨t', y⟩ := by rw [h, smul_smul, hl_def, div_eq_mul_inv]
  have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hG
  have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hG
  have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hG
  simp [linkLift] at c0 c1 c2
  have sx := lastCoords_sum hx
  have sy := lastCoords_sum hy
  have hxy : ∀ i, lastCoords x i = (1 - l) / 6 + l * lastCoords y i := by
    intro i; fin_cases i
    · simp; linear_combination c0
    · simp; linear_combination c1
    · simp; linear_combination sx - c0 - c1 - l * sy
  have hmx : lastCoordsMin x = (1 - l) / 6 + l * lastCoordsMin y := by
    have hm : Monotone fun s : ℝ => (1 - l) / 6 + l * s := fun s s' hss => by
      simp only; nlinarith
    simp only [lastCoordsMin, hxy, hm.map_min]
  have mx := lastCoordsMin_nonneg x
  have my := lastCoordsMin_nonneg y
  have hl1 : l = 1 ∧ (t = t' ∨ lastCoordsMin x = 0) := by
    fin_cases t <;> fin_cases t' <;> simp [sgn] at c2 ⊢
    · nlinarith
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · nlinarith
  have hxy' : x = y := by
    apply Subtype.ext
    funext i
    change (x : Fin 4 → ℝ) i = (y : Fin 4 → ℝ) i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [mem_cornerTriangle] at hx hy; linarith
    · have := hxy j
      rw [hl1.1] at this
      simpa [lastCoords] using this
  subst hxy'
  rcases hl1.2 with rfl | hm0
  · rfl
  · obtain ⟨i, hi⟩ := exists_eq_lastCoordsMin x
    exact mk_eq_of_zero (a := i.succ) (hi.trans hm0) t t'

/-- The map carries the link onto the sphere. -/
theorem linkMap_image : linkMap '' doubleLink 0 2 = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨t, x⟩⟩, hx, rfl⟩
    rw [mem_doubleLink_mk] at hx
    rw [linkMap_mk hx, toLinkSphere, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (linkLift_ne_zero t hx))]
  intro p hp
  rw [mem_sphere_zero_iff_norm] at hp
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq p
    rw [hp, Fin.sum_univ_three] at this
    simpa [sq_abs] using this.symm
  set u : Fin 3 → ℝ := ![p 0, p 1, -(p 0 + p 1)] with hu
  set m := -min (u 0) (min (u 1) (u 2)) with hm_def
  have v0 : -m ≤ p 0 := by simp [hm_def, hu]
  have v1 : -m ≤ p 1 := by simp [hm_def, hu]
  have v2 : -m ≤ -(p 0 + p 1) := by
    have : min (u 0) (min (u 1) (u 2)) ≤ u 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [hm_def, neg_neg]
    simpa [hu] using this
  have hm0 : 0 ≤ m := by linarith
  set s := p 2
  have hD : 0 < m + |s| := by
    rcases (add_nonneg hm0 (abs_nonneg s)).lt_or_eq with h | h
    · exact h
    exfalso
    have hs : s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg s])
    have hm : m = 0 := by rw [hs, abs_zero] at h; linarith
    rw [hm] at v0 v1 v2
    have e0 : p 0 = 0 := by linarith
    have e1 : p 1 = 0 := by linarith
    rw [e0, e1, hs] at hp2; norm_num at hp2
  set l := 1 / (6 * (m + |s|)) with hl_def
  have hl : 0 < l := by positivity
  have hlD : l * (m + |s|) = 1 / 6 := by rw [hl_def]; field_simp
  have hlm : l * m ≤ 1 / 6 := by nlinarith [abs_nonneg s]
  have b0 := mul_le_mul_of_nonneg_left v0 hl.le
  have b1 := mul_le_mul_of_nonneg_left v1 hl.le
  have b2 := mul_le_mul_of_nonneg_left v2 hl.le
  let x : stdSimplex ℝ (Fin 4) :=
    ⟨![1 / 2, 1 / 6 + l * u 0, 1 / 6 + l * u 1, 1 / 6 + l * u 2], fun i => by
      fin_cases i <;> simp [hu] <;> linarith, by simp [hu, Fin.sum_univ_four]; ring⟩
  have hxe : ∀ i, (x : Fin 4 → ℝ) i =
      ![1 / 2, 1 / 6 + l * u 0, 1 / 6 + l * u 1, 1 / 6 + l * u 2] i := fun _ => rfl
  have ht : ∀ i, lastCoords x i = 1 / 6 + l * u i := by
    intro i; rw [lastCoords, hxe]; fin_cases i <;> rfl
  have hxZ : x ∈ cornerTriangle 0 2 := by rw [mem_cornerTriangle, hxe]; norm_num
  have hmx : lastCoordsMin x = l * |s| := by
    have hm : Monotone fun z : ℝ => 1 / 6 + l * z := fun z z' hz => by simp only; nlinarith
    simp only [lastCoordsMin, ht, ← hm.map_min]
    have : min (u 0) (min (u 1) (u 2)) = -m := by rw [hm_def, neg_neg]
    rw [this]; linarith
  refine ⟨Quot.mk _ ⟨if 0 ≤ s then 0 else 1, x⟩, hxZ, ?_⟩
  rw [linkMap_mk hxZ, toLinkSphere]
  have hG : linkLift ⟨if 0 ≤ s then 0 else 1, x⟩ = l • p := by
    ext i
    fin_cases i
    · simp [linkLift, ht, hu]
    · simp [linkLift, ht, hu]
    · simp only [linkLift, hmx]
      by_cases h0 : 0 ≤ s
      · simp [h0, sgn, abs_of_nonneg h0, s]
      · simp [h0, sgn, abs_of_neg (not_le.1 h0), s]
  rw [hG, norm_smul, hp, Real.norm_of_nonneg hl.le, mul_one, smul_smul,
    inv_mul_cancel₀ hl.ne', one_smul]

/-- The link of a corner of the doubled tetrahedron is a 2-sphere. -/
theorem nonempty_doubleLink_homeomorph_sphere :
    Nonempty (doubleLink 0 2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hK : CompactSpace doubleGluing.space := kHomeoSphere.symm.compactSpace
  have hc : CompactSpace (doubleLink 0 2) := isCompact_iff_compactSpace.1
    ((isClosed_cornerTriangle 0 2).preimage continuous_doubleCoord).isCompact
  let f : doubleLink 0 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    ⟨linkMap p, linkMap_image ▸ mem_image_of_mem linkMap p.2⟩
  have hf : Continuous f := Continuous.subtype_mk continuousOn_linkMap.domRestrict _
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun p q h => ?_, fun y => ?_⟩)⟩
  · exact Subtype.ext (linkMap_injOn p.2 q.2 (congrArg Subtype.val h))
  · have hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ linkMap '' doubleLink 0 2 := by
      rw [linkMap_image]; exact y.2
    obtain ⟨p, hp, hpy⟩ := hy
    exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩

/-- One tetrahedron whose faces `0` and `1` are glued by exchanging these labels, and whose faces
`2` and `3` likewise. -/
def foldGluing : TetrahedralGluing (Fin 1) where
  partner f := (0, ![1, 0, 3, 2] f.2)
  vertexMap f := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The saddle function of the first octagon type, on the folded tetrahedron. -/
def foldSaddle : foldGluing.space → ℝ :=
  Quot.lift (fun p => octagonValue 1 p.2) fun p q h => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨a, -, -, hc⟩ := h
    have e0 := hc 0
    have e1 := hc 1
    have e2 := hc 2
    have e3 := hc 3
    fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at e0 e1 e2 e3 <;>
      simp only [octagonValue, Equiv.Perm.coe_one, id, e0, e1, e2, e3] <;> ring

/-- The surface in the folded tetrahedron made of one octagon. -/
def foldOctagon : Set foldGluing.space := {p | foldSaddle p = 0}

/-- The part of the folded surface is the model octagon. -/
theorem tetrahedronPart_foldOctagon (t : Fin 1) :
    foldGluing.tetrahedronPart t foldOctagon = {x | octagonValue 1 x = 0} := rfl

/-- The denominator of a stretch is positive. -/
theorem stretch_pos {k : ℝ} (hk : 0 < k) (x : stdSimplex ℝ (Fin 4)) :
    0 < (x : Fin 4 → ℝ) 0 + k * (1 - (x : Fin 4 → ℝ) 0) := by
  have h0 := coord_nonneg x 0
  have h1 := coord_le_one x 0
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_nonneg hk.le (sub_nonneg.2 h1)]

/-- The projective map of the tetrahedron that fixes the corners and multiplies the coordinates
away from the corner `0` by `k`. -/
def stretch (k : {k : ℝ // 0 < k}) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => (if i = 0 then (x : Fin 4 → ℝ) i else k.1 * (x : Fin 4 → ℝ) i) /
      ((x : Fin 4 → ℝ) 0 + k.1 * (1 - (x : Fin 4 → ℝ) 0)),
    fun i => by
      have := coord_nonneg x i
      have := k.2.le
      refine div_nonneg ?_ (stretch_pos k.2 x).le
      split <;> positivity,
    by
      have hs := coord_sum x
      rw [Fin.sum_univ_four] at hs
      rw [← Finset.sum_div, Fin.sum_univ_four, div_eq_one_iff_eq (stretch_pos k.2 x).ne']
      simp
      linear_combination k.1 * hs⟩

/-- The coordinates of a stretched point. -/
theorem stretch_apply (k : {k : ℝ // 0 < k}) (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (stretch k x : Fin 4 → ℝ) i =
      (if i = 0 then (x : Fin 4 → ℝ) i else k.1 * (x : Fin 4 → ℝ) i) /
        ((x : Fin 4 → ℝ) 0 + k.1 * (1 - (x : Fin 4 → ℝ) 0)) := rfl

/-- A stretch keeps the vanishing coordinates. -/
theorem stretch_eq_zero_iff (k : {k : ℝ // 0 < k}) (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (stretch k x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0 := by
  rw [stretch_apply, div_eq_zero_iff]
  have := (stretch_pos k.2 x).ne'
  split <;> simp [this, k.2.ne']

/-- Stretches with inverse factors undo each other. -/
theorem stretch_stretch (k l : {k : ℝ // 0 < k}) (h : k.1 * l.1 = 1) (x : stdSimplex ℝ (Fin 4)) :
    stretch l (stretch k x) = x := by
  have hd := (stretch_pos k.2 x).ne'
  set D := (x : Fin 4 → ℝ) 0 + k.1 * (1 - (x : Fin 4 → ℝ) 0) with hD
  have h0 : (stretch k x : Fin 4 → ℝ) 0 = (x : Fin 4 → ℝ) 0 / D := by simp [stretch_apply, hD]
  have hden : (stretch k x : Fin 4 → ℝ) 0 + l.1 * (1 - (stretch k x : Fin 4 → ℝ) 0) = 1 / D := by
    rw [h0]
    field_simp
    rw [hD]
    linear_combination (1 - (x : Fin 4 → ℝ) 0) * h
  apply Subtype.ext
  funext i
  change (stretch l (stretch k x) : Fin 4 → ℝ) i = (x : Fin 4 → ℝ) i
  rw [stretch_apply, hden]
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, h0]
    field_simp
  · rw [if_neg hi, stretch_apply, if_neg hi, ← hD]
    field_simp
    linear_combination (x : Fin 4 → ℝ) i * h

/-- A stretch is continuous in factor and point. -/
theorem continuous_stretch {Y : Type*} [TopologicalSpace Y] {k : Y → {k : ℝ // 0 < k}}
    {x : Y → stdSimplex ℝ (Fin 4)} (hk : Continuous k) (hx : Continuous x) :
    Continuous fun y => stretch (k y) (x y) := by
  have hxi : ∀ i, Continuous fun y => (x y : Fin 4 → ℝ) i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hx)
  have hk' : Continuous fun y => (k y).1 := continuous_subtype_val.comp hk
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.div ?_ ((hxi 0).add (hk'.mul (continuous_const.sub (hxi 0))))
    fun y => (stretch_pos (k y).2 (x y)).ne'
  by_cases h : i = 0
  · simp only [h, if_true]; exact hxi 0
  · simp only [h, if_false]; exact hk'.mul (hxi i)

/-- The stretch on both tetrahedra of the double. -/
def doubleStretch (k : {k : ℝ // 0 < k}) : doubleGluing.space → doubleGluing.space :=
  Quot.lift (fun p => Quot.mk _ ⟨p.1, stretch k p.2⟩) fun p q h => by
    have e : p.2 = q.2 := congrArg id (show doubleCoord (Quot.mk _ p) = doubleCoord (Quot.mk _ q) by
      rw [Quot.sound h])
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    dsimp only at e ⊢
    subst e
    obtain ⟨a, ha, -, -⟩ := h
    exact mk_eq_of_zero ((stretch_eq_zero_iff k x a).2 ha) t t'

/-- The stretch of the double is continuous in factor and point. -/
theorem continuous_doubleStretch {Y : Type*} [TopologicalSpace Y] {k : Y → {k : ℝ // 0 < k}}
    (hk : Continuous k) :
    Continuous fun p : Y × doubleGluing.space => doubleStretch (k p.1) p.2 := by
  have := t2Space_doubleSpace
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hp : IsProperMap (Prod.map (id : Y → Y) (Quot.mk doubleGluing.Glued)) :=
    isProperMap_id.prodMap continuous_quot_mk.isProperMap
  have hq : Topology.IsQuotientMap (Prod.map (id : Y → Y) (Quot.mk doubleGluing.Glued)) :=
    hp.isClosedMap.isQuotientMap hp.continuous
      (Function.surjective_id.prodMap Quot.mk_surjective)
  rw [hq.continuous_iff]
  have hsig : Continuous fun p : Y × (Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) =>
      (p.1, p.2.2) := continuous_fst.prodMk ((continuous_sigma fun _ => continuous_id).comp
        continuous_snd)
  have hs := continuous_stretch (hk.comp continuous_fst) continuous_snd
  have ht : Continuous fun p : Y × (Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) => p.2.1 :=
    (continuous_sigma fun _ => continuous_const).comp continuous_snd
  change Continuous fun p : Y × (Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) =>
    Quot.mk doubleGluing.Glued ⟨p.2.1, stretch (k p.1) p.2.2⟩
  exact continuous_quot_mk.comp
    (show Continuous fun p : Y × (Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) =>
      (⟨p.2.1, stretch (k p.1) p.2.2⟩ : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) from
      (show Continuous fun q : Fin 2 × stdSimplex ℝ (Fin 4) =>
          (⟨q.1, q.2⟩ : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) from
        continuous_prod_of_discrete_left.2 fun i =>
          continuous_sigmaMk (σ := fun _ : Fin 2 => stdSimplex ℝ (Fin 4)) (i := i)).comp
        (ht.prodMk (hs.comp hsig)))

/-- Stretches of the double undo each other. -/
theorem doubleStretch_doubleStretch (k l : {k : ℝ // 0 < k}) (h : k.1 * l.1 = 1)
    (p : doubleGluing.space) : doubleStretch l (doubleStretch k p) = p := by
  obtain ⟨⟨t, x⟩⟩ := p
  exact congrArg (fun y => Quot.mk doubleGluing.Glued ⟨t, y⟩) (stretch_stretch k l h x)

/-- The stretch of the double as a homeomorphism. -/
def doubleStretchHomeo (k : {k : ℝ // 0 < k}) : doubleGluing.space ≃ₜ doubleGluing.space where
  toFun := doubleStretch k
  invFun := doubleStretch ⟨k.1⁻¹, inv_pos.2 k.2⟩
  left_inv := doubleStretch_doubleStretch _ _ (mul_inv_cancel₀ k.2.ne')
  right_inv := doubleStretch_doubleStretch _ _ (inv_mul_cancel₀ k.2.ne')
  continuous_toFun :=
    (continuous_doubleStretch (Y := Unit) (k := fun _ => k) continuous_const).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)
  continuous_invFun :=
    (continuous_doubleStretch (Y := Unit) (k := fun _ => ⟨k.1⁻¹, inv_pos.2 k.2⟩)
      continuous_const).comp (continuous_const (y := ()) |>.prodMk continuous_id)

/-- A stretch maps each simplex of the double onto itself. -/
theorem doubleStretch_image_simplexSet (k : {k : ℝ // 0 < k}) (t : Fin 2) (F : Finset (Fin 4)) :
    doubleStretch k '' doubleGluing.simplexSet t F = doubleGluing.simplexSet t F := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨stretch k x, fun i hi => (stretch_eq_zero_iff k x i).2 (hx i hi), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Quot.mk _ ⟨t, stretch ⟨k.1⁻¹, inv_pos.2 k.2⟩ x⟩,
      ⟨_, fun i hi => (stretch_eq_zero_iff _ x i).2 (hx i hi), rfl⟩,
      congrArg (fun y => Quot.mk doubleGluing.Glued ⟨t, y⟩)
        (stretch_stretch _ _ (inv_mul_cancel₀ k.2.ne') x)⟩

end TetrahedralGluing
