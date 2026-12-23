import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Model
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimMatching
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Basic

/-!
# An ideal triangulation as a scheme of polygons

The faces of an ideal triangulation, each side labelled by its edge with the sense in which it runs
along it, form a scheme of triangles. The surface is the realisation of this scheme, each side
being carried to its edge in the parameter of the edge.

## Main definitions

* `Canon.IdealTriangulation.scheme`: the scheme of triangles.

## Main results

* `Canon.IdealTriangulation.exists_homeomorph_scheme`: the surface is its realisation.
-/

noncomputable section

open Set Metric
open scoped Real

namespace Canon

/-- The `k`-th side of the rim of the triangle. -/
lemma rimPath_add (k : Fin 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    rimPath ((k : ℕ) + u) = sidePath k u := by
  obtain ⟨h₀, h₁⟩ := hu
  rcases h₀.eq_or_lt with rfl | h₀'
  · fin_cases k <;> norm_num [rimPath, sidePath, stdTriangleVertex, Fin.add_def]
  · fin_cases k <;> simp [rimPath, h₁, show ¬ 1 + u ≤ 1 by linarith, show 1 + u ≤ 2 by linarith,
      show ¬ 2 + u ≤ 1 by linarith, show ¬ 2 + u ≤ 2 by linarith]

/-- The rim of the standard triangle is a rim loop. -/
lemma isRimLoop_rimPath : IsRimLoop 3 rimPath :=
  ⟨by norm_num, continuous_rimPath.continuousOn, injOn_rimPath, rimPath_three, range_rimPath⟩

/-- The disc is the triangle, the rim of a polygon going along a given rim loop. -/
theorem exists_homeomorph_stdTriangle_of_isRimLoop {n : ℕ} {β : ℝ → EuclideanPlane}
    (hβ : IsRimLoop (n : ℝ) β) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ stdTriangle,
      ∀ t ∈ Icc (0 : ℝ) n, (e (polygonPoint n t) : EuclideanPlane) = β t := by
  set F : ℝ → ℝ → ℂ := fun r t => (r : ℂ) * Circle.exp (2 * π * (t / n))
  have hn : (0 : ℝ) < n := hβ.pos
  have hnorm : ∀ r t, ‖F r t‖ = |r| := fun r t => by
    simp only [F, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]
  obtain ⟨G, hGc, hGF, -, -⟩ := exists_cone_descend hβ (F := F) (x₀ := 0)
    (by fun_prop) (fun t _ => by simp [F])
    (fun r _ => by
      simp only [F, div_self hn.ne', zero_div, mul_zero, mul_one, Circle.exp_two_pi,
        Circle.exp_zero])
  have hrep : ∀ z ∈ stdTriangle, ∃ r ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) n,
      rimCone r (β t) = z := fun z hz => by
    obtain ⟨r, hr, p, hp, rfl⟩ := exists_rimCone_eq hz
    obtain ⟨t, ht, rfl⟩ := hβ.exists_eq hp
    exact ⟨r, hr, t, ht, rfl⟩
  let φ : stdTriangle → closedBall (0 : ℂ) 1 := fun z => ⟨G z, by
    obtain ⟨r, hr, t, ht, e⟩ := hrep z z.2
    rw [mem_closedBall_zero_iff, ← e, hGF r hr t (Ico_subset_Icc_self ht), hnorm,
      abs_of_nonneg hr.1]
    exact hr.2⟩
  have hφc : Continuous φ := (hGc.domRestrict).subtype_mk _
  have hφi : Function.Injective φ := by
    rintro ⟨z, hz⟩ ⟨w, hw⟩ h
    obtain ⟨r, hr, t, ht, rfl⟩ := hrep z hz
    obtain ⟨r', hr', t', ht', rfl⟩ := hrep w hw
    have hG : G (rimCone r (β t)) = G (rimCone r' (β t')) := congrArg Subtype.val h
    rw [hGF r hr t (Ico_subset_Icc_self ht), hGF r' hr' t' (Ico_subset_Icc_self ht')] at hG
    obtain rfl : r = r' := by
      have := congrArg norm hG
      rwa [hnorm, hnorm, abs_of_nonneg hr.1, abs_of_nonneg hr'.1] at this
    rcases hr.1.eq_or_lt with rfl | hr₀
    · simp [rimCone_zero]
    have he : Circle.exp (2 * π * (t / n)) = Circle.exp (2 * π * (t' / n)) :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr₀.ne') hG)
    have hmem : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) n → 2 * π * (s / n) ∈ Ico 0 (2 * π) := fun {s} hs =>
      ⟨mul_nonneg Real.two_pi_pos.le (div_nonneg hs.1 hn.le),
        mul_lt_of_lt_one_right Real.two_pi_pos ((div_lt_one hn).2 hs.2)⟩
    have := Circle.exp_injOn_Ico (by simp) (hmem ht) (hmem ht') he
    obtain rfl : t = t' := by
      rwa [mul_right_inj' Real.two_pi_pos.ne', div_left_inj' hn.ne'] at this
    rfl
  have hφs : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    set t : ℝ := n * Int.fract (Complex.arg w / (2 * π))
    have ht : t ∈ Icc (0 : ℝ) n := ⟨mul_nonneg hn.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hn.le (Int.fract_lt_one _).le⟩
    have hr : ‖w‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg w, mem_closedBall_zero_iff.1 hw⟩
    refine ⟨⟨rimCone ‖w‖ (β t), ?_⟩, Subtype.ext ?_⟩
    · rcases hr.2.eq_or_lt with e | h
      · simpa [e, rimCone_one] using (hβ.mem ht).1
      · exact stdTriangleInterior_subset (rimCone_mem_interior ⟨hr.1, h⟩ (hβ.mem ht).1)
    · show G _ = w
      rw [hGF _ hr t ht]
      have : Circle.exp (2 * π * (t / n)) = Circle.exp (Complex.arg w) := by
        refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg w / (2 * π)⌋, ?_⟩
        rw [show t / n = Int.fract (Complex.arg w / (2 * π)) from by
          simp [t, mul_div_cancel_left₀ _ hn.ne']]
        rw [Int.fract]
        push_cast
        field_simp
        ring
      simp only [F]
      rw [this, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have := isCompact_iff_compactSpace.1 isCompact_stdTriangle
  set h : stdTriangle ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩) hφc
  refine ⟨h.symm, fun t ht => ?_⟩
  have : h ⟨β t, (hβ.mem ht).1⟩ = polygonPoint n t := Subtype.ext <| by
    show G (β t) = _
    rw [← rimCone_one (β t), hGF 1 (right_mem_Icc.2 zero_le_one) t ht]
    simp [F, polygonPoint]
  rw [← this, Homeomorph.symm_apply_apply]

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

open scoped Classical in
/-- Whether a side of a face starts at the start of its edge. -/
def sense (f : Fin T.numFaces) (k : Fin 3) : Bool :=
  decide (T.sideEnd f k k = 0)

/-- The scheme of triangles of an ideal triangulation. -/
def scheme : PolygonScheme (Fin T.numFaces) (Fin T.numEdges) PUnit where
  word f := List.ofFn fun k => (T.side f k, T.sense f k)
  shift := 1

@[simp]
lemma length_word_scheme (f : Fin T.numFaces) : (T.scheme.word f).length = 3 :=
  List.length_ofFn

/-- The sides of the scheme. -/
lemma isSide_scheme_iff {f : Fin T.numFaces} {k : ℕ} {a : Fin T.numEdges × Bool} :
    T.scheme.IsSide f k a ↔ ∃ j : Fin 3, (j : ℕ) = k ∧ a = (T.side f j, T.sense f j) := by
  rw [PolygonScheme.IsSide, scheme]
  simp only [List.getElem?_eq_some_iff, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun ⟨h, e⟩ => ⟨⟨k, h⟩, rfl, e.symm⟩, fun ⟨j,
    hj, e⟩ => ⟨hj ▸ j.2, by subst hj; exact e.symm⟩⟩

/-- Two sides on one edge have opposite senses. -/
lemma sense_eq_not {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) : T.sense p.1 p.2 = !T.sense q.1 q.2 := by
  classical
  have e : T.sideEnd p.1 p.2 p.2 = 1 - T.sideEnd q.1 q.2 q.2 := by
    rw [T.sideEnd_eq_of_side_eq hne h, sideEnd_succ]
  rcases T.sideEnd_eq_zero_or_one q.1 q.2 q.2 with hq | hq <;> simp [sense, e, hq]

/-- A side with its sense is the side of one face only. -/
lemma eq_of_side_sense_eq {p q : Fin T.numFaces × Fin 3} (h : T.side p.1 p.2 = T.side q.1 q.2)
    (h' : T.sense p.1 p.2 = T.sense q.1 q.2) : p = q := by
  by_contra hne
  simp [T.sense_eq_not hne h] at h'

/-- The point of an edge at a parameter of a side. -/
def sidePoint (f : Fin T.numFaces) (k : Fin 3) (s : ℝ) : S.carrier :=
  T.edge (T.side f k) (if T.sense f k then s else 1 - s)

/-- A side in the parameter of its edge. -/
lemma exists_sideReparam (f : Fin T.numFaces) (k : Fin 3) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ StrictMonoOn ψ (Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.face f (sidePath k (ψ s)) = T.sidePoint f k s := by
  classical
  obtain ⟨φ, hc, hm, he, hs, hd⟩ := T.exists_side_parameter_monotone f k
  have h0 : T.sideEnd f k k = φ 0 := by
    rw [sideEnd, if_pos rfl, T.eqOn_sideParam f k hc hm he (left_mem_Icc.2 zero_le_one)]
  set θ : ℝ → ℝ := fun s => if T.sense f k then φ s else 1 - φ s with hθ
  have key : StrictMonoOn θ (Ioo 0 1) ∧ θ 0 = 0 ∧ θ 1 = 1 := by
    rcases hd with ⟨hmo, e0, e1⟩ | ⟨ha, e0, e1⟩
    · have hb : T.sense f k = true := by simp [sense, h0, e0]
      exact ⟨fun s hs u hu h => by simpa [hθ, hb] using hmo hs hu h,
        by simp [hθ, hb, e0], by simp [hθ, hb, e1]⟩
    · have hb : T.sense f k = false := by simp [sense, h0, e0]
      exact ⟨fun s hs u hu h => by simpa [hθ, hb] using ha hs hu h,
        by simp [hθ, hb, e0], by simp [hθ, hb, e1]⟩
  obtain ⟨hθm, hθ0, hθ1⟩ := key
  have hθimg : θ '' Ioo 0 1 = Ioo 0 1 := by
    cases hb : T.sense f k
    · simp only [hθ, hb, Bool.false_eq_true, if_false]
      rw [← image_image (fun y => 1 - y) φ, hs.image_eq_of_mapsTo hm, image_const_sub_Ioo]
      simp
    · simp only [hθ, hb, if_true]
      exact hs.image_eq_of_mapsTo hm
  have hθi : InjOn θ (Ioo 0 1) := hθm.injOn
  set g : ℝ → ℝ := Function.invFunOn θ (Ioo 0 1)
  have hg : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (0 : ℝ) 1 ∧ θ (g s) = s := fun s hs =>
    have he : ∃ u ∈ Ioo (0 : ℝ) 1, θ u = s := hθimg.superset hs
    ⟨Function.invFunOn_mem he, Function.invFunOn_eq he⟩
  have hgm : StrictMonoOn g (Ioo 0 1) := fun s hs u hu h => by
    refine (hθm.lt_iff_lt (hg s hs).1 (hg u hu).1).1 ?_
    rwa [(hg s hs).2, (hg u hu).2]
  have hgimg : g '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun s hs => (hg s hs).1) fun u hu => ?_
    have hu' : θ u ∈ Ioo (0 : ℝ) 1 := hθimg.subset (mem_image_of_mem θ hu)
    exact ⟨θ u, hu', hθi (hg _ hu').1 hu (hg _ hu').2⟩
  obtain ⟨χ, hχc, hχe, hχ0, hχ1⟩ := exists_continuous_extension_Ioo hgm hgimg
  have hχI : ∀ s ∈ Icc (0 : ℝ) 1, θ (χ s) = s ∧ χ s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · rw [hχ0]; exact ⟨hθ0, left_mem_Icc.2 zero_le_one⟩
    · rw [hχ1]; exact ⟨hθ1, right_mem_Icc.2 zero_le_one⟩
    · rw [hχe h]; exact ⟨(hg s h).2, Ioo_subset_Icc_self (hg s h).1⟩
  have hχm : StrictMonoOn χ (Icc 0 1) := by
    intro s hs u hu h
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · rw [hχ0]
      exact (hχI u hu).2.1.lt_of_ne fun e => h.ne (by rw [← (hχI u hu).1, ← e, hθ0])
    · linarith [hu.2]
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
      · linarith [hs.1]
      · rw [hχ1, hχe hs']
        exact (hg s hs').1.2
      · rw [hχe hs', hχe hu']
        exact hgm hs' hu' h
  refine ⟨fun s => χ (projIcc (0 : ℝ) 1 zero_le_one s), ?_, ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · exact hχc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  · exact fun s u h => hχm.monotoneOn (projIcc (0 : ℝ) 1 zero_le_one s).2
      (projIcc (0 : ℝ) 1 zero_le_one u).2 (monotone_projIcc zero_le_one h)
  · intro s hs u hu h
    simpa [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one hu] using hχm hs hu h
  · simp [hχ0]
  · simp [hχ1]
  · simp only [projIcc_of_mem zero_le_one hs]
    rw [← he _ (hχI s hs).2, sidePoint]
    congr 1
    have := (hχI s hs).1
    cases hb : T.sense f k <;> simp [hθ, hb] at this ⊢ <;> linarith

/-- A face as a triangle of the scheme: the disc with each side in the parameter of its edge. -/
lemma exists_facePolygon (f : Fin T.numFaces) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ stdTriangle, ∀ (k : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1,
      (e (polygonPoint 3 ((k : ℕ) + s)) : EuclideanPlane) ∈ sidePath k '' Icc 0 1 ∧
        T.face f (e (polygonPoint 3 ((k : ℕ) + s))) = T.sidePoint f k s ∧
        (s = 0 → (e (polygonPoint 3 ((k : ℕ) + s)) : EuclideanPlane) = stdTriangleVertex k) ∧
        (s = 1 → (e (polygonPoint 3 ((k : ℕ) + s)) : EuclideanPlane) = stdTriangleVertex (k + 1)) := by
  choose ψ hψc hψm hψs hψ0 hψ1 hψe using T.exists_sideReparam f
  have hψI : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ψ k s ∈ Icc (0 : ℝ) 1 := fun k s hs =>
    ⟨hψ0 k ▸ hψm k hs.1, hψ1 k ▸ hψm k hs.2⟩
  -- the times at which the sides are passed
  set μ : ℝ → ℝ := fun t =>
    ψ 0 (projIcc (0 : ℝ) 1 zero_le_one t) + ψ 1 (projIcc (0 : ℝ) 1 zero_le_one (t - 1)) +
      ψ 2 (projIcc (0 : ℝ) 1 zero_le_one (t - 2))
  have hμ : ∀ (k : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1, μ ((k : ℕ) + s) = (k : ℕ) + ψ k s := by
    intro k s hs
    have hlo : ∀ x ≤ (0 : ℝ), ∀ j, ψ j (projIcc (0 : ℝ) 1 zero_le_one x) = 0 := fun x hx j => by
      simp [projIcc_of_le_left zero_le_one hx, hψ0 j]
    have hhi : ∀ x, (1 : ℝ) ≤ x → ∀ j, ψ j (projIcc (0 : ℝ) 1 zero_le_one x) = 1 := fun x hx j => by
      simp [projIcc_of_right_le zero_le_one hx, hψ1 j]
    obtain ⟨h₀, h₁⟩ := hs
    fin_cases k
    · simp [μ, hlo (s - 1) (by linarith), hlo (s - 2) (by linarith),
        projIcc_of_mem zero_le_one ⟨h₀, h₁⟩]
    · simp [μ, hhi (1 + s) (by linarith), hlo (1 + s - 2) (by linarith),
        projIcc_of_mem zero_le_one ⟨h₀, h₁⟩]
    · simp [μ, hhi (2 + s) (by linarith), hhi (2 + s - 1) (by linarith),
        projIcc_of_mem zero_le_one ⟨h₀, h₁⟩]
      norm_num
  have hμm : StrictMonoOn μ (Icc 0 3) := by
    intro t ht u hu h
    set p := fun x : ℝ => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    have hp : ∀ x ∈ Icc (0 : ℝ) 3, p x + p (x - 1) + p (x - 2) = x := fun x hx => by
      obtain ⟨hx₀, hx₃⟩ := hx
      simp only [p, coe_projIcc]
      rcases le_total x 1 with a | a <;> rcases le_total x 2 with b | b <;>
        first
        | (rw [min_eq_right (by linarith : x ≤ 1), max_eq_right hx₀,
            max_eq_left (by simp [a] : min 1 (x - 1) ≤ 0),
            max_eq_left ((min_le_right _ _).trans (by linarith) : min 1 (x - 2) ≤ 0)]; ring)
        | (rw [min_eq_left a, max_eq_right zero_le_one, min_eq_right (by linarith : x - 1 ≤ 1),
            max_eq_right (by linarith : 0 ≤ x - 1),
            max_eq_left ((min_le_right _ _).trans (by linarith) : min 1 (x - 2) ≤ 0)]; ring)
        | (rw [min_eq_left a, max_eq_right zero_le_one, min_eq_left (by linarith : 1 ≤ x - 1),
            max_eq_right zero_le_one, min_eq_right (by linarith : x - 2 ≤ 1),
            max_eq_right (by linarith : 0 ≤ x - 2)]; ring)
    have hle : ∀ c : ℝ, p (t - c) ≤ p (u - c) := fun c =>
      monotone_projIcc zero_le_one (sub_le_sub_right h.le c)
    have hmem : ∀ x, p x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc (0 : ℝ) 1 zero_le_one x).2
    have h₀ : p t ≤ p u := monotone_projIcc zero_le_one h.le
    show ψ 0 (p t) + ψ 1 (p (t - 1)) + ψ 2 (p (t - 2)) <
      ψ 0 (p u) + ψ 1 (p (u - 1)) + ψ 2 (p (u - 2))
    have a := hψm 0 h₀
    have b := hψm 1 (hle 1)
    have c := hψm 2 (hle 2)
    rcases h₀.lt_or_eq with h' | h'
    · linarith [hψs 0 (hmem _) (hmem _) h']
    rcases (hle 1).lt_or_eq with h'' | h''
    · linarith [hψs 1 (hmem _) (hmem _) h'']
    rcases (hle 2).lt_or_eq with h''' | h'''
    · linarith [hψs 2 (hmem _) (hmem _) h''']
    linarith [hp t ht, hp u hu]
  have hμc : Continuous μ := by
    have hp : Continuous fun x : ℝ => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    exact (((hψc 0).comp hp).add ((hψc 1).comp (hp.comp (by fun_prop)))).add
      ((hψc 2).comp (hp.comp (by fun_prop)))
  have hμ0 : μ 0 = 0 := by simpa [hψ0 0] using hμ 0 0 (left_mem_Icc.2 zero_le_one)
  have hμ3 : μ 3 = 3 := by
    have := hμ 2 1 (right_mem_Icc.2 zero_le_one)
    norm_num [hψ1 2] at this
    exact this
  have hloop := isRimLoop_rimPath.comp (by norm_num : (0 : ℝ) < 3) hμc.continuousOn hμm hμ0 hμ3
  obtain ⟨e, he⟩ := exists_homeomorph_stdTriangle_of_isRimLoop (n := 3) (by exact_mod_cast hloop)
  refine ⟨e, fun k s hs => ?_⟩
  have hks : ((k : ℕ) : ℝ) + s ∈ Icc (0 : ℝ) (3 : ℕ) := by
    have : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (k : ℕ) ≤ 2)
    exact ⟨by linarith [hs.1, (k : ℕ).cast_nonneg (α := ℝ)], by push_cast; linarith [hs.2]⟩
  rw [he _ hks, Function.comp_apply, hμ k s hs, rimPath_add k (hψI k s hs)]
  refine ⟨mem_image_of_mem _ (hψI k s hs), hψe k s hs, ?_, ?_⟩ <;> rintro rfl
  · simp [sidePath, hψ0 k]
  · simp [sidePath, hψ1 k]

/-- **The surface of an ideal triangulation is the realisation of its scheme**, with each side
carried to its edge in the parameter of the edge. -/
theorem exists_homeomorph_scheme :
    ∃ Φ : T.scheme.Realisation ≃ₜ S.carrier, ∀ f (k : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1,
      Φ (T.scheme.pt 1 f (polygonPoint 3 ((k : ℕ) + s))) = T.sidePoint f k s := by
  classical
  choose e he using T.exists_facePolygon
  -- the map to the surface
  let Φ : T.scheme.Realisation → S.carrier :=
    Quot.lift (fun x => T.face x.1.2 (e x.1.2 x.2)) fun x y h => by
      obtain ⟨g, i, j, k, l, a, s, hk, hl, hs, rfl, rfl⟩ := h
      obtain ⟨k, rfl, ha⟩ := T.isSide_scheme_iff.1 hk
      obtain ⟨l, rfl, hb⟩ := T.isSide_scheme_iff.1 hl
      subst ha
      obtain ⟨h1, h2⟩ := Prod.mk.inj hb
      simp only [length_word_scheme]
      rw [(he i k s hs).2.1, (he j l (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.1,
        sidePoint, sidePoint, ← h1, ← h2]
      cases T.sense i k <;> simp
  have hΦ : ∀ g f z, Φ (T.scheme.pt g f z) = T.face f (e f z) := fun g f z => rfl
  have hΦc : Continuous Φ := T.scheme.continuous_iff.2 fun g f =>
    (T.face_continuousOn f).comp_continuous (continuous_subtype_val.comp (e f).continuous)
      fun z => (e f z).2
  have hΦs : Function.Surjective Φ := fun x => by
    obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq x
    exact ⟨T.scheme.pt 1 f ((e f).symm ⟨z, hz⟩), by simp [hΦ]⟩
  -- the points over the triangle
  let q : ∀ f, stdTriangle → T.scheme.Realisation := fun f z => T.scheme.pt 1 f ((e f).symm z)
  have hside : ∀ f (k : Fin 3) (z : stdTriangle), (z : EuclideanPlane) ∈ stdTriangleSide k →
      ∃ s ∈ Ioo (0 : ℝ) 1, q f z = T.scheme.pt 1 f (polygonPoint 3 ((k : ℕ) + s)) ∧
        T.face f z = T.sidePoint f k s := by
    intro f k z hz
    -- the point of the edge fixes the parameter
    obtain ⟨t, ht, hte⟩ := (T.face_side f k).mapsTo hz
    set s := if T.sense f k then t else 1 - t with hsd
    have hs : s ∈ Ioo (0 : ℝ) 1 := by
      rw [hsd]; split_ifs
      exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    have hpt : T.sidePoint f k s = T.face f z := by
      rw [sidePoint, hsd, ← hte]; split_ifs <;> simp
    obtain ⟨⟨u, hu, hue⟩, hse, -⟩ := he f k s (Ioo_subset_Icc_self hs)
    have hm : T.sidePoint f k s ∉ S.marked := hpt ▸ hte ▸ (T.edge _).notMem_marked t ht
    have huI : sidePath k u ∈ stdTriangleSide k := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
      · exact absurd (by rw [← hse, ← hue]; simpa [sidePath] using T.face_vertex_mem_marked f k) hm
      · exact absurd (by
          rw [← hse, ← hue]; simpa [sidePath] using T.face_vertex_mem_marked f (k + 1)) hm
      · exact sidePath_image k ▸ mem_image_of_mem _ hu'
    have heq : (e f (polygonPoint 3 ((k : ℕ) + s)) : EuclideanPlane) = z :=
      (T.face_side f k).injOn (hue ▸ huI) hz (hse.trans hpt)
    exact ⟨s, hs, congrArg (T.scheme.pt 1 f) ((e f).symm_apply_eq.2 (Subtype.ext heq.symm)),
      hpt.symm⟩
  have hends : ∀ f (k : Fin 3),
      q f ⟨_, stdTriangleVertex_mem k⟩ = T.scheme.pt 1 f (polygonPoint 3 ((k : ℕ) + 0)) ∧
        q f ⟨_, stdTriangleVertex_mem (k + 1)⟩ =
          T.scheme.pt 1 f (polygonPoint 3 ((k : ℕ) + 1)) := by
    intro f k
    refine ⟨congrArg (T.scheme.pt 1 f) ((e f).symm_apply_eq.2 (Subtype.ext ?_)),
      congrArg (T.scheme.pt 1 f) ((e f).symm_apply_eq.2 (Subtype.ext ?_))⟩
    · exact ((he f k 0 (left_mem_Icc.2 zero_le_one)).2.2.1 rfl).symm
    · exact ((he f k 1 (right_mem_Icc.2 zero_le_one)).2.2.2 rfl).symm
  have hglue : ∀ {p r : Fin T.numFaces × Fin 3}, p ≠ r → T.side p.1 p.2 = T.side r.1 r.2 →
      ∀ s ∈ Icc (0 : ℝ) 1, T.scheme.pt 1 p.1 (polygonPoint 3 ((p.2 : ℕ) + s)) =
        T.scheme.pt 1 r.1 (polygonPoint 3 ((r.2 : ℕ) + (1 - s))) := by
    intro p r hne h s hs
    have := T.scheme.pt_eq_of_isSide (T.isSide_scheme_iff.2 ⟨p.2, rfl, rfl⟩)
      (T.isSide_scheme_iff.2 ⟨r.2, rfl, Prod.ext h (T.sense_eq_not hne.symm h.symm).symm⟩) hs 1
    simp only [length_word_scheme] at this
    exact this
  have hq : ∀ f g (z : stdTriangle) (w : stdTriangle), T.face f z = T.face g w → q f z = q g w := by
    intro f g z w h
    rcases mem_stdTriangle_cases z.2 with hz | ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨rfl, e₂⟩ := T.eq_of_face_eq_interior w.2 hz h.symm
      rw [Subtype.ext e₂]
    · obtain ⟨l, hl, hside'⟩ := T.exists_side_of_face_mem_inner w.2
        (h ▸ (T.face_side f k).mapsTo hk)
      obtain ⟨s, hs, hqs, hfs⟩ := hside f k z hk
      obtain ⟨u, hu, hqu, hfu⟩ := hside g l w hl
      by_cases hp : ((f, k) : Fin T.numFaces × Fin 3) = (g, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rw [Subtype.ext ((T.face_side f k).injOn hk hl h)]
      have hsu : u = 1 - s := by
        have e₁ := hfs.symm.trans (h.trans hfu)
        simp only [sidePoint, T.sense_eq_not hp hside'.symm, hside'] at e₁
        cases hb : T.sense g l
        · simp only [hb, Bool.not_false, if_true, Bool.false_eq_true, if_false] at e₁
          have := (T.edge _).injOn hs ⟨by linarith [hu.2], by linarith [hu.1]⟩ e₁
          linarith
        · simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, if_true] at e₁
          have := (T.edge _).injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩ hu e₁
          linarith
      rw [hqs, hqu, hsu]
      exact hglue hp hside'.symm s (Ioo_subset_Icc_self hs)
    · obtain ⟨m, hm⟩ := (T.face_mem_marked_iff w.2).1 (h ▸ hk ▸ T.face_vertex_mem_marked f k)
      -- corners at one marked point follow one another
      have hc := T.eqvGen_nextCorner_of_vertex_eq (c := (f, k - 1)) (d := (g, m - 1))
        (by simpa [hk, ← hm] using h)
      suffices H : ∀ c d, Relation.EqvGen T.gluing.NextCorner c d →
          q c.1 ⟨_, stdTriangleVertex_mem (c.2 + 1)⟩ =
            q d.1 ⟨_, stdTriangleVertex_mem (d.2 + 1)⟩ by
        simpa [← hk, hm] using H _ _ hc
      intro c d hcd
      induction hcd with
      | rel c d hcd =>
        rw [(hends c.1 c.2).2, (hends d.1 (d.2 + 1)).1]
        simpa using hglue (p := c) (r := (d.1, d.2 + 1)) hcd.2.symm hcd.1.symm 1
          (right_mem_Icc.2 zero_le_one)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  have hΦi : Function.Injective Φ := fun x y h => by
    obtain ⟨g, f, z, rfl⟩ := T.scheme.exists_pt_eq x
    obtain ⟨g', f', w, rfl⟩ := T.scheme.exists_pt_eq y
    rw [hΦ, hΦ] at h
    simpa [q] using hq f f' (e f z) (e f' w) h
  have : CompactSpace T.scheme.Realisation := by
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    exact inferInstanceAs (CompactSpace (Quot T.scheme.Glue))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦi, hΦs⟩) hΦc,
    fun f k s hs => ?_⟩
  exact (he f k s hs).2.1

end IdealTriangulation

end Canon
