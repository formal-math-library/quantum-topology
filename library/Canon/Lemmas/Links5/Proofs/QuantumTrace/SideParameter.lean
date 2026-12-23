/-
Parameters of the sides of the faces along the edges of a triangulation.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.TriangleModel
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Surface.IdealTriangulation.SideCurve
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence

/-!
# Parameters of the sides of the faces

Each face of a triangulation of a marked surface is the image of a disc with three marked points,
smooth up to the sides.  Two sides over one edge run through it in opposite directions, and one is
a smooth reparametrisation of the other.

## Main results

* `Links5.exists_contDiff_facePiece`: the sides in the coordinates along their edges.
* `Links5.exists_matching_params`: diffeomorphisms of the sides after which the parameters match.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Canon Canon.SmoothDisc
open Surface (planeSide planeToTriangle)

/-- An increasing map onto the open unit interval with a smooth immersed left inverse is an
increasing diffeomorphism. -/
theorem contDiff_of_leftInverse {θ s : ℝ → ℝ} (hθ : Monotone θ) (hr : range θ = Ioo 0 1)
    (hs : ContDiffOn ℝ ∞ s (Ioo 0 1)) (hsθ : LeftInverse s θ)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv s t ≠ 0) : ContDiff ℝ ∞ θ ∧ ∀ r, 0 < deriv θ r := by
  have hm : ∀ r, θ r ∈ Ioo (0 : ℝ) 1 := fun r => hr ▸ mem_range_self r
  have hinj : InjOn s (Ioo 0 1) := by
    rw [← hr]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rw [hsθ, hsθ] at e
    rw [e]
  have himg : s '' Ioo 0 1 = univ := eq_univ_of_forall fun r => ⟨θ r, hm r, hsθ r⟩
  have hinv : invFunOn s (Ioo 0 1) = θ := funext fun r => by
    rw [← hsθ r]
    exact (hinj.leftInvOn_invFunOn (hm r)).trans (by rw [hsθ])
  have hθs : ContDiff ℝ ∞ θ := by
    have h := (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hs hinj fun t ht => by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ⟨y / deriv s t, ?_⟩⟩
      · rw [fderiv_eq_smul_deriv, smul_eq_mul] at hx
        exact (mul_eq_zero.1 hx).resolve_right (hd t ht)
      · rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ _ (hd t ht)]).2
    rwa [hinv, himg, contDiffOn_univ] at h
  refine ⟨hθs, fun r => hθ.deriv_nonneg.lt_of_ne fun h0 => ?_⟩
  have h := ((hs.contDiffAt (isOpen_Ioo.mem_nhds (hm r))).differentiableAt
    (by simp)).hasDerivAt.comp r (hθs.differentiable (by simp) r).hasDerivAt
  rw [← h0, mul_zero, show s ∘ θ = id from funext hsθ] at h
  exact one_ne_zero ((hasDerivAt_id r).unique h)

/-- The logarithm of the odds is a diffeomorphism of the open unit interval onto the line which is
odd for the reflection of the interval. -/
theorem exists_odds : ∃ L : ℝ → ℝ, ContDiffOn ℝ ∞ L (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv L t) ∧ SurjOn L (Ioo 0 1) univ ∧ ∀ t, L (1 - t) = -L t := by
  refine ⟨fun t => Real.log t - Real.log (1 - t), ?_, ?_, ?_, ?_⟩
  · exact fun t ht => ((Real.contDiffAt_log.2 ht.1.ne').sub ((Real.contDiffAt_log.2
      (sub_pos.2 ht.2).ne').comp t (contDiffAt_const.sub contDiffAt_id))).contDiffWithinAt
  · intro t ht
    have h1 := sub_pos.2 ht.2
    have h := (Real.hasDerivAt_log ht.1.ne').sub (((hasDerivAt_id t).const_sub 1).log h1.ne')
    have := ht.1
    refine lt_of_lt_of_eq ?_ h.deriv.symm
    simp only [id, neg_div, sub_neg_eq_add]
    positivity
  · intro y _
    have he := Real.exp_pos y
    refine ⟨Real.exp y / (1 + Real.exp y), ⟨by positivity, (div_lt_one (by positivity)).2
      (by linarith)⟩, ?_⟩
    have h : 1 - Real.exp y / (1 + Real.exp y) = 1 / (1 + Real.exp y) := by
      field_simp
      ring
    simp only [h]
    rw [Real.log_div he.ne' (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_exp,
      Real.log_one]
    ring
  · intro t
    simp only [sub_sub_cancel]
    ring


variable {S : MarkedSurface} (T : Canon.IdealTriangulation S)

/-- Off the corners the face of a piece of the gluing of faces is the chosen projection. -/
theorem pieceFace_faceGluing (f : Fin T.numFaces) (g : Fin triangleTriangulation.numFaces)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangle \ range stdTriangleVertex) :
    SurfaceGluing.pieceFace (G := T.faceGluing) (fun _ => triangleTriangulation) f g z =
      T.facePiece f (triangleTriangulation.face g z) :=
  congrArg (T.facePiece f)
    (SurfaceGluing.coe_faceLift (G := T.faceGluing) (Tp := fun _ => triangleTriangulation) f g hz)

/-- The open disc is the open face. -/
theorem openFace_triangleTriangulation (g : Fin triangleTriangulation.numFaces) :
    triangleTriangulation.openFace g = (discSurface trianglePoints).interior := by
  refine subset_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact triangleTriangulation.face_mem_interior g hz
  · rcases triangleTriangulation.cover w with h | ⟨i, h⟩ | ⟨g', h⟩
    · exact absurd hw ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right
        (isIdealTriangle_trianglePoints.2.1 h))
    · exact absurd hw ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right
        (triangleEdge_isBoundary i h))
    · obtain rfl : g' = g := Subsingleton.elim (α := Fin 1) _ _
      exact h

/-- The coordinates of a face and those of the chosen projection of the disc onto it differ by a map
of the closed triangle which fixes the corners and keeps the sides. -/
theorem exists_facePiece_transition (f : Fin T.numFaces) (g : Fin triangleTriangulation.numFaces) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ stdTriangle ∧
      (∀ l, Φ (stdTriangleVertex l) = stdTriangleVertex l) ∧
      (∀ l, MapsTo Φ (stdTriangleSide l) (stdTriangleSide l)) ∧
      ∀ w ∈ stdTriangle, T.facePiece f (triangleTriangulation.face g (Φ w)) = T.face f w := by
  have himg : SurfaceGluing.pieceFace (G := T.faceGluing) (fun _ => triangleTriangulation) f g ''
      stdTriangleInterior = T.openFace f := by
    rw [← (T.facePiece_spec f).2.2.2.2.1.image_eq, ← openFace_triangleTriangulation g,
      IdealTriangulation.openFace, image_image]
    exact image_congr fun z hz => pieceFace_faceGluing T f g (interior_subset_sdiff_vertex hz)
  obtain ⟨Φ, d, hΦ, hi, he, hv, hd, hs⟩ :=
    SurfaceGluing.exists_face_transition (G := T.faceGluing)
      (Tp := fun _ => triangleTriangulation) (π := T.faceGluingEdge) f g
      T.isCompatible_faceGluing himg
  have hd' : ∀ l, T.side f (l + d) = T.side f l := hd
  obtain rfl : d = 0 := by
    have h := sideLeTwo_side T (f, 0 + d + d) (f, 0 + d) (f, 0) (hd' _) (hd' _)
    simp only [Prod.mk.injEq, true_and] at h
    exact (show ∀ d : Fin 3, 0 + d + d = 0 + d ∨ 0 + d = 0 ∨ 0 + d + d = 0 → d = 0 by decide) d h
  simp only [add_zero] at hv hs
  have hm : MapsTo Φ stdTriangle stdTriangle := fun z hz => by
    rcases mem_stdTriangle_cases hz with hz | ⟨k, hz⟩ | ⟨k, rfl⟩
    · exact Canon.stdTriangleInterior_subset (hi hz)
    · exact stdTriangleSide_subset _ (hs k hz)
    · exact (hv k).symm ▸ stdTriangleVertex_mem k
  refine ⟨Φ, hΦ, hv, hs, EqOn.of_subset_closure (s := stdTriangleInterior) (fun w hw => ?_)
    ((T.facePiece_spec f).1.comp_continuousOn
      ((triangleTriangulation.face_continuousOn g).comp hΦ hm)) (T.face_continuousOn f)
    Canon.stdTriangleInterior_subset stdTriangle_subset_closure_interior⟩
  rw [← pieceFace_faceGluing T f g (interior_subset_sdiff_vertex (hi hw)), he w hw]

/-- A self-map of the closed triangle which fixes the ends of a side and is injective on this side
moves its points along it by an increasing bijection of the parameters. -/
theorem exists_strictMonoOn_of_side {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ContinuousOn Φ stdTriangle) (hv : ∀ l, Φ (stdTriangleVertex l) = stdTriangleVertex l)
    {k : Fin 3} (hs : MapsTo Φ (stdTriangleSide k) (stdTriangleSide k))
    (hi : InjOn Φ (stdTriangleSide k)) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Ioo 0 1) ∧ φ '' Ioo 0 1 = Ioo 0 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Φ (planeSide k t) = planeSide k (φ t) := by
  set φ : ℝ → ℝ := fun t => planeToTriangle (Φ (planeSide k t)) (k + 1)
  have hside : ∀ t ∈ Ioo (0 : ℝ) 1, planeSide k t ∈ stdTriangleSide k := fun t ht =>
    Surface.image_planeSide k ▸ mem_image_of_mem _ ht
  have hval : ∀ {t u}, Φ (planeSide k t) = planeSide k u → φ t = u := fun {t u} h => by
    simp only [φ, h, Surface.planeToTriangle_planeSide, Surface.sideAt_add_one]
  have hφ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (planeSide k t) = planeSide k (φ t) ∧ φ t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => by
      obtain ⟨u, hu, he⟩ := (Surface.image_planeSide k).superset (hs (hside t ht))
      rw [hval he.symm]
      exact ⟨he.symm, hu⟩
  have h0 : φ 0 = 0 := hval (by simpa [planeSide] using hv k)
  have h1 : φ 1 = 1 := hval (by simpa [planeSide] using hv (k + 1))
  have hc : ContinuousOn φ (Icc 0 1) := by
    refine (continuous_apply (k + 1)).comp_continuousOn
      (Surface.continuous_planeToTriangle.comp_continuousOn (hΦ.comp ?_ ?_))
    · exact (continuous_sidePath k).continuousOn
    · exact fun t ht => sidePath_mem_stdTriangle k ht
  have hinj : InjOn φ (Icc 0 1) := by
    have key : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr (ht.2.eq_or_lt.imp id fun h' => ⟨h, h'⟩)
    intro t ht u hu e
    rcases key t ht with rfl | rfl | ht <;> rcases key u hu with rfl | rfl | hu
    · rfl
    · exact absurd (h0.symm.trans (e.trans h1)) zero_ne_one
    · exact absurd (h0.symm.trans e) (hφ u hu).2.1.ne
    · exact absurd (h0.symm.trans (e.symm.trans h1)) zero_ne_one
    · rfl
    · exact absurd (h1.symm.trans e) (hφ u hu).2.2.ne'
    · exact absurd (h0.symm.trans e.symm) (hφ t ht).2.1.ne
    · exact absurd (h1.symm.trans e.symm) (hφ t ht).2.2.ne'
    · exact Surface.planeSide_injective k (hi (hside t ht) (hside u hu)
        ((hφ t ht).1.trans ((congrArg _ e).trans (hφ u hu).1.symm)))
  refine ⟨φ, (hc.strictMonoOn_of_injOn_Icc zero_le_one (h0.trans_le (zero_le_one.trans_eq h1.symm))
    hinj).mono Ioo_subset_Icc_self, subset_antisymm (image_subset_iff.2 fun t ht => (hφ t ht).2)
    fun y hy => ?_, fun t ht => (hφ t ht).1⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hc
    (show y ∈ Icc (φ 0) (φ 1) by rw [h0, h1]; exact Ioo_subset_Icc_self hy)
  refine ⟨t, ⟨ht.1.lt_of_ne fun h => hy.1.ne ?_, ht.2.lt_of_ne fun h => hy.2.ne ?_⟩, rfl⟩
  · rw [← h, h0]
  · rw [h, h1]

/-- In the coordinates along an edge the chosen projection of the disc onto a face runs along its
side over the edge in the direction given by the sign of the side. -/
theorem exists_strictMono_facePiece {f : Fin T.numFaces} {k : Fin 3} (E : T.EdgeChart (T.side f k))
    (g : Fin triangleTriangulation.numFaces) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ range θ = Ioo 0 1 ∧ ∀ s,
      T.facePiece f (triangleTriangulation.face g (planeSide k (θ s))) =
        E.toFun (E.sign (f, k) * s, 0) := by
  obtain ⟨Φ, hΦ, hv, hs, he⟩ := exists_facePiece_transition T f g
  obtain ⟨θ, -, hθ, hr, hl⟩ := (E.halfBand (f, k) rfl).exists_lift_line
  obtain ⟨φ, hφ, hφ', hφe⟩ := exists_strictMonoOn_of_side hΦ hv (hs k) fun z hz w hw e =>
    (T.face_side f k).injOn hz hw <| by
      rw [← he z (stdTriangleSide_subset k hz), ← he w (stdTriangleSide_subset k hw), e]
  have hθm : ∀ s, θ s ∈ Ioo (0 : ℝ) 1 := fun s => hr ▸ mem_range_self s
  refine ⟨φ ∘ θ, fun s t h => hφ (hθm s) (hθm t) (hθ h), by rw [range_comp, hr, hφ'], fun s => ?_⟩
  have hz : planeSide k (θ s) = (E.halfBand (f, k) rfl).lift (s, 0) := (hl s).symm
  rw [comp_apply, ← hφe _ (hθm s), he (planeSide k (θ s))
    (sidePath_mem_stdTriangle k (Ioo_subset_Icc_self (hθm s))), hz,
    (E.halfBand (f, k) rfl).face_lift (z := (s, 0)) le_rfl, E.halfBand_eq _ rfl (s, 0) le_rfl]
  simp

/-- The sides of the chosen projection of the disc onto a face are smooth immersed curves. -/
theorem exists_sideCurve_facePiece (f : Fin T.numFaces) (k : Fin 3)
    (g : Fin triangleTriangulation.numFaces) :
    ∃ c : ℝ → S.punctured, (∀ t ∈ Ioo (0 : ℝ) 1,
        (c t : S.carrier) = T.facePiece f (triangleTriangulation.face g (planeSide k t))) ∧
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) (𝓡∂ 2) c t) := by
  obtain ⟨D, hD, -, hf, -⟩ := exists_isSmooth_trianglePoints
  obtain ⟨γ, hγ, hs, hd⟩ := hD.exists_sideCurve g k
  let P : (discSurface trianglePoints).punctured → S.punctured := T.faceGluing.proj f
  have hP : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ P := T.faceGluing.proj_contMDiff f
  have hPo : (Manifold.Orientation.ofOther
      (discSurface trianglePoints).puncturedOrientation).Preserves
        (Manifold.Orientation.ofOther S.puncturedOrientation) P :=
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (T.faceGluing.proj_orientation f)
  refine ⟨P ∘ γ, fun t ht => ?_, hP.comp_contMDiffOn hs, fun t ht => ?_⟩
  · refine congrArg (T.facePiece f) ((congrArg Subtype.val (hγ t ht)).trans
      ((hf g _).trans (congrArg _ ?_)))
    change Surface.triangleToPlane (Surface.sideAt k t) = _
    rw [← Surface.planeToTriangle_planeSide, Surface.triangleToPlane_planeToTriangle]
  · obtain ⟨A, hA, -⟩ := hPo (γ t)
    have hi : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) P (γ t)) := fun v w h =>
      A.injective ((hA v).trans (h.trans (hA w).symm))
    rw [mfderiv_comp t (hP.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp))]
    exact hi.comp (hd t ht)

/-- In the coordinates along an edge the chosen projection of the disc onto a face runs along its
side over the edge by a diffeomorphism, in the direction given by the sign of the side. -/
theorem exists_contDiff_facePiece {f : Fin T.numFaces} {k : Fin 3} {e : Fin T.numEdges}
    (E : T.EdgeChart e) (h : T.side f k = e) (g : Fin triangleTriangulation.numFaces) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ r, 0 < deriv θ r) ∧ range θ = Ioo 0 1 ∧ ∀ r,
      T.facePiece f (triangleTriangulation.face g (planeSide k (θ r))) =
        E.toFun (E.sign (f, k) * r, 0) := by
  subst h
  obtain ⟨θ, hθ, hr, he⟩ := exists_strictMono_facePiece T E g
  obtain ⟨c, hc, hcs, hcd⟩ := exists_sideCurve_facePiece T f k g
  have hθm : ∀ r, θ r ∈ Ioo (0 : ℝ) 1 := fun r => hr ▸ mem_range_self r
  set ε := E.sign (f, k)
  set V := (univ : Set ℝ) ×ˢ E.heights
  have hε : ε * ε = 1 := by rcases E.sign_eq (f, k) with h | h <;> simp [ε, h]
  have hz : ∀ r : ℝ, (r, (0 : ℝ)) ∈ V := fun r => ⟨trivial, E.mem_heights (f, k) rfl 0 (by simp)⟩
  have hcθ : ∀ r, c (θ r) = E.toFun (ε * r, 0) := fun r =>
    Subtype.ext ((hc _ (hθm r)).trans (he r))
  let s : ℝ → ℝ := fun t => ε * (invFunOn E.toFun V (c t)).1
  have hsθ : LeftInverse s θ := fun r => by
    have h := congrArg Prod.fst (E.injOn.leftInvOn_invFunOn (hz (ε * r)))
    rw [← hcθ] at h
    exact (congrArg (ε * ·) h).trans (by simp only [← mul_assoc, hε, one_mul])
  have hcs' : ∀ t ∈ Ioo (0 : ℝ) 1, c t = E.toFun (ε * s t, 0) := fun t ht => by
    obtain ⟨r, rfl⟩ := hr.symm ▸ ht
    rw [hsθ, hcθ]
  have hs : ContDiffOn ℝ ∞ s (Ioo 0 1) := fun t ht => by
    have h := E.contMDiffAt_coord _ (hz (ε * s t))
    rw [← hcs' t ht] at h
    exact (contDiffAt_const.mul (contDiffAt_fst.comp t (h.comp t (hcs.contMDiffAt
      (isOpen_Ioo.mem_nhds ht))).contDiffAt)).contDiffWithinAt
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, deriv s t ≠ 0 := fun t ht h0 => by
    have h1 : HasDerivAt (fun u => (ε * s u, (0 : ℝ))) (0, 0) t := by
      have h := ((((hs.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        (by simp)).hasDerivAt.const_mul ε).prodMk (hasDerivAt_const t (0 : ℝ)))
      simpa [h0] using h
    have h2 := ((E.contMDiffOn _ (hz (ε * s t))).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have h3 := h2.comp t h1.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := univ) fun u _ => hz _
    have h4 := ((hasMFDerivWithinAt_univ.1 h3).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hcs')).mfderiv
    have h5 : ∀ x : ℝ, mfderiv 𝓘(ℝ) (𝓡∂ 2) c t x = (0 : EuclideanSpace ℝ (Fin 2)) := fun x => by
      rw [h4]
      refine (congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) E.toFun V (ε * s t, 0)) ?_).trans
        (map_zero _)
      exact smul_zero x
    exact one_ne_zero (α := ℝ) (hcd t ht ((h5 1).trans (h5 0).symm))
  have h := contDiff_of_leftInverse hθ.monotone hr hs hsθ hd
  exact ⟨θ, h.1, h.2, hr, he⟩

/-- The signs of two sides over one edge are opposite. -/
theorem sign_eq_neg_sign {e : Fin T.numEdges} (E : T.EdgeChart e) {p q : Fin T.numFaces × Fin 3}
    (hp : T.side p.1 p.2 = e) (hq : T.side q.1 q.2 = e) (hne : p ≠ q) : E.sign q = -E.sign p := by
  rcases E.heights_eq with ⟨hh, hi⟩ | ⟨-, hb⟩
  · obtain ⟨a, ha, ha'⟩ := E.exists_side 1 (.inl rfl) (by simp [hh])
    obtain ⟨b, hb, hb'⟩ := E.exists_side (-1) (.inr rfl) (by simp [hh])
    have hab : a ≠ b := fun h => by
      rw [h, hb'] at ha'
      norm_num at ha'
    have hset : {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = e} = {a, b} :=
      (Set.eq_of_subset_of_ncard_le (by rintro _ (rfl | rfl); exacts [ha, hb])
        (by rw [T.ncard_interior e hi, Set.ncard_pair hab])).symm
    rcases hset.subset hp with rfl | rfl <;> rcases hset.subset hq with rfl | rfl
    · exact absurd rfl hne
    · rw [ha', hb']
    · rw [ha', hb', neg_neg]
    · exact absurd rfl hne
  · obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary e hb)
    exact absurd ((hr.subset hp).trans (hr.subset hq).symm) hne

/-- **Matching parameters.**  The sides of the projections of the disc onto the faces can be
re-parametrised so that the parameters of any two sides over one edge match. -/
theorem exists_matching_params (g : Fin triangleTriangulation.numFaces) :
    ∃ σ : Fin T.numFaces → Fin 3 → ℝ → ℝ,
      (∀ f k, ContDiffOn ℝ ∞ (σ f k) (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (σ f k) t) ∧
        MapsTo (σ f k) (Ioo 0 1) (Ioo 0 1) ∧ SurjOn (σ f k) (Ioo 0 1) (Ioo 0 1)) ∧
      ∀ f k f' k', (f, k) ≠ (f', k') → T.side f k = T.side f' k' → ∀ t,
        T.facePiece f (triangleTriangulation.face g (planeSide k (σ f k t))) =
          T.facePiece f' (triangleTriangulation.face g (planeSide k' (σ f' k' (1 - t)))) := by
  have E := fun e => (T.exists_edgeChart e).some
  choose θ hθ hθ' hr he using fun f k => exists_contDiff_facePiece T (E (T.side f k)) rfl g
  obtain ⟨L, hL, hL', hLs, hLn⟩ := exists_odds
  refine ⟨fun f k => θ f k ∘ L, fun f k => ⟨(hθ f k).comp_contDiffOn hL, fun t ht => ?_,
    fun t _ => hr f k ▸ mem_range_self _, fun t ht => ?_⟩, fun f k f' k' hne h t => ?_⟩
  · rw [deriv_comp t ((hθ f k).differentiable (by simp) _)
      ((hL.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp))]
    exact mul_pos (hθ' f k _) (hL' t ht)
  · obtain ⟨r, rfl⟩ := (hr f k).symm ▸ ht
    obtain ⟨u, hu, rfl⟩ := hLs (mem_univ r)
    exact ⟨u, hu, rfl⟩
  · simp only [comp_apply, hLn]
    have key : ∀ e, T.side f' k' = e → (E (T.side f' k')).toFun
        ((E (T.side f' k')).sign (f', k') * -L t, 0) =
          (E e).toFun ((E e).sign (f', k') * -L t, 0) := fun e he => by subst he; rfl
    rw [he, he, key _ h.symm, sign_eq_neg_sign T (E (T.side f k)) rfl h.symm hne, neg_mul_neg]

end Links5
