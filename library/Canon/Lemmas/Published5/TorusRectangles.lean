/-
Four circles on the torus and structures that are nearly symmetric for all of them.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily

/-!
# Four circles on the torus

The three straight circles of `FloerAnalysis.TorusTriangle` and a second longitude cut the torus
into five regions, each of which reaches into the half of the torus where the sheared structures of
`HeegaardFloer.TorusShear` are the complex structure.  With a marked point there in each region the
sheared structures are nearly symmetric for each two of the four circles.
-/

open HeegaardFloer HeegaardFloer.TorusShear FloerAnalysis FloerAnalysis.ShearFamily
open HeegaardFloer.AngleTorus
open scoped ContDiff Manifold Real

noncomputable section

namespace Published5.TorusRectangles

/-- A meridian, a longitude, an antidiagonal and a second longitude of the torus. -/
def circles : Fin 4 → Fin 1 → Set AngleTorus :=
  ![fun _ => TorusTriangle.meridian, fun _ => TorusTriangle.longitude,
    fun _ => TorusTriangle.antidiagonal, fun _ => {q | q.1 = Circle.exp (3 * π / 4)}]

/-- The linear functions of the plane that are multiples of a full turn on the four circles. -/
def height (i : Fin 4) (z : ℂ) : ℝ :=
  ![z.im, z.re, z.re + z.im - π, z.re - 3 * π / 4] i

/-- The circles in the coordinates of the plane. -/
theorem proj_mem_circles_iff (i : Fin 4) (z : ℂ) :
    proj z ∈ circles i 0 ↔ ∃ n : ℤ, height i z = n * (2 * π) := by
  have key : ∀ s t : ℝ, Circle.exp s = Circle.exp t ↔ ∃ n : ℤ, s - t = n * (2 * π) := fun s t => by
    rw [Circle.exp_eq_exp]
    exact exists_congr fun n => ⟨fun h => by rw [h]; ring, fun h => by linarith⟩
  fin_cases i
  · refine Iff.trans (b := Circle.exp z.im = Circle.exp 0) (by rw [Circle.exp_zero]; rfl) ?_
    rw [key, sub_zero]
    rfl
  · refine Iff.trans (b := Circle.exp z.re = Circle.exp 0) (by rw [Circle.exp_zero]; rfl) ?_
    rw [key, sub_zero]
    rfl
  · refine Iff.trans (b := Circle.exp (z.re + z.im) = Circle.exp π) (by rw [Circle.exp_add]; rfl) ?_
    rw [key]
    rfl
  · exact key _ _

/-- The angles of a point in each of the five regions. -/
def angles (k : Fin 5) : ℂ :=
  π * ![⟨5 / 8, 1 / 8⟩, ⟨5 / 8, 1⟩, ⟨7 / 8, 1 / 16⟩, ⟨1, 1⟩, ⟨11 / 8, 15 / 8⟩] k

/-- The marked points, one in each region. -/
def markedPoints : Set AngleTorus := Set.range fun k => proj (angles k)

/-- The classes of the points off the circles for which the cosine of the first angle is
negative. -/
def halfSet : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | ((p 0).1 : ℂ).re < 0 ∧ ∀ i, p 0 ∉ circles i 0}

/-- The circles are closed. -/
theorem isClosed_circles (i : Fin 4) : IsClosed (circles i 0) := by
  have h1 := AngleTorus.continuous_fst
  have h2 := AngleTorus.continuous_snd
  fin_cases i
  exacts [isClosed_eq h2 continuous_const, isClosed_eq h1 continuous_const,
    isClosed_eq (h1.mul h2) continuous_const, isClosed_eq h1 continuous_const]

/-- The height at a point of a segment. -/
theorem height_lineMap (i : Fin 4) (z w : ℂ) (t : ℝ) :
    height i (AffineMap.lineMap z w t) = (1 - t) * height i z + t * height i w := by
  have h1 : (AffineMap.lineMap z w t).re = (1 - t) * z.re + t * w.re := by
    simp [AffineMap.lineMap_apply]
    ring
  have h2 : (AffineMap.lineMap z w t).im = (1 - t) * z.im + t * w.im := by
    simp [AffineMap.lineMap_apply]
    ring
  fin_cases i <;> simp [height, h1, h2] <;> ring

/-- Two points for which the heights lie between the same multiples of a full turn belong to one
region. -/
theorem proj_mem_connectedComponentIn {z w : ℂ} {n : Fin 4 → ℤ}
    (hz : ∀ i, height i z ∈ Set.Ioo (n i * (2 * π)) ((n i + 1) * (2 * π)))
    (hw : ∀ i, height i w ∈ Set.Ioo (n i * (2 * π)) ((n i + 1) * (2 * π))) :
    proj w ∈ connectedComponentIn (⋃ i, circles i 0)ᶜ (proj z) := by
  have hcon : IsPreconnected ((fun t : ℝ => proj (AffineMap.lineMap z w t)) '' Set.Icc 0 1) :=
    isPreconnected_Icc.image _ (continuous_proj.comp AffineMap.lineMap_continuous).continuousOn
  refine hcon.subset_connectedComponentIn ⟨0, by simp, by simp⟩ ?_ ⟨1, by simp, by simp⟩
  rintro _ ⟨t, ht, rfl⟩ hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
  obtain ⟨m, hm⟩ := (proj_mem_circles_iff i _).1 hi
  have h := convex_Ioo _ _ (hz i) (hw i) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul, ← height_lineMap, hm] at h
  have h1 : n i < m := by exact_mod_cast lt_of_mul_lt_mul_right h.1 Real.two_pi_pos.le
  have h2 : m < n i + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h.2 Real.two_pi_pos.le
  omega

/-- Every point of the torus comes from the square of the angles between zero and a full turn. -/
theorem exists_proj_eq (q : AngleTorus) :
    ∃ z : ℂ, proj z = q ∧ z.re ∈ Set.Ico 0 (2 * π) ∧ z.im ∈ Set.Ico 0 (2 * π) := by
  have key : ∀ u : Circle, ∃ s ∈ Set.Ico (0 : ℝ) (2 * π), Circle.exp s = u := fun u => by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg u), ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg u)
    · rw [toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, Circle.exp_arg]
  obtain ⟨s, hs, h1⟩ := key q.1
  obtain ⟨t, ht, h2⟩ := key q.2
  exact ⟨⟨s, t⟩, Prod.ext h1 h2, hs, ht⟩

/-- The multiples of a full turn below the heights of the marked points. -/
def floors : Fin 5 → Fin 4 → ℤ :=
  ![![0, 0, -1, -1], ![0, 0, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]]

/-- The heights of the marked points. -/
theorem height_angles (k : Fin 5) (i : Fin 4) :
    height i (angles k) ∈ Set.Ioo (floors k i * (2 * π)) ((floors k i + 1) * (2 * π)) := by
  have hπ := Real.pi_pos
  fin_cases k <;> fin_cases i <;> simp [height, angles, floors] <;> constructor <;> linarith

/-- The marked points meet every region of the four circles. -/
theorem exists_mem_connectedComponentIn {q : AngleTorus} (hq : q ∉ ⋃ i, circles i 0) :
    ∃ z ∈ markedPoints, z ∈ connectedComponentIn (⋃ i, circles i 0)ᶜ q := by
  obtain ⟨z, rfl, ⟨a0, a1⟩, b0, b1⟩ := exists_proj_eq q
  have hne : ∀ i (n : ℤ), height i z ≠ n * (2 * π) := fun i n h =>
    hq (Set.mem_iUnion.2 ⟨i, (proj_mem_circles_iff i z).2 ⟨n, h⟩⟩)
  have key : ∀ k, (∀ i, height i z ∈ Set.Ioo (floors k i * (2 * π)) ((floors k i + 1) * (2 * π))) →
      ∃ w ∈ markedPoints, w ∈ connectedComponentIn (⋃ i, circles i 0)ᶜ (proj z) :=
    fun k h => ⟨_, ⟨k, rfl⟩, proj_mem_connectedComponentIn h (height_angles k)⟩
  have h0 : 0 < z.im := b0.lt_of_ne fun h => hne 0 0 (by simp [height, ← h])
  have h1 : 0 < z.re := a0.lt_of_ne fun h => hne 1 0 (by simp [height, ← h])
  have g0 : z.re + z.im - π ≠ 0 := by simpa [height] using hne 2 0
  have g1 : z.re + z.im - π ≠ 2 * π := by simpa [height] using hne 2 1
  have g2 : z.re - 3 * π / 4 ≠ 0 := by simpa [height] using hne 3 0
  rcases g2.lt_or_gt with g2 | g2 <;> rcases g0.lt_or_gt with g0 | g0 <;>
    rcases g1.lt_or_gt with g1 | g1
  on_goal 1 => refine key 0 fun i => ?_
  on_goal 3 => refine key 1 fun i => ?_
  on_goal 5 => refine key 2 fun i => ?_
  on_goal 7 => refine key 3 fun i => ?_
  on_goal 8 => refine key 4 fun i => ?_
  all_goals first
    | linarith [Real.pi_pos]
    | fin_cases i <;> simp [height, floors] <;> constructor <;> linarith

/-- The union of the first two and the last two families of curves is that of all four. -/
theorem iUnion_append : (⋃ k, Fin.append (circles 0) (circles 1) k ∪
    Fin.append (circles 2) (circles 3) k) = ⋃ i, circles i 0 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => ?_) (Set.iUnion_subset fun i => ?_)
  · refine Set.union_subset ?_ ?_ <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
      rw [Subsingleton.elim l 0] <;> simp only [Fin.append_left, Fin.append_right] <;>
      exact Set.subset_iUnion (fun i => circles i 0) _
  · fin_cases i
    · exact fun p hp => Set.mem_iUnion.2 ⟨0, Or.inl hp⟩
    · exact fun p hp => Set.mem_iUnion.2 ⟨1, Or.inl hp⟩
    · exact fun p hp => Set.mem_iUnion.2 ⟨0, Or.inr hp⟩
    · exact fun p hp => Set.mem_iUnion.2 ⟨1, Or.inr hp⟩

/-- The marked points meet every region of the four families of curves. -/
theorem meetsEveryRegion_markedPoints :
    MeetsEveryRegion (Fin.append (circles 0) (circles 1)) (Fin.append (circles 2) (circles 3))
      markedPoints := fun q hq => by
  rw [iUnion_append] at hq ⊢
  exact exists_mem_connectedComponentIn hq

/-- The marked points lie off the circles. -/
theorem notMem_circles (k : Fin 5) (i : Fin 4) : proj (angles k) ∉ circles i 0 := fun h => by
  obtain ⟨m, hm⟩ := (proj_mem_circles_iff i _).1 h
  have h := height_angles k i
  rw [hm] at h
  have h1 : floors k i < m := by exact_mod_cast lt_of_mul_lt_mul_right h.1 Real.two_pi_pos.le
  have h2 : m < floors k i + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h.2 Real.two_pi_pos.le
  omega

/-- The sheared structures are nearly symmetric for each two of the circles. -/
theorem isNearlySymmetric_shearField (t : ℝ) (i j : Fin 4) :
    IsNearlySymmetric (circles i) (circles j) markedPoints halfSet AngleTorus.flatMetric
      (shearField t) := by
  have hopen : IsOpen halfSet := by
    refine TorusModel.symmDiffeomorph.toHomeomorph.isOpenMap _ ?_
    have h0 : Continuous fun p : Fin 1 → AngleTorus => p 0 := continuous_apply 0
    have h1 : IsOpen {p : Fin 1 → AngleTorus | ((p 0).1 : ℂ).re < 0} :=
      isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AngleTorus.continuous_fst.comp h0))) continuous_const
    have h2 : IsOpen {p : Fin 1 → AngleTorus | ∀ i, p 0 ∉ circles i 0} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (isClosed_circles i).isOpen_compl.preimage h0
    exact h1.inter h2
  have hmark : ∀ q ∈ markedPoints, (q.1 : ℂ).re < 0 ∧ ∀ i, q ∉ circles i 0 := by
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, notMem_circles k⟩
    have h : π / 2 < (angles k).re ∧ (angles k).re < π + π / 2 := by
      have := Real.pi_pos
      constructor <;> fin_cases k <;> simp [angles] <;> linarith
    change (Circle.exp (angles k).re : ℂ).re < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h.1 h.2
  have hdisj : ∀ i, Disjoint halfSet (torus (circles i)) := fun i => by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨p, hp, rfl⟩ ⟨r, hr, he⟩
    rw [← TorusModel.mk_injective he] at hp
    exact hp.2 i (hr 0)
  have hzero : ∀ x ∈ halfSet, ∀ v : Fin 1 → ℂ, shearGenerator x v = 0 := by
    rintro x ⟨p, ⟨h1, -⟩, rfl⟩ v
    have hp : realMk.symm (SymmetricProductSpace.mk p) = p := realMk.symm_apply_apply p
    have hν : torusNil (realMk.symm (SymmetricProductSpace.mk p)) = 0 := by
      rw [hp, torusNil, weight, Real.smoothTransition.zero_of_nonpos h1.le]
      exact zero_smul ℝ nilMap
    show dMk _ (torusNil _ _) = _
    rw [hν]
    exact map_zero _
  have hdiag : ∀ p : Fin 1 → AngleTorus, Function.Injective p := Function.injective_of_subsingleton
  refine ⟨⟨Set.finite_range _, ?_, hopen, ?_, ?_, (hdisj i).union_right (hdisj j),
    AngleTorus.flatMetric_mul_I⟩, ?_⟩
  · refine Set.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hq'
    rw [Subsingleton.elim k 0] at hk
    exact hk.elim ((hmark q hq).2 i) ((hmark q hq).2 j)
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (hdiag p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    rw [Subsingleton.elim k 0] at hk
    exact ⟨p, hmark _ hk, rfl⟩
  · exact isNearlySymmetricPathFor_shearedPath (τ := fun _ => t) contDiff_const hzero
      AngleTorus.flatMetric_mul_I (ComplexStructurePath.isNearlySymmetricPathFor_smul_I
        (fun x ⟨p, hp, _⟩ => absurd (hdiag p) hp) AngleTorus.flatMetric)

/-- A smooth parameter gives a smooth family of sheared structures. -/
theorem contMDiffOn_shearField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : E → ℝ}
    {s : Set E} (hτ : ContDiffOn ℝ ∞ τ s) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : E × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, shearField (τ p.1) p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (s ×ˢ Set.univ) :=
  contMDiff_shearField.comp_contMDiffOn
    ((hτ.contMDiffOn.comp contMDiffOn_fst fun _ hp => hp.1).prodMk contMDiffOn_snd)

/-- At the crossing the parameter of a sheared structure is a coordinate of a value. -/
theorem re_shearField_crossing (t : ℝ) : (dMkInv crossing (shearField t crossing
    (dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1)) 0).re = t := by
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  have hw : weight p = 1 := by simp [weight, hp, AngleTorus.mk]
  have h1 : shearAt (-t) crossing (dMk p fun _ => 1) = dMk p fun _ => 1 :=
    (shearAt_dMk _ p _).trans (congrArg _ (by ext; simp [torusNil, nilMap_apply]))
  have h2 : shearField t crossing (dMk p fun _ => 1) =
      dMk p (Complex.I • (fun _ => 1) + t • torusNil p (Complex.I • fun _ => 1)) := by
    change shearAt t crossing (Complex.I • shearAt (-t) crossing _) = _
    rw [h1, ← dMk_smul_I]
    exact shearAt_dMk t p _
  rw [h2, show dMkInv crossing (dMk p _) = _ from dMkInv_dMk p _]
  simp [torusNil, nilMap_apply, hw]

/-- The parameter of a smooth family of sheared structures is smooth. -/
theorem contDiffOn_of_shearField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : E → ℝ}
    {s : Set E}
    (hτ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, Fin 1 → ℂ).tangent) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p : E × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) =>
        (⟨p.2.1, shearField (τ p.1) p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) (s ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ τ s := fun p hp => by
  set X := SymmetricProductSpace AngleTorus 1
  set v : Fin 1 → ℂ := dMk (fun _ => AngleTorus.mk 1 1) fun _ => 1
  set e := trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  have hb := mem_baseSet_trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (crossing : X)
  have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun p => (⟨crossing, shearField (τ p) crossing v⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)) s p :=
    (hτ _ ⟨hp, Set.mem_univ _⟩).comp p (f := fun p => (p, (⟨crossing, v⟩ :
      TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X))) (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
      fun q hq => ⟨hq, Set.mem_univ _⟩
  have h2 : ContDiffWithinAt ℝ ∞ (fun q => (e (⟨crossing, shearField (τ q) crossing v⟩ :
      TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2) s p :=
    (Bundle.contMDiffWithinAt_totalSpace.1 h1).2.contDiffWithinAt
  have h3 : ∀ w : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) (crossing : X),
      e.symmL ℝ crossing (e (⟨crossing, w⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) X)).2 = w := fun w => by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb]
    exact e.symmL_continuousLinearMapAt (R := ℝ) hb _
  let L : (Fin 1 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.proj 0).comp
    ((dMkInv crossing).comp (e.symmL ℝ crossing)))
  exact (L.contDiff.comp_contDiffWithinAt h2).congr_of_mem (fun q _ =>
    (re_shearField_crossing _).symm.trans (congrArg (fun w => (dMkInv crossing w 0).re)
      (h3 _).symm)) hp

/-- Each sheared structure is a constant family over the triangles. -/
theorem isTriangleFamily_shearField (t : ℝ) (i j l : Fin 4) :
    IsTriangleFamily (circles i) (circles j) (circles l) markedPoints halfSet AngleTorus.flatMetric
      (fun _ => shearField t) (fun _ => shearField t) (fun _ => shearField t) 0
      fun _ => shearField t :=
  ⟨contMDiffOn_shearField (τ := fun _ : ℂ => t) contDiffOn_const, fun _ _ =>
    ⟨isNearlySymmetric_shearField t i j, isNearlySymmetric_shearField t j l⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Published5.TorusRectangles

end
