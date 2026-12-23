import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The one-sided circle of the projective plane

The projective line in the projective plane is a one-sided circle, and its product with a line is
a one-sided surface in the product of an open Möbius band, the plane without a point, and a line.
-/

noncomputable section

open Set Metric Topology WithLp

namespace Canon.Witnesses.ProjectiveBand

/-- The circle times the open interval, as the band round the equator of the sphere. -/
def band (q : Circle × Ioo (-1 : ℝ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨toLp 2 ![√(1 - (q.2 : ℝ) ^ 2) * (q.1 : ℂ).re, √(1 - (q.2 : ℝ) ^ 2) * (q.1 : ℂ).im, q.2], by
    have h : (q.1 : ℂ).re * (q.1 : ℂ).re + (q.1 : ℂ).im * (q.1 : ℂ).im = 1 := by
      rw [← Complex.normSq_apply]; exact Circle.normSq_coe q.1
    have hs : √(1 - (q.2 : ℝ) ^ 2) ^ 2 = 1 - (q.2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by nlinarith [q.2.2.1, q.2.2.2])
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination √(1 - (q.2 : ℝ) ^ 2) ^ 2 * h + hs⟩

theorem isOpenEmbedding_band : IsOpenEmbedding band := by
  have hz : ∀ p : {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // (p : EuclideanSpace ℝ (Fin 3)) 2
      ∈ Ioo (-1 : ℝ) 1}, 0 < √(1 - (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) := fun p =>
    Real.sqrt_pos.2 (by nlinarith [p.2.1, p.2.2])
  let e : Circle × Ioo (-1 : ℝ) 1 ≃ₜ
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // (p : EuclideanSpace ℝ (Fin 3)) 2
        ∈ Ioo (-1 : ℝ) 1} :=
    { toFun := fun q => ⟨band q, by simp [band, q.2.2]⟩
      invFun := fun p => (⟨((√(1 - (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2))⁻¹ : ℝ) *
          ⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩, by
          rw [Submonoid.unitSphere, ← SetLike.mem_coe]
          show _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_pos (hz p), Complex.norm_eq_sqrt_sq_add_sq,
            inv_mul_eq_one₀ (hz p).ne']
          have := mem_sphere_zero_iff_norm.1 p.1.2
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
          simp only [Real.norm_eq_abs, sq_abs] at this
          congr 1
          linarith⟩, ⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 2, p.2⟩)
      left_inv := fun q => by
        have hs : √(1 - (q.2 : ℝ) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.2 (by nlinarith [q.2.2.1, q.2.2.2])).ne'
        refine Prod.ext (Circle.ext ?_) (Subtype.ext (by simp [band]))
        refine Complex.ext ?_ ?_ <;> simp [band, ← mul_assoc, hs]
      right_inv := fun p => by
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        fin_cases i <;> simp [band, (hz p).ne']
      continuous_toFun := by
        refine (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _).subtype_mk _
        refine continuous_pi fun i => ?_
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by
        have hco : ∀ i, Continuous fun p : {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
            (p : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (-1 : ℝ) 1} =>
            (p.1 : EuclideanSpace ℝ (Fin 3)) i := fun i =>
          (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_subtype_val)
        refine (Continuous.subtype_mk ?_ _).prodMk ((hco 2).subtype_mk _)
        exact (Complex.continuous_ofReal.comp (((continuous_const.sub ((hco 2).pow 2)).sqrt).inv₀
          fun p => (hz p).ne')).mul
            (Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))) }
  exact (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 2).comp
    continuous_subtype_val)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The projection of a band of angles and heights to the projective plane. -/
def bandProj (q : ℝ × Ioo (-1 : ℝ) 1) : RealProjectivePlane :=
  RealProjectivePlane.mk (band (Circle.exp q.1, q.2))

theorem continuous_bandProj : Continuous bandProj :=
  RealProjectivePlane.continuous_mk.comp (isOpenEmbedding_band.continuous.comp
    ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd))

theorem isOpenMap_bandProj : IsOpenMap bandProj :=
  RealProjectivePlane.isOpenMap_mk.comp (isOpenEmbedding_band.isOpenMap.comp
    (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id))

/-- The image of the equator in the projective plane, a one-sided circle. -/
def projectiveLine : Set RealProjectivePlane :=
  RealProjectivePlane.mk '' {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    (x : EuclideanSpace ℝ (Fin 3)) 2 = 0}

theorem bandProj_mem_projectiveLine_iff {q : ℝ × Ioo (-1 : ℝ) 1} :
    bandProj q ∈ projectiveLine ↔ (q.2 : ℝ) = 0 := by
  constructor
  · rintro ⟨x, hx, he⟩
    rcases RealProjectivePlane.mk_eq_mk_iff.1 he with rfl | rfl <;> simpa [band] using hx
  · intro h
    exact ⟨band (Circle.exp q.1, q.2), by simp [band, h], rfl⟩

theorem bandProj_add_pi (θ : ℝ) (s : Ioo (-1 : ℝ) 1) :
    bandProj (θ + Real.pi, ⟨-s, by constructor <;> linarith [s.2.1, s.2.2]⟩) = bandProj (θ, s) := by
  refine Quot.sound (Or.inr (Subtype.ext (PiLp.ext fun i => ?_)))
  fin_cases i <;> simp [band, Circle.exp_add]

theorem bandProj_twist (θ : ℝ) (s s' : Ioo (-1 : ℝ) 1) (hs : (s' : ℝ) = -s) :
    bandProj (θ + Real.pi, s') = bandProj (θ, s) := by
  rw [← bandProj_add_pi θ s]
  exact congrArg (fun t => bandProj (θ + Real.pi, t)) (Subtype.ext hs)

/-- The north pole of the sphere. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The open Möbius band: the projective plane without a point. -/
abbrev Moebius : Type := {p : RealProjectivePlane // p ≠ RealProjectivePlane.mk pole}

/-- The product of the one-sided circle with a line. -/
def coreSurface : Set (Moebius × ℝ) := {q | q.1.1 ∈ projectiveLine}

theorem bandProj_ne_pole (q : ℝ × Ioo (-1 : ℝ) 1) :
    bandProj q ≠ RealProjectivePlane.mk pole := by
  intro h
  rcases RealProjectivePlane.mk_eq_mk_iff.1 h with h | h <;>
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
    simp [band, pole] at h2
    linarith [q.2.2.1, q.2.2.2]

/-- The band, as a map into the Möbius band. -/
def bandCore (q : ℝ × Ioo (-1 : ℝ) 1) : Moebius := ⟨bandProj q, bandProj_ne_pole q⟩

/-- The band of angles, heights and levels in the product. -/
def bandMoebius (q : (ℝ × ℝ) × Ioo (-1 : ℝ) 1) : Moebius × ℝ :=
  (bandCore (q.1.1, q.2), q.1.2)

theorem continuous_bandMoebius : Continuous bandMoebius :=
  ((continuous_bandProj.subtype_mk bandProj_ne_pole).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)

theorem isOpenMap_bandMoebius : IsOpenMap bandMoebius := by
  let e : (ℝ × ℝ) × Ioo (-1 : ℝ) 1 ≃ₜ (ℝ × Ioo (-1 : ℝ) 1) × ℝ :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : IsOpenMap bandCore := fun s hs => by
    have hpre : bandCore '' s = Subtype.val ⁻¹' (bandProj '' s) := by
      ext p
      exact ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, congrArg Subtype.val he⟩,
        fun ⟨q, hq, he⟩ => ⟨q, hq, Subtype.ext he⟩⟩
    rw [hpre]
    exact (isOpenMap_bandProj s hs).preimage continuous_subtype_val
  have hfac : bandMoebius = Prod.map bandCore (id : ℝ → ℝ) ∘ e := rfl
  rw [hfac]
  exact (h.prodMap IsOpenMap.id).comp e.isOpenMap

theorem bandMoebius_mem_coreSurface_iff {q : (ℝ × ℝ) × Ioo (-1 : ℝ) 1} :
    bandMoebius q ∈ coreSurface ↔ (q.2 : ℝ) = 0 :=
  bandProj_mem_projectiveLine_iff (q := (q.1.1, q.2))

theorem isTopologicalManifoldWithBoundary_moebius :
    IsTopologicalManifoldWithBoundary 2 Moebius ∧ manifoldBoundary 2 Moebius = ∅ := by
  have := RealProjectivePlane.t2Space
  have := RealProjectivePlane.isClosedTopologicalManifold.secondCountable
  have : SecondCountableTopology Moebius := IsEmbedding.subtypeVal.secondCountableTopology
  let U : TopologicalSpace.Opens RealProjectivePlane :=
    ⟨{p | p ≠ RealProjectivePlane.mk pole}, isOpen_ne⟩
  have hi : manifoldInterior 2 Moebius = univ := eq_univ_of_forall fun p => by
    have hp : p.1 ∈ manifoldInterior 2 RealProjectivePlane :=
      RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ.symm ▸ mem_univ _
    obtain ⟨e, he⟩ := hp
    have : Nonempty U := ⟨⟨p.1, p.2⟩⟩
    exact ⟨(U.openPartialHomeomorphSubtypeCoe this).trans e,
      ⟨mem_univ _, he⟩⟩
  exact ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hi,
    manifoldBoundary_eq_empty_iff.2 hi⟩

theorem manifoldBoundary_moebiusProd : manifoldBoundary 3 (Moebius × ℝ) = ∅ :=
  eq_empty_of_forall_notMem fun p hp => by
    have := (isTopologicalManifoldWithBoundary_moebius.1.mem_manifoldBoundary_prod_real_iff
      (p := p)).1 hp
    simp [isTopologicalManifoldWithBoundary_moebius.2] at this

/-- The middle line of the band, as a map onto the one-sided circle. -/
def lineMap (θ : ℝ) : projectiveLine :=
  ⟨bandProj (θ, ⟨0, by simp⟩), bandProj_mem_projectiveLine_iff.2 rfl⟩

theorem isLocalHomeomorph_lineMap : IsLocalHomeomorph lineMap := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro θ
  refine ⟨Ioo (θ - 1) (θ + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  have hc : Continuous lineMap :=
    (continuous_bandProj.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have ho : IsOpenMap lineMap := fun s hs => by
    convert (isOpenMap_bandProj (s ×ˢ univ) (hs.prod isOpen_univ)).preimage
      continuous_subtype_val using 1
    ext p
    refine ⟨fun ⟨a, ha, he⟩ => ⟨(a, ⟨0, by simp⟩), ⟨ha, trivial⟩, congrArg Subtype.val he⟩,
      fun ⟨q, ⟨hq, _⟩, he⟩ => ⟨q.1, hq, Subtype.ext ?_⟩⟩
    have h0 : (q.2 : ℝ) = 0 := bandProj_mem_projectiveLine_iff.1 (he.symm ▸ p.2)
    change bandProj (q.1, ⟨0, by simp⟩) = p
    rw [← he]
    exact congrArg (fun t => bandProj (q.1, t)) (Subtype.ext h0.symm)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_
    (ho.comp isOpen_Ioo.isOpenMap_subtype_val)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  have he' := congrArg Subtype.val he
  have hab : |a - b| < 2 := by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hexp : Circle.exp a = Circle.exp b ∨ Circle.exp a = -Circle.exp b := by
    rcases RealProjectivePlane.mk_eq_mk_iff.1 he' with h | h
    · exact Or.inl (congrArg Prod.fst (isOpenEmbedding_band.injective h))
    · refine Or.inr ?_
      have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 0) h
      have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (x : EuclideanSpace ℝ (Fin 3)) 1) h
      simp [band] at h0 h1
      exact Circle.ext (Complex.ext (by simpa using h0) (by simpa using h1))
  refine Subtype.ext ?_
  have hpi := Real.pi_gt_three
  rcases hexp with h | h
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hm0 : m = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [show a - b = m * (2 * Real.pi) by linarith, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at hab
      nlinarith
    simp [hm0] at hm
    exact hm
  · have hneg : -Circle.exp b = Circle.exp (b + Real.pi) := Circle.ext (by simp [Circle.exp_add])
    rw [hneg] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exfalso
    have : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
      exact_mod_cast Int.one_le_abs (show 2 * m + 1 ≠ 0 by omega)
    rw [show a - b = (2 * (m : ℝ) + 1) * Real.pi by linarith, abs_mul,
      abs_of_pos Real.pi_pos] at hab
    nlinarith

theorem surjective_lineMap : Function.Surjective lineMap := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨⟨z, s⟩, rfl⟩ : x ∈ range band := by
    have hn := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    rw [show (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hx] at hn
    refine ⟨(⟨⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩, ?_⟩,
      ⟨0, by simp⟩), Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [Submonoid.unitSphere, ← SetLike.mem_coe]
      show _ ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      simpa using hn
    · fin_cases i
      · simp [band]
      · simp [band]
      · simpa [band] using (show (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hx).symm
  have h0 : (s : ℝ) = 0 := by simpa [band] using hx
  refine ⟨Complex.arg z, Subtype.ext ?_⟩
  change RealProjectivePlane.mk (band (Circle.exp (Complex.arg z), ⟨0, by simp⟩)) = _
  rw [Circle.exp_arg]
  exact congrArg (fun t => RealProjectivePlane.mk (band (z, t))) (Subtype.ext h0.symm)

theorem manifoldBoundary_coreSurface :
    IsTopologicalManifoldWithBoundary 2 coreSurface ∧ manifoldBoundary 2 coreSurface = ∅ := by
  have := RealProjectivePlane.t2Space
  have := RealProjectivePlane.isClosedTopologicalManifold.secondCountable
  have h1 : manifoldInterior 1 projectiveLine = univ := eq_univ_of_forall fun p => by
    obtain ⟨θ, rfl⟩ := surjective_lineMap p
    obtain ⟨e, hθ, he⟩ := isLocalHomeomorph_lineMap θ
    let c : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun a => toLp 2 fun _ => a
        invFun := fun v => v 0
        left_inv := fun _ => rfl
        right_inv := fun v => PiLp.ext fun i => by fin_cases i; rfl
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
        continuous_invFun := PiLp.continuous_apply 2 _ 0 }
    refine ⟨e.symm.trans c.toOpenPartialHomeomorph, ?_⟩
    rw [he]
    simpa using e.map_source hθ
  have hl := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ h1
  let e : projectiveLine × ℝ ≃ₜ coreSurface :=
    { toFun := fun q => ⟨(⟨q.1.1, by
          obtain ⟨θ, hθ⟩ := surjective_lineMap q.1
          rw [← hθ]
          exact bandProj_ne_pole _⟩, q.2), q.1.2⟩
      invFun := fun p => (⟨p.1.1.1, p.2⟩, p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨hl.prod_real.of_homeomorph e, ?_⟩
  rw [← image_manifoldBoundary e, image_eq_empty]
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h := (hl.mem_manifoldBoundary_prod_real_iff (p := p)).1 hp
  rw [manifoldBoundary, h1] at h
  exact h (mem_univ p.1)

theorem isClosed_projectiveLine : IsClosed projectiveLine := by
  rw [← isOpen_compl_iff]
  have : projectiveLineᶜ = RealProjectivePlane.mk ''
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0} := by
    ext p
    obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_mk p
    constructor
    · intro h
      exact ⟨x, fun h0 => h ⟨x, h0, rfl⟩, rfl⟩
    · rintro ⟨y, hy, he⟩ ⟨z, hz, he'⟩
      rcases RealProjectivePlane.mk_eq_mk_iff.1 (he.trans he'.symm) with rfl | rfl
      · exact hy hz
      · exact hy (by simpa using hz)
  rw [this]
  exact RealProjectivePlane.isOpenMap_mk _ ((isClosed_eq ((PiLp.continuous_apply 2 _ 2).comp
    continuous_subtype_val) continuous_const).isOpen_compl)

theorem isProperlyEmbeddedSurface_coreSurface : IsProperlyEmbeddedSurface coreSurface where
  isClosed := isClosed_projectiveLine.preimage (continuous_subtype_val.comp continuous_fst)
  isSurface := manifoldBoundary_coreSurface.1
  boundary_eq := by simp [manifoldBoundary_coreSurface.2, manifoldBoundary_moebiusProd]
  isLocallyBicollared := by
    refine IsLocallyBicollared.of_pieces fun x => ?_
    obtain ⟨θ, hθ⟩ := surjective_lineMap ⟨x.1.1.1, x.2⟩
    let g : (Ioo (θ - 1) (θ + 1) × Ioo (-1 : ℝ) 1) × ℝ → Moebius × ℝ :=
      fun q => (⟨bandProj ((q.1.1 : ℝ), q.1.2), bandProj_ne_pole _⟩, q.2)
    have hpi := Real.pi_gt_three
    have hband : IsOpenEmbedding
        fun q : Ioo (θ - 1) (θ + 1) × Ioo (-1 : ℝ) 1 => bandProj ((q.1 : ℝ), q.2) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_bandProj.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)) ?_
        (isOpenMap_bandProj.comp (isOpen_Ioo.isOpenMap_subtype_val.prodMap IsOpenMap.id))
      rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, s'⟩ he
      have hab : |a - b| < 2 := by
        rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      rcases RealProjectivePlane.mk_eq_mk_iff.1 he with h | h
      · have h' := isOpenEmbedding_band.injective h
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h')
        have hm0 : m = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [show a - b = m * (2 * Real.pi) by linarith, abs_mul,
            abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at hab
          nlinarith
        simp [hm0] at hm
        exact Prod.ext (Subtype.ext hm) (congrArg Prod.snd h' :)
      · exfalso
        have hs : (s : ℝ) = -(s' : ℝ) := by
          simpa [band] using congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
            (v : EuclideanSpace ℝ (Fin 3)) 2) h
        have hsq : √(1 - (s : ℝ) ^ 2) = √(1 - (s' : ℝ) ^ 2) := by rw [hs, neg_sq]
        have hne : √(1 - (s' : ℝ) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.2 (by nlinarith [s'.2.1, s'.2.2])).ne'
        have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 0) h
        have h1 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) 1) h
        simp only [band] at h0 h1
        simp [hsq, ← mul_neg, hne] at h0 h1
        have hexp : Circle.exp a = Circle.exp (b + Real.pi) :=
          Circle.ext (Complex.ext (by simpa [Circle.exp_add, Complex.exp_re] using h0)
            (by simpa [Circle.exp_add, Complex.exp_im] using h1))
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
        have : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
          exact_mod_cast Int.one_le_abs (show 2 * m + 1 ≠ 0 by omega)
        rw [show a - b = (2 * (m : ℝ) + 1) * Real.pi by linarith, abs_mul,
          abs_of_pos Real.pi_pos] at hab
        nlinarith
    have hne : IsOpen {p : RealProjectivePlane | p ≠ RealProjectivePlane.mk pole} :=
      have := RealProjectivePlane.t2Space
      isOpen_ne
    have hg : IsOpenEmbedding g :=
      ((hne.isOpenEmbedding_subtypeVal.of_comp_iff
        (fun q : Ioo (θ - 1) (θ + 1) × Ioo (-1 : ℝ) 1 =>
          (⟨bandProj ((q.1 : ℝ), q.2), bandProj_ne_pole _⟩ : Moebius))).1 hband).prodMap
        IsOpenEmbedding.id
    refine ⟨_, inferInstance, g, hg, ⟨((⟨θ, by simp⟩, ⟨0, by simp⟩), x.1.2),
      Prod.ext (Subtype.ext (congrArg Subtype.val hθ :)) rfl⟩, ?_⟩
    have h : g ⁻¹' coreSurface = {q | (q.1.2 : ℝ) = 0} := by
      ext q
      exact bandProj_mem_projectiveLine_iff
    rw [h]
    let φ : {q : (Ioo (θ - 1) (θ + 1) × Ioo (-1 : ℝ) 1) × ℝ | (q.1.2 : ℝ) = 0} ≃ₜ
        Ioo (θ - 1) (θ + 1) × ℝ :=
      { toFun := fun q => (q.1.1.1, q.1.2)
        invFun := fun q => ⟨((q.1, ⟨0, by simp⟩), q.2), rfl⟩
        left_inv := fun q => Subtype.ext (Prod.ext (Prod.ext rfl (Subtype.ext q.2.symm)) rfl)
        right_inv := fun _ => rfl }
    let ψ : (Ioo (θ - 1) (θ + 1) × ℝ) × Ioo (-1 : ℝ) 1 ≃ₜ
        (Ioo (θ - 1) (θ + 1) × Ioo (-1 : ℝ) 1) × ℝ :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact IsTwoSided.isLocallyBicollared ⟨_, ((φ.prodCongr (Homeomorph.refl _)).trans
      ψ).isOpenEmbedding, fun q => Prod.ext (Prod.ext rfl (Subtype.ext q.2.symm)) rfl⟩

/-- Forget the height of a point of the sphere off the poles and project radially onto the
equator, then into the projective plane. -/
def toEquator (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : RealProjectivePlane :=
  if h : toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1, 0]
      = (0 : EuclideanSpace ℝ (Fin 3)) then RealProjectivePlane.mk pole
  else RealProjectivePlane.mk ⟨‖toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0,
      (x : EuclideanSpace ℝ (Fin 3)) 1, 0]‖⁻¹ • toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0,
      (x : EuclideanSpace ℝ (Fin 3)) 1, 0], by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem toEquator_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    toEquator (-x) = toEquator x := by
  have hneg : toLp 2 ![((-x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) 0, ((-x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) 1, 0] = -toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0,
      (x : EuclideanSpace ℝ (Fin 3)) 1, 0] := PiLp.ext fun i => by fin_cases i <;> simp
  unfold toEquator
  split_ifs with h h' h'
  · rfl
  · rw [hneg, neg_eq_zero] at h; exact absurd h h'
  · rw [hneg, neg_eq_zero] at h; exact absurd h' h
  · refine RealProjectivePlane.mk_eq_mk_iff.2 (Or.inr (Subtype.ext ?_))
    change ‖toLp 2 _‖⁻¹ • toLp 2 _ = -(‖toLp 2 _‖⁻¹ • toLp 2 _)
    rw [hneg, norm_neg, smul_neg]

/-- The retraction of the open Möbius band onto its core. -/
def coreRetraction : C(Moebius × ℝ, coreSurface) := by
  let F : RealProjectivePlane → RealProjectivePlane := Quot.lift toEquator (by
    rintro a b (rfl | rfl)
    · rfl
    · exact toEquator_neg b)
  have hne : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      RealProjectivePlane.mk x ≠ RealProjectivePlane.mk pole →
      toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1, 0]
        ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
    intro x hx h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
    simp at h00 h01
    have hn := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
    simp [h00, h01] at hn
    rcases hn with h | h
    · exact hx (RealProjectivePlane.mk_eq_mk_iff.2 (Or.inl (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [pole, h00, h01, h]))))
    · exact hx (RealProjectivePlane.mk_eq_mk_iff.2 (Or.inr (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [pole, h00, h01, h]))))
  have hmem : ∀ p : Moebius, F p.1 ∈ projectiveLine := by
    rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_mk p
    change toEquator x ∈ projectiveLine
    rw [toEquator, dif_neg (hne x hp)]
    exact ⟨_, by simp, rfl⟩
  have hne' : ∀ p, p ∈ projectiveLine → p ≠ RealProjectivePlane.mk pole := by
    intro p hp
    obtain ⟨θ, hθ⟩ := surjective_lineMap ⟨p, hp⟩
    rw [show p = bandProj _ from (congrArg Subtype.val hθ).symm]
    exact bandProj_ne_pole _
  have hcF : ContinuousOn F {p | p ≠ RealProjectivePlane.mk pole} := by
    have := RealProjectivePlane.t2Space
    have hopen : IsOpen {p | p ≠ RealProjectivePlane.mk pole} := isOpen_ne
    rw [hopen.continuousOn_iff]
    intro p hp
    obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_mk p
    change Filter.Tendsto F _ _
    rw [← RealProjectivePlane.isOpenQuotientMap_mk.map_nhds_eq x, Filter.tendsto_map'_iff]
    have hv : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        toLp 2 ![(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1, 0] := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
      · exact continuous_const
    suffices ContinuousAt toEquator x from this
    have hW : IsOpen {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        toLp 2 ![(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1, 0] ≠ 0} :=
      isOpen_ne.preimage hv
    refine ContinuousOn.continuousAt ?_ (hW.mem_nhds (hne x hp))
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Set.domRestrict _ toEquator = fun y : {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        toLp 2 ![(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1, 0] ≠ 0} =>
        RealProjectivePlane.mk ⟨‖toLp 2 ![((y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) 0, ((y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) 1, 0]‖⁻¹ • toLp 2
          ![((y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 0,
          ((y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) 1, 0], by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)]⟩ :=
      funext fun y => dif_neg y.2
    rw [heq]
    have hvy := hv.comp (continuous_subtype_val
      (p := fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => toLp 2
        ![(y : EuclideanSpace ℝ (Fin 3)) 0, (y : EuclideanSpace ℝ (Fin 3)) 1, 0] ≠ 0))
    exact RealProjectivePlane.continuous_mk.comp
      ((Continuous.smul (hvy.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2) hvy).subtype_mk _)
  exact ⟨fun q => ⟨(⟨F q.1.1, hne' _ (hmem q.1)⟩, q.2), hmem q.1⟩,
    (((hcF.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2).subtype_mk
      _).prodMk continuous_snd).subtype_mk _⟩

theorem coreRetraction_apply (p : coreSurface) : coreRetraction p = p := by
  obtain ⟨⟨⟨p, hp'⟩, t⟩, hp⟩ := p
  obtain ⟨x, hx, hxp⟩ := id hp
  change RealProjectivePlane.mk x = p at hxp
  subst hxp
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  have hv : toLp 2 ![(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1, 0]
      = (x : EuclideanSpace ℝ (Fin 3)) := PiLp.ext fun i => by
    fin_cases i <;> simp [show (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hx]
  change toEquator x = RealProjectivePlane.mk x
  rw [toEquator, dif_neg (by rw [hv]; exact ne_of_mem_sphere x.2 one_ne_zero)]
  refine congrArg RealProjectivePlane.mk (Subtype.ext ?_)
  simp [hv]

end Canon.Witnesses.ProjectiveBand
