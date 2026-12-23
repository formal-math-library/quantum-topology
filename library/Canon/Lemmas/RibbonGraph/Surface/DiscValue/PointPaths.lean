/-
Objects of the skein category of a part of the plane whose framed points are joined by paths are
isomorphic.
-/
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Frame
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Paths of configurations of framed points

A smooth path of finitely many distinct framed points of an open set `U` of the plane is carried
by an isotopy of embeddings of small squares, one about each point, so the objects of its two
ends are isomorphic in the skein category. In a convex open set any two configurations with the
same colours and directions are joined by two such paths, through a configuration on a line in
general position, and so give isomorphic objects.

## Main statements

* `RibbonGraphB.SkeinCat.nonempty_iso_of_path`: the ends of a path.
* `RibbonGraphB.exists_injective_paths`: paths between configurations in a convex set.
* `RibbonGraphB.SkeinCat.nonempty_iso_of_convex`: configurations in a convex open set.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A smooth cutoff: `1` on `[-1, 1]`, `0` off `(-3 / 2, 3 / 2)`. -/
def boxCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * (3 / 2 - x)) * Real.smoothTransition (2 * (3 / 2 + x))

/-- The cutoff is smooth. -/
theorem contDiff_boxCutoff : ContDiff ℝ ∞ boxCutoff :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))

/-- The cutoff is `1` on `[-1, 1]`. -/
theorem boxCutoff_of_abs_le {x : ℝ} (h : |x| ≤ 1) : boxCutoff x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [boxCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The cutoff vanishes off `(-3 / 2, 3 / 2)`. -/
theorem boxCutoff_of_le_abs {x : ℝ} (h : 3 / 2 ≤ |x|) : boxCutoff x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [boxCutoff, Real.smoothTransition.zero_of_nonpos (x := 2 * (3 / 2 - x)) (by linarith),
      zero_mul]
  · rw [boxCutoff, Real.smoothTransition.zero_of_nonpos (x := 2 * (3 / 2 + x)) (by linarith),
      mul_zero]

/-- A frame scaled to zero carries everything to its point. -/
theorem planeFrame_zero (a p : ℝ × ℝ) : planeFrame (a, 0) p = a := by
  simp [planeFrame]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)} {n : ℕ}

/-- The framed point at `p` with the framing `v`, coloured and directed by `a`. -/
def planePt (p v : ℝ × ℝ) (a : C × Bool) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool :=
  (⟨p, v⟩, a)

/-- **Paths of configurations.** The boundaries at the two ends of a smooth path of finitely
many distinct framed points of `U` give isomorphic objects of the skein category. -/
theorem SkeinCat.nonempty_iso_of_path {γ v : Fin n → ℝ → ℝ × ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, γ i t ∈ U)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, v i t ≠ 0)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun i => γ i t) (col : Fin n → C × Bool)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A.pts = range fun i => planePt (γ i 0) (v i 0) (col i))
    (hB : B.pts = range fun i => planePt (γ i 1) (v i 1) (col i)) :
    Nonempty (obj k θ A ≅ obj k θ B) := by
  classical
  set ctr : ℝ × ℝ := (1 / 2, 1 / 2) with hctr
  set Q := Metric.closedBall ctr 1 with hQ
  -- a scale at which the small squares stay in `U` and apart
  have hscale : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Q ×ˢ Q), ∀ i,
      planeFrame (γ i z.1, c • v i z.1) z.2.1 ∈ U ∧ ∀ j, i ≠ j →
        planeFrame (γ i z.1, c • v i z.1) z.2.1 ≠ planeFrame (γ j z.1, c • v j z.1) z.2.2 := by
    refine (isCompact_Icc.prod ((isCompact_closedBall ctr 1).prod
      (isCompact_closedBall ctr 1))).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc1 : ∀ i, Continuous fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        planeFrame (γ i y.2.1, y.1 • v i y.2.1) y.2.2.1 := fun i => by
      have := (hγ i).continuous
      have := (hv i).continuous
      exact contDiff_uncurry_planeFrame.continuous.comp
        (f := fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          ((γ i y.2.1, y.1 • v i y.2.1), y.2.2.1)) (by fun_prop)
    have hc2 : ∀ i, Continuous fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
        planeFrame (γ i y.2.1, y.1 • v i y.2.1) y.2.2.2 := fun i => by
      have := (hγ i).continuous
      have := (hv i).continuous
      exact contDiff_uncurry_planeFrame.continuous.comp
        (f := fun y : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) =>
          ((γ i y.2.1, y.1 • v i y.2.1), y.2.2.2)) (by fun_prop)
    refine Filter.eventually_all.2 fun i => Filter.Eventually.and ?_
      (Filter.eventually_all.2 fun j => ?_)
    · refine (hc1 i).continuousAt.eventually (U.isOpen.mem_nhds ?_)
      simpa [planeFrame_zero] using hU _ hz.1 i
    · by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun y h => absurd hij h
      · refine (((hc1 i).prodMk (hc2 j)).continuousAt.eventually
          ((isClosed_diagonal.isOpen_compl).mem_nhds ?_)).mono fun y h _ => h
        simp only [mem_compl_iff, mem_diagonal_iff, zero_smul, planeFrame_zero]
        exact fun h => hij (hinj _ hz.1 h)
  obtain ⟨c, hcs, hc⟩ := ((hscale.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi (0 : ℝ))).exists
  have hc0 : c ≠ 0 := (mem_Ioi.1 hc).ne'
  -- the source of the isotopy
  let W : Opens (ℝ × ℝ) := ⟨⋃ i : Fin n, (fun p : ℝ × ℝ => (p.1 - 3 * (i : ℝ), p.2)) ⁻¹'
    Metric.ball ctr 1, isOpen_iUnion fun i => Metric.isOpen_ball.preimage (by fun_prop)⟩
  set e : Fin n → ℝ → ℝ × ℝ → ℝ × ℝ := fun i t p =>
    planeFrame (γ i t, c • v i t) (p.1 - 3 * (i : ℝ), p.2) with he
  set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    ∑ i : Fin n, boxCutoff (p.1 - 3 * (i : ℝ) - 1 / 2) • e i t p with hf
  have hfe : ∀ (t : ℝ) (p : ℝ × ℝ) (i : Fin n),
      (p.1 - 3 * (i : ℝ), p.2) ∈ Metric.ball ctr 1 → f t p = e i t p := by
    intro t p i hp
    have hx : |p.1 - 3 * (i : ℝ) - 1 / 2| < 1 := by
      have := (max_lt_iff.1 (Prod.dist_eq.symm.trans_lt (Metric.mem_ball.1 hp))).1
      rwa [Real.dist_eq] at this
    simp only [hf]
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), boxCutoff_of_abs_le hx.le, one_smul]
    rw [boxCutoff_of_le_abs, zero_smul]
    have h3 : (3 : ℝ) ≤ |3 * ((i : ℕ) : ℝ) - 3 * ((j : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne fun h => hji (Fin.ext h) with h | h
      · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
    have h4 := abs_add_le (p.1 - 3 * ((j : ℕ) : ℝ) - 1 / 2)
      (-(p.1 - 3 * ((i : ℕ) : ℝ) - 1 / 2))
    rw [abs_neg, show p.1 - 3 * ((j : ℕ) : ℝ) - 1 / 2 + -(p.1 - 3 * ((i : ℕ) : ℝ) - 1 / 2) =
      3 * ((i : ℕ) : ℝ) - 3 * ((j : ℕ) : ℝ) by ring] at h4
    linarith
  have hW : ∀ p ∈ W, ∃ i : Fin n, (p.1 - 3 * (i : ℝ), p.2) ∈ Metric.ball ctr 1 :=
    fun p hp => by
      have hp' : p ∈ ⋃ i : Fin n,
          (fun p : ℝ × ℝ => (p.1 - 3 * (i : ℝ), p.2)) ⁻¹' Metric.ball ctr 1 := hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
      exact ⟨i, hi⟩
  have hev : ∀ (t : ℝ) (p : ℝ × ℝ) (i : Fin n),
      (p.1 - 3 * (i : ℝ), p.2) ∈ Metric.ball ctr 1 → f t =ᶠ[𝓝 p] e i t := fun t p i hp =>
    Filter.eventually_of_mem ((Metric.isOpen_ball.preimage (show Continuous fun q : ℝ × ℝ =>
      (q.1 - 3 * (i : ℝ), q.2) by fun_prop)).mem_nhds hp) fun q hq => hfe t q i hq
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ∀ i : Fin n,
      (p.1 - 3 * (i : ℝ), p.2) ∈ Metric.ball ctr 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) p = planeFrameLinear (c • v i t) := by
    intro t _ p i hp
    rw [(hev t p i hp).mfderiv_eq, mfderiv_eq_fderiv]
    refine HasFDerivAt.fderiv ?_
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - 3 * (i : ℝ), q.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      ((hasFDerivAt_id p).sub_const ((3 * (i : ℝ), 0) : ℝ × ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => Prod.ext rfl (sub_zero _).symm)
    exact ((hasFDerivAt_planeFrame _ _).comp p h1).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hiso : IsEmbeddingIsotopy f W U := {
    contMDiff := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      refine (ContDiff.sum fun i _ => ?_).contMDiff
      refine (contDiff_boxCutoff.comp (by fun_prop)).smul ?_
      refine contDiff_uncurry_planeFrame.comp
        (f := fun y : ℝ × ℝ × ℝ => ((γ i y.1, c • v i y.1), (y.2.1 - 3 * (i : ℝ), y.2.2))) ?_
      have := hγ i
      have := hv i
      fun_prop
    mapsTo := fun t ht p hp => by
      obtain ⟨i, hi⟩ := hW p hp
      rw [hfe t p i hi]
      exact (hcs (t, _, _) ⟨ht, Metric.ball_subset_closedBall hi,
        Metric.ball_subset_closedBall hi⟩ i).1
    injOn := fun t ht p hp q hq h => by
      obtain ⟨i, hi⟩ := hW p hp
      obtain ⟨j, hj⟩ := hW q hq
      rw [hfe t p i hi, hfe t q j hj] at h
      by_cases hij : i = j
      · subst hij
        have h' := injective_planeFrame (u := (γ i t, c • v i t))
          (smul_ne_zero hc0 (hne t ht i)) h
        simp only [Prod.mk.injEq, sub_left_inj] at h'
        exact Prod.ext h'.1 h'.2
      · exact absurd h ((hcs (t, _, _) ⟨ht, Metric.ball_subset_closedBall hi,
          Metric.ball_subset_closedBall hj⟩ i).2 j hij)
    det_pos := fun t ht p hp => by
      obtain ⟨i, hi⟩ := hW p hp
      rw [hd t ht p i hi]
      show 0 < (planeFrameLinear (c • v i t)).det
      rw [det_plane]
      simpa [sub_neg_eq_add, mul_comm] using
        normSq_pos_of_ne_zero (smul_ne_zero hc0 (hne t ht i)) }
  -- the configuration in the source
  set b : Fin n → ℝ × ℝ := fun i => (1 / 2 + 3 * (i : ℝ), 1 / 2) with hb
  have hbball : ∀ i, ((b i).1 - 3 * (i : ℝ), (b i).2) ∈ Metric.ball ctr 1 := fun i => by
    rw [show ((b i).1 - 3 * (i : ℝ), (b i).2) = ctr from Prod.ext (by simp [hb, hctr]) rfl]
    exact Metric.mem_ball_self one_pos
  let X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C := {
    pts := range fun i => planePt (b i) (c⁻¹, 0) (col i)
    finite := finite_range _
    mem_surface := by
      rintro _ ⟨i, rfl⟩
      exact mem_iUnion.2 ⟨i, hbball i⟩
    framing_ne_zero := by
      rintro _ ⟨i, rfl⟩ h
      exact inv_ne_zero hc0 (congrArg Prod.fst h :)
    position_injective := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      have h' : 1 / 2 + 3 * ((i : ℕ) : ℝ) = 1 / 2 + 3 * ((j : ℕ) : ℝ) := (congrArg Prod.fst h :)
      rw [show i = j from Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))] }
  have himg : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C},
      (D.pts = range fun i => planePt (γ i t) (v i t) (col i)) → hiso.image ht X = D := by
    intro t ht D hD
    refine SurfaceBoundary.ext_pts ?_
    rw [hD]
    show (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) a.1, a.2)) ''
      range (fun i => planePt (b i) (c⁻¹, 0) (col i)) = _
    rw [← range_comp]
    refine congrArg range (funext fun i => ?_)
    refine Prod.ext ?_ rfl
    have h1 : f t (b i) = γ i t := by
      rw [hfe t (b i) i (hbball i), he]
      show planeFrame (γ i t, c • v i t) ((b i).1 - 3 * (i : ℝ), (b i).2) = _
      rw [show ((b i).1 - 3 * (i : ℝ), (b i).2) = ctr from Prod.ext (by simp [hb, hctr]) rfl]
      exact planeFrame_centre _
    refine TotalSpace.ext h1 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) (b i) (c⁻¹, (0 : ℝ)) = v i t
    rw [hd t ht (b i) i (hbball i)]
    show planeFrameLinear (c • v i t) (c⁻¹, (0 : ℝ)) = v i t
    rw [planeFrameLinear_apply]
    refine Prod.ext ?_ ?_ <;> simp <;> field_simp
  have h0 := himg (left_mem_Icc.2 zero_le_one) hA
  have h1 := himg (right_mem_Icc.2 zero_le_one) hB
  exact ⟨eqToIso (congrArg (obj k θ) h0.symm) ≪≫ trackIso k θ hiso X ≪≫
    eqToIso (congrArg (obj k θ) h1)⟩

/-- A smooth path without zeros between two non-zero vectors of the plane. -/
theorem exists_path_ne_zero {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ v : ℝ → ℝ × ℝ, ContDiff ℝ ∞ v ∧ (∀ t, v t ≠ 0) ∧ v 0 = a ∧ v 1 = b := by
  set e := Complex.equivRealProdCLM with he
  have ha' : e.symm a ≠ 0 := fun h => ha (by simpa using congrArg e h)
  have hb' : e.symm b ≠ 0 := fun h => hb (by simpa using congrArg e h)
  refine ⟨fun t => e (Complex.exp ((1 - t : ℝ) • Complex.log (e.symm a) +
    t • Complex.log (e.symm b))), ?_, fun t h => Complex.exp_ne_zero ((1 - t : ℝ) •
    Complex.log (e.symm a) + t • Complex.log (e.symm b)) ?_, ?_, ?_⟩
  · exact e.contDiff.comp (Complex.contDiff_exp.comp
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)))
  · simpa using congrArg e.symm h
  · simp [Complex.exp_log ha']
  · simp [Complex.exp_log hb']

/-- Smooth paths of distinct points of a convex open set from one configuration to another,
through a configuration on a line in general position, at rest after the time `2 / 3`. -/
theorem exists_injective_paths (hU : Convex ℝ (U : Set (ℝ × ℝ))) {p q : Fin n → ℝ × ℝ}
    (hp : Injective p) (hq : Injective q) (hpU : ∀ i, p i ∈ U) (hqU : ∀ i, q i ∈ U) :
    ∃ γ : Fin n → ℝ → ℝ × ℝ, (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ t i, γ i t ∈ U) ∧
      (∀ t, Injective fun i => γ i t) ∧ (∀ i, γ i 0 = p i) ∧
      ∀ t, 2 / 3 ≤ t → ∀ i, γ i t = q i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0,
      fun i => i.elim0, fun _ _ i => i.elim0⟩
  -- a direction parallel to no difference of two points
  obtain ⟨μ, hμ⟩ := (finite_range fun ij : Fin n × Fin n =>
    (p ij.1 - p ij.2).2 / (p ij.1 - p ij.2).1).union (finite_range fun ij : Fin n × Fin n =>
    (q ij.1 - q ij.2).2 / (q ij.1 - q ij.2).1) |>.exists_notMem
  set d : ℝ × ℝ := (1, μ) with hd
  obtain ⟨η, hrU, hη⟩ : ∃ η : ℝ, (∀ i : Fin n, p ⟨0, hn⟩ + (η * (i : ℝ)) • d ∈ U) ∧ 0 < η := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin n, p ⟨0, hn⟩ + (η * (i : ℝ)) • d ∈ U :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds <| Filter.eventually_all.2 fun i =>
        (show Continuous fun η : ℝ => p ⟨0, hn⟩ + (η * (i : ℝ)) • d by
          fun_prop).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using hpU _))
    exact (this.and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ))).exists
  set r : Fin n → ℝ × ℝ := fun i => p ⟨0, hn⟩ + (η * (i : ℝ)) • d with hr
  have key : ∀ {p : Fin n → ℝ × ℝ}, Injective p →
      (∀ i j, μ ≠ (p i - p j).2 / (p i - p j).1) →
      ∀ t : ℝ, Injective fun i => (1 - t) • p i + t • r i := by
    intro p hp hμ t i j h
    by_contra hij
    have e : (1 - t) • (p i - p j) = (t * η * ((j : ℝ) - (i : ℝ))) • d := by
      simp only [hr] at h
      ext
      · have := congrArg Prod.fst h
        simp at this ⊢
        linarith
      · have := congrArg Prod.snd h
        simp at this ⊢
        linarith
    have e1 : (1 - t) * (p i - p j).1 = t * η * ((j : ℝ) - (i : ℝ)) := by
      simpa [hd] using congrArg Prod.fst e
    have e2 : (1 - t) * (p i - p j).2 = t * η * ((j : ℝ) - (i : ℝ)) * μ := by
      simpa [hd] using congrArg Prod.snd e
    rw [← e1] at e2
    rcases eq_or_ne t 1 with rfl | ht1
    · simp only [sub_self, zero_mul, one_mul, zero_eq_mul, hη.ne', false_or, sub_eq_zero] at e1
      exact hij (Fin.ext (by exact_mod_cast e1.symm))
    · have e3 : (p i - p j).2 = (p i - p j).1 * μ :=
        mul_left_cancel₀ (sub_ne_zero.2 ht1.symm) (e2.trans (by ring))
      rcases eq_or_ne (p i - p j).1 0 with h0 | h0
      · rw [h0, zero_mul] at e3
        exact hij (hp (sub_eq_zero.1 (Prod.ext h0 e3)))
      · exact hμ i j (by rw [e3, mul_div_cancel_left₀ _ h0])
  have hP := key hp fun i j h => hμ (Or.inl ⟨(i, j), h.symm⟩)
  have hQ := key hq fun i j h => hμ (Or.inr ⟨(i, j), h.symm⟩)
  refine ⟨fun i t => p i + Real.smoothTransition (3 * t) • (r i - p i) +
    Real.smoothTransition (3 * t - 1) • (q i - r i), fun i => ?_, fun t i => ?_, fun t => ?_,
    fun i => ?_, fun t ht i => ?_⟩
  · exact (contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const)
  · dsimp only
    rcases le_total t (1 / 3) with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (x := 3 * t - 1) (by linarith), zero_smul,
        add_zero]
      exact hU.add_smul_sub_mem (hpU i) (hrU i)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [Real.smoothTransition.one_of_one_le (x := 3 * t) (by linarith), one_smul,
        add_sub_cancel]
      exact hU.add_smul_sub_mem (hrU i) (hqU i)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rcases le_total t (1 / 3) with ht | ht
    · simp only [Real.smoothTransition.zero_of_nonpos (x := 3 * t - 1) (by linarith), zero_smul,
        add_zero]
      convert hP (Real.smoothTransition (3 * t)) using 2 with i
      module
    · simp only [Real.smoothTransition.one_of_one_le (x := 3 * t) (by linarith), one_smul,
        add_sub_cancel]
      convert hQ (1 - Real.smoothTransition (3 * t - 1)) using 2 with i
      module
  · dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (x := 3 * 0) (by norm_num),
      Real.smoothTransition.zero_of_nonpos (x := 3 * 0 - 1) (by norm_num), zero_smul, zero_smul,
      add_zero, add_zero]
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le (x := 3 * t) (by linarith),
      Real.smoothTransition.one_of_one_le (x := 3 * t - 1) (by linarith), one_smul, one_smul]
    abel

/-- **Configurations in a convex open set.** Two boundaries over a convex open set of the plane
with equally many points of the same colours and directions give isomorphic objects. -/
theorem SkeinCat.nonempty_iso_of_convex (hU : Convex ℝ (U : Set (ℝ × ℝ)))
    {p q a b : Fin n → ℝ × ℝ} (hp : Injective p) (hq : Injective q) (col : Fin n → C × Bool)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A.pts = range fun i => planePt (p i) (a i) (col i))
    (hB : B.pts = range fun i => planePt (q i) (b i) (col i)) :
    Nonempty (obj k θ A ≅ obj k θ B) := by
  obtain ⟨γ, hγ, hγU, hγinj, hγ0, hγ1⟩ := exists_injective_paths hU hp hq
    (fun i => A.mem_surface _ (hA ▸ mem_range_self i))
    fun i => B.mem_surface _ (hB ▸ mem_range_self i)
  choose v hvs hv0 hva hvb using fun i => exists_path_ne_zero
    (A.framing_ne_zero _ (hA ▸ mem_range_self i) : a i ≠ 0)
    (B.framing_ne_zero _ (hB ▸ mem_range_self i) : b i ≠ 0)
  refine SkeinCat.nonempty_iso_of_path k θ hγ hvs (fun t _ i => hγU t i) (fun t _ i => hv0 i t)
    (fun t _ => hγinj t) col ?_ ?_
  · simp only [hγ0, hva]
    exact hA
  · simp only [hγ1 1 (by norm_num), hvb]
    exact hB

end RibbonGraphB

end
