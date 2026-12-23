import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Collar.HeightChange
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LevelPreserving
import Canon.Other.Proofs.Lemmas.Manifold.SliceDifferential
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Germs of changes of collars extend

A germ along the boundary of a change of a collar of a closed manifold, the identity on the
boundary, is the germ of a diffeomorphism of the collar that is supported below a given level and
joined to the identity by injective maps fixing the boundary. Finitely many vertical lines that
the germ keeps are kept, and along them the diffeomorphism hardly moves the vectors of the closed
manifold. The germ is a level-preserving one followed by a change of the height.

## Main results

* `Canon.exists_collarChange`
-/

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The velocity of the inclusion of the half line has coordinate one at zero. -/
lemma mfderivWithin_halfLineMk_zero :
    (show EuclideanSpace ℝ (Fin 1) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 (1 : ℝ)) 0 = 1 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt
  have hH : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp (halfLineMk 0)
        (𝓡∂ 1).hasMFDerivAt
  have h := (hH.comp_hasMFDerivWithinAt 0 ((contMDiffOn_halfLineMk (n := ∞) 0
    self_mem_Ici).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin hu
  have heq : EqOn (halfLineCoord ∘ halfLineMk) id (Ici (0 : ℝ)) := fun u hu' ↦ max_eq_left hu'
  rw [mfderivWithin_congr heq (heq self_mem_Ici), mfderivWithin_id hu] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The height of a change of a collar rises from the boundary. -/
lemma derivWithin_height_pos
    {g : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1} (x : M)
    (hg : ContMDiffAt (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) ∞ g (x, 0))
    (h0 : ∀ y, g (y, 0) = (y, 0))
    (hd : Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g (x, 0))) :
    0 < derivWithin (fun t ↦ halfLineCoord (g (x, halfLineMk t)).2) (Ici 0) 0 := by
  have hmk : halfLineMk 0 = 0 := halfLineMk_of_nonpos le_rfl
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt
  have hline : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0 :=
    (contMDiffOn_halfLineMk (n := ∞) 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
  set e : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0 (1 : ℝ)
    with he
  set D : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g (x, 0)
  have hflat : ∀ v : E, D (v, 0) = (v, 0) := fun v ↦ by
    have hι : HasMFDerivAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod (𝓡∂ 1)) (fun y : M ↦
        (y, (0 : EuclideanHalfSpace 1))) x
        ((ContinuousLinearMap.id ℝ E).prod 0) :=
      (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) x)
    have h := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp x hι).mfderiv
    rw [show g ∘ (fun y : M ↦ (y, (0 : EuclideanHalfSpace 1))) = fun y ↦ (y, 0) from funext h0,
      hι.mfderiv] at h
    exact (DFunLike.congr_fun h v).symm
  have hh : HasMFDerivAt (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ) (fun q : M × EuclideanHalfSpace 1 ↦
      halfLineCoord q.2) (g (x, 0))
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1)))) :=
    HasMFDerivAt.comp (g (x, 0)) (((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp _ (𝓡∂ 1).hasMFDerivAt)
      (hasMFDerivAt_snd _)
  have hcurve : HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ, E).prod (𝓡∂ 1)) (fun t ↦ (x, halfLineMk t)) (Ici 0) 0
      ((0 : ℝ →L[ℝ] E).prod (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0)) :=
    (hasMFDerivWithinAt_const x _ _).prodMk hline.hasMFDerivWithinAt
  have hq : (x, halfLineMk 0) = ((x, 0) : M × EuclideanHalfSpace 1) := by rw [hmk]
  have hgh : HasMFDerivAt (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ) (fun q ↦ halfLineCoord (g q).2) (x,
      halfLineMk 0)
      (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1)))).comp D) :=
    hq.symm ▸ hh.comp (x, 0) (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp_hasMFDerivWithinAt
    (g := fun q ↦ halfLineCoord (g q).2) (f := fun t ↦ (x, halfLineMk t)) (0 : ℝ) hgh hcurve
  have hc := hcomp.mfderivWithin hu
  have hval : derivWithin (fun t ↦ halfLineCoord (g (x, halfLineMk t)).2) (Ici 0) 0 =
      (D (0, e)).2 0 := by
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
    exact DFunLike.congr_fun hc (1 : ℝ)
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · have hd' : DifferentiableWithinAt ℝ (fun t ↦ halfLineCoord (g (x, halfLineMk t)).2) (Ici 0) 0 :=
      hcomp.mdifferentiableWithinAt.differentiableWithinAt
    have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd'.hasDerivWithinAt
    rw [show Ici (0 : ℝ) \ {0} = Ioi 0 from Ici_sdiff_left] at ht
    refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht' ↦ ?_)
    rw [slope_def_field, sub_zero, hmk, h0]
    exact div_nonneg (by simpa using halfLineCoord_nonneg _) (le_of_lt ht')
  · rw [hval] at h
    have h2 : (D (0, e)).2 = 0 := PiLp.ext fun i ↦ by
      rw [Subsingleton.elim i 0]; exact h.symm
    have h3 : D (0, e) = D ((D (0, e)).1, 0) := by
      rw [hflat]
      exact Prod.ext rfl h2
    have h4 : e = 0 := congrArg Prod.snd (hd h3)
    have h5 : e 0 = 1 := mfderivWithin_halfLineMk_zero
    rw [h4] at h5
    exact zero_ne_one h5

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- The slices of a map of a collar that is the identity on the boundary are, near it, bijections
with bijective differentials. -/
lemma exists_bijective_slices {X : M × EuclideanHalfSpace 1 → M}
    {O : Set (M × EuclideanHalfSpace 1)} (hO : IsOpen O) (h0 : ∀ x, (x, 0) ∈ O)
    (hX : ContMDiffOn (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ X O) (hX0 : ∀ x, X (x, 0) = x) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) η, (∀ x, (x, halfLineMk t) ∈ O) ∧
      (Bijective fun x ↦ X (x, halfLineMk t)) ∧
      ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, halfLineMk t)) x) := by
  have hmk : halfLineMk 0 = 0 := halfLineMk_of_nonpos le_rfl
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hat : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) 1 X (x, 0) := fun x ↦
    (hX.contMDiffAt (hO.mem_nhds (h0 x))).of_le (by simp)
  set Z : Set (M × EuclideanHalfSpace 1) := univ ×ˢ {0}
  have hZ : IsCompact Z := isCompact_univ.prod isCompact_singleton
  let G : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun q ↦ (X q, q.2)
  have hslice0 : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, (0 : EuclideanHalfSpace 1))) x =
      ContinuousLinearMap.id ℝ E := fun x ↦ by
    rw [show (fun y : M ↦ X (y, 0)) = id from funext hX0]
    exact mfderiv_id
  have hGat : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) 1 G (x, 0) := fun x ↦
      (hat x).prodMk contMDiffAt_snd
  have hGinj : ∀ x, Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) G (x, 0)) :=
      fun x ↦ by
    set L : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) X (x, 0)
    have hG' : mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) G (x, 0) =
        L.prod (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1))) :=
      (((hat x).mdifferentiableAt one_ne_zero).hasMFDerivAt.prodMk
        (hasMFDerivAt_snd (x, (0 : EuclideanHalfSpace 1)))).mfderiv
    have hL : ∀ v : E, L (v, 0) = v := fun v ↦ by
      have h := (((hat x).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
        ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) x))).mfderiv
      exact (DFunLike.congr_fun ((hslice0 x).symm.trans h) v).symm
    rw [hG']
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    obtain ⟨v, w⟩ := w
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
    obtain rfl : w = 0 := h₂
    exact Prod.ext ((hL v).symm.trans h₁) rfl
  obtain ⟨W, hW, hZW, hWinj⟩ : ∃ W, IsOpen W ∧ Z ⊆ W ∧ InjOn G W := by
    refine InjOn.exists_isOpen_superset ?_ hZ ?_ ?_
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩ ⟨y, u⟩ ⟨-, rfl : u = 0⟩ h
      simpa [G, hX0] using h
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
      exact (hGat x).continuousAt
    · rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
      exact exists_injOn_nhds_of_injective_mfderiv (hGat x) (hGinj x)
  set V : Set (M × EuclideanHalfSpace 1) := interior
    {q | Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, q.2)) q.1)}
  have hZV : Z ⊆ V := by
    rintro ⟨x, s⟩ ⟨-, rfl : s = 0⟩
    exact mem_interior_iff_mem_nhds.2 (eventually_bijective_mfderiv_slice (hat x)
      (by rw [hslice0]; exact bijective_id))
  obtain ⟨U, U', -, hU', hU, h0U', hUU'⟩ := generalized_tube_lemma (isCompact_univ (X := M))
    (isCompact_singleton (x := (0 : EuclideanHalfSpace 1))) ((hW.inter isOpen_interior).inter hO)
    (fun q hq ↦ ⟨⟨hZW hq, hZV hq⟩, by
      obtain ⟨x, s⟩ := q
      obtain rfl : s = 0 := hq.2
      exact h0 x⟩)
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) η, halfLineMk t ∈ U' := by
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1
      ((hU'.preimage continuous_halfLineMk).mem_nhds
        (show halfLineMk 0 ∈ U' by rw [hmk]; exact h0U' rfl))
    exact ⟨η / 2, half_pos hη, fun t ht ↦ h (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])⟩
  have hin : ∀ t ∈ Icc (0 : ℝ) η, ∀ x, (x, halfLineMk t) ∈ W ∩ V ∩ O := fun t ht x ↦
    hUU' (show (x, halfLineMk t) ∈ U ×ˢ U' from ⟨hU (mem_univ x), hηU t ht⟩)
  have hbij : ∀ t ∈ Icc (0 : ℝ) η, ∀ x,
      Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, halfLineMk t)) x) := fun t ht x ↦ by
    have h := interior_subset (hin t ht x).1.2
    exact h
  refine ⟨η, hη, fun t ht ↦ ⟨fun x ↦ (hin t ht x).2, ?_, hbij t ht⟩⟩
  set f : M → M := fun x ↦ X (x, halfLineMk t)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f :=
    hX.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun x ↦ (hin t ht x).2
  have hinj : Injective f := fun x y h ↦
    congrArg Prod.fst (hWinj (hin t ht x).1.1 (hin t ht y).1.1 (Prod.ext h rfl))
  have hopen : IsOpen (range f) :=
    (IsLocalDiffeomorph.isOpenMap fun x ↦
      have : Nonempty M := ⟨x⟩
      isLocalDiffeomorphAt_of_injOn isOpen_univ hf.contMDiffOn hinj.injOn
        (fun y _ ↦ hbij t ht y) (mem_univ x)).isOpen_range
  refine ⟨hinj, fun y ↦ ?_⟩
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range hf.continuous).isClosed, hopen⟩
  have hpath : IsPreconnected ((fun s ↦ X (y, halfLineMk s)) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (hX.continuousOn.comp
      (continuous_const.prodMk continuous_halfLineMk).continuousOn fun s hs ↦
        (hin s ⟨hs.1, hs.2.trans ht.2⟩ y).2)
  have hy : y ∈ (fun s ↦ X (y, halfLineMk s)) '' Icc 0 t :=
    ⟨0, left_mem_Icc.2 ht.1, by simp only [hmk, hX0]⟩
  exact hpath.subset_isClopen hclopen
    ⟨f y, ⟨t, right_mem_Icc.2 ht.1, rfl⟩, mem_range_self y⟩ hy

/-- The cut-off parameter of the levels: the ratio to `η` near zero, zero from `η` on. -/
def levelCutoff (η t : ℝ) : ℝ :=
  t / η * (1 - Real.smoothTransition ((2 * t - η) / η))

lemma contDiff_levelCutoff (η : ℝ) : ContDiff ℝ ∞ (levelCutoff η) :=
  (contDiff_id.div_const η).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const η)))

lemma levelCutoff_of_ge {η t : ℝ} (hη : 0 < η) (ht : η ≤ t) : levelCutoff η t = 0 := by
  rw [levelCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)),
    sub_self, mul_zero]

lemma levelCutoff_of_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ η / 2) : levelCutoff η t = t / η := by
  rw [levelCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), sub_zero, mul_one]

lemma levelCutoff_mem {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) : levelCutoff η t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total η t with h | h
  · rw [levelCutoff_of_ge hη h]
    exact left_mem_Icc.2 zero_le_one
  · have h1 : 0 ≤ 1 - Real.smoothTransition ((2 * t - η) / η) :=
      sub_nonneg.2 (Real.smoothTransition.le_one _)
    exact ⟨mul_nonneg (div_nonneg ht hη.le) h1, mul_le_one₀ ((div_le_one hη).2 h) h1
      (by linarith [Real.smoothTransition.nonneg ((2 * t - η) / η)])⟩

/-- A germ along the boundary of a change of a collar is that of a diffeomorphism supported below a
given level, joined to the identity by injective maps that fix the boundary and keep given finitely
many lines; along these it moves the vectors of the closed manifold as little as wanted. -/
theorem exists_collarChange {g : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1}
    {O : Set (M × EuclideanHalfSpace 1)} (hO : IsOpen O) (h0 : ∀ x, (x, 0) ∈ O)
    (hg : ContMDiffOn (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) ∞ g O)
    (hg0 : ∀ x, g (x, 0) = (x, 0))
    (hd : ∀ x, Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g (x, 0)))
    {P : Set M} (hP : P.Finite)
    (hline : ∀ p ∈ P, ∀ᶠ z in 𝓝 0, (g (p, z)).1 = p) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (Φ : (M × EuclideanHalfSpace 1) ≃ₘ^∞⟮(𝓘(ℝ, E).prod (𝓡∂ 1)), (𝓘(ℝ, E).prod (𝓡∂ 1))⟯
        (M × EuclideanHalfSpace 1))
      (H : ℝ → M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1),
      Continuous (uncurry H) ∧ (∀ q, H 0 q = q) ∧ (∀ q, H 1 q = Φ q) ∧
      (∀ u, Injective (H u)) ∧ (∀ u x, H u (x, 0) = (x, 0)) ∧
      (∀ u q, δ ≤ halfLineCoord q.2 → H u q = q) ∧
      (∀ p ∈ P, ∀ u z, (H u (p, z)).1 = p) ∧
      (∃ a > 0, ∀ q, halfLineCoord q.2 ≤ a → q ∈ O ∧ Φ q = g q) ∧
      ∀ p ∈ P, ∀ z, ∀ v : E × EuclideanSpace ℝ (Fin 1),
        ‖(show E × EuclideanSpace ℝ (Fin 1) from mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1))
            (𝓘(ℝ, E).prod (𝓡∂ 1)) Φ (p, z) v).1 - v.1‖ ≤
          ε * ‖v.1‖ := by
  have hmk : halfLineMk 0 = 0 := halfLineMk_of_nonpos le_rfl
  set X : M × EuclideanHalfSpace 1 → M := fun q ↦ (g q).1
  have hX : ContMDiffOn (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ X O := contMDiff_fst.comp_contMDiffOn hg
  have hX0 : ∀ x, X (x, 0) = x := fun x ↦ congrArg Prod.fst (hg0 x)
  obtain ⟨η₀, hη₀, hsl⟩ := exists_bijective_slices hO h0 hX hX0
  -- a level up to which the lines are kept and their vectors hardly moved
  have hev : ∀ p ∈ P, ∀ᶠ z in 𝓝 (0 : EuclideanHalfSpace 1), X (p, z) = p ∧
      ‖(show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, z)) p) -
        ContinuousLinearMap.id ℝ E‖ < ε := fun p hp ↦ by
    have hc := continuousAt_mfderiv_slice_of_fixed (X := X) (p := p)
      (a₀ := (0 : EuclideanHalfSpace 1))
      ((hX.contMDiffAt (hO.mem_nhds (h0 p))).of_le (by simp)) (hline p hp)
    refine (hline p hp).and ((hc.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_)
    show ‖(show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun y ↦ X (y, (0 : EuclideanHalfSpace 1))) p) - ContinuousLinearMap.id ℝ E‖ < ε
    rw [show (fun y : M ↦ X (y, 0)) = id from funext hX0]
    rw [show (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) p) =
      ContinuousLinearMap.id ℝ E from mfderiv_id, sub_self, norm_zero]
    exact hε
  obtain ⟨η₁, hη₁, hlines⟩ : ∃ η₁ > 0, ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) η₁,
      X (p, halfLineMk t) = p ∧
      ‖(show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, halfLineMk t)) p) -
        ContinuousLinearMap.id ℝ E‖ < ε := by
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      ((eventually_all_finite hP).2 fun p hp ↦
        ((continuous_halfLineMk.tendsto' 0 0 hmk).eventually (hev p hp)))
    exact ⟨η / 2, half_pos hη, fun p hp t ht ↦ h (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]) p hp⟩
  set η := min (min η₀ η₁) δ
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) hδ
  have hmem : ∀ a : Icc (0 : ℝ) 1, η * (a : ℝ) ∈ Icc 0 η := fun a ↦
    ⟨mul_nonneg hη.le a.2.1, mul_le_of_le_one_right hη.le a.2.2⟩
  have hle₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hmem₀ : ∀ a : Icc (0 : ℝ) 1, η * (a : ℝ) ∈ Icc 0 η₀ := fun a ↦
    Icc_subset_Icc_right hle₀ (hmem a)
  -- the level-preserving part
  let f : M × Icc (0 : ℝ) 1 → M := fun q ↦ X (q.1, halfLineMk (η * (q.2 : ℝ)))
  have hf : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ f := by
    refine hX.comp_contMDiff (contMDiff_fst.prodMk
      (contMDiffOn_halfLineMk.comp_contMDiff ?_ fun q ↦ (hmem q.2).1)) fun q ↦
        (hsl _ (hmem₀ q.2)).1 q.1
    exact ((contDiff_const.mul contDiff_id).contMDiff.comp
      ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp
        (contMDiff_snd (I := 𝓘(ℝ, E)) (J := 𝓡∂ 1) (M := M) (N := Icc (0 : ℝ) 1))) :)
  obtain ⟨F, hF⟩ := exists_diffeomorph_levelPreserving hf (fun a ↦ (hsl _ (hmem₀ a)).2.1)
    fun a x ↦ (hsl _ (hmem₀ a)).2.2 x
  let c : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun z ↦
    ⟨levelCutoff η (halfLineCoord z), levelCutoff_mem hη (halfLineCoord_nonneg z)⟩
  have hcs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ c :=
    have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (levelCutoff η ∘ halfLineCoord) :=
      (contDiff_levelCutoff η).contMDiff.comp contMDiff_halfLineCoord
    contMDiff_iff_comp_subtypeVal_Icc.2 ⟨h.continuous.subtype_mk _, h⟩
  have hFsnd : ∀ q, (F.symm q).2 = q.2 := fun q ↦ by
    conv_rhs => rw [← F.apply_symm_apply q, hF]
  let A : (M × EuclideanHalfSpace 1) ≃ₘ^∞⟮(𝓘(ℝ, E).prod (𝓡∂ 1)), (𝓘(ℝ, E).prod (𝓡∂ 1))⟯ (M ×
      EuclideanHalfSpace 1) :=
    { toFun := fun q ↦ ((F (q.1, c q.2)).1, q.2)
      invFun := fun q ↦ ((F.symm (q.1, c q.2)).1, q.2)
      left_inv := fun q ↦ by
        have h : ((F (q.1, c q.2)).1, c q.2) = F (q.1, c q.2) := by rw [hF]
        simp only [h, F.symm_apply_apply]
      right_inv := fun q ↦ by
        have h : ((F.symm (q.1, c q.2)).1, c q.2) = F.symm (q.1, c q.2) :=
          Prod.ext rfl (hFsnd (q.1, c q.2)).symm
        simp only [h, F.apply_symm_apply]
      contMDiff_toFun := (contMDiff_fst.comp (F.contMDiff.comp
        (contMDiff_fst.prodMk (hcs.comp contMDiff_snd)))).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.comp (F.symm.contMDiff.comp
        (contMDiff_fst.prodMk (hcs.comp contMDiff_snd)))).prodMk contMDiff_snd }
  have hA : ∀ q, A q = (X (q.1, halfLineMk (η * levelCutoff η (halfLineCoord q.2))), q.2) :=
    fun q ↦ by
    show ((F (q.1, c q.2)).1, q.2) = _
    rw [hF]
  have hA0 : ∀ x, A (x, 0) = (x, 0) := fun x ↦ by
    rw [hA]
    simp only [halfLineCoord_zero, levelCutoff_of_le hη (half_pos hη).le, zero_div, mul_zero,
      hmk, hX0]
  have hAlow : ∀ q, halfLineCoord q.2 ≤ η / 2 → A q = (X q, q.2) := fun q hq ↦ by
    rw [hA, levelCutoff_of_le hη hq, mul_div_cancel₀ _ hη.ne', halfLineMk_coord]
  -- the change of the height
  set g' : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := g ∘ A.symm
  have hA0' : ∀ x, A.symm (x, 0) = (x, 0) := fun x ↦ A.symm_apply_eq.2 (hA0 x).symm
  have hg'0 : ∀ x, g' (x, 0) = (x, 0) := fun x ↦ by
    show g (A.symm (x, 0)) = _
    rw [hA0', hg0]
  set O' : Set (M × EuclideanHalfSpace 1) := A.symm ⁻¹' O
  have hO' : IsOpen O' := hO.preimage A.symm.continuous
  have h0' : ∀ x, (x, 0) ∈ O' := fun x ↦ by
    show A.symm (x, 0) ∈ O
    rw [hA0']
    exact h0 x
  have hg' : ContMDiffOn (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) ∞ g' O' :=
    hg.comp A.symm.contMDiff.contMDiffOn fun q hq ↦ hq
  have hd' : ∀ x, Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g' (x, 0)) := fun
      x ↦ by
    have hgat : MDifferentiableAt (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g (A.symm (x, 0)) :=
        by
      rw [hA0']
      exact (hg.contMDiffAt (hO.mem_nhds (h0 x))).mdifferentiableAt (by simp)
    rw [mfderiv_comp (x, 0) hgat (A.symm.mdifferentiable (by simp) _)]
    have hinj : Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) g (A.symm (x, 0)))
        := by rw [hA0']; exact hd x
    exact hinj.comp (A.symm.mfderivToContinuousLinearEquiv (by simp) (x, 0)).injective
  obtain ⟨B, hBfst, hB0, hBδ, hBmono, a, ha, hBa⟩ :=
    exists_heightChange (T := fun q ↦ halfLineCoord (g' q).2) hO' h0'
      (contMDiff_halfLineCoord.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hg'))
      (fun x ↦ by rw [hg'0, halfLineCoord_zero])
      (fun x ↦ derivWithin_height_pos x (hg'.contMDiffAt (hO'.mem_nhds (h0' x))) hg'0 (hd' x))
      hδ
  let cl : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let A' : ℝ → M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun u q ↦
    (X (q.1, halfLineMk ((cl u : ℝ) * (η * levelCutoff η (halfLineCoord q.2)))), q.2)
  have hlevel : ∀ u (z : EuclideanHalfSpace 1),
      (cl u : ℝ) * (η * levelCutoff η (halfLineCoord z)) ∈ Icc 0 η := fun u z ↦
    ⟨mul_nonneg (cl u).2.1 (hmem (c z)).1,
      (mul_le_of_le_one_left (hmem (c z)).1 (cl u).2.2).trans (hmem (c z)).2⟩
  let B' : ℝ → M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1 := fun u q ↦
    (q.1, halfLineMk ((1 - (cl u : ℝ)) * halfLineCoord q.2 + (cl u : ℝ) * halfLineCoord (B q).2))
  have hBz : ∀ x z, halfLineCoord (B (x, halfLineMk (halfLineCoord z))).2 =
      halfLineCoord (B (x, z)).2 := fun x z ↦ by rw [halfLineMk_coord]
  have hA'1 : ∀ q, A' 1 q = A q := fun q ↦ by simp [A', cl, hA]
  have hB'1 : ∀ q, B' 1 q = B q := fun q ↦
    Prod.ext (hBfst q).symm (by simp [B', cl])
  have hA'inj : ∀ u, Injective (A' u) := fun u q q' h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₂' : q.2 = q'.2 := h₂
    simp only [A', h₂'] at h₁
    exact Prod.ext ((hsl _ (Icc_subset_Icc_right hle₀ (hlevel u q'.2))).2.1.1 h₁) h₂'
  have hB'inj : ∀ u, Injective (B' u) := fun u q q' h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₁' : q.1 = q'.1 := h₁
    have h₃ := congrArg halfLineCoord h₂
    have hnn : ∀ q : M × EuclideanHalfSpace 1, 0 ≤
        (1 - (cl u : ℝ)) * halfLineCoord q.2 + (cl u : ℝ) * halfLineCoord (B q).2 := fun q ↦
      add_nonneg (mul_nonneg (sub_nonneg.2 (cl u).2.2) (halfLineCoord_nonneg _))
        (mul_nonneg (cl u).2.1 (halfLineCoord_nonneg _))
    simp only [B', halfLineCoord_mk, max_eq_left (hnn _)] at h₃
    refine Prod.ext h₁' (halfLineCoord_injective ?_)
    have key : ∀ z z', halfLineCoord z < halfLineCoord z' →
        (1 - (cl u : ℝ)) * halfLineCoord z + (cl u : ℝ) * halfLineCoord (B (q'.1, z)).2 <
          (1 - (cl u : ℝ)) * halfLineCoord z' + (cl u : ℝ) * halfLineCoord (B (q'.1, z')).2 := by
      intro z z' hzz'
      have hb := hBmono q'.1 (halfLineCoord_nonneg z) (halfLineCoord_nonneg z') hzz'
      simp only [hBz] at hb
      rcases (cl u).2.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hzz'.le (sub_nonneg.2 (cl u).2.2))
          (mul_lt_mul_of_pos_left hb h0)
    obtain ⟨x, z⟩ := q
    obtain ⟨x', z'⟩ := q'
    obtain rfl : x = x' := h₁'
    rcases lt_trichotomy (halfLineCoord z) (halfLineCoord z') with hl | hl | hl
    · exact absurd h₃ (key z z' hl).ne
    · exact hl
    · exact absurd h₃ (key z' z hl).ne'
  have hfix : ∀ p ∈ P, ∀ u z, (B' u (A' u (p, z))).1 = p := fun p hp u z ↦
    (hlines p hp _ (Icc_subset_Icc_right hle₁ (hlevel u z))).1
  refine ⟨A.trans B, fun u q ↦ B' u (A' u q), ?_, fun q ↦ ?_, fun q ↦ ?_,
    fun u ↦ (hB'inj u).comp (hA'inj u), fun u x ↦ ?_, fun u q hq ↦ ?_, hfix, ?_, ?_⟩
  · have hcl : Continuous fun r : ℝ × (M × EuclideanHalfSpace 1) ↦ (cl r.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    have hcA : Continuous (uncurry A') := by
      refine (hX.continuousOn.comp_continuous ((continuous_fst.comp continuous_snd).prodMk
        (continuous_halfLineMk.comp (hcl.mul (continuous_const.mul
          ((contDiff_levelCutoff η).continuous.comp
            (continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd)))))))
        fun r ↦ (hsl _ (Icc_subset_Icc_right hle₀ (hlevel r.1 r.2.2))).1 r.2.1).prodMk
        (continuous_snd.comp continuous_snd)
    have hcB : Continuous (uncurry B') :=
      (continuous_fst.comp continuous_snd).prodMk (continuous_halfLineMk.comp
        (((continuous_const.sub hcl).mul
          (continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd))).add
          (hcl.mul (continuous_halfLineCoord.comp (continuous_snd.comp
            (B.continuous.comp continuous_snd))))))
    exact hcB.comp (continuous_fst.prodMk hcA)
  · simp [A', B', cl, hmk, hX0]
  · show B' 1 (A' 1 q) = B (A q)
    rw [hA'1, hB'1]
  · simp [A', B', hB0, hmk, hX0, levelCutoff_of_le hη (half_pos hη).le]
  · have hA' : A' u q = q := by
      simp [A', levelCutoff_of_ge hη ((min_le_right _ _).trans hq), hmk, hX0]
    show B' u (A' u q) = q
    rw [hA']
    show (q.1, halfLineMk _) = q
    rw [hBδ q hq, ← add_mul, sub_add_cancel, one_mul, halfLineMk_coord]
  · refine ⟨min a (η / 2), lt_min ha (half_pos hη), fun q hq ↦ ?_⟩
    have hAq := hAlow q (hq.trans (min_le_right _ _))
    obtain ⟨hmemO, hBq⟩ := hBa (A q) (by rw [hAq]; exact hq.trans (min_le_left _ _))
    refine ⟨A.symm_apply_apply q ▸ hmemO, ?_⟩
    show B (A q) = g q
    refine Prod.ext ((hBfst _).trans (by rw [hAq])) (halfLineCoord_injective ?_)
    exact hBq.trans (congrArg (fun r ↦ halfLineCoord (g r).2) (A.symm_apply_apply q))
  · intro p hp z v
    set t := η * levelCutoff η (halfLineCoord z)
    have ht : t ∈ Icc 0 η₁ := Icc_subset_Icc_right hle₁ (hmem (c z))
    set Λ : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E)
      (fun q ↦ (A.trans B q).1) (p, z)
    set S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ X (y, halfLineMk t)) p
    have hfst : (fun q ↦ (A.trans B q).1) = fun q : M × EuclideanHalfSpace 1 ↦
        X (q.1, halfLineMk (η * levelCutoff η (halfLineCoord q.2))) := funext fun q ↦ by
      show (B (A q)).1 = _
      rw [hBfst, hA]
    have hmd : HasMFDerivAt (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) (fun q ↦ (A.trans B q).1) (p, z) Λ :=
      ((mdifferentiableAt_fst).comp _ ((A.trans B).mdifferentiable (by simp) _)).hasMFDerivAt
    have h₁ : ∀ w : E, Λ (w, 0) = S w := fun w ↦ by
      have h := (hmd.comp p ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const z p))).mfderiv
      rw [show (fun q ↦ (A.trans B q).1) ∘ (fun y : M ↦ (id y, z)) =
        fun y ↦ X (y, halfLineMk t) from
        funext fun y ↦ congrFun hfst (y, z)] at h
      exact (DFunLike.congr_fun h w).symm
    have h₂ : ∀ w : EuclideanSpace ℝ (Fin 1), Λ (0, w) = 0 := fun w ↦ by
      have h := (hmd.comp z ((hasMFDerivAt_const p z).prodMk (hasMFDerivAt_id z))).mfderiv
      rw [show (fun q ↦ (A.trans B q).1) ∘ Prod.mk p = fun _ ↦ p
        from funext fun y ↦ (congrFun hfst (p, y)).trans
          (hlines p hp _ (Icc_subset_Icc_right hle₁ (hmem (c y)))).1, mfderiv_const] at h
      exact (DFunLike.congr_fun h w).symm
    have hv : Λ v = S v.1 := by
      conv_lhs => rw [show v = (v.1, 0) + (0, v.2) from by simp]
      rw [map_add, h₁, h₂, add_zero]
    have hΛ : Λ v = (show E × EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) (A.trans B) (p, z) v).1 := by
      have h := (mfderiv_comp (p, z) mdifferentiableAt_fst
        ((A.trans B).mdifferentiable (by simp) (p, z)))
      rw [mfderiv_fst] at h
      exact DFunLike.congr_fun h v
    rw [← hΛ, hv]
    exact (((S - ContinuousLinearMap.id ℝ E).le_opNorm v.1).trans
      (mul_le_mul_of_nonneg_right (hlines p hp t ht).2.le (norm_nonneg _)) :)

end Canon

end
