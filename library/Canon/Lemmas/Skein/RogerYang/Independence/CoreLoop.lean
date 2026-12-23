/-
The cores of crossingless systems of loops, and flat systems over the same cores.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.RogerYang.Simple

/-!
# The cores of crossingless loops

The cores of the loops of a crossingless link project to disjoint immersed simple closed curves
of the punctured surface.  Without arcs the link is isotopic to the link of the bands of heights
`[-1, 1]` over these curves: along the vertical segments of the bands the heights are strictly
monotone in one direction for each loop, so they may be interpolated linearly.

## Main definitions

* `Skein.RogerYang.coreSet k`: the projection of the core of the band `k`.

## Main results

* `Skein.RogerYang.Link.IsCrossingless.core_eq_imp`, `mfderiv_core_ne_zero`: disjoint immersed
  simple closed curves.
* `Skein.RogerYang.Link.IsCrossingless.exists_flat`: the flat link over the same curves.
* `Skein.RogerYang.exists_isCrossingless_of_curves`: flat loops over given curves.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- The projection to the surface of the core of a band. -/
def coreSet (k : ℝ × ℝ → Sbar × ℝ) : Set Sbar :=
  range fun s => (k (s, 0)).1

/-- The differential of a map of the plane whose first coordinate is an immersed curve of the
first variable is injective where the second coordinate moves with the second variable. -/
theorem injective_mfderiv_prodMk_curve {γ : ℝ → Sbar} {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ p.1) (hH : DifferentiableAt ℝ H p)
    (hγ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 ≠ 0) (hH0 : fderiv ℝ H p (0, 1) ≠ 0) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, H q)) p) := by
  have hfst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) p :=
    (contMDiff_iff_contDiff.2 contDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, H q)) p = _ :=
    mfderiv_prodMk (hγ.comp p hfst) hH.mdifferentiableAt
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ q.1) p =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have := mfderiv_comp p hγ hfst
    rw [mfderiv_eq_fderiv, fderiv_fst] at this
    exact this
  rw [key, mfderiv_eq_fderiv, e1]
  set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ p.1 with hA
  change Function.Injective ((A.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (fderiv ℝ H p))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : A v.1 = 0 := congrArg Prod.fst hv
  have h2 : fderiv ℝ H p v = 0 := congrArg Prod.snd hv
  have hv1 : v.1 = 0 := by
    by_contra hne
    refine hγ0 (ContinuousLinearMap.ext_ring ?_)
    have h3 : A v.1 = v.1 • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h3] at h1
    exact (smul_eq_zero.1 h1).resolve_left hne
  have hv2 : v.2 • fderiv ℝ H p (0, 1) = 0 := by
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rwa [show (0, v.2) = v from Prod.ext hv1.symm rfl]
  exact Prod.ext hv1 ((smul_eq_zero.1 hv2).resolve_right hH0)

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {L : Link V} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- The core of a loop of a crossingless link is a smooth curve of the surface. -/
theorem Link.IsCrossingless.contMDiff_core (hL : L.IsCrossingless c a) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s => (c i (s, 0)).1 :=
  contMDiff_fst.comp
    ((hL.1.1.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)))

/-- The core of a loop has period `1`. -/
theorem Link.IsCrossingless.periodic_core (hL : L.IsCrossingless c a) (i : Fin n) :
    Function.Periodic (fun s => (c i (s, 0)).1) 1 :=
  fun s => congrArg Prod.fst (hL.1.1.2.1 i s 0)

/-- The cores of the loops avoid the punctures. -/
theorem Link.IsCrossingless.core_notMem (hL : L.IsCrossingless c a) (i : Fin n) (s : ℝ) :
    (c i (s, 0)).1 ∉ V :=
  hL.1.2.1 _ ⟨i, s, 0, by simp, rfl⟩

/-- The projected cores are simple and pairwise disjoint. -/
theorem Link.IsCrossingless.core_eq_imp (hL : L.IsCrossingless c a) {i j : Fin n} {s t : ℝ}
    (h : (c i (s, 0)).1 = (c j (t, 0)).1) : i = j ∧ ∃ k : ℤ, t = s + k := by
  have hx : ∀ (i : Fin n) (s : ℝ), c i (s, 0) ∈ (⋃ i, range fun s => c i (s, 0)) ∪
      ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
    fun i s => Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨he, -, hk⟩ := hL.1.1.2.2.2.1 i j s 0 t 0 (by simp) (by simp)
    (hL.2.2.2.2 _ (hx i s) _ (hx j t) h (hL.core_notMem i s))
  exact ⟨he, hk⟩

/-- The differential of the projection of a band at a point of its strip factors through the
core. -/
theorem Link.IsCrossingless.mfderiv_fst_apply (hL : L.IsCrossingless c a) (i : Fin n) {s t : ℝ}
    (ht : |t| ≤ 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (c i p).1) (s, t) (1, 0) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (c i (s, 0)).1) s 1 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (c i p).1) (s, t) (0, 1) = 0 := by
  set f : ℝ × ℝ → Sbar := fun p => (c i p).1 with hf
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (s, t) :=
    (contMDiff_fst.comp (hL.1.1.1 i)).mdifferentiableAt (by simp)
  constructor
  · have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => ((u, t) : ℝ × ℝ)) s :=
      (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
    have hcomp := mfderiv_comp_apply (f := fun u : ℝ => ((u, t) : ℝ × ℝ)) (g := f) s hfd hg 1
    rw [show f ∘ (fun u : ℝ => ((u, t) : ℝ × ℝ)) = fun u => (c i (u, 0)).1 from
      funext fun u => hL.2.2.1 i u t ht, mfderiv_eq_fderiv] at hcomp
    have he : fderiv ℝ (fun u : ℝ => ((u, t) : ℝ × ℝ)) s 1 = (1, 0) := by
      rw [(hasFDerivAt_prodMk_left (𝕜 := ℝ) s t).fderiv]
      rfl
    erw [he] at hcomp
    exact hcomp.symm
  · have hg : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => ((s, u) : ℝ × ℝ))
        (Icc (-1) 1) t (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      (hasFDerivAt_prodMk_right s t).hasFDerivWithinAt.hasMFDerivWithinAt
    have h1 := hfd.hasMFDerivAt.comp_hasMFDerivWithinAt t hg
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ fun u : ℝ => ((s, u) : ℝ × ℝ))
        (Icc (-1) 1) t 0 :=
      ((hasMFDerivAt_const (c := (c i (s, 0)).1) (x := t)).hasMFDerivWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu =>
          hL.2.2.1 i s u (abs_le.2 hu)) (hL.2.2.1 i s t ht)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t (abs_le.1 ht)).uniqueMDiffWithinAt
    exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => D 1) (hu.eq h1 h2)

/-- The differential of a band in its strip has the differentials of its two coordinates. -/
theorem Link.IsCrossingless.mfderiv_band_apply (hL : L.IsCrossingless c a) (i : Fin n)
    (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) p v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (c i p).1) p v,
        fderiv ℝ (fun p => (c i p).2) p v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (c i p).1) p :=
    (contMDiff_fst.comp (hL.1.1.1 i)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (c i p).2) p :=
    (contMDiff_snd.comp (hL.1.1.1 i)).mdifferentiableAt (by simp)
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) p = _ := mfderiv_prodMk h1 h2
  rw [key, mfderiv_eq_fderiv]
  rfl

/-- Along the vertical segments of a band the height has nonzero derivative. -/
theorem Link.IsCrossingless.fderiv_height_ne_zero (hL : L.IsCrossingless c a) (i : Fin n)
    {s t : ℝ} (ht : |t| ≤ 1) : fderiv ℝ (fun p => (c i p).2) (s, t) (0, 1) ≠ 0 := by
  intro h0
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) (s, t) (0, 1) = 0 := by
    rw [hL.mfderiv_band_apply i, (hL.mfderiv_fst_apply i ht).2, h0]
    rfl
  exact one_ne_zero (congrArg Prod.snd (hL.1.1.2.2.1 i s t ht (h1.trans (map_zero _).symm)))

/-- The cores of the loops are immersed curves. -/
theorem Link.IsCrossingless.mfderiv_core_ne_zero (hL : L.IsCrossingless c a) (i : Fin n) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (c i (s, 0)).1) s ≠ 0 := by
  intro h0
  have h : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨e1, e2⟩ := hL.mfderiv_fst_apply i (s := s) h
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (c i p).1) (s, 0) with hD
  set φ : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fun p => (c i p).2) (s, 0) with hφ
  have e1' : D (1, 0) = 0 := e1.trans (by rw [h0]; rfl)
  have e2' : D (0, 1) = 0 := e2
  have hdec : ∀ v : ℝ × ℝ, v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := fun v => by
    simp
  -- the vertical part of the differential has a kernel
  set v : ℝ × ℝ := (φ (0, 1), -φ (1, 0)) with hv
  have hv1 : D v = 0 := by
    rw [hdec v, map_add, map_smul, map_smul, e1', e2', smul_zero, smul_zero, add_zero]
  have hv2 : φ v = 0 := by
    rw [hdec v, map_add, map_smul, map_smul, hv, smul_eq_mul, smul_eq_mul]
    ring
  have hv3 : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) (s, 0) v = 0 := by
    rw [hL.mfderiv_band_apply i]
    exact Prod.ext hv1 hv2
  exact hL.fderiv_height_ne_zero i h
    (congrArg Prod.fst (hL.1.1.2.2.1 i s 0 h (hv3.trans (map_zero _).symm)))

/-- The cores of the loops are pairwise disjoint. -/
theorem Link.IsCrossingless.pairwise_disjoint_coreSet (hL : L.IsCrossingless c a) :
    Pairwise (Function.onFun Disjoint fun i => coreSet (c i)) := fun _ _ hij =>
  Set.disjoint_left.2 fun _ ⟨_, hs⟩ ⟨_, ht⟩ => hij (hL.core_eq_imp (hs.trans ht.symm)).1

/-- **Flattening.**  A crossingless link without arcs is isotopic to the link of the bands of
heights `[-1, 1]` over its cores. -/
theorem Link.IsCrossingless.exists_flat {a : Fin 0 → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c a) :
    ∃ L₀ : Link V, LinkClass.mk L = LinkClass.mk L₀ ∧
      L₀.1 = (⋃ i, coreSet (c i)) ×ˢ Icc (-1 : ℝ) 1 := by
  set γ : Fin n → ℝ → Sbar := fun i s => (c i (s, 0)).1 with hγ
  set h : Fin n → ℝ × ℝ → ℝ := fun i p => (c i p).2 with hh
  have hhs : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hL.1.1.1 i))
  -- one sign of the vertical derivative for each band
  have hsign : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s t, |t| ≤ 1 → 0 < ε * fderiv ℝ (h i) (s, t) (0, 1) := by
    intro i
    set f : ℝ × ℝ → ℝ := fun p => fderiv ℝ (h i) p (0, 1) with hf
    have hfc : Continuous f := ((hhs i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hK : IsPreconnected ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
      isPreconnected_univ.prod isPreconnected_Icc
    by_cases hpos : 0 < f (0, 0)
    · refine ⟨1, Or.inl rfl, fun s t ht => ?_⟩
      rw [one_mul]
      by_contra hle
      obtain ⟨q, hq, hq0⟩ := hK.intermediate_value (a := (s, t)) (b := (0, 0))
        ⟨mem_univ _, abs_le.1 ht⟩ ⟨mem_univ _, by norm_num⟩ hfc.continuousOn
        ⟨not_lt.1 hle, hpos.le⟩
      exact hL.fderiv_height_ne_zero i (abs_le.2 hq.2) hq0
    · refine ⟨-1, Or.inr rfl, fun s t ht => ?_⟩
      rw [neg_one_mul, neg_pos]
      by_contra hle
      obtain ⟨q, hq, hq0⟩ := hK.intermediate_value (a := (0, 0)) (b := (s, t))
        ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, abs_le.1 ht⟩ hfc.continuousOn
        ⟨not_lt.1 hpos, not_lt.1 hle⟩
      exact hL.fderiv_height_ne_zero i (abs_le.2 hq.2) hq0
  choose ε hε1 hεpos using hsign
  -- the interpolation of the heights
  set H : ℝ → Fin n → ℝ × ℝ → ℝ := fun u i p => (1 - u) * h i p + u * ε i * p.2 with hH
  have hHd : ∀ u i p, HasFDerivAt (H u i)
      ((1 - u) • fderiv ℝ (h i) p + (u * ε i) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun u i p =>
    (((hhs i).differentiable (by simp) p).hasFDerivAt.const_mul (1 - u)).add
      (hasFDerivAt_snd.const_mul (u * ε i))
  have hεε : ∀ i, ε i * ε i = 1 := fun i => by rcases hε1 i with e | e <;> rw [e] <;> norm_num
  have hHpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 →
      0 < ε i * fderiv ℝ (H u i) (s, t) (0, 1) := by
    intro u hu i s t ht
    rw [(hHd u i (s, t)).fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    rw [mul_add, ← mul_assoc, mul_comm (ε i) (1 - u), mul_assoc, mul_left_comm (ε i) u, hεε,
      mul_one]
    rcases hu.2.lt_or_eq with hu1 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) (hεpos i s t ht)) hu.1
    · simp
  have hHper : ∀ u i (k : ℤ) s t, H u i (s + k, t) = H u i (s, t) := by
    intro u i k s t
    have hp : Function.Periodic (fun s => c i (s, t)) 1 := fun s => hL.1.1.2.1 i s t
    have h1 := hp.int_mul k s
    simp only [mul_one] at h1
    simp only [hH, hh, h1]
  set F : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ := fun u i p => (γ i p.1, H u i p) with hF
  have hFs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => F q.1 i q.2 := by
    intro i
    refine ((hL.contMDiff_core i).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.comp contDiff_snd))).prodMk
      (contMDiff_iff_contDiff.2 ?_)
    show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (1 - q.1) * h i q.2 + q.1 * ε i * q.2.2
    exact ((contDiff_const.sub contDiff_fst).mul ((hhs i).comp contDiff_snd)).add
      ((contDiff_fst.mul contDiff_const).mul (contDiff_snd.comp contDiff_snd))
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F u) := by
    intro u hu
    refine ⟨fun i => (hFs i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)),
      fun i s t => Prod.ext (hL.periodic_core i s) ?_, fun i s t ht => ?_, ?_,
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    · simpa using hHper u i 1 s t
    · refine injective_mfderiv_prodMk_curve ((hL.contMDiff_core i).mdifferentiableAt (by simp))
        (hHd u i _).differentiableAt (hL.mfderiv_core_ne_zero i s) fun h0 => ?_
      have := hHpos u hu i s t ht
      rw [h0, mul_zero] at this
      exact this.false
    · intro i j s t s' t' ht ht' e
      have e1 : (c i (s, 0)).1 = (c j (s', 0)).1 := (Prod.ext_iff.1 e).1
      obtain ⟨rfl, k, rfl⟩ := hL.core_eq_imp e1
      refine ⟨rfl, ?_, k, rfl⟩
      have e2 : H u i (s, t) = H u i (s, t') := (congrArg Prod.snd e).trans (hHper u i k s t')
      have hd : ∀ y, HasDerivAt (fun y => ε i * H u i (s, y))
          (ε i * fderiv ℝ (H u i) (s, y) (0, 1)) y := fun y => by
        have hp : HasDerivAt (fun y : ℝ => ((s, y) : ℝ × ℝ)) (0, 1) y :=
          (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
        have h1 := (hHd u i (s, y)).differentiableAt.hasFDerivAt.comp_hasDerivAt y hp
        exact h1.const_mul (ε i)
      have hmono : StrictMonoOn (fun y => ε i * H u i (s, y)) (Icc (-1 : ℝ) 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => by
            rw [(hd y).deriv]
            have hy' : y ∈ Icc (-1 : ℝ) 1 := interior_subset hy
            exact hHpos u hu i s y (abs_le.2 hy')
      exact hmono.injOn (abs_le.1 ht) (abs_le.1 ht') (congrArg (ε i * ·) e2)
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsLinkParam V (F u) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := fun u hu => by
    refine ⟨hfam u hu, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, ?_⟩
    · rintro _ ⟨i, s, t, -, rfl⟩
      exact hL.core_notMem i s
    · rw [arcBandSet_fin_zero]
      exact disjoint_empty _
  refine ⟨⟨bandSystemSet (F 1) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ),
    n, 0, F 1, Fin.elim0, hlink 1 ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, ?_⟩
  · refine Quot.sound ⟨n, 0, F, fun _ => Fin.elim0, ⟨hFs, fun j => j.elim0⟩, hlink, ?_, rfl⟩
    rw [hL.2.1, bandSystemSet_fin_zero_right, bandSystemSet_fin_zero_right]
    have h0 : ∀ i s t, |t| ≤ 1 → F 0 i (s, t) = c i (s, t) := fun i s t ht =>
      Prod.ext (hL.2.2.1 i s t ht).symm (by simp [hF, hH, hh])
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, h0 i s t ht⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (h0 i s t ht).symm⟩
  · show bandSystemSet (F 1) _ = _
    rw [bandSystemSet_fin_zero_right]
    have h1 : ∀ i s t, F 1 i (s, t) = (γ i s, ε i * t) := fun i s t => by simp [hF, hH]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨i, s, t, ht, e⟩
      rw [h1] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      refine ⟨mem_iUnion.2 ⟨i, s, rfl⟩, abs_le.1 ?_⟩
      rcases hε1 i with e | e <;> simpa [e] using ht
    · rintro ⟨hx, hy⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      refine ⟨i, s, ε i * y, ?_, ?_⟩
      · rcases hε1 i with e | e <;> simpa [e] using abs_le.2 hy
      · rw [h1, ← mul_assoc, hεε, one_mul]


/-- **Flat loops over given curves.**  Disjoint immersed simple closed curves off the punctures
are the cores of a crossingless link without arcs. -/
theorem exists_isCrossingless_of_curves {m : ℕ} {γ : Fin m → ℝ → Sbar}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) t ≠ 0)
    (hγi : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ z : ℤ, t' = t + z)
    (hγV : ∀ i t, γ i t ∉ V) :
    ∃ (L : Link V) (k : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless k Fin.elim0 ∧
      ∀ i s, (k i (s, 0)).1 = γ i s := by
  set k : Fin m → ℝ × ℝ → Sbar × ℝ := fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1 with hk
  have hP : IsLinkParam V k (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := by
    refine ⟨isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
      (fun _ => one_pos) hγ hγp hγd (fun i t t' e => (hγi i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => (hij (hγi i j t t' e).1).elim)
      fun _ _ => BoundarylessManifold.isInteriorPoint, ?_, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    · rintro _ ⟨i, s, t, -, rfl⟩
      exact hγV i s
    · rw [arcBandSet_fin_zero]
      exact disjoint_empty _
  refine ⟨⟨_, m, 0, _, _, hP, rfl⟩, k, ⟨hP, rfl, fun i s t _ => rfl, fun j => j.elim0, ?_⟩,
    fun i s => rfl⟩
  rintro x (hx | hx) y (hy | hy) hxy -
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    exact Prod.ext hxy (by simp [hk])
  all_goals simp at *

end Skein.RogerYang
