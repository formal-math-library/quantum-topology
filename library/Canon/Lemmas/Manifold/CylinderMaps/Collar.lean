import Canon.Lemmas.Manifold.CylinderMaps
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.Manifold.IntervalOverPoint
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Collar maps of a cylinder

The maps `(y, t) ↦ (y, a + c t)` from `M × [0, ∞)` to the cylinder `M × [0, 1]` over a manifold
`M` without boundary: smoothness, the derivative, and the open embedding given by the collars
of the two ends.
-/

open Set Topology Manifold Fact.Manifold IntervalOverPoint
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {a c : ℝ}

/-! ### The second component -/

/-- The second component `t ↦ a + c t` of the collar map, clamped to `[0, 1]`. -/
private def collarSnd (a c : ℝ) (t : EuclideanHalfSpace 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (a + c * halfLineCoord t)

omit [TopologicalSpace M] in
/-- The collar map is the product of the identity of `M` and of its second component. -/
private theorem collar_eq_prodMap :
    (collar a c : M × EuclideanHalfSpace 1 → M × Icc (0 : ℝ) 1) = Prod.map id (collarSnd a c) :=
  rfl

/-- A condition on the second coordinate that holds near a point of `M × [0, ∞)` holds near its
second coordinate. -/
private theorem eventually_snd {p : M × EuclideanHalfSpace 1}
    (hp : ∀ᶠ q in 𝓝 p, a + c * q.2.1 0 ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝 p.2, a + c * halfLineCoord t ∈ Icc (0 : ℝ) 1 := by
  have h : ContinuousAt (fun t : EuclideanHalfSpace 1 => (p.1, t)) p.2 := by fun_prop
  exact h.eventually hp

/-- At a point near which `a + c t` stays in `[0, 1]`, the second component of the collar map is
smooth. -/
private theorem contMDiffAt_collarSnd {t₀ : EuclideanHalfSpace 1}
    (h : ∀ᶠ t in 𝓝 t₀, a + c * halfLineCoord t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ (collarSnd a c) t₀ := by
  have hφ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun t : EuclideanHalfSpace 1 => a + c * halfLineCoord t) := by
    have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ halfLineCoord := contMDiff_halfLineCoord
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => a + c * s) := by fun_prop
    exact h2.contMDiff.comp h1
  have hproj : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1)
      (a + c * halfLineCoord t₀) :=
    contMDiffOn_projIcc _ h.self_of_nhds
  have hcomp := hproj.comp (t := Icc (0 : ℝ) 1)
    (s := {t | a + c * halfLineCoord t ∈ Icc (0 : ℝ) 1}) t₀ hφ.contMDiffAt.contMDiffWithinAt
    (fun t ht => ht)
  exact hcomp.contMDiffAt h

/-- A real function that gives the collar coordinate on the half line and is affine to the left
of `0`, so that it is differentiable at `0` too. -/
private def collarFun (a c : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then (projIcc (0 : ℝ) 1 zero_le_one (a + c * t) : ℝ) else a + c * t

/-- The second component of the collar map is the real function `collarFun a c` of the coordinate of
the half line. -/
private theorem coe_collarSnd (t : EuclideanHalfSpace 1) :
    (collarSnd a c t : ℝ) = collarFun a c (halfLineCoord t) := by
  rw [collarFun, if_pos (halfLineCoord_nonneg t)]
  rfl

/-- At the coordinate of a point near which `a + c t` stays in `[0, 1]`, the real function
`collarFun a c` has derivative `c`. -/
private theorem hasDerivAt_collarFun {t₀ : EuclideanHalfSpace 1}
    (h : ∀ᶠ t in 𝓝 t₀, a + c * halfLineCoord t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (collarFun a c) c (halfLineCoord t₀) := by
  have h1 : HasDerivAt (fun s : ℝ => a + c * s) c (halfLineCoord t₀) := by
    simpa using HasDerivAt.const_add a (HasDerivAt.const_mul c (hasDerivAt_id (halfLineCoord t₀)))
  refine h1.congr_of_eventuallyEq ?_
  have hmk : ContinuousAt halfLineMk (halfLineCoord t₀) := continuous_halfLineMk.continuousAt
  rw [ContinuousAt, halfLineMk_coord] at hmk
  filter_upwards [hmk.eventually h] with s hs
  rw [collarFun]
  split_ifs with h0
  · rw [halfLineCoord_mk_of_nonneg h0] at hs
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  · rfl

/-- At a point near which `a + c t` stays in `[0, 1]`, the derivative of the second component of the
collar map is multiplication by `c`, up to the sign of the preferred chart of the interval. -/
private theorem mfderiv_collarSnd {t₀ : EuclideanHalfSpace 1}
    (h : ∀ᶠ t in 𝓝 t₀, a + c * halfLineCoord t ∈ Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (collarSnd a c) t₀ =
      (c * chartSign (collarSnd a c t₀)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  by_cases hlt : (collarSnd a c t₀ : ℝ) < 1
  · rw [chartSign, if_pos hlt, mul_one]
    exact (hasMFDerivAt_halfLine_icc_of_lt coe_collarSnd (hasDerivAt_collarFun h) hlt).mfderiv
  · rw [chartSign, if_neg hlt, mul_neg_one]
    exact (hasMFDerivAt_halfLine_icc_of_le coe_collarSnd (hasDerivAt_collarFun h)
      (not_lt.1 hlt)).mfderiv

/-! ### Smoothness and the derivative -/

omit [IsManifold (𝓡 n) ∞ M] in
/-- The collar map is smooth at a point near which `a + c t` stays in `[0, 1]`. -/
theorem contMDiffAt_collar {p : M × EuclideanHalfSpace 1}
    (hp : ∀ᶠ q in 𝓝 p, a + c * q.2.1 0 ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (collar a c) p := by
  rw [collar_eq_prodMap]
  exact ContMDiffAt.prodMap' contMDiffAt_id (contMDiffAt_collarSnd (eventually_snd hp))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The derivative of the collar map: the identity along `M`, and multiplication by `c` along
the half line, up to the sign of the preferred chart of the interval. -/
theorem mfderiv_collar {p : M × EuclideanHalfSpace 1}
    (hp : ∀ᶠ q in 𝓝 p, a + c * q.2.1 0 ∈ Icc (0 : ℝ) 1)
    (v : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (collar a c) p v =
      (v.1, (c * chartSign (collar a c p).2) • v.2) := by
  have h2 := eventually_snd hp
  have hd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (collarSnd a c) p.2 :=
    (contMDiffAt_collarSnd h2).mdifferentiableAt (by simp)
  rw [collar_eq_prodMap, mfderiv_prodMap mdifferentiableAt_id hd, mfderiv_id,
    mfderiv_collarSnd h2]
  rfl

/-! ### The collars of the two ends -/

/-- The collar map is continuous. -/
private theorem continuous_collar (a c : ℝ) : Continuous (collar (M := M) a c) := by
  unfold collar
  exact continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.add
    (continuous_const.mul (continuous_halfLineCoord.comp continuous_snd))))

/-- The affine map `(y, s) ↦ (y, b + d s)` from the cylinder to `M × [0, ∞)`, clamped at `0`. -/
private def collarInv (b d : ℝ) (x : M × Icc (0 : ℝ) 1) : M × EuclideanHalfSpace 1 :=
  (x.1, halfLineMk (b + d * x.2))

/-- The clamped affine map `collarInv b d` from the cylinder to `M × [0, ∞)` is continuous. -/
private theorem continuous_collarInv (b d : ℝ) : Continuous (collarInv (M := M) b d) := by
  unfold collarInv
  exact continuous_fst.prodMk (continuous_halfLineMk.comp (continuous_const.add
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))

omit [TopologicalSpace M] in
/-- The height of the image of a point under the collar map, where `a + c t` lies in
`[0, 1]`. -/
private theorem coe_collar_snd {p : M × EuclideanHalfSpace 1}
    (h : a + c * halfLineCoord p.2 ∈ Icc (0 : ℝ) 1) :
    ((collar a c p).2 : ℝ) = a + c * halfLineCoord p.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

/-- A collar map restricted to the collar of width `ε` is an open embedding, when it has an
affine inverse `s ↦ b + d s` there. -/
private theorem isOpenEmbedding_domRestrict_collar {b d ε : ℝ}
    (hmem : ∀ t, 0 ≤ t → t < ε → a + c * t ∈ Icc (0 : ℝ) 1)
    (hinv : ∀ t, b + d * (a + c * t) = t) (hinv' : ∀ s, a + c * (b + d * s) = s)
    (hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ b + d * s) :
    IsOpenEmbedding
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar a c)) := by
  have hval : ∀ p : {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε},
      ((collar a c p.1).2 : ℝ) = a + c * halfLineCoord p.1.2 := fun p =>
    coe_collar_snd (hmem _ (halfLineCoord_nonneg p.1.2) p.2)
  have hcont : Continuous
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar a c)) :=
    (continuous_collar a c).comp continuous_subtype_val
  refine ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp hcont (continuous_collarInv b d) ?_
    have hcomp : collarInv b d ∘ Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε}
        (collar a c) = Subtype.val := by
      funext p
      refine Prod.ext rfl ?_
      show halfLineMk (b + d * ((collar a c p.1).2 : ℝ)) = p.1.2
      rw [hval p, hinv, halfLineMk_coord]
    rw [hcomp]
    exact IsEmbedding.subtypeVal
  · have hrange : range (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε}
        (collar a c)) = {x : M × Icc (0 : ℝ) 1 | b + d * (x.2 : ℝ) < ε} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        show b + d * ((collar a c p.1).2 : ℝ) < ε
        rw [hval p, hinv]
        exact p.2
      · intro hx
        have hx' : b + d * (x.2 : ℝ) < ε := hx
        have hc : halfLineCoord (halfLineMk (b + d * (x.2 : ℝ))) = b + d * (x.2 : ℝ) :=
          halfLineCoord_mk_of_nonneg (hnn _ x.2.2)
        have hmem' : a + c * halfLineCoord (halfLineMk (b + d * (x.2 : ℝ))) ∈ Icc (0 : ℝ) 1 := by
          rw [hc, hinv']
          exact x.2.2
        refine ⟨⟨(x.1, halfLineMk (b + d * (x.2 : ℝ))), ?_⟩, ?_⟩
        · show halfLineCoord (halfLineMk (b + d * (x.2 : ℝ))) < ε
          rw [hc]
          exact hx'
        · refine Prod.ext rfl (Subtype.ext ?_)
          show ((collar a c (x.1, halfLineMk (b + d * (x.2 : ℝ)))).2 : ℝ) = x.2
          rw [coe_collar_snd hmem']
          show a + c * halfLineCoord (halfLineMk (b + d * (x.2 : ℝ))) = x.2
          rw [hc, hinv']
    rw [hrange]
    exact isOpen_lt (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) continuous_const

/-- The two collar maps of the cylinder of length `τ`, from the end `0` upwards and from the
end `1` downwards, restricted to the collars of width `ε ≤ τ / 2`, form an open embedding of the
disjoint union of the two collars. -/
theorem isOpenEmbedding_sumElim_collar {τ ε : ℝ} (hε : 0 < ε) (hτ : 2 * ε ≤ τ) :
    IsOpenEmbedding (Sum.elim
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar 0 (1 / τ)))
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar 1 (-(1 / τ))))) := by
  have hτ0 : 0 < τ := by linarith
  have hm0 : ∀ t, 0 ≤ t → t < ε → 0 + 1 / τ * t ∈ Icc (0 : ℝ) 1 := by
    intro t h0 ht
    constructor
    · positivity
    · rw [zero_add, one_div, inv_mul_le_iff₀ hτ0]
      linarith
  have hm1 : ∀ t, 0 ≤ t → t < ε → 1 + -(1 / τ) * t ∈ Icc (0 : ℝ) 1 := by
    intro t h0 ht
    have h := hm0 t h0 ht
    constructor <;> linarith [h.1, h.2]
  have h0 : IsOpenEmbedding
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar 0 (1 / τ))) :=
    isOpenEmbedding_domRestrict_collar (b := 0) (d := τ) hm0
      (fun t => by field_simp; ring) (fun s => by field_simp; ring)
      (fun s hs => by nlinarith [hs.1])
  have h1 : IsOpenEmbedding
      (Set.domRestrict {p : M × EuclideanHalfSpace 1 | p.2.1 0 < ε} (collar 1 (-(1 / τ)))) :=
    isOpenEmbedding_domRestrict_collar (b := τ) (d := -τ) hm1
      (fun t => by field_simp; ring) (fun s => by field_simp; ring)
      (fun s hs => by nlinarith [hs.2])
  refine h0.sumElim h1 (Function.Injective.sumElim h0.injective h1.injective ?_)
  intro p q hpq
  have hp : halfLineCoord p.1.2 < ε := p.2
  have hq : halfLineCoord q.1.2 < ε := q.2
  have e := congrArg (fun x : M × Icc (0 : ℝ) 1 => (x.2 : ℝ)) hpq
  simp only [Set.domRestrict_apply] at e
  rw [coe_collar_snd (hm0 _ (halfLineCoord_nonneg _) hp),
    coe_collar_snd (hm1 _ (halfLineCoord_nonneg _) hq)] at e
  have e' : halfLineCoord p.1.2 + halfLineCoord q.1.2 = τ := by
    field_simp at e
    linarith
  linarith

end Manifold.Cylinder
