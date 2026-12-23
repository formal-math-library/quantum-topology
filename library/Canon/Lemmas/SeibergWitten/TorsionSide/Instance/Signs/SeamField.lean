/-
Outward fields of a gluing along tori.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CapField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardShift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The field of a gluing

Outward fields of two pieces run against each other on the seams of a gluing.  Passed from one
to the other by cut-off functions, with a field turning the tori where both are cut, they give an
outward field of the glued manifold.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.endCutoff`: the cut-off of some ends.
* `SeibergWitten.TorsionSide.TorusGluing.symm`: the gluing read from the second factor.
* `SeibergWitten.TorsionSide.TorusGluing.seamField`: the field.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.seamField_incl₁`,
  `SeibergWitten.TorsionSide.TorusGluing.seamField_incl₂`: away from the seams it is the field of
  the factor.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The smooth step is symmetric about its middle. -/
theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - x)), ← add_div,
    add_comm (expNegInvGlue (1 - x)), div_self h]

/-- The bump of the turning field on a seam. -/
def seamBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The field turning the first circle of a thickened torus, cut off away from the middle. -/
def seamDirection (p : Torus × ℝ) : TangentSpace endModel p :=
  seamBump p.2 • ((((circleDirection p.1.1 : EuclideanSpace ℝ (Fin 1)), 0), 0) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)

/-- The turning field is smooth. -/
theorem contMDiff_seamDirection :
    ContMDiff endModel endModel.tangent ∞
      fun p => (⟨p, seamDirection p⟩ : TangentBundle endModel (Torus × ℝ)) :=
  ContMDiff.smul_section (seamBump.contDiff.contMDiff.comp contMDiff_snd)
    (contMDiff_equivTangentBundleProd_symm.comp
      ((((contMDiff_equivTangentBundleProd_symm.comp
        ((contMDiff_circleDirection.comp contMDiff_fst).prodMk
          ((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_snd)))).comp
            contMDiff_fst).prodMk
        ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_snd)))

/-- The turning field vanishes far from the middle. -/
theorem seamDirection_eq_zero {p : Torus × ℝ} (h : 1 ≤ |p.2|) : seamDirection p = 0 := by
  rw [seamDirection, seamBump.zero_of_le_dist (by simpa [seamBump] using h)]
  exact zero_smul ℝ _

namespace TorusManifold

variable (E : TorusManifold) {n : ℕ} (slot : Fin n ↪ Fin E.numEnds)

/-- The cut-off of some ends: one off them, falling to zero about their height zero. -/
def endCutoff (y : E.carrier) : ℝ :=
  1 - ∑ k, extend (E.torusEnd (slot k)) (fun p => Real.smoothTransition (p.2 + 1 / 2)) 0 y

/-- The cut-off on the ends which are cut. -/
theorem endCutoff_torusEnd (k : Fin n) (p : Torus × ℝ) :
    E.endCutoff slot (E.torusEnd (slot k) p) = Real.smoothTransition (1 / 2 - p.2) := by
  rw [endCutoff, Finset.sum_eq_single k,
    (E.isOpenEmbedding_torusEnd _).injective.extend_apply, ← smoothTransition_one_sub]
  · ring_nf
  · intro j _ hj
    rw [extend_apply']
    · rfl
    · exact fun h => disjoint_left.1 (E.disjoint_torusEnd fun e => hj (slot.injective e))
        h (mem_range_self p)
  · exact fun h => absurd (Finset.mem_univ k) h

/-- Below height `-1` on the ends which are cut, and off them, the cut-off is one. -/
theorem endCutoff_eq_one {y : E.carrier}
    (hy : ∀ k, y ∉ E.torusEnd (slot k) '' {p | -1 < p.2}) : E.endCutoff slot y = 1 := by
  rw [endCutoff, Finset.sum_eq_zero, sub_zero]
  intro k _
  by_cases h : y ∈ range (E.torusEnd (slot k))
  · obtain ⟨p, rfl⟩ := h
    rw [(E.isOpenEmbedding_torusEnd _).injective.extend_apply]
    refine Real.smoothTransition.zero_of_nonpos ?_
    by_contra h'
    exact hy k ⟨p, show -1 < p.2 by linarith, rfl⟩
  · exact extend_apply' _ _ _ h

/-- The cut-off is smooth. -/
theorem contMDiff_endCutoff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (E.endCutoff slot) := by
  refine contMDiff_const.sub (contMDiff_finsetSum fun k _ => ?_)
  refine contMDiff_extend_zero_of_isClosed_image (E.isLocalDiffeomorph_torusEnd _)
    (E.isOpenEmbedding_torusEnd _).injective
    (Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_snd.add contMDiff_const))
    (E.isClosed_image_torusEnd_Ici _ (-(1 / 2))) fun p hp => ?_
  exact Real.smoothTransition.zero_of_nonpos (by
    simp only [mem_ofPred_eq, not_le] at hp
    linarith)

end TorusManifold

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- A seam read in the first factor is the seam read in the second. -/
theorem image_seam (k : Fin f.numSeams) :
    f.incl₂ '' range (E₂.torusEnd (f.slot₂ k)) = f.incl₁ '' range (E₁.torusEnd (f.slot₁ k)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨q, t⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨((f.seamMap k).symm q, -t), rfl⟩, ?_⟩
    rw [f.incl_seam]
    simp
  · rintro ⟨_, ⟨⟨q, t⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, (f.incl_seam k q t).symm⟩

/-- The gluing read from the second factor. -/
def symm : TorusGluing E₂ E₁ M where
  incl₁ := f.incl₂
  incl₂ := f.incl₁
  isOpenEmbedding_incl₁ := f.isOpenEmbedding_incl₂
  isOpenEmbedding_incl₂ := f.isOpenEmbedding_incl₁
  isLocalDiffeomorph_incl₁ := f.isLocalDiffeomorph_incl₂
  isLocalDiffeomorph_incl₂ := f.isLocalDiffeomorph_incl₁
  preserves_incl₁ := f.preserves_incl₂
  preserves_incl₂ := f.preserves_incl₁
  numSeams := f.numSeams
  slot₁ := f.slot₂
  slot₂ := f.slot₁
  seamMap k := (f.seamMap k).symm
  incl_seam k q t := by simp [f.incl_seam]
  range_union := by rw [union_comm, f.range_union]
  range_inter := by
    rw [inter_comm, f.range_inter]
    exact iUnion_congr fun k => (f.image_seam k).symm
  endEquiv := (Equiv.sumComm _ _).trans f.endEquiv
  incl₁_torusEnd := f.incl₂_torusEnd
  incl₂_torusEnd := f.incl₁_torusEnd

/-- Points of both factors with one image lie on a seam. -/
theorem exists_seam_of_incl_eq {y : E₁.carrier} {z : E₂.carrier} (h : f.incl₁ y = f.incl₂ z) :
    ∃ k p, E₁.torusEnd (f.slot₁ k) p = y ∧
      E₂.torusEnd (f.slot₂ k) (f.seamMap k p.1, -p.2) = z := by
  have hx : f.incl₁ y ∈ range f.incl₁ ∩ range f.incl₂ :=
    ⟨mem_range_self y, h ▸ mem_range_self z⟩
  rw [f.range_inter] at hx
  obtain ⟨k, y', ⟨p, rfl⟩, hy⟩ := mem_iUnion.1 hx
  refine ⟨k, p, f.isOpenEmbedding_incl₁.injective hy, f.isOpenEmbedding_incl₂.injective ?_⟩
  rw [← f.incl_seam, Prod.mk.eta, hy, h]

/-- A seam in the glued manifold. -/
def seamChart (k : Fin f.numSeams) : Torus × ℝ → M.carrier :=
  f.incl₁ ∘ E₁.torusEnd (f.slot₁ k)

/-- A seam is embedded. -/
theorem isLocalDiffeomorph_seamChart (k : Fin f.numSeams) :
    IsLocalDiffeomorph endModel (𝓡 3) ∞ (f.seamChart k) := fun p =>
  IsLocalDiffeomorphAt.comp _ _ (E₁.isLocalDiffeomorph_torusEnd _ p)
    (f.isLocalDiffeomorph_incl₁ _)

/-- A seam is embedded without double points. -/
theorem injective_seamChart (k : Fin f.numSeams) : Injective (f.seamChart k) :=
  f.isOpenEmbedding_incl₁.injective.comp (E₁.isOpenEmbedding_torusEnd _).injective

section Side

variable (Q : E₁.OutwardField)

/-- The field of the first factor, cut off on the seams. -/
def sidePart : M.Field :=
  pushFieldZero f.incl₁ fun y => E₁.endCutoff f.slot₁ y • Q.toFun y

/-- The cut field at the first factor. -/
theorem sidePart_incl₁ (y : E₁.carrier) :
    f.sidePart Q (f.incl₁ y) =
      E₁.endCutoff f.slot₁ y • mfderiv (𝓡 3) (𝓡 3) f.incl₁ y (Q.toFun y) :=
  (pushFieldZero_apply f.isOpenEmbedding_incl₁.injective _ y).trans (map_smul _ _ _)

/-- The cut field of one factor is zero far inside the other. -/
theorem sidePart_incl₂ {z : E₂.carrier}
    (hz : ∀ k, z ∉ E₂.torusEnd (f.slot₂ k) '' {p | -1 < p.2}) :
    f.sidePart Q (f.incl₂ z) = 0 := by
  by_cases h : f.incl₂ z ∈ range f.incl₁
  · obtain ⟨y, hy⟩ := h
    obtain ⟨k, p, rfl, hpz⟩ := f.exists_seam_of_incl_eq hy
    have hp : 1 ≤ p.2 := not_lt.1 fun hlt => hz k ⟨_, show -1 < -p.2 by linarith, hpz⟩
    rw [← hy, sidePart_incl₁, E₁.endCutoff_torusEnd,
      Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · exact pushFieldZero_of_notMem_range _ h

/-- Away from the seams the cut field is the field. -/
theorem sidePart_incl₁_eq {y : E₁.carrier}
    (hy : ∀ k, y ∉ E₁.torusEnd (f.slot₁ k) '' {p | -1 < p.2}) :
    f.sidePart Q (f.incl₁ y) = mfderiv (𝓡 3) (𝓡 3) f.incl₁ y (Q.toFun y) := by
  rw [sidePart_incl₁, E₁.endCutoff_eq_one _ hy, one_smul]

/-- The cut field on a seam, from the height where the field is the field along the end. -/
theorem sidePart_seamChart (k : Fin f.numSeams) {p : Torus × ℝ} (hp : Q.bound ≤ p.2) :
    f.sidePart Q (f.seamChart k p) = Real.smoothTransition (1 / 2 - p.2) •
      mfderiv endModel (𝓡 3) (f.seamChart k) p (endDirection p) := by
  show f.sidePart Q (f.incl₁ (E₁.torusEnd (f.slot₁ k) p)) = _
  rw [sidePart_incl₁, E₁.endCutoff_torusEnd, Q.apply_torusEnd _ p hp, seamChart,
    mfderiv_comp p ((f.isLocalDiffeomorph_incl₁ _).mdifferentiableAt (by simp))
      ((E₁.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))]
  rfl

/-- The part of the first factor where its field is kept has closed image. -/
theorem isClosed_image_sideSupport :
    IsClosed (f.incl₁ '' (⋃ k, E₁.torusEnd (f.slot₁ k) '' {p | 1 / 2 < p.2})ᶜ) := by
  rw [← isOpen_compl_iff]
  have hset : (f.incl₁ '' (⋃ k, E₁.torusEnd (f.slot₁ k) '' {p | 1 / 2 < p.2})ᶜ)ᶜ =
      f.incl₂ '' (⋃ k, E₂.torusEnd (f.slot₂ k) '' {p | -(1 / 2 : ℝ) ≤ p.2})ᶜ := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ range f.incl₁
      · obtain ⟨y, rfl⟩ := h
        obtain ⟨k, ⟨q, t⟩, ht, rfl⟩ : ∃ k, y ∈ E₁.torusEnd (f.slot₁ k) '' {p | 1 / 2 < p.2} := by
          by_contra hy
          exact hx ⟨y, fun hy' => hy (mem_iUnion.1 hy'), rfl⟩
        refine ⟨_, fun hz => ?_, (f.incl_seam k q t).symm⟩
        obtain ⟨l, p', hp', he⟩ := mem_iUnion.1 hz
        obtain rfl : l = k := by
          by_contra hlk
          exact disjoint_left.1 (E₂.disjoint_torusEnd fun e => hlk (f.slot₂.injective e))
            ⟨p', rfl⟩ ⟨_, he.symm⟩
        rw [(E₂.isOpenEmbedding_torusEnd _).injective he] at hp'
        simp only [mem_ofPred_eq] at hp' ht
        linarith
      · obtain ⟨z, rfl⟩ : x ∈ range f.incl₂ :=
          (f.range_union.ge (mem_univ x)).resolve_left h
        refine ⟨z, fun hz => h ?_, rfl⟩
        obtain ⟨k, ⟨q, t⟩, -, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, (f.incl_seam k ((f.seamMap k).symm q) (-t)).trans (by simp)⟩
    · rintro ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
      obtain ⟨k, p, rfl, rfl⟩ := f.exists_seam_of_incl_eq hyz
      have hp : p.2 ≤ 1 / 2 := not_lt.1 fun hlt => hy (mem_iUnion.2 ⟨k, p, hlt, rfl⟩)
      exact hz (mem_iUnion.2 ⟨k, _, show -(1 / 2 : ℝ) ≤ -p.2 by linarith, rfl⟩)
  rw [hset]
  exact f.isOpenEmbedding_incl₂.isOpenMap _ (isClosed_iUnion_of_finite fun k =>
    E₂.isClosed_image_torusEnd_Ici _ (-(1 / 2))).isOpen_compl

/-- The cut field is smooth. -/
theorem contMDiff_sidePart :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, f.sidePart Q x⟩ : TangentBundle (𝓡 3) M.carrier) := by
  refine contMDiff_pushFieldZero_of_isClosed_image f.isLocalDiffeomorph_incl₁
    f.isOpenEmbedding_incl₁.injective
    (ContMDiff.smul_section (E₁.contMDiff_endCutoff _) Q.contMDiff)
    f.isClosed_image_sideSupport fun y hy => ?_
  obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
  rw [E₁.endCutoff_torusEnd, Real.smoothTransition.zero_of_nonpos (by
    simp only [mem_ofPred_eq] at hp
    linarith), zero_smul]

end Side

/-- The field turning the seams. -/
def seamPart : M.Field := fun x =>
  ∑ k, pushFieldZero (f.seamChart k) seamDirection x

/-- The turning field on a seam. -/
theorem seamPart_seamChart (k : Fin f.numSeams) (p : Torus × ℝ) :
    f.seamPart (f.seamChart k p) =
      mfderiv endModel (𝓡 3) (f.seamChart k) p (seamDirection p) := by
  rw [seamPart, Finset.sum_eq_single k, pushFieldZero_apply (f.injective_seamChart k)]
  · intro l _ hl
    refine pushFieldZero_of_notMem_range _ ?_
    rintro ⟨p', hp'⟩
    exact disjoint_left.1 (E₁.disjoint_torusEnd fun e => hl (f.slot₁.injective e))
      ⟨p', rfl⟩ ⟨p, (f.isOpenEmbedding_incl₁.injective hp').symm⟩
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The turning field vanishes off the middles of the seams. -/
theorem seamPart_eq_zero {x : M.carrier} (h : ∀ k p, f.seamChart k p = x → 1 ≤ |p.2|) :
    f.seamPart x = 0 :=
  Finset.sum_eq_zero fun k _ => by
    by_cases hx : x ∈ range (f.seamChart k)
    · obtain ⟨p, rfl⟩ := hx
      rw [pushFieldZero_apply (f.injective_seamChart k), seamDirection_eq_zero (h k p rfl)]
      exact map_zero _
    · exact pushFieldZero_of_notMem_range _ hx

/-- The turning field is smooth. -/
theorem contMDiff_seamPart :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, f.seamPart x⟩ : TangentBundle (𝓡 3) M.carrier) :=
  ContMDiff.sum_section fun k _ =>
    contMDiff_pushFieldZero (f.isLocalDiffeomorph_seamChart k) (f.injective_seamChart k)
      contMDiff_seamDirection (K := (univ : Set Torus) ×ˢ Icc (-1 : ℝ) 1)
      (isCompact_univ.prod isCompact_Icc) fun p hp => seamDirection_eq_zero <| by
        by_contra h
        exact hp ⟨trivial, abs_le.1 (not_le.1 h).le⟩

/-- On a seam the two fields along the ends are opposite. -/
theorem mfderiv_seamChart_symm (k : Fin f.numSeams) (p : Torus × ℝ) :
    mfderiv endModel (𝓡 3) (f.symm.seamChart k) (f.seamMap k p.1, -p.2)
        (endDirection (f.seamMap k p.1, -p.2)) =
      -mfderiv endModel (𝓡 3) (f.seamChart k) p (endDirection p) := by
  obtain ⟨q, t⟩ := p
  have hline : ∀ (a : Torus) (s : ℝ), HasMFDerivAt 𝓘(ℝ) endModel (fun u => (a, u)) s
      ((0 : TangentSpace 𝓘(ℝ) s →L[ℝ] TangentSpace ((𝓡 1).prod (𝓡 1)) a).prod
        (ContinuousLinearMap.id ℝ ℝ)) := fun a s =>
    (hasMFDerivAt_const a s).prodMk (hasMFDerivAt_id s)
  have h₁ := ((f.isLocalDiffeomorph_seamChart k _).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t (hline q t)
  have hneg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) t
      (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id t).neg
  have h₂ := (((f.symm.isLocalDiffeomorph_seamChart k _).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (-t) (hline (f.seamMap k q) (-t))).comp t hneg
  have hfun : f.seamChart k ∘ (fun u => (q, u)) =
      (f.symm.seamChart k ∘ fun u => (f.seamMap k q, u)) ∘ fun s : ℝ => -s :=
    funext fun u => f.incl_seam k q u
  rw [hfun] at h₁
  have h := DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) (1 : ℝ)
  refine (neg_eq_iff_eq_neg.1 ?_)
  refine Eq.trans ?_ h.symm
  exact (map_neg (mfderiv endModel (𝓡 3) (f.symm.seamChart k) (f.seamMap k q, -t)) _).symm.trans
    (congrArg (mfderiv endModel (𝓡 3) (f.symm.seamChart k) (f.seamMap k q, -t))
      (Prod.ext neg_zero rfl))

section Field

variable (Q₁ : E₁.OutwardField) (Q₂ : E₂.OutwardField)

/-- The field of a gluing, as a function. -/
def seamFun : M.Field := fun x =>
  f.sidePart Q₁ x + f.symm.sidePart Q₂ x + f.seamPart x

/-- Away from the seams it is the field of the first factor. -/
theorem seamFun_incl₁ {y : E₁.carrier}
    (hy : ∀ k, y ∉ E₁.torusEnd (f.slot₁ k) '' {p | -1 < p.2}) :
    f.seamFun Q₁ Q₂ (f.incl₁ y) = mfderiv (𝓡 3) (𝓡 3) f.incl₁ y (Q₁.toFun y) := by
  have h₂ : f.symm.sidePart Q₂ (f.incl₁ y) = 0 := f.symm.sidePart_incl₂ Q₂ hy
  rw [seamFun, f.sidePart_incl₁_eq Q₁ hy, h₂, f.seamPart_eq_zero fun k p hp => ?_, add_zero,
    add_zero]
  rw [← (f.isOpenEmbedding_incl₁.injective hp)] at hy
  exact le_abs.2 (Or.inr (le_neg.1 (not_lt.1 fun h => hy k ⟨p, h, rfl⟩)))

/-- Away from the seams it is the field of the second factor. -/
theorem seamFun_incl₂ {z : E₂.carrier}
    (hz : ∀ k, z ∉ E₂.torusEnd (f.slot₂ k) '' {p | -1 < p.2}) :
    f.seamFun Q₁ Q₂ (f.incl₂ z) = mfderiv (𝓡 3) (𝓡 3) f.incl₂ z (Q₂.toFun z) := by
  have h₂ : f.symm.sidePart Q₂ (f.incl₂ z) = mfderiv (𝓡 3) (𝓡 3) f.incl₂ z (Q₂.toFun z) :=
    f.symm.sidePart_incl₁_eq Q₂ hz
  rw [seamFun, f.sidePart_incl₂ Q₁ hz, h₂, f.seamPart_eq_zero fun k p hp => ?_, add_zero, zero_add]
  have he : E₂.torusEnd (f.slot₂ k) (f.seamMap k p.1, -p.2) = z :=
    f.isOpenEmbedding_incl₂.injective ((f.incl_seam k p.1 p.2).symm.trans hp)
  exact le_abs.2 (Or.inl (not_lt.1 fun h => hz k ⟨_, show -1 < -p.2 by linarith, he⟩))

/-- The field on the middle of a seam. -/
theorem seamFun_seamChart (h₁ : Q₁.bound ≤ -1) (h₂ : Q₂.bound ≤ -1) (k : Fin f.numSeams)
    {p : Torus × ℝ} (hp : |p.2| ≤ 1) :
    f.seamFun Q₁ Q₂ (f.seamChart k p) =
      mfderiv endModel (𝓡 3) (f.seamChart k) p
        ((Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2)) •
          endDirection p + seamDirection p) := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hp
  have he : f.seamChart k p = f.symm.seamChart k (f.seamMap k p.1, -p.2) := f.incl_seam k p.1 p.2
  have hs : f.symm.sidePart Q₂ (f.seamChart k p) = -(Real.smoothTransition (1 / 2 + p.2) •
      mfderiv endModel (𝓡 3) (f.seamChart k) p (endDirection p)) := by
    rw [he, f.symm.sidePart_seamChart Q₂ k (show Q₂.bound ≤ -p.2 by linarith),
      f.mfderiv_seamChart_symm, sub_neg_eq_add]
    exact smul_neg _ _
  rw [seamFun, hs, f.seamPart_seamChart, f.sidePart_seamChart Q₁ k (by linarith), map_add,
    map_smul, sub_smul]
  congr 1

/-- The field of a gluing has no zeros. -/
theorem seamFun_ne_zero (h₁ : Q₁.bound ≤ -1) (h₂ : Q₂.bound ≤ -1) (x : M.carrier) :
    f.seamFun Q₁ Q₂ x ≠ 0 := by
  have hfirst : ∀ y, (∀ k, y ∉ E₁.torusEnd (f.slot₁ k) '' {p | -1 < p.2}) →
      f.seamFun Q₁ Q₂ (f.incl₁ y) ≠ 0 := fun y hy h => by
    rw [f.seamFun_incl₁ Q₁ Q₂ hy] at h
    exact Q₁.ne_zero y (((f.isLocalDiffeomorph_incl₁ y).mfderivToContinuousLinearEquiv
      (by simp)).injective (h.trans (map_zero _).symm))
  have hsecond : ∀ z, (∀ k, z ∉ E₂.torusEnd (f.slot₂ k) '' {p | -1 < p.2}) →
      f.seamFun Q₁ Q₂ (f.incl₂ z) ≠ 0 := fun z hz h => by
    rw [f.seamFun_incl₂ Q₁ Q₂ hz] at h
    exact Q₂.ne_zero z (((f.isLocalDiffeomorph_incl₂ z).mfderivToContinuousLinearEquiv
      (by simp)).injective (h.trans (map_zero _).symm))
  have hseam : ∀ k p, f.seamFun Q₁ Q₂ (f.seamChart k p) ≠ 0 := by
    intro k p
    by_cases hp : |p.2| ≤ 1
    · rw [f.seamFun_seamChart Q₁ Q₂ h₁ h₂ k hp]
      intro h
      have h0 := ((f.isLocalDiffeomorph_seamChart k p).mfderivToContinuousLinearEquiv
        (by simp)).injective (h.trans (map_zero _).symm)
      set a := Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2)
      have ha : a * 1 + seamBump p.2 * 0 = 0 := congrArg Prod.snd h0
      have hc : a • (0 : EuclideanSpace ℝ (Fin 1)) +
          seamBump p.2 • @id (EuclideanSpace ℝ (Fin 1)) (circleDirection p.1.1) = 0 :=
        congrArg (fun v => v.1.1) h0
      have hlt : |p.2| < 1 / 2 := by
        by_contra hge
        rcases le_abs.1 (not_lt.1 hge) with hge | hge
        · have e₁ := Real.smoothTransition.zero_of_nonpos (show 1 / 2 - p.2 ≤ 0 by linarith)
          have e₂ := Real.smoothTransition.one_of_one_le (show 1 ≤ 1 / 2 + p.2 by linarith)
          simp only [a, e₁, e₂] at ha
          norm_num at ha
        · have e₁ := Real.smoothTransition.one_of_one_le (show 1 ≤ 1 / 2 - p.2 by linarith)
          have e₂ := Real.smoothTransition.zero_of_nonpos (show 1 / 2 + p.2 ≤ 0 by linarith)
          simp only [a, e₁, e₂] at ha
          norm_num at ha
      rw [seamBump.one_of_mem_closedBall (by simpa [seamBump] using hlt.le), smul_zero, zero_add,
        one_smul] at hc
      exact circleDirection_ne_zero p.1.1 hc
    · rcases lt_abs.1 (not_le.1 hp) with h | h
      · rw [show f.seamChart k p = f.incl₂ _ from f.incl_seam k p.1 p.2]
        refine hsecond _ fun l => ?_
        rintro ⟨p', hp', he⟩
        obtain rfl : l = k := by
          by_contra hlk
          exact disjoint_left.1 (E₂.disjoint_torusEnd fun e => hlk (f.slot₂.injective e))
            ⟨p', rfl⟩ ⟨_, he.symm⟩
        rw [(E₂.isOpenEmbedding_torusEnd _).injective he] at hp'
        simp only [mem_ofPred_eq] at hp'
        linarith
      · refine hfirst _ fun l => ?_
        rintro ⟨p', hp', he⟩
        obtain rfl : l = k := by
          by_contra hlk
          exact disjoint_left.1 (E₁.disjoint_torusEnd fun e => hlk (f.slot₁.injective e))
            ⟨p', rfl⟩ ⟨_, he.symm⟩
        rw [(E₁.isOpenEmbedding_torusEnd _).injective he] at hp'
        simp only [mem_ofPred_eq] at hp'
        linarith
  rcases (f.range_union.ge (mem_univ x)) with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · by_cases hy : ∃ k, y ∈ E₁.torusEnd (f.slot₁ k) '' {p | -1 < p.2}
    · obtain ⟨k, p, -, rfl⟩ := hy
      exact hseam k p
    · exact hfirst y (not_exists.1 hy)
  · by_cases hz : ∃ k, z ∈ E₂.torusEnd (f.slot₂ k) '' {p | -1 < p.2}
    · obtain ⟨k, ⟨q, t⟩, -, rfl⟩ := hz
      have := hseam k ((f.seamMap k).symm q, -t)
      rwa [show f.seamChart k ((f.seamMap k).symm q, -t) = _ from f.incl_seam k _ _,
        neg_neg, Diffeomorph.apply_symm_apply] at this
    · exact hsecond z (not_exists.1 hz)

/-- **The field of a gluing**: an outward field of the glued manifold. -/
def seamField (h₁ : Q₁.bound ≤ -1) (h₂ : Q₂.bound ≤ -1) : M.OutwardField where
  toFun := f.seamFun Q₁ Q₂
  contMDiff := ((f.contMDiff_sidePart Q₁).add_section (f.symm.contMDiff_sidePart Q₂)).add_section
    f.contMDiff_seamPart
  ne_zero := f.seamFun_ne_zero Q₁ Q₂ h₁ h₂
  bound := max Q₁.bound Q₂.bound
  apply_torusEnd j p hp := by
    obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
    · have hfun : (M.torusEnd (f.endEquiv (Sum.inl i)) : Torus × ℝ → M.carrier) =
          f.incl₁ ∘ E₁.torusEnd i.1 := funext fun p => (f.incl₁_torusEnd i p).symm
      rw [hfun, mfderiv_comp p ((f.isLocalDiffeomorph_incl₁ _).mdifferentiableAt (by simp))
        ((E₁.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))]
      refine (f.seamFun_incl₁ Q₁ Q₂ ?_).trans ?_
      · rintro k ⟨p', -, he⟩
        exact disjoint_left.1 (E₁.disjoint_torusEnd fun e => i.2 ⟨k, e⟩) ⟨p', rfl⟩ ⟨p, he.symm⟩
      · rw [Q₁.apply_torusEnd i.1 p ((le_max_left _ _).trans hp)]
        rfl
    · have hfun : (M.torusEnd (f.endEquiv (Sum.inr i)) : Torus × ℝ → M.carrier) =
          f.incl₂ ∘ E₂.torusEnd i.1 := funext fun p => (f.incl₂_torusEnd i p).symm
      rw [hfun, mfderiv_comp p ((f.isLocalDiffeomorph_incl₂ _).mdifferentiableAt (by simp))
        ((E₂.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))]
      refine (f.seamFun_incl₂ Q₁ Q₂ ?_).trans ?_
      · rintro k ⟨p', -, he⟩
        exact disjoint_left.1 (E₂.disjoint_torusEnd fun e => i.2 ⟨k, e⟩) ⟨p', rfl⟩ ⟨p, he.symm⟩
      · rw [Q₂.apply_torusEnd i.1 p ((le_max_right _ _).trans hp)]
        rfl

variable (h₁ : Q₁.bound ≤ -1) (h₂ : Q₂.bound ≤ -1)

/-- Away from the seams the field is that of the first factor. -/
theorem seamField_incl₁ {y : E₁.carrier}
    (hy : ∀ k, y ∉ E₁.torusEnd (f.slot₁ k) '' {p | -1 < p.2}) :
    (f.seamField Q₁ Q₂ h₁ h₂).toFun (f.incl₁ y) =
      mfderiv (𝓡 3) (𝓡 3) f.incl₁ y (Q₁.toFun y) :=
  f.seamFun_incl₁ Q₁ Q₂ hy

/-- Away from the seams the field is that of the second factor. -/
theorem seamField_incl₂ {z : E₂.carrier}
    (hz : ∀ k, z ∉ E₂.torusEnd (f.slot₂ k) '' {p | -1 < p.2}) :
    (f.seamField Q₁ Q₂ h₁ h₂).toFun (f.incl₂ z) =
      mfderiv (𝓡 3) (𝓡 3) f.incl₂ z (Q₂.toFun z) :=
  f.seamFun_incl₂ Q₁ Q₂ hz

end Field

end TorusGluing

end SeibergWitten.TorsionSide

end
