import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.SingularKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Layers
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# A smaller box inside the box of a ball

Consecutive layers on the first strands lie in a box inside the box of the ball, reached by a map
of space that squeezes the first coordinate and rescales the height. So layers put into a link in
the place of a braid give a replacement in that smaller box.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module

namespace Canon.BraidWord

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-! ### Changing the two outer coordinates -/

/-- The map of space that changes the first coordinate by `a` and the third by `b`. -/
def coordMap (a b : ℝ → ℝ) (x : V) : V := !₂[a (x 0), x 1, b (x 2)]

lemma coordMap_injective {a b : ℝ → ℝ} (ha : Injective a) (hb : Injective b) :
    Injective (coordMap a b) := fun x y e => by
  have h₀ := congrArg (fun v : V => v 0) e
  have h₁ := congrArg (fun v : V => v 1) e
  have h₂ := congrArg (fun v : V => v 2) e
  simp [coordMap] at h₀ h₁ h₂
  ext j
  fin_cases j
  exacts [ha h₀, h₁, hb h₂]

variable {a b : ℝ → ℝ}

lemma contDiff_coordMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (coordMap a b) := by
  refine contDiff_euclidean.2 fun j => ?_
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : V => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases j <;> simp [coordMap]
  exacts [ha.comp (hc 0), hc 1, hb.comp (hc 2)]

lemma det_fderiv_coordMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : V) :
    LinearMap.det (fderiv ℝ (coordMap a b) x).toLinearMap =
      deriv a (x 0) * deriv b (x 2) := by
  have hA : HasFDerivAt (coordMap a b) (fderiv ℝ (coordMap a b) x) x :=
    ((contDiff_coordMap ha hb).differentiable (by simp) x).hasFDerivAt
  have key : ∀ i j : Fin 3, fderiv ℝ (coordMap a b) x (EuclideanSpace.single j 1) i =
      (![deriv a (x 0), 1, deriv b (x 2)] i) * if i = j then 1 else 0 := by
    intro i j
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hA
    have hp : ∀ k : Fin 3, HasFDerivAt (fun v : V => v k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have h2 : HasFDerivAt (fun v => coordMap a b v i)
        (![deriv a (x 0), 1, deriv b (x 2)] i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      fin_cases i
      · simpa [coordMap, Function.comp_def] using
          ((ha.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hp 0)
      · simpa [coordMap] using hp 1
      · simpa [coordMap, Function.comp_def] using
          ((hb.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x (hp 2)
    simpa [Pi.single_apply] using congrArg
      (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) (h1.unique h2)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, key]

/-- With a positive Jacobian the map preserves the orientation of space. -/
lemma isOrientationPreserving_coordMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpos : ∀ x : V, 0 < deriv a (x 0) * deriv b (x 2)) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (coordMap a b) :=
  fun x => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
      det_fderiv_coordMap ha hb]
    exact hpos x

/-- With a negative Jacobian the map reverses the orientation of space. -/
lemma isOrientationPreserving_coordMap_neg (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hneg : ∀ x : V, deriv a (x 0) * deriv b (x 2) < 0) :
    IsOrientationPreserving (standardOrientation 3) (-standardOrientation 3) (coordMap a b) :=
  fun x => by
    have hbij : Bijective (differential (𝓡 3) (𝓡 3) (coordMap a b) x) := by
      rw [Skein.Closure.differential_eq_fderiv]
      exact (LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (f := (fderiv ℝ (coordMap a b) x).toLinearMap)
        (by rw [LinearMap.det_toMatrix, det_fderiv_coordMap ha hb];
            exact (hneg x).ne.isUnit)).bijective
    refine (preservesOrientation_or_neg hbij _ _).resolve_left fun h => ?_
    change PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3) at h
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
      det_fderiv_coordMap ha hb] at h
    linarith [hneg x]

/-! ### The squeeze -/

/-- The increasing map of the line that fixes what is at most `m'` and brings `m' + 1` nearer. -/
def squeeze (m' : ℕ) (t : ℝ) : ℝ := t - expNegInvGlue (t - m')

lemma squeeze_of_le {m' : ℕ} {t : ℝ} (h : t ≤ m') : squeeze m' t = t := by
  rw [squeeze, expNegInvGlue.zero_of_nonpos (by linarith), sub_zero]

lemma contDiff_squeeze (m' : ℕ) : ContDiff ℝ ∞ (squeeze m') :=
  contDiff_id.sub (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

lemma deriv_squeeze_pos (m' : ℕ) (t : ℝ) : 0 < deriv (squeeze m') t := by
  have hd : HasDerivAt (squeeze m') (1 - deriv expNegInvGlue (t - m')) t := by
    have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (t - m')) (t - m') :=
      (((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt
    exact (hasDerivAt_id' t).sub (hg.comp_sub_const _ _)
  rw [hd.deriv, sub_pos]
  set s := t - (m' : ℝ)
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : expNegInvGlue =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_le_nhds hs] with r hr using expNegInvGlue.zero_of_nonpos hr
    simp [this.deriv_eq]
  · rw [hs, IsLocalMin.deriv_eq_zero]
    · norm_num
    · exact Eventually.of_forall fun r => by
        rw [expNegInvGlue.zero]; exact expNegInvGlue.nonneg r
  · have he : HasDerivAt expNegInvGlue (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s := by
      have h1 := ((hasDerivAt_inv hs.ne').neg).exp
      rw [neg_neg] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hs] with r hr
      simp [expNegInvGlue, not_le.2 hr]
    rw [he.deriv]
    have hu : 0 < s⁻¹ := inv_pos.2 hs
    have hlt : (s⁻¹) ^ 2 < Real.exp (s⁻¹) := by
      generalize s⁻¹ = u at hu ⊢
      have h3 := Real.sum_le_exp_of_nonneg hu.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      nlinarith [mul_nonneg hu.le (sq_nonneg (u - 3 / 2))]
    rw [Real.exp_neg, ← inv_pow, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact hlt

lemma squeeze_strictMono (m' : ℕ) : StrictMono (squeeze m') :=
  strictMono_of_deriv_pos (deriv_squeeze_pos m')

lemma squeeze_lt {m' : ℕ} {t : ℝ} (h : t ≤ (m' : ℝ) + 1) : squeeze m' t < (m' : ℝ) + 1 := by
  refine ((squeeze_strictMono m').monotone h).trans_lt ?_
  rw [squeeze, add_sub_cancel_left]
  linarith [expNegInvGlue.pos_of_pos one_pos]

/-! ### Layers between other layers -/

variable {m m' : ℕ}

namespace Layer

/-- The coordinates of blank layers in the middle and those of other layers agree where the
latter are straight. -/
lemma coord_middle (pre mid post : List (Layer m)) (hmid : bottom mid = 1) (p : Fin m) (u : ℝ)
    (h : x mid (bottom pre p) (u - pre.length) = (bottom pre p : ℝ) + 1 ∧
      y mid (bottom pre p) (u - pre.length) = 0) :
    x (pre ++ mid ++ post) p u = x (pre ++ List.replicate mid.length none ++ post) p u ∧
      y (pre ++ mid ++ post) p u = y (pre ++ List.replicate mid.length none ++ post) p u := by
  simp [x_append, y_append, hmid, bottom_replicate, x_replicate, y_replicate,
    h.1, h.2]

/-- In the depths of the middle layers only those move the strands. -/
lemma coord_slab (pre mid post : List (Layer m)) (hmid : bottom mid = 1) (p : Fin m) {u : ℝ}
    (hu : u ∈ Icc (pre.length : ℝ) (pre.length + mid.length)) :
    x (pre ++ mid ++ post) p u = x mid (bottom pre p) (u - pre.length) ∧
      y (pre ++ mid ++ post) p u = y mid (bottom pre p) (u - pre.length) := by
  have h₁ : u - pre.length - mid.length ≤ 0 := by linarith [hu.2]
  simp [x_append, y_append, hmid, x_below pre p hu.1, y_below pre p hu.1,
    x_above post _ h₁, y_above post _ h₁]

/-- On the first strands a widened word moves as before, and the further strands stay. -/
lemma coord_widen (hm : m' ≤ m) : ∀ w : BraidWord m',
    (∀ q : Fin m', bottom (widen hm w) (q.castLE hm) = (bottom (ofWord w) q).castLE hm ∧
      ∀ u, x (widen hm w) (q.castLE hm) u = x (ofWord w) q u ∧
        y (widen hm w) (q.castLE hm) u = y (ofWord w) q u) ∧
    ∀ p : Fin m, m' ≤ (p : ℕ) → bottom (widen hm w) p = p ∧
      ∀ u, x (widen hm w) p u = (p : ℝ) + 1 ∧ y (widen hm w) p u = 0
  | [] => by simp [widen, ofWord, bottom, x, y]
  | (i, s) :: w => by
    obtain ⟨ih, ih'⟩ := coord_widen hm w
    have hi := i.isLt
    set i' : Fin (m - 1) := ⟨i, by omega⟩
    set c : ℝ := if s then 1 else -1
    have e : widen hm ((i, s) :: w) = some (i', c) :: widen hm w := rfl
    have e' : ofWord ((i, s) :: w) = some (i, c) :: ofWord w := rfl
    have hl : BraidGroup.left i' = (BraidGroup.left i).castLE hm := Fin.ext rfl
    have hr : BraidGroup.right i' = (BraidGroup.right i).castLE hm := Fin.ext rfl
    constructor
    · intro q
      have hp : perm (some (i', c)) (q.castLE hm) = (perm (some (i, c)) q).castLE hm := by
        simp only [perm, hl, hr]
        exact ((Fin.castLE_injective hm).swap_apply _ _ _)
      have hpush : push (some (i', c)) (q.castLE hm) = push (some (i, c)) q := by
        simp only [push, hl, hr, (Fin.castLE_injective hm).eq_iff]
      refine ⟨by simp [e, e', bottom, hp, (ih _).1], fun u => ?_⟩
      simp [e, e', x, y, hp, hpush, ((ih _).2 _).1, ((ih _).2 _).2]
    · intro p hp
      have h₁ : p ≠ BraidGroup.left i' := fun e => by
        simp [e, BraidGroup.left, i'] at hp; omega
      have h₂ : p ≠ BraidGroup.right i' := fun e => by
        simp [e, BraidGroup.right, i'] at hp; omega
      have hperm : perm (some (i', c)) p = p := Equiv.swap_apply_of_ne_of_ne h₁ h₂
      refine ⟨by simp [e, bottom, hperm, (ih' p hp).1], fun u => ?_⟩
      simp [e, x, y, hperm, push, h₁, h₂, ((ih' p hp).2 _).1, ((ih' p hp).2 _).2]

lemma bottom_widen (hm : m' ≤ m) {w : BraidWord m'}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) : bottom (widen hm w) = 1 := by
  obtain ⟨h₁, h₂⟩ := coord_widen hm w
  ext p
  rcases lt_or_ge (p : ℕ) m' with hp | hp
  · have := (h₁ ⟨p, hp⟩).1
    rw [bottom_ofWord, hw, inv_one] at this
    exact congrArg Fin.val this
  · rw [(h₂ p hp).1]; rfl

lemma length_widen (hm : m' ≤ m) (w : BraidWord m') : (widen hm w).length = w.length := by
  simp [widen, ofWord]

end Layer

/-! ### Links that differ inside a set only -/

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a' : ℕ}

/-- Two links with one parametrisation that differ only inside a closed set agree outside it. -/
lemma agreeOutside_of_eq {B : Set M} (hB : IsClosed B) {g g' : ProperLink J M c a'}
    (hc : ∀ i t, g.circle i t ∉ B ∨ g'.circle i t ∉ B → g.circle i t = g'.circle i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g.arc i t ∉ B ∨ g'.arc i t ∉ B → g.arc i t = g'.arc i t)
    (hend : ∀ i, g.arc i 0 = g'.arc i 0 ∧ g.arc i 1 = g'.arc i 1) :
    ProperLink.AgreeOutside B g g' := by
  have hg := g.isProperLinkFamily
  have hg' := g'.isProperLinkFamily
  refine ⟨fun i => ⟨?_, fun s t hst hs => ?_⟩, fun i => ⟨?_, (hend i).1, (hend i).2,
    fun s hs' t ht hst hs => ?_⟩⟩
  · ext y
    constructor <;> rintro ⟨⟨t, rfl⟩, hy⟩
    · exact ⟨⟨t, (hc i t (Or.inl hy)).symm⟩, hy⟩
    · exact ⟨⟨t, hc i t (Or.inr hy)⟩, hy⟩
  · have hev : g.circle i =ᶠ[𝓝 s] g'.circle i :=
      ((hg.circle_smooth i).continuous.continuousAt.eventually_mem
        (hB.isOpen_compl.mem_nhds hs)).mono fun r hr => hc i r (Or.inl hr)
    obtain ⟨-, k, rfl⟩ := hg'.circle_injective i i s t
      ((hc i s (Or.inl hs)).symm.trans hst)
    have hsh : curveVelocity J (g'.circle i) (s + k) = curveVelocity J (g'.circle i) s := by
      have hper : (fun r => g'.circle i (r + k)) = g'.circle i := funext fun r => by
        simpa using (hg'.circle_periodic i).int_mul k r
      conv_rhs => rw [← hper]
      exact ((curveVelocity_comp (γ := g'.circle i) (h := fun r : ℝ => r + k) (t := s)
        ((hg'.circle_smooth i).mdifferentiableAt (by simp)) (by fun_prop)).trans (by simp)).symm
    rw [show (curveVelocity J (g'.circle i) (s + k) : V) = curveVelocity J (g'.circle i) s from
      hsh, show (curveVelocity J (g.circle i) s : V) = curveVelocity J (g'.circle i) s by
      simp only [curveVelocity, hev.mfderiv_eq]; rfl]
    exact SameRay.rfl
  · ext y
    constructor <;> rintro ⟨⟨t, ht, rfl⟩, hy⟩
    · exact ⟨⟨t, ht, (ha i t ht (Or.inl hy)).symm⟩, hy⟩
    · exact ⟨⟨t, ht, ha i t ht (Or.inr hy)⟩, hy⟩
  · obtain rfl := (hg'.arc_injective i i s hs' t ht ((ha i s hs' (Or.inl hs)).symm.trans hst)).2
    have hev : g.arc i =ᶠ[𝓝[Icc 0 1] s] g'.arc i := by
      filter_upwards [((hg.arc_smooth i) s hs').continuousWithinAt.preimage_mem_nhdsWithin
        (hB.isOpen_compl.mem_nhds hs), self_mem_nhdsWithin] with r hr hrI
      exact ha i r hrI (Or.inl hr)
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hs')]
    exact SameRay.rfl

namespace SeesBraidIn

variable {e : V → M} {w : BraidWord m} {L : ProperLink J M c a'} (h : SeesBraidIn e w L)

include h

/-- Layers of a word on the first strands and blank layers, between the same other layers, differ
by a replacement of the word in a smaller box. -/
theorem replacesBraid_block {o : ManifoldOrientation J M} (hpos : Skein.IsPositiveEmbedding o e)
    (hm : m' ≤ m) {v : BraidWord m'} (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1)
    (hne : v ≠ []) (pre post : List (Layer m))
    (h₁ : IsStrands (Layer.strands (pre ++ widen hm v ++ post)))
    (h₀ : IsStrands (Layer.strands (pre ++ List.replicate v.length none ++ post))) :
    (h.relinkLink h₁).ReplacesBraid o v (h.relinkLink h₀) := by
  set L₀ : ℝ := pre.length + v.length + post.length with hL₀
  set n : ℝ := (v.length : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]; exact_mod_cast List.length_pos_iff.2 hne
  have hLpos : 0 < L₀ := by positivity
  set b : ℝ → ℝ := fun z => 1 - (pre.length + n * (1 - z)) / L₀ with hb
  have hbd : ∀ z, HasDerivAt b (n / L₀) z := fun z => by
    have := ((((hasDerivAt_id' z).const_sub 1).const_mul n).const_add
      (pre.length : ℝ)).div_const L₀ |>.const_sub 1
    exact this.congr_deriv (by ring)
  have hbsm : ContDiff ℝ ∞ b := by simp only [hb]; fun_prop
  have hbmono : StrictMono b := fun y z hyz => by
    simp only [hb]
    gcongr
  set Φ := coordMap (squeeze m') b with hΦ
  have hΦo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ :=
    isOrientationPreserving_coordMap (contDiff_squeeze m') hbsm fun x => by
      rw [(hbd _).deriv]
      exact mul_pos (deriv_squeeze_pos m' _) (div_pos hn0 hLpos)
  have hΦs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ :=
    (contDiff_coordMap (contDiff_squeeze m') hbsm).contMDiff
  have hepos : Skein.IsPositiveEmbedding o (e ∘ Φ) :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving (h.contMDiff.comp hΦs)
      (h.isOpenEmbedding.injective.comp
        (coordMap_injective (squeeze_strictMono m').injective hbmono.injective))
      (hpos.isOrientationPreserving.comp hΦo (h.contMDiff.mdifferentiable (by simp))
        (hΦs.mdifferentiable (by simp)))
  have hbz : ∀ z, L₀ * (1 - b z) = pre.length + n * (1 - z) := fun z => by
    simp only [hb, sub_sub_cancel]
    rw [mul_div_cancel₀ _ hLpos.ne']
  have hbmem : ∀ z ∈ Icc (0 : ℝ) 1, b z ∈ Icc (0 : ℝ) 1 ∧
      L₀ * (1 - b z) ∈ Icc (pre.length : ℝ) (pre.length + n) := fun z hz => by
    have hu : L₀ * (1 - b z) ∈ Icc (pre.length : ℝ) (pre.length + n) := by
      rw [hbz]; constructor <;> nlinarith [hz.1, hz.2]
    refine ⟨⟨?_, ?_⟩, hu⟩
    · nlinarith [hu.2, (Nat.cast_nonneg post.length : (0 : ℝ) ≤ _)]
    · nlinarith [hu.1, (Nat.cast_nonneg pre.length : (0 : ℝ) ≤ _)]
  have hbox : Φ '' box m' ⊆ box m := by
    rintro _ ⟨x, ⟨hx0, hx1, hx2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, by simpa [hΦ, coordMap] using hx1,
      by simpa [hΦ, coordMap] using (hbmem _ hx2).1⟩
    · have := (squeeze_strictMono m').monotone hx0.1
      rw [squeeze_of_le (Nat.cast_nonneg m')] at this
      simpa [hΦ, coordMap] using this
    · have hm' : (m' : ℝ) ≤ m := by exact_mod_cast hm
      simp [hΦ, coordMap]
      linarith [squeeze_lt hx0.2]
  set B := (e ∘ Φ) '' box m' with hB
  have hBsub : B ⊆ e '' box m := by
    rw [hB, image_comp]; exact image_mono hbox
  -- layers in the middle and the strands in the small box
  have inter : ∀ (mid : List (Layer m)) (v' : BraidWord m'), bottom mid = 1 →
      mid.length = v.length →
      (∀ (q : Fin m') (z : ℝ), z ∈ Icc (0 : ℝ) 1 →
        x mid (q.castLE hm) (n * (1 - z)) = strand v' q z 0 ∧
          y mid (q.castLE hm) (n * (1 - z)) = strand v' q z 1) →
      (∀ p : Fin m, m' ≤ (p : ℕ) → ∀ u, x mid p u = (p : ℝ) + 1) →
      ∀ hP : IsStrands (Layer.strands (pre ++ mid ++ post)),
        (h.relinkLink hP).image ∩ B = (e ∘ Φ) '' geometricBraid v' := by
    intro mid v' hmid hlen hin hout hP
    set P := Layer.strands (pre ++ mid ++ post)
    have hlen' : ((pre ++ mid ++ post).length : ℝ) = L₀ := by
      simp [hL₀, hlen]; ring
    have hPz : ∀ p z, z ∈ Icc (0 : ℝ) 1 →
        P p (b z) = !₂[x mid (bottom pre p) (n * (1 - z)), y mid (bottom pre p) (n * (1 - z)),
          b z] := fun p z hz => by
      obtain ⟨e₁, e₂⟩ := coord_slab pre mid post hmid p (u := L₀ * (1 - b z))
        (by rw [hlen]; exact (hbmem z hz).2)
      simp only [hbz, add_sub_cancel_left] at e₁ e₂
      simp only [P, Layer.strands, Layer.graph, hlen', hbz, e₁, e₂]
    have hΦstrand : ∀ (q : Fin m') z, z ∈ Icc (0 : ℝ) 1 → ∀ p, bottom pre p = q.castLE hm →
        P p (b z) = Φ (strand v' q z) := fun q z hz p hp => by
      obtain ⟨hx, hy⟩ := hin q z hz
      rw [hPz p z hz, hp, hx, hy]
      obtain ⟨⟨-, hle⟩, -⟩ := strand_mem_box v' q (v'.length * (1 - z))
      ext j
      fin_cases j <;> simp [hΦ, coordMap, strand, squeeze_of_le hle]
    have himg : (h.relinkLink hP).image = relink e (strand w) P '' L.image := by
      simp only [ProperLink.image, relinkLink, image_union, image_iUnion, range_comp',
        image_image]
    rw [himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨r, hr, rfl⟩, hmem⟩
      rcases h.inside_or_outside hr with ⟨p, ζ, hζ, rfl⟩ | hr'
      · rw [h.relink_strand P p hζ] at hmem ⊢
        obtain ⟨y', hy', hye⟩ := hmem
        have hye' := h.isOpenEmbedding.injective hye
        have hζ' : ζ = b (y' 2) := by
          simpa [hΦ, coordMap, hP.height] using (congrArg (fun u : V => u 2) hye').symm
        subst hζ'
        have hq : ((bottom pre p : Fin m) : ℕ) < m' := by
          by_contra hq
          have h0 : squeeze m' (y' 0) = ((bottom pre p : Fin m) : ℝ) + 1 := by
            have := congrArg (fun u : V => u 0) hye'
            rw [hPz p _ hy'.2.2] at this
            simpa [hΦ, coordMap, hout _ (not_lt.1 hq)] using this
          have : (m' : ℝ) ≤ ((bottom pre p : Fin m) : ℝ) := by exact_mod_cast not_lt.1 hq
          linarith [squeeze_lt hy'.1.2]
        exact ⟨strand v' ⟨_, hq⟩ (y' 2), mem_iUnion.2 ⟨_, _, hy'.2.2, rfl⟩,
          congrArg e (hΦstrand ⟨_, hq⟩ _ hy'.2.2 p (Fin.ext rfl)).symm⟩
      · rw [relink_of_notMem _ hr'] at hmem
        exact absurd (hBsub hmem) hr'
    · rintro _ ⟨_, hy, rfl⟩
      refine ⟨?_, mem_image_of_mem _ (geometricBraid_subset_box v' hy)⟩
      obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hy
      set p := (bottom pre).symm (q.castLE hm)
      refine ⟨e (strand w p (b z)),
        (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, _, (hbmem z hz).1, rfl⟩, rfl⟩).1, ?_⟩
      rw [h.relink_strand P p (hbmem z hz).1,
        hΦstrand q z hz p ((bottom pre).apply_symm_apply _)]
      rfl
  obtain ⟨hcw, hcw'⟩ := coord_widen hm v
  have hbw := bottom_widen hm hv
  refine ⟨e ∘ Φ, hepos, inter _ v hbw (length_widen hm v) (fun q z hz => ?_)
    (fun p hp u => ((hcw' p hp).2 u).1) h₁,
    inter _ [] (bottom_replicate _) (by simp) (fun q z hz => ?_) (fun p hp u => x_replicate _ p u)
      h₀, ?_⟩
  · rw [((hcw q).2 _).1, ((hcw q).2 _).2, x_ofWord, y_ofWord]
    simp [strand, hn]
  · simp [x_replicate, y_replicate, strand_nil]
  -- outside the small box nothing changes
  have hkey : ∀ r ∈ L.image,
      relink e (strand w) (Layer.strands (pre ++ widen hm v ++ post)) r ∉ B ∨
        relink e (strand w) (Layer.strands (pre ++ List.replicate v.length none ++ post)) r ∉ B →
      relink e (strand w) (Layer.strands (pre ++ widen hm v ++ post)) r =
        relink e (strand w) (Layer.strands (pre ++ List.replicate v.length none ++ post)) r := by
    intro r hr hor
    rcases h.inside_or_outside hr with ⟨p, ζ, hζ, rfl⟩ | hr'
    swap
    · rw [relink_of_notMem _ hr', relink_of_notMem _ hr']
    rw [h.relink_strand _ p hζ, h.relink_strand _ p hζ] at hor ⊢
    set u := L₀ * (1 - ζ) with hu
    have hlen₁ : ((pre ++ widen hm v ++ post).length : ℝ) = L₀ := by
      simp [hL₀, length_widen]; ring
    have hlen₀ : ((pre ++ List.replicate v.length none ++ post : List (Layer m)).length : ℝ) =
        L₀ := by
      simp [hL₀]; ring
    by_cases hs : x (widen hm v) (bottom pre p) (u - pre.length) = (bottom pre p : ℝ) + 1 ∧
        y (widen hm v) (bottom pre p) (u - pre.length) = 0
    · obtain ⟨e₁, e₂⟩ := coord_middle pre (widen hm v) post hbw p u hs
      rw [length_widen] at e₁ e₂
      simp only [Layer.strands, Layer.graph, hlen₁, hlen₀, ← hu, e₁, e₂]
    exfalso
    have hin : u - pre.length ∈ Ioo (0 : ℝ) n := by
      by_contra hc'
      exact hs (straight_of_bottom _ hbw _ (by rwa [length_widen]))
    have hq : ((bottom pre p : Fin m) : ℕ) < m' :=
      not_le.1 fun hq => hs ((hcw' _ hq).2 _)
    set q : Fin m' := ⟨_, hq⟩
    set z := 1 - (u - pre.length) / n
    have hz : z ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((div_le_one hn0).2 hin.2.le),
        sub_le_self _ (div_nonneg hin.1.le hn0.le)⟩
    have hζb : ζ = b z := by
      have := hbz z
      rw [show n * (1 - z) = u - pre.length by simp [z]; field_simp] at this
      have h' : L₀ * (1 - b z) = L₀ * (1 - ζ) := by rw [this, hu]; ring
      linarith [mul_left_cancel₀ hLpos.ne' h']
    have hslab := (hbmem z hz).2
    rcases hor with hor | hor
    rotate_left
    · refine hor ⟨strand [] q z,
        geometricBraid_subset_box [] (mem_iUnion.2 ⟨q, z, hz, rfl⟩), ?_⟩
      obtain ⟨e₁, e₂⟩ := coord_slab pre (List.replicate v.length none) post (bottom_replicate _) p
        (u := L₀ * (1 - b z)) (by simpa using hslab)
      simp only [hbz, add_sub_cancel_left, x_replicate, y_replicate] at e₁ e₂
      refine congrArg e ?_
      simp only [Layer.strands, Layer.graph, hlen₀, hζb, hbz, e₁, e₂]
      ext j
      fin_cases j <;> simp [hΦ, coordMap, strand_nil, squeeze_of_le (show ((q : ℕ) : ℝ) + 1 ≤ m' by
        exact_mod_cast q.isLt), q]
    · refine hor ⟨strand v q z, geometricBraid_subset_box v (mem_iUnion.2 ⟨q, z, hz, rfl⟩), ?_⟩
      obtain ⟨e₁, e₂⟩ := coord_slab pre (widen hm v) post hbw p
        (u := L₀ * (1 - b z)) (by rw [length_widen]; exact hslab)
      have hcast : bottom pre p = q.castLE hm := Fin.ext rfl
      simp only [hbz, add_sub_cancel_left, hcast, ((hcw q).2 _).1, ((hcw q).2 _).2, x_ofWord,
        y_ofWord] at e₁ e₂
      obtain ⟨⟨-, hle⟩, -⟩ := strand_mem_box v q (v.length * (1 - z))
      refine congrArg e ?_
      simp only [Layer.strands, Layer.graph, hlen₁, hζb, hbz, e₁, e₂]
      ext j
      fin_cases j <;> simp [hΦ, coordMap, strand, hn, squeeze_of_le hle]
  have hclosed : IsClosed B :=
    ((isCompact_box m').image hepos.1.continuous).isClosed
  exact agreeOutside_of_eq hclosed (fun i t => hkey _ (circle_mem_image L i t))
    (fun i t ht => hkey _ (arc_mem_image L i ht)) fun i =>
    ⟨(h.relink_of_isBoundaryPoint _ ((L.isProperLinkFamily.arc_boundary i 0 (by simp)).2
        (Or.inl rfl))).trans (h.relink_of_isBoundaryPoint _
          ((L.isProperLinkFamily.arc_boundary i 0 (by simp)).2 (Or.inl rfl))).symm,
      (h.relink_of_isBoundaryPoint _ ((L.isProperLinkFamily.arc_boundary i 1 (by simp)).2
        (Or.inr rfl))).trans (h.relink_of_isBoundaryPoint _
          ((L.isProperLinkFamily.arc_boundary i 1 (by simp)).2 (Or.inr rfl))).symm⟩

end SeesBraidIn

end Canon.BraidWord
