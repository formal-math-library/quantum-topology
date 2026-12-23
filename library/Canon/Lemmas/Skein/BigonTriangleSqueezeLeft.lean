/-
The coaction of the middle line on a collared stated tangle of the model triangle, computed
after squeezing the tangle into the left half.
-/
import Canon.Lemmas.Skein.BigonSqueezeLeft
import Canon.Lemmas.Skein.BigonTriangleCollarDefs
import Canon.Lemmas.Skein.BigonTriangleMidCoaction
import Canon.Lemmas.Skein.BigonTriangleParamLift
import Canon.Lemmas.Skein.BigonTriangleSqueeze
import Canon.Lemmas.Skein.BigonTriangleStack

/-!
# The state sum of a collared tangle of the model triangle squeezed to the left

Let `T₁` be a stated tangle of the model triangle, the strip `[0, 1] × ℝ` without the point
`(1, 1/2)`, which is collared: over the collar `x ≥ 1 - δ` of the right boundary line it consists
of the flat bands at the heights `k < nD + nU` over the levels `y = k + 1 - nD`, the `nD` lowest
ones below the removed point and the `nU` highest ones above it.  The stretching of the strip by
the function `Skein.Bigon.squeezeLeft δ` squeezes the part of `T₁` over `x ≤ 1 - δ` into the left
half and stretches the right collar over the right half.  The image is isotopic to `T₁`, it is
vertically transverse to the middle line, and its part in the right half consists of flat bands:
it is isotopic to a stack of `nD` lower arcs below `nU` upper arcs.  So the coaction of the
middle line sends the class of `T₁` to a combination of tensors whose second factor is the class
of such a stack.

## Main results

* `Skein.BigonTriangle.IsCollaredParam.midCoaction_mem_span_stack`: the coaction of the middle
  line sends the class of a collared tangle into the span of the tensors whose second factor is
  the class of a stack.

The lemmas of the namespace `Skein.BigonTriangle.SqueezeLeft` are the steps of the proof: the
part of the squeezed tangle in the right half (`preimage_halfRight`), the isotopy from the flat
bands over the right collar to a stack (`isotopic_collar_stackTangle`), and the vertical
transversality of the squeezed tangle to the middle line (`isVerticallyTransverse_midLine`).
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

namespace SqueezeLeft

/-! ### The right half of the squeezed tangle -/

section Halves

variable {δ : ℝ} {φ : ℝ → ℝ} {B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {P : ℝ → ℝ → Prop}

/-- **The right half of the squeezed set, in the strip.**  If the points of a subset of the
thickened strip over the collar `x ≥ 1 - δ` are those whose second coordinate and height satisfy
`P`, the part over the right half of its image under the stretching by the squeezing function
consists of the points whose second coordinate and height satisfy `P`. -/
theorem preimage_half_one_image_stretch (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hc : Continuous φ)
    (h1 : φ 1 = 1) (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) → (p ∈ B ↔ P p.1.2 p.2)) :
    Prod.map (Bigon.IsCoproduct.half 1) id ⁻¹' (Bigon.stretch φ '' B) =
      {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ | P q.1.2 q.2} := by
  ext q
  constructor
  · rintro ⟨p, hp, he⟩
    have e1 : φ p.1.1 = ((q.1.1 : ℝ) + 1) / 2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ)) he
      simp only [Prod.map_fst] at h
      rwa [Bigon.SqueezeLeft.stretch_fst_coe hδ h1 hm haff, Bigon.half_one_fst] at h
    have e2 : p.1.2 = q.1.2 := by
      have h := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => z.1.2) he
      exact h
    have e3 : p.2 = q.2 := by
      have h := congrArg Prod.snd he
      exact h
    have hx : 1 - δ ≤ (p.1.1 : ℝ) := by
      by_contra hlt
      have h := (Bigon.SqueezeLeft.map_le_iff hm haff).2 (not_le.1 hlt).le
      rw [e1] at h
      linarith [q.1.1.2.1]
    have hP := (hR p hx).1 hp
    rwa [e2, e3] at hP
  · intro hq
    obtain ⟨x, hx0, hxv⟩ := Bigon.SqueezeLeft.exists_map_eq hδ0 hc h1 haff
      (v := ((q.1.1 : ℝ) + 1) / 2) ⟨by linarith [q.1.1.2.1], by linarith [q.1.1.2.2]⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
    refine ⟨((⟨x, hxI⟩, q.1.2), q.2), (hR _ hx0.1).2 hq,
      Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
    show ((Bigon.stretch φ ((⟨x, hxI⟩, q.1.2), q.2)).1.1 : ℝ) =
      ((Bigon.IsCoproduct.half 1 q.1).1 : ℝ)
    rw [Bigon.SqueezeLeft.stretch_fst_coe hδ h1 hm haff, Bigon.half_one_fst]
    exact hxv

/-- **The right half of the squeezed set.**  If a subset of the thickened triangle is, read in
the thickened strip, the image under the stretching by the squeezing function of a set whose
points over the collar `x ≥ 1 - δ` are those whose second coordinate and height satisfy `P`, its
part over the right half consists of the points whose second coordinate and height satisfy
`P`. -/
theorem preimage_halfRight (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hc : Continuous φ) (h1 : φ 1 = 1)
    (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) → (p ∈ B ↔ P p.1.2 p.2))
    {A : Set (surface × ℝ)} (hA : incl '' A = Bigon.stretch φ '' B) :
    Prod.map halfRight id ⁻¹' A = {q : surface × ℝ | P (q.1 : Icc (0 : ℝ) 1 × ℝ).2 q.2} := by
  have key := preimage_half_one_image_stretch hδ0 hδ hc h1 hm haff hR
  ext q
  have e : incl (Prod.map halfRight id q) = Prod.map (Bigon.IsCoproduct.half 1) id (incl q) := rfl
  rw [mem_preimage, ← incl_injective.mem_set_image, hA, e, ← mem_preimage, key]
  rfl

end Halves

/-! ### The flat bands over the right collar -/

section Stack

variable {nD nU : ℕ}

/-- The levels of the lower bands over the right collar are at most `0`. -/
theorem level_nonpos {k : ℕ} (hk : k < nD) : (k : ℝ) + 1 - nD ≤ 0 := by
  have h : (k : ℝ) + 1 ≤ nD := by exact_mod_cast hk
  linarith

/-- The levels of the upper bands over the right collar are at least `1`. -/
theorem one_le_level {k : ℕ} (hk : nD ≤ k) : 1 ≤ (k : ℝ) + 1 - nD := by
  have h : (nD : ℝ) ≤ k := by exact_mod_cast hk
  linarith

variable (nD nU) in
/-- The flat bands over the right collar of a collared tangle, the `k`-th at the height `k` over
the level `k + 1 - nD`, are ribbons of a tangle of the model triangle. -/
theorem isRibbonFamily_collar :
    IsRibbonFamily (fun (_ : Fin (nD + nU)) t => t) (fun k _ => ((k : ℕ) : ℝ) + 1 - nD)
      (fun k _ => ((k : ℕ) : ℝ)) :=
  (Bigon.isRibbonFamily_heights fun k : Fin (nD + nU) => ((k : ℕ) : ℝ) + 1 - nD).triangle
    fun k _ _ _ h => by
      rcases lt_or_ge (k : ℕ) nD with hk | hk
      · linarith [level_nonpos hk]
      · linarith [one_le_level hk]

/-- The points of the flat bands over the right collar. -/
theorem mem_collar_bands (σ : Fin (nD + nU) → Bool → ℤˣ) (q : surface × ℝ) :
    q ∈ (ribbonTangle _ _ _ (isRibbonFamily_collar nD nU) σ).1.1 ↔
      ∃ k : ℕ, k < nD + nU ∧ (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (k : ℝ) + 1 - nD ∧
        |q.2 - k| ≤ 1 / 4 := by
  rw [mem_ribbonTangle_bands]
  constructor
  · rintro ⟨k, t, -, -, e2, e3⟩
    exact ⟨k, k.2, e2, e3⟩
  · rintro ⟨k, hk, e2, e3⟩
    exact ⟨⟨k, hk⟩, _, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, e2, e3⟩

/-- **The flat bands over the right collar are a stack.**  The tangle of the flat bands over the
right collar of a collared tangle is isotopic to the stack of its `nD` lower bands, as arcs to
the lower right edge, below its `nU` upper bands, as arcs to the upper right edge, with the same
states. -/
theorem isotopic_collar_stackTangle (σ : Fin (nD + nU) → Bool → ℤˣ) :
    (ribbonTangle _ _ _ (isRibbonFamily_collar nD nU) σ).IsotopicB
      (stackTangle (fun j => σ (Fin.castAdd nU j) false) (fun j => σ (Fin.castAdd nU j) true)
        (fun i => σ (Fin.natAdd nD i) false) (fun i => σ (Fin.natAdd nD i) true)) := by
  have hσ : Bigon.endLabels
      (Fin.append (fun j => σ (Fin.castAdd nU j) false) fun i => σ (Fin.natAdd nD i) false)
      (Fin.append (fun j => σ (Fin.castAdd nU j) true) fun i => σ (Fin.natAdd nD i) true) =
      σ := by
    funext k b
    cases b
    · exact congrFun (Fin.append_castAdd_natAdd (f := fun k => σ k false)) k
    · exact congrFun (Fin.append_castAdd_natAdd (f := fun k => σ k true)) k
  rw [stackTangle, hσ]
  refine isotopic_ribbonTangle_segment _ (isRibbonFamily_levelStack (stackLevel nD nU))
    (fun u hu => ?_) σ
  have e1 : (fun (_ : Fin (nD + nU)) (t : ℝ) => (1 - u) * t + u * t) = fun _ t => t := by
    funext _ t
    ring
  have e3 : (fun (k : Fin (nD + nU)) (_ : ℝ) => (1 - u) * ((k : ℕ) : ℝ) + u * ((k : ℕ) : ℝ)) =
      fun (k : Fin (nD + nU)) (_ : ℝ) => ((k : ℕ) : ℝ) := by
    funext k _
    ring
  rw [e1, e3]
  refine (Bigon.isRibbonFamily_heights fun k : Fin (nD + nU) =>
    (1 - u) * (((k : ℕ) : ℝ) + 1 - nD) + u * (![0, 1] : Fin 2 → ℝ) (stackLevel nD nU k)).triangle
    fun k _ _ _ => ?_
  induction k using Fin.addCases with
  | left j =>
    rw [stackLevel_castAdd, Fin.val_castAdd]
    have h1 := level_nonpos j.2
    have h2 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have h3 := mul_nonpos_of_nonneg_of_nonpos h2 h1
    simp only [Matrix.cons_val_zero, mul_zero, add_zero]
    linarith
  | right i =>
    rw [stackLevel_natAdd, Fin.val_natAdd]
    have h1 : (1 : ℝ) ≤ ((nD + (i : ℕ) : ℕ) : ℝ) + 1 - nD := one_le_level (Nat.le_add_right _ _)
    have h2 : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    linarith

end Stack

/-! ### The squeezed tangle is vertically transverse to the middle line -/

section Transverse

/-- A curve of the model triangle whose first coordinate has a non-zero derivative at a time
crosses the middle line transversally there. -/
theorem isTransverseAtB_midLine {γ : ℝ → surface} {t d : ℝ} (hd : d ≠ 0)
    (h : HasDerivAt (fun s => (((γ s : Icc (0 : ℝ) 1 × ℝ).1 : Icc (0 : ℝ) 1) : ℝ)) d t) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine γ t := by
  refine ⟨univ, Filter.univ_mem, fun z => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2, ?_, ?_, d, hd,
    ?_⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact ((h2.comp h1).comp contMDiff_subtype_val).contMDiffOn
  · ext z
    exact ⟨fun hz => ⟨mem_univ z, sub_eq_zero.2 ((mem_midLine_iff z).1 hz.1)⟩,
      fun hz => ⟨(mem_midLine_iff z).2 (sub_eq_zero.1 hz.2), mem_univ z⟩⟩
  · exact h.sub_const _

variable {δ : ℝ} {nL nD nU n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ} {φ : ℝ → ℝ}
  {c' : Fin n → ℝ × ℝ → surface × ℝ} {a' : Fin m → ℝ × ℝ → surface × ℝ}
  {TL : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface}

/-- **The closed components of a collared tangle stay off the right collar.**  A flat band over
the right collar is connected and reaches the right boundary line, so it does not meet a closed
component. -/
theorem closed_lt (hcol : IsCollaredParam δ nL nD nU c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (i : Fin n) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) : ((c i p).1.1 : ℝ) < 1 - δ := by
  have hqc : c i p ∈ bandSet c := ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩
  have hx01 := (c i p).1.1.2
  have hint : ∀ z ∈ bandSet c, ¬ ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) := by
    rintro z ⟨i', s, t, ht, rfl⟩ hz
    exact ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.1.2.2.2.2 i' s t ht) ((Bigon.mem_boundary_thickStrip_iff _).2 hz)
  have hcont : Continuous fun x : ℝ =>
      (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    (continuous_projIcc.prodMk continuous_const).prodMk continuous_const
  have hself : (((projIcc 0 1 zero_le_one ((c i p).1.1 : ℝ), (c i p).1.2), (c i p).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ) = c i p :=
    Prod.ext (Prod.ext (projIcc_val zero_le_one _) rfl) rfl
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨k, hk, hy, hh⟩ := (hcol.right _ hle).1 (Or.inl hqc)
  have hsub : (fun x : ℝ => (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ)) '' Icc ((c i p).1.1 : ℝ) 1 ⊆ bandSystemSet c a := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hcol.right _ ?_).2 ⟨k, hk, hy, hh⟩
    show 1 - δ ≤ ((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ)
    rw [projIcc_of_mem zero_le_one ⟨hx01.1.trans hx.1, hx.2⟩]
    exact hle.trans hx.1
  have h1 := Bigon.subset_bandSet_of_isPreconnected h
    (isPreconnected_Icc.image _ hcont.continuousOn) hsub ⟨_, left_mem_Icc.2 hx01.2, hself⟩ hqc
    ⟨1, right_mem_Icc.2 hx01.2, rfl⟩
  exact hint _ h1 (Or.inr (by simp))

/-- The first coordinate of the image of a point under the stretching of the thickened triangle
by a squeezing function. -/
theorem stretch_fst_coe (hδ : δ < 1 / 2) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) (p : surface × ℝ) :
    (((stretch φ p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
  have e := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ))
    (incl_stretch hm (Bigon.SqueezeLeft.map_zero hδ haff) h1 p)
  exact e.trans (Bigon.SqueezeLeft.stretch_fst_coe hδ h1 hm haff (incl p))

/-- **The squeezed tangle is vertically transverse to the middle line.**  The image of a
collared tangle of the model triangle under the stretching by the squeezing function meets the
middle line in the image of its right collar, where its bands are flat and cross the collar
vertically and transversally.  The tangle is given by a parametrisation `c'`, `a'` in the
thickened triangle which, read in the thickened strip, is the collared parametrisation `c`,
`a`. -/
theorem isVerticallyTransverse_midLine (hcol : IsCollaredParam δ nL nD nU c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) c' a')
    (hc' : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → incl (c' i p) = c i p)
    (ha' : ∀ j, ∀ p ∈ bandRect, incl (a' j p) = a j p)
    (hincl : incl '' bandSystemSet c' a' = bandSystemSet c a)
    (hdiff : Differentiable ℝ φ) (hd : ∀ x, 0 < deriv φ x) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) {Φ : ℝ → surface × ℝ → surface × ℝ}
    (hΦ : IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ) (hΦ1 : Φ 1 = stretch φ)
    (hTLb : TL.1.1 = stretch φ '' bandSystemSet c' a') (hTLe : TL.1.2 = bandEnds a' σ) :
    TL.IsVerticallyTransverse midLine := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpar := h'.comp_diffeotopy hΦ h11
  rw [hΦ1] at hpar
  have hends := h'.bandEnds_comp_diffeotopy hΦ h11 σ
  rw [hΦ1] at hends
  have hfst : ∀ p : surface × ℝ, (((stretch φ p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
      φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := stretch_fst_coe hcol.lt h1 hm haff
  have hmid : ∀ p : surface × ℝ, (stretch φ p).1 ∈ midLine →
      1 - δ < ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < 1 := by
    intro p hp
    have e : φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 / 2 := by
      rw [← hfst]
      exact (mem_midLine_iff _).1 hp
    constructor
    · by_contra hle
      have h2 := (Bigon.SqueezeLeft.map_le_iff hm haff).2 (not_lt.1 hle)
      rw [e] at h2
      linarith [hcol.pos]
    · refine lt_of_le_of_ne (p.1 : Icc (0 : ℝ) 1 × ℝ).1.2.2 fun hx => ?_
      rw [hx, h1] at e
      norm_num at e
  -- the stretching acts on the base points
  have hbase : ∀ q q' : surface × ℝ, q.1 = q'.1 → (stretch φ q).1 = (stretch φ q').1 := by
    intro q q' e
    simp only [stretch, incl, Bigon.stretch, e]
  refine ⟨n, m, fun i => stretch φ ∘ c' i, fun j => stretch φ ∘ a' j, σ, hpar, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext (hTLb.trans (TangleStack.bandSystemSet_comp _ _ _).symm)
      (hTLe.trans hends.symm)
  · intro i p hp hmem
    exfalso
    have h2 := closed_lt hcol h i hp
    rw [← hc' i p hp] at h2
    exact absurd h2 (not_lt.2 (hmid (c' i p) hmem).1.le)
  · intro j p hp hmem
    obtain ⟨hx1, hx2⟩ := hmid (a' j p) hmem
    have hap : ∀ q ∈ bandRect, ((a' j q).1 : Icc (0 : ℝ) 1 × ℝ) = (a j q).1 := fun q hq =>
      congrArg Prod.fst (ha' j q hq)
    have hah : ∀ q ∈ bandRect, (a' j q).2 = (a j q).2 := fun q hq =>
      congrArg Prod.snd (ha' j q hq)
    obtain ⟨hv1, hv2, d, hd0, hder⟩ := hcol.vertical j p hp
      (Or.inr ⟨by rw [← hap p hp]; exact hx1.le, by rw [← hap p hp]; exact hx2⟩)
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · refine hbase _ _ (Subtype.ext ?_)
      rw [hap (p.1, s) ⟨hp.1, hs⟩, hap p hp]
      exact hv1 s hs
    · refine hv2.congr fun s hs => ?_
      exact (hah (p.1, s) ⟨hp.1, hs⟩).symm
    · -- the parameter along the band is not that of an end
      have hp01 : p.1 ∈ Ioo (0 : ℝ) 1 := by
        have hnb : a j p ∉ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary
            ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
          rw [Bigon.mem_boundary_thickStrip_iff, ← hap p hp]
          rintro (e0 | e1)
          · linarith [hcol.lt]
          · linarith
        have hne := (not_congr (h.1.2.2.2.2.1 j p hp)).1 hnb
        exact ⟨lt_of_le_of_ne hp.1.1 fun e => hne (Or.inl e.symm),
          lt_of_le_of_ne hp.1.2 fun e => hne (Or.inr e)⟩
      have hφd : HasDerivAt φ (deriv φ ((a j (p.1, p.2)).1.1 : ℝ))
          ((a j (p.1, p.2)).1.1 : ℝ) := (hdiff _).hasDerivAt
      have hcomp := hφd.comp p.1 hder
      refine isTransverseAtB_midLine (mul_ne_zero (hd _).ne' hd0)
        (hcomp.congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hp01.1 hp01.2] with t ht
      show (((stretch φ (a' j (t, p.2))).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
        φ ((a j (t, p.2)).1.1 : ℝ)
      rw [hfst, hap (t, p.2) ⟨⟨ht.1.le, ht.2.le⟩, hp.2⟩]
  · intro p hp q hq hpc hqc hh
    rw [hTLb] at hp hq
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hpx := hmid p₀ hpc
    have hqx := hmid q₀ hqc
    have ex : ((p₀.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = (q₀.1 : Icc (0 : ℝ) 1 × ℝ).1 := by
      refine hm.injective ?_
      rw [← hfst, ← hfst]
      exact ((mem_midLine_iff _).1 hpc).trans ((mem_midLine_iff _).1 hqc).symm
    have hp₁ : incl p₀ ∈ bandSystemSet c a := hincl ▸ mem_image_of_mem incl hp₀
    have hq₁ : incl q₀ ∈ bandSystemSet c a := hincl ▸ mem_image_of_mem incl hq₀
    obtain ⟨k, -, hy, hk⟩ := (hcol.right (incl p₀) hpx.1.le).1 hp₁
    obtain ⟨k', -, hy', hk'⟩ := (hcol.right (incl q₀) hqx.1.le).1 hq₁
    have hh' : p₀.2 = q₀.2 := hh
    have hk2 : |q₀.2 - k| ≤ 1 / 4 := hh' ▸ hk
    have hkk := Bigon.SqueezeLeft.level_eq hk2 hk'
    have hy2 : (p₀.1 : Icc (0 : ℝ) 1 × ℝ).2 = (q₀.1 : Icc (0 : ℝ) 1 × ℝ).2 :=
      hy.trans (hkk ▸ hy'.symm)
    have hpq : p₀ = q₀ := Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ex) hy2)) hh'
    rw [hpq]

end Transverse

end SqueezeLeft

section Collar

variable {R : Type*} [CommRing R] {r : Rˣ} {δ : ℝ} {nL nD nU n m : ℕ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {σ : Fin m → Bool → ℤˣ} {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface}
  {Δ : StatedSkein orientation R r →ₗ[R]
    StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r}

/-- **The coaction of a collared stated tangle, squeezed to the left.**  Let `T₁` be a stated
tangle of the model triangle which, read in the thickened strip, has a collared parametrisation
`c`, `a` with the states `σ`.  The coaction of the middle line sends the class of `T₁` to a
combination of tensors whose second factor is the class of a stack of lower arcs below upper
arcs.  It is computed on the image of `T₁` under `stretch (squeezeLeft δ)`, which is isotopic to
`T₁` and vertically transverse to the middle line: the right half of the image consists of the
flat bands over the right collar, a tangle isotopic to a stack. -/
theorem IsCollaredParam.midCoaction_mem_span_stack (hcol : IsCollaredParam δ nL nD nU c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl '' T₁.1.1 = bandSystemSet c a) (hT' : ∀ l, incl '' T₁.1.2 l = bandEnds a σ l)
    (hΔ : IsMidCoaction R r Δ) :
    Δ (StatedSkein.mk orientation R r T₁) ∈ Submodule.span R
      {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein orientation R r |
        ∃ (x : StatedSkein Bigon.orientation R r) (n m : ℕ) (ηD μD : Fin n → ℤˣ)
          (ηU μU : Fin m → ℤˣ),
          z = x ⊗ₜ[R] StatedSkein.mk orientation R r (stackTangle ηD μD ηU μU)} := by
  obtain ⟨hφ, h0, h1, hd, hm, haff⟩ := Bigon.squeezeLeft_spec hcol.pos (by linarith [hcol.lt])
  obtain ⟨c', a', h', hT₁, hc', ha'⟩ := exists_param_of_incl h hT hT'
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isInteriorDiffeotopy_stretch hφ h0 h1 hd
  obtain ⟨TL, hiso, hTLb, hTLe⟩ := T₁.exists_isotopicB_image hΦ
  rw [hΦ1] at hTLb
  have hB : T₁.1.1 = bandSystemSet c' a' := congrArg Prod.fst hT₁
  have hvert : TL.IsVerticallyTransverse midLine :=
    SqueezeLeft.isVerticallyTransverse_midLine hcol h h' hc' ha' (hB ▸ hT)
      (hφ.differentiable (by simp)) hd h1 hm haff hΦ hΦ1 (by rw [hTLb, hB])
      (by rw [hTLe]; exact congrArg Prod.snd hT₁)
  have hTLi : incl '' TL.1.1 = Bigon.stretch (Bigon.squeezeLeft δ) '' bandSystemSet c a := by
    rw [hTLb, ← hT, image_image, image_image]
    exact image_congr fun p _ => incl_stretch hm h0 h1 p
  rw [StatedSkein.mk_eq_of_isotopic hiso, hΔ TL hvert]
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun q => ?_
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun hq => ?_
  -- the right piece consists of the flat bands over the right collar
  have hB2 : q.2.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) fun j : Fin (nD + nU) =>
      ribbonBand (fun t => t) (fun _ => ((j : ℕ) : ℝ) + 1 - nD) fun _ => ((j : ℕ) : ℝ) := by
    rw [hq.2.2.1, SqueezeLeft.preimage_halfRight
      (P := fun y s => ∃ k : ℕ, k < nD + nU ∧ y = (k : ℝ) + 1 - nD ∧ |s - k| ≤ 1 / 4)
      hcol.pos hcol.lt hφ.continuous h1 hm haff hcol.right hTLi]
    ext p
    exact (SqueezeLeft.mem_collar_bands (fun _ _ => 1) p).symm
  obtain ⟨σ₁, hσ₁⟩ := q.2.exists_labels_of_bands_eq
    ((SqueezeLeft.isRibbonFamily_collar nD nU).isTangleParam _) hB2
  have hq2 : q.2 = ribbonTangle _ _ _ (SqueezeLeft.isRibbonFamily_collar nD nU) σ₁ :=
    Subtype.ext (Prod.ext hB2 hσ₁)
  rw [hq2, StatedSkein.mk_eq_of_isotopic (SqueezeLeft.isotopic_collar_stackTangle σ₁)]
  exact Submodule.subset_span ⟨_, _, _, _, _, _, _, rfl⟩

end Collar

end BigonTriangle

end Skein
