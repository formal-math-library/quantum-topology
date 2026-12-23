/-
The coaction of the middle line on a collared stated tangle of the strip without points of its
right edge, computed after squeezing the tangle into the left half.
-/
import Canon.Lemmas.Skein.BigonTriangleSqueezeLeft
import Canon.Lemmas.Skein.NotchedStrip.CollarDefs
import Canon.Lemmas.Skein.NotchedStrip.MidCoaction
import Canon.Lemmas.Skein.NotchedStrip.Stretch

/-!
# The state sum of a collared tangle of the notched strip squeezed to the left

Let `N` be a closed set of real numbers and `T₁` a stated tangle of the strip `[0, 1] × ℝ`
without the points `(1, y)`, `y ∈ N` (`Skein.NotchedStrip.surface N`), which is collared for
`N`: over the collar `x ≥ 1 - δ` of the right boundary line it consists of the flat bands at the
heights `k < nR` over the levels `y = Y k`, none of which is removed.  The stretching of the
strip by the function `Skein.Bigon.squeezeLeft δ` squeezes the part of `T₁` over `x ≤ 1 - δ`
into the left half and stretches the right collar over the right half.  The image is isotopic
to `T₁`, it is vertically transverse to the middle line, and its part in the right half consists
of flat bands: it is the stack of the arcs across the strip at the levels `Y k`
(`Skein.NotchedStrip.flatStack`).  So the coaction of the middle line sends the class of `T₁` to
a combination of tensors whose second factor is the class of a stack of arcs.

## Main results

* `Skein.NotchedStrip.IsCollaredParam.midCoaction_mem_span_flatStack`: the coaction of the
  middle line sends the class of a collared tangle into the span of the tensors whose second
  factor is the class of a stack of arcs.

The lemmas of the namespace `Skein.NotchedStrip.SqueezeLeft` are the steps of the proof: the
part of the squeezed tangle in the right half (`preimage_halfRight`) and the vertical
transversality of the squeezed tangle to the middle line (`isVerticallyTransverse_midLine`).
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein.NotchedStrip

namespace SqueezeLeft

/-! ### The right half of the squeezed tangle -/

section Halves

variable {N : TopologicalSpace.Closeds ℝ} {δ : ℝ} {φ : ℝ → ℝ}
  {B : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {P : ℝ → ℝ → Prop}

/-- **The right half of the squeezed set.**  If a subset of the thickened surface is, read in
the thickened strip, the image under the stretching by the squeezing function of a set whose
points over the collar `x ≥ 1 - δ` are those whose second coordinate and height satisfy `P`, its
part over the right half consists of the points whose second coordinate and height satisfy
`P`. -/
theorem preimage_halfRight (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hc : Continuous φ) (h1 : φ 1 = 1)
    (hm : StrictMono φ) (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2)
    (hR : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) → (p ∈ B ↔ P p.1.2 p.2))
    {A : Set (surface N × ℝ)} (hA : incl N '' A = Bigon.stretch φ '' B) :
    Prod.map (halfRight N) id ⁻¹' A =
      {q : surface N × ℝ | P (q.1 : Icc (0 : ℝ) 1 × ℝ).2 q.2} := by
  have key := BigonTriangle.SqueezeLeft.preimage_half_one_image_stretch hδ0 hδ hc h1 hm haff hR
  ext q
  have e : incl N (Prod.map (halfRight N) id q) =
      Prod.map (Bigon.IsCoproduct.half 1) id (incl N q) := rfl
  rw [mem_preimage, ← incl_injective.mem_set_image, hA, e, ← mem_preimage, key]
  rfl

end Halves

/-! ### The squeezed tangle is vertically transverse to the middle line -/

section Transverse

variable {N : TopologicalSpace.Closeds ℝ}

/-- A curve of the surface whose first coordinate has a non-zero derivative at a time crosses
the middle line transversally there. -/
theorem isTransverseAtB_midLine {γ : ℝ → surface N} {t d : ℝ} (hd : d ≠ 0)
    (h : HasDerivAt (fun s => (((γ s : Icc (0 : ℝ) 1 × ℝ).1 : Icc (0 : ℝ) 1) : ℝ)) d t) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (midLine N) γ t := by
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

variable {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ} {φ : ℝ → ℝ}
  {c' : Fin n → ℝ × ℝ → surface N × ℝ} {a' : Fin m → ℝ × ℝ → surface N × ℝ}
  {TL : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}

/-- **The closed components of a collared tangle stay off the right collar.**  A flat band over
the right collar is connected and reaches the right boundary line, so it does not meet a closed
component. -/
theorem closed_lt (hcol : IsCollaredParam N δ nL nR Y c a)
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

/-- The first coordinate of the image of a point under the stretching of the thickened surface
by a squeezing function. -/
theorem stretch_fst_coe (hδ : δ < 1 / 2) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) (p : surface N × ℝ) :
    (((stretch N φ p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
      φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
  have e := congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ))
    (incl_stretch hm (Bigon.SqueezeLeft.map_zero hδ haff) h1 p)
  exact e.trans (Bigon.SqueezeLeft.stretch_fst_coe hδ h1 hm haff (incl N p))

/-- **The squeezed tangle is vertically transverse to the middle line.**  The image of a
collared tangle of the surface under the stretching by the squeezing function meets the middle
line in the image of its right collar, where its bands are flat and cross the collar vertically
and transversally.  The tangle is given by a parametrisation `c'`, `a'` in the thickened surface
which, read in the thickened strip, is the collared parametrisation `c`, `a`. -/
theorem isVerticallyTransverse_midLine (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N))
      c' a')
    (hc' : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → incl N (c' i p) = c i p)
    (ha' : ∀ j, ∀ p ∈ bandRect, incl N (a' j p) = a j p)
    (hincl : incl N '' bandSystemSet c' a' = bandSystemSet c a)
    (hdiff : Differentiable ℝ φ) (hd : ∀ x, 0 < deriv φ x) (h1 : φ 1 = 1) (hm : StrictMono φ)
    (haff : ∀ x, x ≤ 1 - δ → φ x = x / 2) {Φ : ℝ → surface N × ℝ → surface N × ℝ}
    (hΦ : IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ)
    (hΦ1 : Φ 1 = stretch N φ)
    (hTLb : TL.1.1 = stretch N φ '' bandSystemSet c' a') (hTLe : TL.1.2 = bandEnds a' σ) :
    TL.IsVerticallyTransverse (midLine N) := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpar := h'.comp_diffeotopy hΦ h11
  rw [hΦ1] at hpar
  have hends := h'.bandEnds_comp_diffeotopy hΦ h11 σ
  rw [hΦ1] at hends
  have hfst : ∀ p : surface N × ℝ, (((stretch N φ p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
      φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := stretch_fst_coe hcol.lt h1 hm haff
  have hmid : ∀ p : surface N × ℝ, (stretch N φ p).1 ∈ midLine N →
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
  have hbase : ∀ q q' : surface N × ℝ, q.1 = q'.1 →
      (stretch N φ q).1 = (stretch N φ q').1 := by
    intro q q' e
    simp only [stretch, incl, Bigon.stretch, e]
  refine ⟨n, m, fun i => stretch N φ ∘ c' i, fun j => stretch N φ ∘ a' j, σ, hpar, ?_, ?_, ?_,
    ?_⟩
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
      show (((stretch N φ (a' j (t, p.2))).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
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
    have hp₁ : incl N p₀ ∈ bandSystemSet c a := hincl ▸ mem_image_of_mem (incl N) hp₀
    have hq₁ : incl N q₀ ∈ bandSystemSet c a := hincl ▸ mem_image_of_mem (incl N) hq₀
    obtain ⟨k, -, hy, hk⟩ := (hcol.right (incl N p₀) hpx.1.le).1 hp₁
    obtain ⟨k', -, hy', hk'⟩ := (hcol.right (incl N q₀) hqx.1.le).1 hq₁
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

variable {N : TopologicalSpace.Closeds ℝ} {R : Type*} [CommRing R] {r : Rˣ} {δ : ℝ}
  {nL nR n m : ℕ} {Y : ℕ → ℝ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
  {Δ : StatedSkein (orientation N) R r →ₗ[R]
    StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r}

/-- **The coaction of a collared stated tangle, squeezed to the left.**  Let `T₁` be a stated
tangle of the strip without the points `(1, y)`, `y ∈ N`, which, read in the thickened strip,
has a parametrisation `c`, `a` collared for `N` with the states `σ`.  The coaction of the middle
line sends the class of `T₁` to a combination of tensors whose second factor is the class of a
stack of arcs across the strip at levels that are not removed.  It is computed on the image of
`T₁` under `stretch N (squeezeLeft δ)`, which is isotopic to `T₁` and vertically transverse to
the middle line: the right half of the image consists of the flat bands over the right collar,
the `k`-th at the height `k` over the level `Y k`, which is the stack of the arcs at the levels
`Y k`. -/
theorem IsCollaredParam.midCoaction_mem_span_flatStack (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl N '' T₁.1.1 = bandSystemSet c a)
    (hT' : ∀ l, incl N '' T₁.1.2 l = bandEnds a σ l) (hΔ : IsMidCoaction N R r Δ) :
    Δ (StatedSkein.mk (orientation N) R r T₁) ∈ Submodule.span R
      {z : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r |
        ∃ (x : StatedSkein Bigon.orientation R r) (n : ℕ) (y : Fin n → ℝ) (hy : ∀ k, y k ∉ N)
          (σ : Fin n → Bool → ℤˣ),
          z = x ⊗ₜ[R] StatedSkein.mk (orientation N) R r (flatStack N y hy σ)} := by
  obtain ⟨hφ, h0, h1, hd, hm, haff⟩ := Bigon.squeezeLeft_spec hcol.pos (by linarith [hcol.lt])
  obtain ⟨c', a', h', hT₁, hc', ha'⟩ := exists_param_of_incl h hT hT'
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isInteriorDiffeotopy_stretch (N := N) hφ h0 h1 hd
  obtain ⟨TL, hiso, hTLb, hTLe⟩ := T₁.exists_isotopicB_image hΦ
  rw [hΦ1] at hTLb
  have hB : T₁.1.1 = bandSystemSet c' a' := congrArg Prod.fst hT₁
  have hvert : TL.IsVerticallyTransverse (midLine N) :=
    SqueezeLeft.isVerticallyTransverse_midLine hcol h h' hc' ha' (hB ▸ hT)
      (hφ.differentiable (by simp)) hd h1 hm haff hΦ hΦ1 (by rw [hTLb, hB])
      (by rw [hTLe]; exact congrArg Prod.snd hT₁)
  have hTLi : incl N '' TL.1.1 =
      Bigon.stretch (Bigon.squeezeLeft δ) '' bandSystemSet c a := by
    rw [hTLb, ← hT, image_image, image_image]
    exact image_congr fun p _ => incl_stretch hm h0 h1 p
  rw [StatedSkein.mk_eq_of_isotopic hiso, hΔ TL hvert]
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun q => ?_
  refine finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) fun hq => ?_
  -- the right piece consists of the flat bands over the right collar
  have hy : ∀ k : Fin nR, Y k ∉ N := fun k => hcol.notMem k k.2
  have hB2 : q.2.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) fun j : Fin nR =>
      ribbonBand N (fun t => t) (fun _ => Y j) fun _ => ((j : ℕ) : ℝ) := by
    rw [hq.2.2.1, SqueezeLeft.preimage_halfRight
      (P := fun y s => ∃ k : ℕ, k < nR ∧ y = Y k ∧ |s - k| ≤ 1 / 4)
      hcol.pos hcol.lt hφ.continuous h1 hm haff hcol.right hTLi]
    ext p
    refine Iff.trans ?_ (mem_flatStack_bands hy (fun _ _ => (1 : ℤˣ)) p).symm
    exact ⟨fun ⟨k, hk, e2, e3⟩ => ⟨⟨k, hk⟩, e2, e3⟩, fun ⟨k, e2, e3⟩ => ⟨k, k.2, e2, e3⟩⟩
  obtain ⟨σ₁, hσ₁⟩ := q.2.exists_labels_of_bands_eq
    ((isRibbonFamily_flatStack hy).isTangleParam _) hB2
  have hq2 : q.2 = flatStack N (fun k : Fin nR => Y k) hy σ₁ :=
    Subtype.ext (Prod.ext hB2 hσ₁)
  rw [hq2]
  exact Submodule.subset_span ⟨_, _, _, _, _, rfl⟩

end Collar

end Skein.NotchedStrip
