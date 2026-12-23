import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Arcs

/-!
# Arcs given in a chart

Arcs in the slab between two heights of a chart give arcs in the unit slab. Two systems of arcs,
each followed by a map of space, have one type when in every knot that meets the slab in lines
they give knots that are isotopic near the slab. A family of arcs that avoids the closed set off
which the map is a smooth embedding joins systems of one type.

## Main definitions

* `Canon.PlaneMotion.toSlab`, `Canon.PlaneMotion.ofSlab`: the change of the heights;
* `Canon.PlaneMotion.chartArcs`: arcs of the unit slab from arcs of a chart;
* `Canon.PlaneMotion.SameType`: systems of arcs, with maps, that give knots isotopic near the
  slab.

## Main results

* `Canon.PlaneMotion.isArcs_chartArcs`, `Canon.PlaneMotion.sameType_of_family`
* `Canon.PlaneMotion.MeetsInLines.replace_curve_eq_comp`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Unit heights become the heights between `lo` and `hi`. -/
def toSlab (lo hi : ℝ) (p : V) : V := !₂[p 0, p 1, lo + (hi - lo) * p 2]

/-- The heights between `lo` and `hi` become unit heights. -/
def ofSlab (lo hi : ℝ) (p : V) : V := !₂[p 0, p 1, (p 2 - lo) / (hi - lo)]

/-- A map in the heights between `lo` and `hi`, read in unit heights. -/
def slabConj (lo hi : ℝ) (ψ : V → V) : V → V := ofSlab lo hi ∘ ψ ∘ toSlab lo hi

/-- Arcs of the slab between `lo` and `hi`, read in unit heights. -/
def chartArcs (lo hi : ℝ) (c : ℂ → ℝ → V) (q : ℂ) (z : ℝ) : V :=
  ofSlab lo hi (c q (lo + (hi - lo) * z))

/-- The two systems of arcs, followed by the two maps, give knots that are isotopic near the
slab. -/
structure SameType (C S : Set ℂ) (ψ ψ' : V → V) (A A' : ℂ → ℝ → V) : Prop where
  left : IsArcs C S A
  right : IsArcs C S A'
  isotopicNear : ∀ (K : Knot) (h : MeetsInLines K C S), ∃ K₀ K₁ : Knot,
    K₀.curve = ψ ∘ (h.replace left).curve ∧ K₁.curve = ψ' ∘ (h.replace right).curve ∧
      K₀.IsotopicNear (slab C) K₁

variable {C S : Set ℂ} {ψ ψ' ψ'' : V → V} {A A' A'' : ℂ → ℝ → V}

theorem SameType.symm (h : SameType C S ψ ψ' A A') : SameType C S ψ' ψ A' A where
  left := h.right
  right := h.left
  isotopicNear K hK := by
    obtain ⟨K₀, K₁, e₀, e₁, e⟩ := h.isotopicNear K hK
    exact ⟨K₁, K₀, e₁, e₀, e.symm⟩

theorem SameType.trans (h : SameType C S ψ ψ' A A') (h' : SameType C S ψ' ψ'' A' A'') :
    SameType C S ψ ψ'' A A'' where
  left := h.left
  right := h'.right
  isotopicNear K hK := by
    obtain ⟨K₀, K₁, e₀, e₁, e⟩ := h.isotopicNear K hK
    obtain ⟨L₀, L₁, f₀, f₁, f⟩ := h'.isotopicNear K hK
    exact ⟨K₀, L₁, e₀, f₁, e.trans ((Knot.IsotopicNear.of_curve_eq (e₁.trans f₀.symm)).trans f)⟩

/-- A map that fixes the outside of the slab carries the knot to the knot with the images of the
lines as arcs. -/
theorem MeetsInLines.replace_curve_eq_comp {K : Knot} (h : MeetsInLines K C S)
    (hA : IsArcs C S A) {Φ : V → V} (hfix : ∀ p ∉ slab C, Φ p = p)
    (hline : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, Φ (point q z) = A q z) :
    (h.replace hA).curve = Φ ∘ K.curve := by
  funext t
  simp only [replace_curve, comp_apply]
  by_cases ht : K.curve t ∈ slab C
  · rw [replaceCurve_of_mem ht, ← hline _ (h.shadow_mem ht) _ ht.2, point_shadow]
  · rw [replaceCurve_of_notMem ht, hfix _ ht]

variable {lo hi : ℝ}

@[simp] lemma toSlab_apply_two (p : V) : toSlab lo hi p 2 = lo + (hi - lo) * p 2 := by
  simp [toSlab]

@[simp] lemma ofSlab_apply_two (p : V) : ofSlab lo hi p 2 = (p 2 - lo) / (hi - lo) := by
  simp [ofSlab]

@[simp] lemma shadow_toSlab (p : V) : shadow (toSlab lo hi p) = shadow p := by
  simp [shadow, toSlab]

@[simp] lemma shadow_ofSlab (p : V) : shadow (ofSlab lo hi p) = shadow p := by
  simp [shadow, ofSlab]

lemma contDiff_toSlab : ContDiff ℝ ∞ (toSlab lo hi) :=
  contDiff_euclidean.2 fun i => by
    have h := fun j => (EuclideanSpace.proj (𝕜 := ℝ) (j : Fin 3)).contDiff (n := (∞ : WithTop ℕ∞))
    fin_cases i <;> simp [toSlab]
    exacts [h 0, h 1, contDiff_const.add (contDiff_const.mul (h 2))]

lemma contDiff_ofSlab : ContDiff ℝ ∞ (ofSlab lo hi) :=
  contDiff_euclidean.2 fun i => by
    have h := fun j => (EuclideanSpace.proj (𝕜 := ℝ) (j : Fin 3)).contDiff (n := (∞ : WithTop ℕ∞))
    fin_cases i <;> simp [ofSlab]
    exacts [h 0, h 1, ((h 2).sub contDiff_const).div_const _]

variable (hlo : lo < hi)
include hlo

lemma toSlab_ofSlab (p : V) : toSlab lo hi (ofSlab lo hi p) = p := by
  have := (sub_pos.2 hlo).ne'
  ext i
  fin_cases i <;> simp [toSlab, ofSlab, mul_div_cancel₀ _ this]

lemma ofSlab_toSlab (p : V) : ofSlab lo hi (toSlab lo hi p) = p := by
  have := (sub_pos.2 hlo).ne'
  ext i
  fin_cases i <;> simp [toSlab, ofSlab, this]

lemma injective_toSlab : Injective (toSlab lo hi) :=
  LeftInverse.injective (ofSlab_toSlab hlo)

lemma injective_ofSlab : Injective (ofSlab lo hi) :=
  LeftInverse.injective (toSlab_ofSlab hlo)

lemma injective_fderiv_toSlab (p : V) : Injective (fderiv ℝ (toSlab lo hi) p) := by
  refine LeftInverse.injective (g := fderiv ℝ (ofSlab lo hi) (toSlab lo hi p)) fun v => ?_
  have := congrArg (fun f => fderiv ℝ f p v)
    (show ofSlab lo hi ∘ toSlab lo hi = id from funext (ofSlab_toSlab hlo))
  simpa [fderiv_comp p (contDiff_ofSlab.differentiable (by simp) _)
    (contDiff_toSlab.differentiable (by simp) _)] using this

lemma injective_fderiv_ofSlab (p : V) : Injective (fderiv ℝ (ofSlab lo hi) p) := by
  refine LeftInverse.injective (g := fderiv ℝ (toSlab lo hi) (ofSlab lo hi p)) fun v => ?_
  have := congrArg (fun f => fderiv ℝ f p v)
    (show toSlab lo hi ∘ ofSlab lo hi = id from funext (toSlab_ofSlab hlo))
  simpa [fderiv_comp p (contDiff_toSlab.differentiable (by simp) _)
    (contDiff_ofSlab.differentiable (by simp) _)] using this

/-- A map that is a smooth embedding off a closed set is one in unit heights, off the preimage. -/
theorem slabConj_props {Z : Set V} (hψ : ContDiffOn ℝ ∞ ψ Zᶜ) (hinj : InjOn ψ Zᶜ)
    (hd : ∀ x ∈ Zᶜ, Injective (fderiv ℝ ψ x)) (hZ : IsClosed Z) :
    ContDiffOn ℝ ∞ (slabConj lo hi ψ) (toSlab lo hi ⁻¹' Z)ᶜ ∧
      InjOn (slabConj lo hi ψ) (toSlab lo hi ⁻¹' Z)ᶜ ∧
      ∀ x ∈ (toSlab lo hi ⁻¹' Z)ᶜ, Injective (fderiv ℝ (slabConj lo hi ψ) x) := by
  refine ⟨contDiff_ofSlab.comp_contDiffOn
      (hψ.comp contDiff_toSlab.contDiffOn fun _ h => h), fun x hx y hy e =>
      injective_toSlab hlo (hinj hx hy (injective_ofSlab hlo e)), fun x hx => ?_⟩
  have h1 : DifferentiableAt ℝ ψ (toSlab lo hi x) :=
    (hψ.contDiffAt (hZ.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  rw [slabConj, fderiv_comp x (contDiff_ofSlab.differentiable (by simp) _)
    (h1.comp x (contDiff_toSlab.differentiable (by simp) x)),
    fderiv_comp x h1 (contDiff_toSlab.differentiable (by simp) x)]
  exact (injective_fderiv_ofSlab hlo _).comp ((hd _ hx).comp (injective_fderiv_toSlab hlo x))

/-- Regular disjoint arcs of the chart that continue the lines are arcs of the unit slab. -/
theorem isArcs_chartArcs {c : ℂ → ℝ → V} (hsm : ∀ q ∈ S, ContDiff ℝ ∞ (c q))
    (hends : ∀ q ∈ S, ∀ u ∉ Ioo lo hi, c q u = point q u)
    (hmem : ∀ q ∈ S, ∀ u ∈ Icc lo hi, shadow (c q u) ∈ C ∧ c q u 2 ∈ Icc lo hi)
    (hd : ∀ q ∈ S, ∀ u ∈ Ioo lo hi, deriv (c q) u ≠ 0)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, ∀ u ∈ Icc lo hi, ∀ u' ∈ Icc lo hi,
      c q u = c q' u' → q = q' ∧ u = u') :
    IsArcs C S (chartArcs lo hi c) := by
  have hw := sub_pos.2 hlo
  have hmap : ∀ z ∈ Icc (0 : ℝ) 1, lo + (hi - lo) * z ∈ Icc lo hi := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hin : ∀ z ∈ Ioo (0 : ℝ) 1, lo + (hi - lo) * z ∈ Ioo lo hi := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hu : ContDiff ℝ ∞ fun z : ℝ => lo + (hi - lo) * z :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨fun q hq => contDiff_ofSlab.comp ((hsm q hq).comp hu), fun q hq z hz => ?_,
    fun q hq z hz => ?_, fun q hq z hz h0 => ?_, fun q hq q' hq' z hz z' hz' e => ?_⟩
  · rw [chartArcs, hends q hq _ fun h => hz
      ⟨by nlinarith [h.1], by nlinarith [h.2]⟩]
    ext i
    fin_cases i <;> simp [ofSlab, point, hw.ne']
  · obtain ⟨h1, h2⟩ := hmem q hq _ (hmap z hz)
    refine ⟨by simpa [chartArcs] using h1, ?_⟩
    simp only [chartArcs, ofSlab_apply_two, mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw]
    constructor <;> linarith [h2.1, h2.2]
  · have h1 : HasDerivAt (fun w => c q (lo + (hi - lo) * w))
        ((hi - lo) • deriv (c q) (lo + (hi - lo) * z)) z :=
      ((hsm q hq).differentiable (by simp) _).hasDerivAt.scomp z
        (by simpa using ((hasDerivAt_id z).const_mul (hi - lo)).const_add lo)
    have h2 : HasDerivAt (chartArcs lo hi c q) _ z :=
      ((contDiff_ofSlab (lo := lo) (hi := hi)).differentiable (by simp)
        (c q (lo + (hi - lo) * z))).hasFDerivAt.comp_hasDerivAt z h1
    refine (smul_ne_zero hw.ne' (hd q hq _ (hin z hz))) ?_
    refine injective_fderiv_ofSlab hlo (c q (lo + (hi - lo) * z)) ?_
    rw [map_zero, ← h2.deriv]
    exact h0
  · obtain ⟨e1, e2⟩ := hinj q hq q' hq' _ (hmap z hz) _ (hmap z' hz') (injective_ofSlab hlo e)
    exact ⟨e1, by nlinarith⟩

/-- A smooth family of arcs of the chart that avoids the closed set `Z` joins systems of one type,
for a map that is a smooth embedding off `Z` and the identity off the slab over `C` between `lo`
and `hi`; the lines outside the slab avoid `Z` if it lies in that slab. -/
theorem sameType_of_family {c : ℝ → ℂ → ℝ → V} {Z : Set V} (hZ : IsClosed Z)
    (hZC : ∀ p ∈ Z, shadow p ∈ C ∧ p 2 ∈ Icc lo hi) (hψ : ContDiffOn ℝ ∞ ψ Zᶜ)
    (hinj : InjOn ψ Zᶜ) (hd : ∀ x ∈ Zᶜ, Injective (fderiv ℝ ψ x))
    (hfix : ∀ p, ¬(shadow p ∈ C ∧ p 2 ∈ Icc lo hi) → ψ p = p)
    (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => c x.1 q x.2)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs C S (chartArcs lo hi (c s)))
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ u ∈ Icc lo hi, c s q u ∉ Z) :
    SameType C S (slabConj lo hi ψ) (slabConj lo hi ψ) (chartArcs lo hi (c 0))
      (chartArcs lo hi (c 1)) := by
  obtain ⟨h1, h2, h3⟩ := slabConj_props hlo hψ hinj hd hZ
  have hw := sub_pos.2 hlo
  refine ⟨hA 0 (by simp), hA 1 (by simp), fun K h => ?_⟩
  set U : Set V := (toSlab lo hi ⁻¹' Z)ᶜ
  have hU : IsOpen U := (hZ.preimage contDiff_toSlab.continuous).isOpen_compl
  have hout : range K.curve \ slab C ⊆ U := fun p hp hm => by
    obtain ⟨e1, e2⟩ := hZC _ hm
    refine hp.2 ⟨by simpa using e1, ?_⟩
    simp only [toSlab_apply_two, mem_Icc] at e2
    exact ⟨by nlinarith [e2.1], by nlinarith [e2.2]⟩
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1,
      chartArcs lo hi (c s) q z ∈ U := fun s hs q hq z hz hm => by
    simp only [mem_preimage, chartArcs, toSlab_ofSlab hlo] at hm
    exact hav s hs q hq _ ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩ hm
  have hex : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      ∃ K' : Knot, K'.curve = slabConj lo hi ψ ∘ (h.replace (hA s hs)).curve := fun s hs =>
    Knot.exists_curve_eq_comp hU h1 h2 h3 _ <| by
      rw [h.range_replace]
      exact union_subset hout (iUnion₂_subset fun q hq => image_subset_iff.2 (hin s hs q hq))
  have hkeep : MapsTo (slabConj lo hi ψ) (slab C ∩ U) (slab C) := fun p ⟨hp, hpU⟩ => by
    by_contra hn
    have hb : ¬(shadow (ψ (toSlab lo hi p)) ∈ C ∧ ψ (toSlab lo hi p) 2 ∈ Icc lo hi) :=
      fun hm => hn ⟨by simpa [slabConj] using hm.1, by
        simp only [slabConj, comp_apply, ofSlab_apply_two, mem_Icc, le_div_iff₀ hw,
          div_le_iff₀ hw]
        constructor <;> linarith [hm.2.1, hm.2.2]⟩
    -- a point sent out of the slab would be sent to a fixed point
    have e : ψ (toSlab lo hi p) = toSlab lo hi p := hinj (fun hm => hb (hZC _ hm)) hpU (hfix _ hb)
    exact hn (by rwa [slabConj, comp_apply, comp_apply, e, ofSlab_toSlab hlo])
  obtain ⟨K₀, e₀⟩ := hex 0 (by simp)
  obtain ⟨K₁, e₁⟩ := hex 1 (by simp)
  refine ⟨K₀, K₁, e₀, e₁, h.isotopicNear_comp_replace_family
    (A := fun s => chartArcs lo hi (c s)) (fun q hq => ?_) hA hU h1 h2 h3 hout hin hkeep e₀ e₁⟩
  exact contDiff_ofSlab.comp ((hsm q hq).comp
    (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))))

end Canon.PlaneMotion
