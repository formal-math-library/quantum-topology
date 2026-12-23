/-
Sub-bands of a family of parametrised bands.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Sub-bands of a family of bands

A family of bands in a manifold `M` is given by maps `b i : ℝ × ℝ → M`; the first variable runs
along the band and has period `1`, the second runs across it and is restricted to a width set
`W ⊆ ℝ`.  The conditions making such a family a system of pairwise disjoint embedded annuli are
spelled out here as hypotheses, so that the results apply to every predicate of that shape.

The main result says that narrower bands cut lengthwise out of the bands of such a family, by
reparametrisations of the width variable that are affine with nonzero slope, form such a family
again as soon as they are pairwise disjoint.

## Main results

* `Skein.bandConditions_comp_widthAffine`: the five band conditions pass to a family of
  lengthwise sub-bands.
* `Skein.subBandFamily`, `Skein.bandConditions_subBandFamily`, `Skein.setOf_subBandFamily`: the
  sub-bands of a finite band family cut out by pairwise disjoint closed intervals of widths
  satisfy the band conditions, and sweep out the union of the corresponding strips.
* `Skein.exists_deformation_subBandFamily`: two such systems of sub-bands in the same order are
  joined by a smooth family of band systems.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The reparametrisation `(s, t) ↦ (s, c + r * t)` of the plane: the identity in the first
variable and affine in the second. -/
def widthAffine (c r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, c + r * p.2)

@[simp]
theorem widthAffine_apply (c r s t : ℝ) : widthAffine c r (s, t) = (s, c + r * t) :=
  rfl

theorem hasFDerivAt_widthAffine (c r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (widthAffine c r)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul r).const_add c)

theorem contDiff_widthAffine (c r : ℝ) : ContDiff ℝ ∞ (widthAffine c r) := by
  unfold widthAffine
  fun_prop

theorem injective_fderiv_widthAffine {r : ℝ} (hr : r ≠ 0) :
    Function.Injective
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ huv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', FunLike.coe_smul,
    ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Prod.mk.injEq] at huv
  exact Prod.ext huv.1 (mul_left_cancel₀ hr huv.2)

/-- Precomposition with an affine change of the width variable of nonzero slope keeps the
differential injective. -/
theorem injective_mfderiv_comp_widthAffine {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (c : ℝ) {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (widthAffine c r p))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (widthAffine c r q)) p) := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine c r) p :=
    (hasFDerivAt_widthAffine c r p).differentiableAt.mdifferentiableAt
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (widthAffine c r p) :=
    hf.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (widthAffine c r q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (widthAffine c r p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have := mfderiv_comp p hf' hA
    rw [mfderiv_eq_fderiv, (hasFDerivAt_widthAffine c r p).fderiv] at this
    exact this
  rw [hcomp]
  exact h.comp (injective_fderiv_widthAffine hr)

/-- The five band conditions pass to lengthwise sub-bands.  Let the maps `b i` satisfy the band
conditions over the width set `W`: smoothness, period `1` in the first variable, injective
differential along `ℝ × W`, injectivity on `ℝ × W` up to the period, and values in the interior.
Then so do, over the width set `W'`, the maps `(s, t) ↦ b (ι j) (s, c j + r j * t)`, provided each
slope `r j` is nonzero, each affine map `t ↦ c j + r j * t` sends `W'` into `W`, and two of these
maps that belong to the same band `ι j = ι j'` and share a value on `W'` have the same index. -/
theorem bandConditions_comp_widthAffine {κ κ' : Type*} {W W' : Set ℝ} {b : κ → ℝ × ℝ → M}
    (hb : (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, t ∈ W → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ W → t' ∈ W → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ W → I.IsInteriorPoint (b i (s, t)))
    (ι : κ' → κ) (c r : κ' → ℝ) (hr : ∀ j, r j ≠ 0) (hW : ∀ j, ∀ t ∈ W', c j + r j * t ∈ W)
    (hdisj : ∀ j j', ι j = ι j' → ∀ t ∈ W', ∀ t' ∈ W',
      c j + r j * t = c j' + r j' * t' → j = j') :
    (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p => b (ι j) (widthAffine (c j) (r j) p))) ∧
      (∀ j s t, b (ι j) (widthAffine (c j) (r j) (s + 1, t)) =
        b (ι j) (widthAffine (c j) (r j) (s, t))) ∧
      (∀ j s t, t ∈ W' → Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => b (ι j) (widthAffine (c j) (r j) p)) (s, t))) ∧
      (∀ j j' s t s' t', t ∈ W' → t' ∈ W' →
        b (ι j) (widthAffine (c j) (r j) (s, t)) = b (ι j') (widthAffine (c j') (r j') (s', t')) →
        j = j' ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ j s t, t ∈ W' → I.IsInteriorPoint (b (ι j) (widthAffine (c j) (r j) (s, t))) := by
  obtain ⟨hsmooth, hper, hder, hinj, hint⟩ := hb
  refine ⟨fun j => ?_, fun j s t => ?_, fun j s t ht => ?_, fun j j' s t s' t' ht ht' h => ?_,
    fun j s t ht => ?_⟩
  · exact (hsmooth (ι j)).comp (contDiff_widthAffine (c j) (r j)).contMDiff
  · exact hper (ι j) s _
  · exact injective_mfderiv_comp_widthAffine (hsmooth (ι j)) (c j) (hr j) (s, t)
      (hder (ι j) s _ (hW j t ht))
  · obtain ⟨h1, h2, h3⟩ := hinj (ι j) (ι j') s _ s' _ (hW j t ht) (hW j' t' ht') h
    obtain rfl := hdisj j j' h1 t ht t' ht' h2
    exact ⟨rfl, mul_left_cancel₀ (hr j) (add_left_cancel h2), h3⟩
  · exact hint (ι j) s _ (hW j t ht)

omit [TopologicalSpace M] in
/-- The set swept out by a family of lengthwise sub-bands: the union of the images of the strips
`ℝ × (c j + r j * W')` under the maps of the bands they are cut from. -/
theorem setOf_comp_widthAffine {κ κ' : Type*} {W' : Set ℝ} (b : κ → ℝ × ℝ → M) (ι : κ' → κ)
    (c r : κ' → ℝ) :
    {x | ∃ j s t, t ∈ W' ∧ b (ι j) (widthAffine (c j) (r j) (s, t)) = x} =
      ⋃ j, b (ι j) '' (Set.univ ×ˢ ((fun t => c j + r j * t) '' W')) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists, widthAffine_apply]
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨j, s, _, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨j, s, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨j, s, t, ht, rfl⟩

/-- The affine map with slope `(v - u) / (q - p)` sending `p` to `u` maps the interval `[p, q]`
onto the interval `[u, v]`. -/
theorem image_affine_Icc {p q u v : ℝ} (hpq : p < q) (huv : u < v) :
    (fun t => (u - (v - u) / (q - p) * p) + (v - u) / (q - p) * t) '' Set.Icc p q =
      Set.Icc u v := by
  have hq : 0 < q - p := sub_pos.mpr hpq
  have hv : 0 < v - u := sub_pos.mpr huv
  have hr : 0 < (v - u) / (q - p) := div_pos hv hq
  have key : (v - u) / (q - p) * (q - p) = v - u := div_mul_cancel₀ _ hq.ne'
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    constructor
    · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h1)]
    · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h2)]
  · rintro ⟨h1, h2⟩
    refine ⟨p + (y - u) / ((v - u) / (q - p)), ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ (y - u) / ((v - u) / (q - p)) := div_nonneg (sub_nonneg.mpr h1) hr.le
      linarith
    · have : (y - u) / ((v - u) / (q - p)) ≤ q - p := by
        rw [div_le_iff₀ hr]
        nlinarith
      linarith
    · field_simp
      ring

/-- The sub-band of the band `f` over the interval `[u, v]` of widths, parametrised over the
interval `[p, q]`: the map `f` precomposed with the affine change of the width variable that
sends `p` to `u` and `q` to `v`. -/
noncomputable def subBand (f : ℝ × ℝ → M) (p q u v : ℝ) (x : ℝ × ℝ) : M :=
  f (widthAffine (u - (v - u) / (q - p) * p) ((v - u) / (q - p)) x)

/-- Sub-bands over closed subintervals.  Let the maps `b i` satisfy the band conditions over a
width set `W`, and for each `j` let `[u j, v j]` be a nondegenerate closed interval inside `W`,
attached to the band `ι j`, such that intervals attached to the same band are pairwise disjoint.
Then the sub-bands of the `b (ι j)` over the `[u j, v j]`, parametrised over any nondegenerate
interval `[p, q]`, satisfy the band conditions over `[p, q]`. -/
theorem bandConditions_subBand {κ κ' : Type*} {W : Set ℝ} {p q : ℝ} (hpq : p < q)
    {b : κ → ℝ × ℝ → M}
    (hb : (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, t ∈ W → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ W → t' ∈ W → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ W → I.IsInteriorPoint (b i (s, t)))
    (ι : κ' → κ) (u v : κ' → ℝ) (huv : ∀ j, u j < v j) (hW : ∀ j, Set.Icc (u j) (v j) ⊆ W)
    (hdisj : ∀ j j', ι j = ι j' → j ≠ j' →
      Disjoint (Set.Icc (u j) (v j)) (Set.Icc (u j') (v j'))) :
    (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (subBand (b (ι j)) p q (u j) (v j))) ∧
      (∀ j s t, subBand (b (ι j)) p q (u j) (v j) (s + 1, t) =
        subBand (b (ι j)) p q (u j) (v j) (s, t)) ∧
      (∀ j s t, t ∈ Set.Icc p q → Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (subBand (b (ι j)) p q (u j) (v j)) (s, t))) ∧
      (∀ j j' s t s' t', t ∈ Set.Icc p q → t' ∈ Set.Icc p q →
        subBand (b (ι j)) p q (u j) (v j) (s, t) = subBand (b (ι j')) p q (u j') (v j') (s', t') →
        j = j' ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ j s t, t ∈ Set.Icc p q → I.IsInteriorPoint (subBand (b (ι j)) p q (u j) (v j) (s, t)) := by
  have himage : ∀ j, (fun t => (u j - (v j - u j) / (q - p) * p) + (v j - u j) / (q - p) * t) ''
      Set.Icc p q = Set.Icc (u j) (v j) := fun j => image_affine_Icc hpq (huv j)
  refine bandConditions_comp_widthAffine hb ι _ _ (fun j => ?_) (fun j t ht => ?_)
    (fun j j' hjj' t ht t' ht' h => ?_)
  · exact (div_pos (sub_pos.mpr (huv j)) (sub_pos.mpr hpq)).ne'
  · exact hW j (himage j ▸ Set.mem_image_of_mem _ ht)
  · by_contra hne
    refine Set.disjoint_left.mp (hdisj j j' hjj' hne) (himage j ▸ Set.mem_image_of_mem _ ht) ?_
    rw [h]
    exact himage j' ▸ Set.mem_image_of_mem _ ht'

omit [TopologicalSpace M] in
/-- The set swept out by sub-bands over closed subintervals. -/
theorem setOf_subBand {κ κ' : Type*} {p q : ℝ} (hpq : p < q) (b : κ → ℝ × ℝ → M) (ι : κ' → κ)
    (u v : κ' → ℝ) (huv : ∀ j, u j < v j) :
    {x | ∃ j s t, t ∈ Set.Icc p q ∧ subBand (b (ι j)) p q (u j) (v j) (s, t) = x} =
      ⋃ j, b (ι j) '' (Set.univ ×ˢ Set.Icc (u j) (v j)) := by
  unfold subBand
  rw [setOf_comp_widthAffine]
  exact Set.iUnion_congr fun j => by rw [image_affine_Icc hpq (huv j)]

/-- A family of sub-bands of one band whose intervals of widths depend smoothly on a parameter
is jointly smooth in the parameter and the point of the plane. -/
theorem contMDiff_subBand_family {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (p q : ℝ)
    {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun x : ℝ × ℝ × ℝ => subBand f p q (u x.1) (v x.1) x.2) := by
  unfold subBand widthAffine
  exact hf.comp (contMDiff_iff_contDiff.2 (by fun_prop))

/-- Two closed intervals, the first ending before the second begins, are disjoint. -/
theorem disjoint_Icc_of_lt {a b c d : ℝ} (h : b < c) : Disjoint (Set.Icc a b) (Set.Icc c d) :=
  Set.disjoint_left.mpr fun _ hx hx' => (hx.2.trans_lt h).not_ge hx'.1

/-- The family of all sub-bands of the bands `b i`, `i : Fin n`, over the intervals
`[u i j, v i j]`, `j < k i`, each parametrised over `[p, q]`; it is indexed by `Fin (∑ i, k i)`
through `finSigmaFinEquiv`. -/
noncomputable def subBandFamily {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) (p q : ℝ)
    (u v : Fin n → ℕ → ℝ) (l : Fin (∑ i, k i)) : ℝ × ℝ → M :=
  subBand (b (finSigmaFinEquiv.symm l).1) p q
    (u (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2)
    (v (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2)

/-- Sub-bands of a finite band family over finitely many closed subintervals per band.  Let the
maps `b i`, `i : Fin n`, satisfy the band conditions over a width set `W`, and for each `i` let
`[u i j, v i j]`, `j < k i`, be pairwise disjoint nondegenerate closed intervals inside `W`.
Then the `∑ i, k i` sub-bands over these intervals, parametrised over any nondegenerate interval
`[p, q]`, satisfy the band conditions over `[p, q]`. -/
theorem bandConditions_subBandFamily {W : Set ℝ} {p q : ℝ} (hpq : p < q) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M}
    (hb : (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, t ∈ W → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ W → t' ∈ W → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ W → I.IsInteriorPoint (b i (s, t)))
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hW : ∀ i, ∀ j < k i, Set.Icc (u i j) (v i j) ⊆ W)
    (hdisj : ∀ i, ∀ j < k i, ∀ j' < k i, j ≠ j' →
      Disjoint (Set.Icc (u i j) (v i j)) (Set.Icc (u i j') (v i j'))) :
    (∀ l, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (subBandFamily b k p q u v l)) ∧
      (∀ l s t, subBandFamily b k p q u v l (s + 1, t) = subBandFamily b k p q u v l (s, t)) ∧
      (∀ l s t, t ∈ Set.Icc p q →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (subBandFamily b k p q u v l) (s, t))) ∧
      (∀ l l' s t s' t', t ∈ Set.Icc p q → t' ∈ Set.Icc p q →
        subBandFamily b k p q u v l (s, t) = subBandFamily b k p q u v l' (s', t') →
        l = l' ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ l s t, t ∈ Set.Icc p q → I.IsInteriorPoint (subBandFamily b k p q u v l (s, t)) := by
  let e : (i : Fin n) × Fin (k i) ≃ Fin (∑ i, k i) := finSigmaFinEquiv
  have key : ∀ x y : (i : Fin n) × Fin (k i), x.1 = y.1 → x ≠ y →
      Disjoint (Set.Icc (u x.1 x.2) (v x.1 x.2)) (Set.Icc (u y.1 y.2) (v y.1 y.2)) := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ h hne
    obtain rfl : i = i' := h
    exact hdisj i a a.isLt a' a'.isLt fun h => hne (by rw [Fin.ext h])
  exact bandConditions_subBand hpq hb (fun l => (e.symm l).1)
    (fun l => u (e.symm l).1 (e.symm l).2) (fun l => v (e.symm l).1 (e.symm l).2)
    (fun l => huv _ _ (e.symm l).2.isLt) (fun l => hW _ _ (e.symm l).2.isLt)
    (fun l l' hll' hne => key _ _ hll' fun h => hne (e.symm.injective h))

omit [TopologicalSpace M] in
/-- The set swept out by the sub-bands of a finite band family: the union over `i` of the images
under `b i` of the strips `ℝ × ⋃ j < k i, [u i j, v i j]`. -/
theorem setOf_subBandFamily {p q : ℝ} (hpq : p < q) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j) :
    {x | ∃ l s t, t ∈ Set.Icc p q ∧ subBandFamily b k p q u v l (s, t) = x} =
      ⋃ i, b i '' (Set.univ ×ˢ ⋃ j ∈ Finset.range (k i), Set.Icc (u i j) (v i j)) := by
  let e : (i : Fin n) × Fin (k i) ≃ Fin (∑ i, k i) := finSigmaFinEquiv
  refine (setOf_subBand hpq b (fun l => (e.symm l).1) (fun l => u (e.symm l).1 (e.symm l).2)
    (fun l => v (e.symm l).1 (e.symm l).2) (fun l => huv _ _ (e.symm l).2.isLt)).trans ?_
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Prod.exists,
    Finset.mem_range]
  constructor
  · rintro ⟨l, s, t, ht, rfl⟩
    exact ⟨_, s, t, ⟨_, (e.symm l).2.isLt, ht⟩, rfl⟩
  · rintro ⟨i, s, t, ⟨j, hj, ht⟩, rfl⟩
    refine ⟨e ⟨i, ⟨j, hj⟩⟩, s, t, ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact ht
    · rw [Equiv.symm_apply_apply]

/-- Moving sub-bands inside their bands.  Let the maps `b i`, `i : Fin n`, satisfy the band
conditions over a convex width set `W`, and let `[u i j, v i j]` and `[u' i j, v' i j]`,
`j < k i`, be two systems of nondegenerate closed intervals inside `W`, each increasing with
`j`.  Then the two systems of sub-bands are joined by a family of maps `F τ l`, jointly smooth in
the parameter `τ` and the point of the plane, which satisfies the band conditions over `[p, q]`
for every `τ` in `[0, 1]`, sweeps out the first system of sub-bands for `τ = 0` and the second
for `τ = 1`. -/
theorem exists_deformation_subBandFamily {W : Set ℝ} (hWc : Convex ℝ W) {p q : ℝ} (hpq : p < q)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, t ∈ W → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ W → t' ∈ W → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ W → I.IsInteriorPoint (b i (s, t)))
    (k : Fin n → ℕ) (u v u' v' : Fin n → ℕ → ℝ)
    (huv : ∀ i, ∀ j < k i, u i j < v i j) (huv' : ∀ i, ∀ j < k i, u' i j < v' i j)
    (hu : ∀ i, ∀ j < k i, u i j ∈ W) (hv : ∀ i, ∀ j < k i, v i j ∈ W)
    (hu' : ∀ i, ∀ j < k i, u' i j ∈ W) (hv' : ∀ i, ∀ j < k i, v' i j ∈ W)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j')
    (hord' : ∀ i, ∀ j' < k i, ∀ j < j', v' i j < u' i j') :
    ∃ F : ℝ → Fin (∑ i, k i) → ℝ × ℝ → M,
      (∀ l, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => F x.1 l x.2) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (∀ l, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (F τ l)) ∧
        (∀ l s t, F τ l (s + 1, t) = F τ l (s, t)) ∧
        (∀ l s t, t ∈ Set.Icc p q →
          Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F τ l) (s, t))) ∧
        (∀ l l' s t s' t', t ∈ Set.Icc p q → t' ∈ Set.Icc p q → F τ l (s, t) = F τ l' (s', t') →
          l = l' ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
        ∀ l s t, t ∈ Set.Icc p q → I.IsInteriorPoint (F τ l (s, t))) ∧
      {x | ∃ l s t, t ∈ Set.Icc p q ∧ F 0 l (s, t) = x} =
        ⋃ i, b i '' (Set.univ ×ˢ ⋃ j ∈ Finset.range (k i), Set.Icc (u i j) (v i j)) ∧
      {x | ∃ l s t, t ∈ Set.Icc p q ∧ F 1 l (s, t) = x} =
        ⋃ i, b i '' (Set.univ ×ˢ ⋃ j ∈ Finset.range (k i), Set.Icc (u' i j) (v' i j)) := by
  refine ⟨fun τ => subBandFamily b k p q (fun i j => (1 - τ) * u i j + τ * u' i j)
    (fun i j => (1 - τ) * v i j + τ * v' i j), fun l => ?_, fun τ hτ => ?_, ?_, ?_⟩
  · exact contMDiff_subBand_family (hb.1 _) p q
      (u := fun τ => (1 - τ) * u (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2 +
        τ * u' (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2)
      (v := fun τ => (1 - τ) * v (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2 +
        τ * v' (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2)
      (by fun_prop) (by fun_prop)
  · have h0 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    have hmem : ∀ x ∈ W, ∀ y ∈ W, (1 - τ) * x + τ * y ∈ W := fun x hx y hy =>
      hWc hx hy h0 hτ.1 (by ring)
    have hlt : ∀ x x' y y' : ℝ, x < y → x' < y' → (1 - τ) * x + τ * x' < (1 - τ) * y + τ * y' := by
      intro x x' y y' h h'
      rcases hτ.1.eq_or_lt with rfl | hpos
      · simpa using h
      · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h.le), mul_pos hpos (sub_pos.mpr h')]
    refine bandConditions_subBandFamily hpq hb k _ _ (fun i j hj => hlt _ _ _ _ (huv i j hj)
      (huv' i j hj)) (fun i j hj => hWc.ordConnected.out (hmem _ (hu i j hj) _ (hu' i j hj))
      (hmem _ (hv i j hj) _ (hv' i j hj))) (fun i j hj j' hj' hne => ?_)
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_Icc_of_lt (hlt _ _ _ _ (hord i j' hj' j h) (hord' i j' hj' j h))
    · exact (disjoint_Icc_of_lt (hlt _ _ _ _ (hord i j hj j' h) (hord' i j hj j' h))).symm
  · have h := setOf_subBandFamily (M := M) hpq b k u v huv
    simpa using h
  · have h := setOf_subBandFamily (M := M) hpq b k u' v' huv'
    simpa using h

end Skein
