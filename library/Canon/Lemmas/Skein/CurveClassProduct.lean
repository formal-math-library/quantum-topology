/-
The class of a system of parallel copies of disjoint curves of a surface in its skein algebra is
the product of the powers of the classes of the curves.
-/
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Classes of parallel curves in the skein algebra of a surface

In the skein algebra of an oriented surface `F`, the class of a system of pairwise disjoint
simple closed curves is the product of the classes of the curves, and `k` parallel copies of a
curve, pushed off inside an annulus around it, have the `k`-th power of its class.

## Main statements

* `Skein.FramedLink.bandIsotopic_of_curve_family_of_heights`: vertical annuli over a smooth
  family of systems of simple closed curves, in fixed intervals of heights which are disjoint
  for curves that meet, are joined by an isotopy of bands.
* `Skein.SkeinAlgebra.exists_mk_eq_prod`: the ordered product of the classes of framed links
  lying over pairwise disjoint parts of the surface is the class of their union.
* `Skein.curveClass_iUnion_range`: the class of a system of pairwise disjoint simple closed
  curves is the ordered product of the classes of the curves.
* `Skein.curveClass_iUnion_level`: for pairwise disjoint annuli `τ i` in the surface and `k i`
  distinct levels of the `i`-th annulus, the class of the system of these level curves is the
  ordered product of the `k i`-th powers of the classes of the cores of the annuli.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Two framed links in `F × ℝ` made of vertical annuli over systems of simple closed curves of
`F`, the `i`-th annulus at the heights `[m i - r i, m i + r i]`, are joined by an isotopy of
bands as soon as the two systems of curves are joined by a smooth family `γ u` of systems of
simple closed curves, `u ∈ [0, 1]`, such that whenever two different curves of a system meet,
their intervals of heights are disjoint.  The curves `γ u i` have period `1`, depend smoothly on
`u` and the parameter together, are immersed, injective up to the period, and lie in the
interior of `F`. -/
theorem FramedLink.bandIsotopic_of_curve_family_of_heights
    {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {n : ℕ} {γ : ℝ → Fin n → ℝ → F}
    {m r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => γ q.1 i q.2)
    (hγp : ∀ u i, Function.Periodic (γ u i) 1)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t t', γ u i t = γ u i t' → ∃ k : ℤ, t' = t + k)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → (∃ t t', γ u i t = γ u j t') →
      r i + r j < |m i - m j|)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (γ u i t))
    (hL : (L : Set (F × ℝ)) = ⋃ i, range (γ 0 i) ×ˢ Icc (m i - r i) (m i + r i))
    (hL' : (L' : Set (F × ℝ)) = ⋃ i, range (γ 1 i) ×ˢ Icc (m i - r i) (m i + r i)) :
    L.BandIsotopic L' := by
  refine ⟨n, fun u i => verticalBand (γ u i) (fun _ => m i) (r i), fun i => ?_, fun u hu => ?_,
    by rw [hL, bandSet_verticalBand_const _ _ hr], by rw [hL', bandSet_verticalBand_const _ _ hr]⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ q.1 i q.2) (hγ i)
      (h := fun _ => m i) contDiff_const (r := fun _ => r i) contDiff_const
  · have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ u i) := fun i =>
      (hγ i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (u, t))
    exact isBandFamily_verticalBand_const hr hsm (hγp u) (himm u hu) (hinj u hu) (hsep u hu)
      (hint u hu)

/-! ### Level curves of a family of annuli in the surface -/

section Level

variable {n : ℕ} {τ : Fin n → ℝ × ℝ → F}

/-- A level curve of a band is smooth. -/
theorem IsBandFamily.contMDiff_level (hτ : IsBandFamily I τ) (i : Fin n) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => τ i (s, c) :=
  (hτ.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, c))

/-- The level curves of a band at the levels `u * c` are smooth in `u` and the parameter
together. -/
theorem IsBandFamily.contMDiff_level_family (hτ : IsBandFamily I τ) (i : Fin n) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => τ i (q.2, q.1 * c) :=
  (hτ.1 i).comp (contMDiff_iff_contDiff.2
    (contDiff_snd.prodMk (contDiff_fst.mul contDiff_const)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.2, q.1 * c))

/-- A level curve of a band has period `1`. -/
theorem IsBandFamily.periodic_level (hτ : IsBandFamily I τ) (i : Fin n) (c : ℝ) :
    Function.Periodic (fun s : ℝ => τ i (s, c)) 1 :=
  fun s => hτ.2.1 i s c

/-- The velocity of a level curve of a band vanishes nowhere. -/
theorem IsBandFamily.mfderiv_level_ne_zero (hτ : IsBandFamily I τ) (i : Fin n) {c : ℝ}
    (hc : |c| ≤ 1) (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => τ i (s, c)) s ≠ 0 := by
  have hι : HasFDerivAt (fun s : ℝ => (s, c))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const c s)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (τ i) (s, c) :=
    (hτ.1 i).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, c)) s :=
    hι.differentiableAt.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => τ i (s, c)) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (τ i) (s, c)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, c)) s) :=
    mfderiv_comp s h1 h2
  intro h0
  rw [hcomp, mfderiv_eq_fderiv, hι.fderiv] at h0
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (τ i) (s, c) ((1 : ℝ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (τ i) (s, c) 0 := by
    rw [map_zero]
    exact congrArg (fun f : ℝ →L[ℝ] TangentSpace I (τ i (s, c)) => f 1) h0
  exact one_ne_zero (congrArg Prod.fst (hτ.2.2.1 i s c hc h3))

end Level

/-- The vertical annuli over a system of pairwise disjoint simple closed curves of the surface,
at the heights `[a, b]`, form a framed link of the thickened surface. -/
theorem exists_framedLink_iUnion_range_prod_Icc [IsManifold I ∞ F] [T2Space F] {n : ℕ}
    {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) {a b : ℝ} (hab : a < b) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc a b := by
  obtain ⟨k, β, hβ, h⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I) (γ := γ)
    (a := fun _ => a) (b := fun _ => b) (fun _ => hab) hγ hγp himm
    (fun i t t' e => (hinj i i t t' e).2)
    (fun i j hij ⟨t, t', e⟩ => absurd (hinj i j t t' e).1 hij) hint
  exact ⟨⟨_, k, β, hβ, h⟩, iUnion_prod_const.symm⟩

/-! ### Products of classes -/

section Algebra

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- In the skein algebra of a surface, the ordered product of the classes of finitely many framed
links of the thickened surface lying over pairwise disjoint parts of the surface is the class of
a framed link whose underlying set is the union of theirs. -/
theorem SkeinAlgebra.exists_mk_eq_prod {n : ℕ} (L : Fin n → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hd : Pairwise fun i j => Disjoint (Prod.fst '' (L i : Set (F × ℝ)))
      (Prod.fst '' (L j : Set (F × ℝ)))) :
    ∃ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (U : Set (F × ℝ)) = ⋃ i, (L i : Set (F × ℝ)) ∧
      SkeinModule.mk (thickenedOrientation o) R A U =
        (List.ofFn fun i => SkeinModule.mk (thickenedOrientation o) R A (L i)).prod := by
  induction n with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    rw [List.ofFn_zero, List.prod_nil, SkeinAlgebra.one_def]
  | succ n ih =>
    obtain ⟨U, hU, hUm⟩ := ih (fun i => L i.succ)
      (fun i j hij => hd (fun h => hij (Fin.succ_injective _ h)))
    have hfst : Disjoint (Prod.fst '' (L 0 : Set (F × ℝ))) (Prod.fst '' (U : Set (F × ℝ))) := by
      rw [hU, image_iUnion, disjoint_iUnion_right]
      exact fun i => hd (Fin.succ_ne_zero i).symm
    have hdisj := LinkClass.disjoint_of_disjoint_fst hfst
    refine ⟨(L 0).union U, ?_, ?_⟩
    · rw [FramedLink.coe_union hdisj, hU]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact ⟨0, h⟩
        · exact ⟨i.succ, h⟩
      · rintro ⟨i, h⟩
        induction i using Fin.cases with
        | zero => exact Or.inl h
        | succ i => exact Or.inr ⟨i, h⟩
    · rw [List.ofFn_succ, List.prod_cons, ← hUm]
      exact (SkeinAlgebra.mk_mul_mk_of_disjoint o R A hfst (FramedLink.coe_union hdisj)).symm

/-- The class of a system of pairwise disjoint simple closed curves of a surface, in the skein
algebra of the surface, is the product of the classes of the curves, in the order of their
numbering.  The curves `γ i` are smooth immersed curves of period `1` in the interior of the
surface, jointly injective up to the period. -/
theorem curveClass_iUnion_range {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) :
    curveClass o R A (⋃ i, range (γ i)) =
      (List.ofFn fun i => curveClass o R A (range (γ i))).prod := by
  have hone : ∀ i, ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = range (γ i) ×ˢ Icc (-1 : ℝ) 1 := by
    intro i
    obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := I)
      (γ := fun _ : Fin 1 => γ i) (fun _ => hγ i) (fun _ => hγp i) (fun _ => himm i)
      (fun j j' t t' e => ⟨Subsingleton.elim j j', (hinj i i t t' e).2⟩) (fun _ => hint i)
      (a := -1) (b := 1) (by norm_num)
    exact ⟨L, by rw [hL, iUnion_const]⟩
  choose L hL using hone
  obtain ⟨U, hU, hUm⟩ := SkeinAlgebra.exists_mk_eq_prod o R A L (fun i j hij => by
    change Disjoint (Prod.fst '' (L i : Set (F × ℝ))) (Prod.fst '' (L j : Set (F × ℝ)))
    rw [hL i, hL j]
    refine Disjoint.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _) ?_
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ ⟨t', e⟩
    exact hij (hinj j i t' t e).1.symm)
  have hU' : (U : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hU, iUnion_prod_const]
    exact iUnion_congr hL
  have e1 : ∀ i, curveClass o R A (range (γ i)) =
      SkeinModule.mk (thickenedOrientation o) R A (L i) := fun i =>
    curveClass_eq_mk_of_coe_eq o R A (hL i)
  rw [curveClass_eq_mk_of_coe_eq o R A hU', hUm]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => (e1 i).symm))

/-- In the skein algebra of a surface, `k` parallel copies of a simple closed curve have the
`k`-th power of its class: let `τ i` be one of a family of pairwise disjoint annuli in the
surface, and `c j`, for `j < k`, distinct levels in `[-1, 1]`; the class of a framed link made
of the vertical annuli over the `k` level curves `s ↦ τ i (s, c j)` is the `k`-th power of the
class of the core `s ↦ τ i (s, 0)` of the annulus. -/
theorem mk_iUnion_level_eq_pow {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    (i : Fin n) {k : ℕ} {c : Fin k → ℝ} (hc : ∀ j, |c j| ≤ 1) (hcinj : Function.Injective c)
    {B : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hB : (B : Set (F × ℝ)) = (⋃ j, range fun s : ℝ => τ i (s, c j)) ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A B =
      curveClass o R A (range fun s : ℝ => τ i (s, 0)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : B = ∅ := FramedLink.ext (by
      rw [hB]
      simp)
    rw [h, pow_zero, SkeinAlgebra.one_def]
  -- the level curves at the levels `u * c j`
  set γ : ℝ → Fin k → ℝ → F := fun u j t => τ i (t, u * c j) with hγdef
  have hlev : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ j, |u * c j| ≤ 1 := by
    intro u hu j
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_one₀ hu.2 (abs_nonneg _) (hc j)
  have hγsm : ∀ u j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ u j) := fun u j => hτ.contMDiff_level i _
  have hγp : ∀ u j, Function.Periodic (γ u j) 1 := fun u j => hτ.periodic_level i _
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, mfderiv 𝓘(ℝ, ℝ) I (γ u j) t ≠ 0 :=
    fun u hu j t => hτ.mfderiv_level_ne_zero i (hlev hu j) t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t t', γ u j t = γ u j t' → ∃ z : ℤ, t' = t + z :=
    fun u hu j t t' e => (hτ.2.2.2.1 i i t _ t' _ (hlev hu j) (hlev hu j) e).2.2
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, I.IsInteriorPoint (γ u j t) :=
    fun u hu j t => hτ.2.2.2.2 i t _ (hlev hu j)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the heights of the strips
  have hr : 0 < stripWidth k := stripWidth_pos hk
  have hstrip : ∀ j j' : Fin k, j ≠ j' →
      stripWidth k + stripWidth k < |stripCentre k j - stripCentre k j'| := by
    intro j j' hjj
    rcases lt_or_gt_of_ne (fun h => hjj (Fin.ext h) : (j : ℕ) ≠ j') with h | h
    · have := stripCentre_add_lt_sub hk h
      rw [abs_sub_comm, lt_abs]
      left
      linarith
    · have := stripCentre_add_lt_sub hk h
      rw [lt_abs]
      left
      linarith
  -- the framed links in between
  obtain ⟨K, hK⟩ : ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (K : Set (F × ℝ)) = (range fun s : ℝ => τ i (s, 0)) ×ˢ Icc (-1 : ℝ) 1 := by
    obtain ⟨K, hK⟩ := exists_framedLink_iUnion_range_prod_Icc (I := I)
      (γ := fun _ : Fin 1 => fun s : ℝ => τ i (s, 0)) (fun _ => hτ.contMDiff_level i 0)
      (fun _ => hτ.periodic_level i 0)
      (fun _ => hτ.mfderiv_level_ne_zero i (by simp))
      (fun j j' t t' e => ⟨Subsingleton.elim j j',
        (hτ.2.2.2.1 i i t 0 t' 0 (by simp) (by simp) e).2.2⟩)
      (fun _ t => hτ.2.2.2.2 i t 0 (by simp)) (a := -1) (b := 1) (by norm_num)
    exact ⟨K, by rw [hK, iUnion_const]⟩
  obtain ⟨B₀, hB₀⟩ := exists_framedLink_prod_parallelStrip (I := I)
    (γ := fun s : ℝ => τ i (s, 0)) (hτ.contMDiff_level i 0) (hτ.periodic_level i 0)
    (hτ.mfderiv_level_ne_zero i (by simp))
    (fun t t' e => (hτ.2.2.2.1 i i t 0 t' 0 (by simp) (by simp) e).2.2)
    (fun t => hτ.2.2.2.2 i t 0 (by simp)) k
  have hB₀' : (B₀ : Set (F × ℝ)) = ⋃ j, range (γ 0 j) ×ˢ
      Icc (stripCentre k j - stripWidth k) (stripCentre k j + stripWidth k) := by
    rw [hB₀, prod_parallelStrip_eq_iUnion]
    refine iUnion_congr fun j => ?_
    rw [stripCentre_sub_width hk j, stripCentre_add_width hk j]
    simp only [hγdef, zero_mul]
  obtain ⟨m, β, hβ, hβset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I) (γ := γ 1)
    (a := fun j => stripCentre k j - stripWidth k)
    (b := fun j => stripCentre k j + stripWidth k) (fun j => by linarith) (hγsm 1) (hγp 1)
    (himm 1 h11) (hinj 1 h11)
    (fun j j' hjj _ => by
      have := hstrip j j' hjj
      rcases lt_abs.1 this with h | h
      · right
        linarith
      · left
        linarith)
    (hint 1 h11)
  set B₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, m, β, hβ, hβset⟩ with hB₁def
  have hB₁ : (B₁ : Set (F × ℝ)) = ⋃ j, range (γ 1 j) ×ˢ
      Icc (stripCentre k j - stripWidth k) (stripCentre k j + stripWidth k) := rfl
  -- the level curves at different levels are disjoint
  have hdisj : ∀ j j' : Fin k, j ≠ j' → ¬ ∃ t t', γ 1 j t = γ 1 j' t' := by
    rintro j j' hjj ⟨t, t', e⟩
    have := (hτ.2.2.2.1 i i t _ t' _ (hlev h11 j) (hlev h11 j') e).2.1
    rw [one_mul, one_mul] at this
    exact hjj (hcinj this)
  -- first isotopy: the heights are changed over the level curves
  have hiso₁ : B.BandIsotopic B₁ := by
    refine FramedLink.bandIsotopic_of_iUnion_prod_Icc (γ := γ 1) (a := fun _ => -1)
      (b := fun _ => 1) (a' := fun j => stripCentre k j - stripWidth k)
      (b' := fun j => stripCentre k j + stripWidth k) (fun _ => by norm_num)
      (fun j => by linarith) (hγsm 1) (hγp 1) (himm 1 h11) (hinj 1 h11)
      (fun j j' hjj hmeet => absurd hmeet (hdisj j j' hjj)) (hint 1 h11) ?_ hB₁
    rw [hB, iUnion_prod_const]
    simp only [hγdef, one_mul]
  -- second isotopy: the level curves are moved onto the core, at separate heights
  have hiso₀ : B₀.BandIsotopic B₁ := by
    refine FramedLink.bandIsotopic_of_curve_family_of_heights (γ := γ)
      (m := fun j => stripCentre k j) (r := fun _ => stripWidth k) (fun _ => hr)
      (fun j => hτ.contMDiff_level_family i (c j)) hγp himm hinj
      (fun u _ j j' hjj _ => hstrip j j' hjj) hint hB₀' hB₁
  have e1 : SkeinModule.mk (thickenedOrientation o) R A B =
      SkeinModule.mk (thickenedOrientation o) R A B₀ :=
    SkeinModule.mk_eq_of_isotopic _ R A
      (Relation.EqvGen.trans _ _ _ hiso₁.isotopic (Relation.EqvGen.symm _ _ hiso₀.isotopic))
  rw [e1, mk_prod_parallelStrip_eq_pow o R A (hτ.contMDiff_level i 0) (hτ.periodic_level i 0)
    (hτ.mfderiv_level_ne_zero i (by simp))
    (fun t t' e => (hτ.2.2.2.1 i i t 0 t' 0 (by simp) (by simp) e).2.2)
    (fun t => hτ.2.2.2.2 i t 0 (by simp)) hK k B₀ hB₀]
  rw [curveClass_eq_mk_of_coe_eq o R A hK]

/-- **Parallel copies give powers.**  Let `τ i`, `i < n`, be pairwise disjoint annuli in an
oriented surface, and choose `k i` distinct levels `c i j` in `[-1, 1]` for the `i`-th annulus.
In the skein algebra of the surface, the class of the system of all the level curves
`s ↦ τ i (s, c i j)`, `k i` parallel copies of the core of the `i`-th annulus for every `i`, is
the product over `i`, in the order of the numbering, of the `k i`-th powers of the classes of the
cores `s ↦ τ i (s, 0)`. -/
theorem curveClass_iUnion_level {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → ℝ) (hc : ∀ i j, |c i j| ≤ 1)
    (hcinj : ∀ i, Function.Injective (c i)) :
    curveClass o R A (⋃ i, ⋃ j, range fun s : ℝ => τ i (s, c i j)) =
      (List.ofFn fun i => curveClass o R A (range fun s : ℝ => τ i (s, 0)) ^ k i).prod := by
  have hone : ∀ i, ∃ B : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (B : Set (F × ℝ)) = (⋃ j, range fun s : ℝ => τ i (s, c i j)) ×ˢ Icc (-1 : ℝ) 1 :=
    fun i => exists_framedLink_iUnion_range_prod_Icc (I := I)
      (γ := fun j : Fin (k i) => fun s : ℝ => τ i (s, c i j))
      (fun j => hτ.contMDiff_level i _) (fun j => hτ.periodic_level i _)
      (fun j => hτ.mfderiv_level_ne_zero i (hc i j))
      (fun j j' t t' e => by
        obtain ⟨-, h1, h2⟩ := hτ.2.2.2.1 i i t _ t' _ (hc i j) (hc i j') e
        exact ⟨hcinj i h1, h2⟩)
      (fun j t => hτ.2.2.2.2 i t _ (hc i j)) (by norm_num)
  choose B hB using hone
  obtain ⟨U, hU, hUm⟩ := SkeinAlgebra.exists_mk_eq_prod o R A B (fun i i' hii => by
    change Disjoint (Prod.fst '' (B i : Set (F × ℝ))) (Prod.fst '' (B i' : Set (F × ℝ)))
    rw [hB i, hB i']
    refine Disjoint.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _) ?_
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j', t', e⟩ := mem_iUnion.1 hx'
    exact hii (hτ.2.2.2.1 i' i t' _ t _ (hc i' j') (hc i j) e).1.symm)
  have hU' : (U : Set (F × ℝ)) =
      (⋃ i, ⋃ j, range fun s : ℝ => τ i (s, c i j)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hU, iUnion_prod_const]
    exact iUnion_congr hB
  rw [curveClass_eq_mk_of_coe_eq o R A hU', hUm]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    mk_iUnion_level_eq_pow o R A hτ i (hc i) (hcinj i) (hB i)))

end Algebra

end Skein
