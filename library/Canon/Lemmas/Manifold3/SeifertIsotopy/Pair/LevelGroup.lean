/-
The group of a space from a level and the two sides of it.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand

/-!
# A level that carries the group

Let `h` have a band flow at the value `t`.  The sets `h < t + δ` and `h > t - δ` deform onto the
two closed sides of the level and their intersection onto the level, keeping the level in place.
So if the level and the sides are path connected and the group of the level maps onto those of
the sides, it maps onto the group of the space, by the generation half of the theorem of van
Kampen.  If moreover a side is pushed off a subset of the level by a homotopy, every class of
the space is carried by loops off that subset.

## Main results

* `Manifold3.SeifertIsotopy.surjective_map_level`
* `Manifold3.SeifertIsotopy.exists_homotopic_notMem_of_pushOff`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

/-- The part `h < t + δ` moves down into the side, a path in it to one in the side with the same
ends if these are on the level. -/
theorem exists_path_lower (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h) :
    (∀ y, h y < t + δ → ∃ y', h y' ≤ t ∧ JoinedIn (h ⁻¹' Iio (t + δ)) y y') ∧
      ∀ {x : M}, h x = t → ∀ q : Path x x, (∀ s, h (q s) < t + δ) →
        ∃ q' : Path x x, (∀ s, h (q' s) ≤ t) ∧ q.Homotopic q' := by
  set d : M → ℝ := fun y => max (h y - t) 0
  have hd : Continuous d := (hh.sub continuous_const).max continuous_const
  have hδ := hΘ.pos
  have hmove : ∀ (r : I) y, h y < t + δ →
      h (Θ (-((r : ℝ) * d y)) y) < t + δ ∧ h (Θ (-(d y)) y) ≤ t := fun r y hy => by
    rcases le_or_gt (h y) t with hle | hlt
    · have h0 : d y = 0 := max_eq_right (by linarith)
      simp only [h0, mul_zero, neg_zero, hΘ.map_zero]
      exact ⟨hy, hle⟩
    · have h0 : d y = h y - t := max_eq_left (by linarith)
      have hb : |h y - t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      have hr : (r : ℝ) * (h y - t) ≤ h y - t := mul_le_of_le_one_left (by linarith) r.2.2
      have hr0 : 0 ≤ (r : ℝ) * (h y - t) := mul_nonneg r.2.1 (by linarith)
      rw [h0, hΘ.height _ _ hb (abs_le.2 ⟨by linarith, by linarith⟩),
        hΘ.height _ _ hb (abs_le.2 ⟨by linarith, by linarith⟩)]
      constructor <;> linarith
  refine ⟨fun y hy => ⟨_, (hmove 0 y hy).2, ⟨⟨fun r : I => Θ (-((r : ℝ) * d y)) y,
    hΘ.continuous.comp (Continuous.prodMk (by fun_prop) continuous_const)⟩,
    by simp [hΘ.map_zero], by simp⟩, fun r => (hmove r y hy).1⟩, fun {x} hx q hq => ?_⟩
  have hdx : d x = 0 := by simp [d, hx]
  have hc : Continuous fun p : I × I => Θ (-((p.1 : ℝ) * d (q p.2))) (q p.2) :=
    hΘ.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (hd.comp (q.continuous.comp continuous_snd))).neg (q.continuous.comp continuous_snd))
  refine ⟨{ toFun := fun s => Θ (-(d (q s))) (q s)
            continuous_toFun := hΘ.continuous.comp
              ((hd.comp q.continuous).neg.prodMk q.continuous)
            source' := by simp [hdx, hΘ.map_zero]
            target' := by simp [hdx, hΘ.map_zero] }, fun s => (hmove 0 _ (hq s)).2, ⟨{
    toFun := fun p => Θ (-((p.1 : ℝ) * d (q p.2))) (q p.2)
    continuous_toFun := hc
    map_zero_left := fun s => by simp [hΘ.map_zero]
    map_one_left := fun s => by simp
    prop' := fun r s hs => by
      rcases hs with rfl | rfl <;> simp [hdx, hΘ.map_zero] }⟩⟩

/-- **The level carries the group.** -/
theorem surjective_map_level (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h)
    (hL : IsPathConnected (h ⁻¹' {t})) (hA : IsPathConnected (h ⁻¹' Iic t))
    (hA' : IsPathConnected (h ⁻¹' Ici t))
    (hs : ∀ x : ↥(h ⁻¹' {t}), Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (preimage_mono (fun _ hr => le_of_eq hr) : h ⁻¹' {t} ⊆ h ⁻¹' Iic t)) x))
    (hs' : ∀ x : ↥(h ⁻¹' {t}), Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (preimage_mono (fun _ hr => ge_of_eq hr) : h ⁻¹' {t} ⊆ h ⁻¹' Ici t)) x))
    (x : ↥(h ⁻¹' {t})) :
    Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(h ⁻¹' {t}), M)) x) := by
  have hδ := hΘ.pos
  set U := h ⁻¹' Iio (t + δ)
  set V := h ⁻¹' Ioi (t - δ)
  have hxt : h (x : M) = t := x.2
  obtain ⟨hUj, hUq⟩ := exists_path_lower hΘ hh
  obtain ⟨hVj, hVq⟩ := exists_path_lower hΘ.neg (hh.neg : Continuous fun z => -h z)
  have hVmem : ∀ y, y ∈ V ↔ -h y < -t + δ := fun y =>
    ⟨fun hy => by have : t - δ < h y := hy; linarith,
      fun hy => show t - δ < h y by linarith⟩
  have hVset : (fun z => -h z) ⁻¹' Iio (-t + δ) = V := Set.ext fun y => (hVmem y).symm
  have hAU : h ⁻¹' Iic t ⊆ U := fun y (hy : h y ≤ t) => show h y < t + δ by linarith
  have hA'V : h ⁻¹' Ici t ⊆ V := fun y (hy : t ≤ h y) => show t - δ < h y by linarith
  have hxU : (x : M) ∈ U := hAU (show h (x : M) ≤ t from hxt.le)
  have hxV : (x : M) ∈ V := hA'V (show t ≤ h (x : M) from hxt.ge)
  have hUc : IsPathConnected U := ⟨x, hxU, fun {y} hy => by
    obtain ⟨y', hy', hj⟩ := hUj y hy
    exact (((hA.joinedIn _ hxt.le _ hy').mono hAU).trans hj.symm)⟩
  have hVc : IsPathConnected V := ⟨x, hxV, fun {y} hy => by
    obtain ⟨y', hy', hj⟩ := hVj y ((hVmem y).1 hy)
    rw [hVset] at hj
    exact (((hA'.joinedIn _ hxt.ge _ (show t ≤ h y' by linarith)).mono hA'V).trans hj.symm)⟩
  have hWc : IsPathConnected (U ∩ V) := by
    refine ⟨x, ⟨hxU, hxV⟩, fun {y} ⟨hy, hy'⟩ => ?_⟩
    have hy₁ : h y < t + δ := hy
    have hy₂ : t - δ < h y := hy'
    have hb : |h y - t| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    have hmem : ∀ r : I, Θ (-((r : ℝ) * (h y - t))) y ∈ U ∩ V ∧
        h (Θ (-((r : ℝ) * (h y - t))) y) = t + (1 - r) * (h y - t) := fun r => by
      have hr : |(1 - (r : ℝ)) * (h y - t)| < δ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 r.2.2)]
        have : |h y - t| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (h y - t), r.2.1]
      have e : h (Θ (-((r : ℝ) * (h y - t))) y) = t + (1 - r) * (h y - t) := by
        rw [hΘ.height _ _ hb (le_of_eq_of_le (congrArg abs (by ring)) hr.le)]
        ring
      obtain ⟨h1, h2⟩ := abs_lt.1 hr
      exact ⟨⟨show _ < t + δ by rw [e]; linarith, show t - δ < _ by rw [e]; linarith⟩, e⟩
    have hfoot : h (Θ (-(h y - t)) y) = t := by simpa using (hmem 1).2
    refine ((hL.joinedIn _ hxt _ hfoot).mono (show h ⁻¹' {t} ⊆ U ∩ V from
      fun z (hz : h z = t) => ⟨hAU hz.le, hA'V hz.ge⟩)).trans
      (JoinedIn.symm (x := y) (y := Θ (-(h y - t)) y) (F := U ∩ V) ?_)
    exact ⟨⟨⟨fun r : I => Θ (-((r : ℝ) * (h y - t))) y,
      hΘ.continuous.comp (Continuous.prodMk (by fun_prop) continuous_const)⟩,
      by simp [hΘ.map_zero], by simp⟩, fun r => (hmem r).1⟩
  set S := (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(h ⁻¹' {t}), M)) x).range
  suffices S = ⊤ from MonoidHom.range_eq_top.1 this
  have hside : ∀ (A : Set M) (hLA : h ⁻¹' {t} ⊆ A),
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion hLA) x) →
      ∀ q : Path (x : M) x, (∀ s, q s ∈ A) →
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈ S := by
    intro A hLA hA q hq
    let qA : Path (ContinuousMap.inclusion hLA x) (ContinuousMap.inclusion hLA x) :=
      { toFun := fun s => ⟨q s, hq s⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    obtain ⟨c, hc⟩ := hA (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk qA))
    refine ⟨c, ?_⟩
    have e := congrArg (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, M))
      (ContinuousMap.inclusion hLA x)) hc
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    exact e
  refine FundamentalGroup.eq_top_of_isOpen_union (isOpen_Iio.preimage hh)
    (isOpen_Ioi.preimage hh) (eq_univ_of_forall fun y => ?_) hUc hVc hWc ⟨hxU, hxV⟩ S
    (fun q hq => ?_) fun q hq => ?_
  · rcases le_or_gt (h y) t with hy | hy
    exacts [Or.inl (hAU hy), Or.inr (hA'V hy.le)]
  · obtain ⟨q', hq', hom⟩ := hUq hxt q hq
    rw [Path.Homotopic.Quotient.eq.2 hom]
    exact hside _ _ (hs x) q' hq'
  · obtain ⟨q', hq', hom⟩ := hVq (show -h (x : M) = -t by rw [hxt]) q fun s => (hVmem _).1 (hq s)
    rw [Path.Homotopic.Quotient.eq.2 hom]
    exact hside _ _ (hs' x) q' fun s => show t ≤ h (q' s) by linarith [hq' s]

/-- **Loops of a pushed side.** A loop of `A` at a point off `γ` is homotopic to one off `γ` when
`A` is pushed off `γ`. -/
theorem exists_homotopic_notMem_of_pushOff {A γ : Set M} (P : C(I × ↥A, ↥A))
    (hP0 : ∀ x, P (0, x) = x) (hP : ∀ (r : I) x, 0 < (r : ℝ) → (P (r, x) : M) ∉ γ)
    {x : M} (hxγ : x ∉ γ) (q : Path x x) (hq : ∀ s, q s ∈ A) :
    ∃ q' : Path x x, (∀ s, q' s ∉ γ) ∧ q.Homotopic q' := by
  have hxA : x ∈ A := by simpa using hq 0
  let Q : C(I × I, M) := ⟨fun p => P (p.1, ⟨q p.2, hq p.2⟩), continuous_subtype_val.comp
    (P.continuous.comp (continuous_fst.prodMk
      ((q.continuous.comp continuous_snd).subtype_mk fun p => hq p.2)))⟩
  let f₀ : C(I, M) := q.toContinuousMap
  let f₁ : C(I, M) := Q.comp ⟨fun s => (1, s), by fun_prop⟩
  let F : f₀.Homotopy f₁ :=
    { toFun := Q
      continuous_toFun := Q.continuous
      map_zero_left := fun s => by simp [Q, f₀, hP0]
      map_one_left := fun s => rfl }
  let w : Path x (P (1, ⟨x, hxA⟩) : M) :=
    { toFun := fun r => P (r, ⟨x, hxA⟩)
      continuous_toFun := continuous_subtype_val.comp (P.continuous.comp (by fun_prop))
      source' := by simp [hP0]
      target' := rfl }
  let l : Path (P (1, ⟨x, hxA⟩) : M) (P (1, ⟨x, hxA⟩)) :=
    { toFun := fun s => P (1, ⟨q s, hq s⟩)
      continuous_toFun := f₁.continuous
      source' := by simp
      target' := by simp }
  refine ⟨(w.trans l).trans w.symm, fun s => ?_, ?_⟩
  · have hw : ∀ r, w r ∉ γ := fun r => by
      rcases r.2.1.eq_or_lt with h0 | h0
      · rw [show r = 0 from Subtype.ext h0.symm, w.source]
        exact hxγ
      · exact hP r _ h0
    exact Path.trans_mem (s := γᶜ) (Path.trans_mem (s := γᶜ) hw fun s => hP 1 _ (by simp))
      (Path.symm_mem (s := γᶜ) hw) s
  · let u : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
    have h₁ := Path.Homotopic.map_trans_evalAt F u
    have e0 : F.evalAt 0 = w.cast q.source (by simp [f₁, Q]) := by
      refine Path.ext (funext fun r => ?_)
      show (Q (r, 0) : M) = P (r, ⟨x, hxA⟩)
      simp [Q]
    have e1 : F.evalAt 1 = w.cast q.target (by simp [f₁, Q]) := by
      refine Path.ext (funext fun r => ?_)
      show (Q (r, 1) : M) = P (r, ⟨x, hxA⟩)
      simp [Q]
    have h₂ : (q.trans w).Homotopic (w.trans l) :=
      Path.Homotopic.of_forall_eq (p' := (u.map f₀.continuous).trans (F.evalAt 1))
        (q' := (F.evalAt 0).trans (u.map f₁.continuous))
        (fun s => by
          simp only [Path.trans_apply]
          split_ifs
          · rfl
          · rw [e1]; rfl)
        (fun s => by
          simp only [Path.trans_apply]
          split_ifs
          · rw [e0]; rfl
          · rfl) h₁
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h₃ := Path.Homotopic.Quotient.eq.2 h₂
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₃ ⊢
    rw [← h₃, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

end Manifold3.SeifertIsotopy

end
