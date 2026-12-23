import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.LoopOrientation
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Push
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thickened strips along null-homotopic loops are untwisted

A slab in a three-manifold which is the image of an open slab of space by a map injective up to a
unit translation, twisted or not, has a smooth structure from the affine changes of its windows;
where handles can be straightened this extends over a singular disc spanning its core, so that the
translation preserves orientation and is not twisted.

## Main results

* `Canon.DehnLemma.eq_one_of_core_disc`
-/

noncomputable section

open Set Metric Filter Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

namespace Canon.DehnLemma

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev D2 : Set E2 := closedBall 0 1

/-- The open slab of space over the strip of half-width one, of height one. -/
def stripSlab : Opens E3 :=
  ⟨{p | |p 1| < 1 ∧ 0 < p 2 ∧ p 2 < 1},
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))
      continuous_const).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).inter
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const))⟩

/-- The translation by one along the first axis which scales the second coordinate. -/
def deckMap (n : ℝ) (s : ℝ) (p : E3) : E3 := !₂[p 0 + n, s * p 1, p 2]

theorem contDiff_deckMap (n s : ℝ) : ContDiff ℝ ∞ (deckMap n s) := by
  have hi : ∀ i, ContDiff ℝ ∞ (fun q : E3 ↦ q i) := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp [deckMap]
  · exact (hi 0).add contDiff_const
  · exact contDiff_const.mul (hi 1)
  · exact hi 2

/-- The differential of a deck map, whose determinant is the scaling. -/
theorem exists_hasFDerivAt_deckMap (n s : ℝ) (p : E3) :
    ∃ L : E3 →L[ℝ] E3, HasFDerivAt (deckMap n s) L p ∧ L.det = s := by
  let A : E3 →ₗ[ℝ] E3 := Matrix.toEuclideanLin (Matrix.diagonal ![1, s, 1])
  have hA : ∀ q : E3, deckMap n s q = A q + !₂[n, 0, 0] := fun q ↦ by
    ext i
    fin_cases i <;> simp [deckMap, A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  refine ⟨A.toContinuousLinearMap, ?_, ?_⟩
  · rw [show deckMap n s = fun q ↦ A.toContinuousLinearMap q + !₂[n, 0, 0] from funext hA]
    exact A.toContinuousLinearMap.hasFDerivAt.add_const _
  · show LinearMap.det A = s
    simp [A, Matrix.toEuclideanLin, Fin.prod_univ_three]

variable {M : Type*} [TopologicalSpace M]

/-- A slab map with twisted period along a loop that spans a singular disc is not twisted. -/
theorem eq_one_of_core_disc (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (hM : IsTopologicalManifoldWithBoundary 3 M) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {J : E3 → M}
    (hJ : ContinuousOn J stripSlab)
    (hper : ∀ p ∈ stripSlab, J (deckMap 1 ε p) = J p)
    (hinj : ∀ p ∈ stripSlab, ∀ q ∈ stripSlab, J p = J q → ∃ m : ℤ, q = deckMap m (ε ^ m) p)
    (F : C(D2, M))
    (hF : ∀ t (h : turnPolar (t, 1) ∈ D2), F ⟨_, h⟩ = J !₂[t, 0, 1 / 2]) : ε = 1 := by
  classical
  have := hM.t2Space
  let win : ℝ → Opens E3 := fun a ↦ ⟨stripSlab ∩ {p | |p 0 - a| < 1 / 2}, stripSlab.isOpen.inter
    (isOpen_lt (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).sub
      continuous_const)) continuous_const)⟩
  have hwi : ∀ a, InjOn J (win a) := fun a p hp q hq he ↦ by
    obtain ⟨m, hm⟩ := hinj p hp.1 q hq.1 he
    have h0 : q 0 = p 0 + m := by simp [hm, deckMap]
    have h1 := abs_lt.1 (show |p 0 - a| < 1 / 2 from hp.2)
    have h2 := abs_lt.1 (show |q 0 - a| < 1 / 2 from hq.2)
    obtain rfl : m = 0 := by
      have h3 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [← Int.cast_abs] at h3
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hm]
    ext i
    fin_cases i <;> simp [deckMap]
  let e : ℝ → OpenPartialHomeomorph M E3 := fun a ↦
    (OpenPartialHomeomorph.ofContinuousOpenRestrict ((hwi a).toPartialEquiv J _)
      (hJ.mono inter_subset_left) (fun S hS ↦ by
        have hsub : Subtype.val '' S ⊆ (win a : Set E3) := by
          rintro _ ⟨z, -, rfl⟩
          exact z.2
        refine (congrArg IsOpen (image_image J Subtype.val S).symm).mpr ?_
        exact (hM.isOpen_image ((win a).isOpen.isOpenMap_subtype_val S hS)
          (hJ.mono (hsub.trans inter_subset_left)) ((hwi a).mono hsub)).1) (win a).isOpen).symm
  have hesrc : ∀ a, (e a).source = J '' win a := fun a ↦ rfl
  have hetgt : ∀ a, (e a).target = win a := fun a ↦ rfl
  have hesymm : ∀ a p, (e a).symm p = J p := fun a p ↦ rfl
  have heJ : ∀ a, ∀ p ∈ win a, e a (J p) = p := fun a p hp ↦ by
    have := (e a).right_inv (x := p) hp
    rwa [hesymm] at this
  let P : Opens M := ⟨⋃ a, (e a).source, isOpen_iUnion fun a ↦ (e a).open_source⟩
  obtain ⟨cs, hmfd, hLD⟩ := Smoothing.exists_isManifold_of_charts (W := P) (range e)
    (fun x hx ↦ by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      exact ⟨e a, mem_range_self a, ha⟩) (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ y hy hys
      obtain ⟨q, hq, he⟩ : J y ∈ J '' win b := hys
      obtain ⟨m, hm⟩ := hinj y hy.1 q hq.1 he.symm
      refine (contDiff_deckMap (m : ℝ) (ε ^ m)).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
      have hperm : ∀ (k : ℤ), ∀ p ∈ stripSlab, J (deckMap k (ε ^ k) p) = J p := by
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        have hmem : ∀ (n : ℤ) (p : E3), p ∈ stripSlab → deckMap n (ε ^ n) p ∈ stripSlab :=
          fun n p hp ↦ by
          refine ⟨?_, by simpa [deckMap] using hp.2⟩
          have : |ε ^ n| = 1 := by rw [abs_zpow, (abs_eq zero_le_one).2 hε, one_zpow]
          show |deckMap n (ε ^ n) p 1| < 1
          simpa [deckMap, abs_mul, this] using hp.1
        intro k
        induction k using Int.induction_on with
        | zero =>
          intro p hp
          congr 1
          ext i
          fin_cases i <;> simp [deckMap]
        | succ n ih =>
          intro p hp
          rw [← ih p hp, ← hper _ (hmem n p hp)]
          congr 1
          ext i
          fin_cases i <;> simp [deckMap, zpow_add_one₀ hε0]
          · ring
          · ring
        | pred n ih =>
          intro p hp
          rw [← ih p hp, ← hper _ (hmem (-(n : ℤ) - 1) p hp)]
          congr 1
          ext i
          fin_cases i <;> simp [deckMap]
          · ring
          · rw [zpow_sub_one₀ hε0, zpow_neg, zpow_natCast]
            field_simp
      have hqe : deckMap m (ε ^ m) y = q := hm.symm
      filter_upwards [(win a).isOpen.mem_nhds hy,
        (contDiff_deckMap (m : ℝ) (ε ^ m)).continuous.continuousAt.preimage_mem_nhds
          ((win b).isOpen.mem_nhds (hqe.symm ▸ hq))] with z hz hz'
      show e b ((e a).symm z) = _
      rw [hesymm, ← hperm m z hz.1, heJ b _ hz'])
  -- the core
  let p : ℝ → E3 := fun t ↦ !₂[t, 0, 1 / 2]
  have hp : Continuous p := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)
  have hpw : ∀ t, p t ∈ win t := fun t ↦ by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [p]
    norm_num
  have hJP : ∀ t, J (p t) ∈ P := fun t ↦ mem_iUnion.2 ⟨t, mem_image_of_mem J (hpw t)⟩
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨F', hF'L, hF'i⟩ := exists_map_manifoldInterior hM F
    (L := {x | ‖(x : E2)‖ = 1}) (isClosed_eq (by fun_prop) continuous_const)
    (fun x hx ↦ by
      obtain ⟨t, ht⟩ : ∃ t, turnPolar (t, 1) = (x : E2) := ⟨_, by
        have := turnPolar_arg (x : E2)
        rwa [show ‖(x : E2)‖ = 1 from hx] at this⟩
      have hx' : (⟨turnPolar (t, 1), ht ▸ x.2⟩ : D2) = x := Subtype.ext ht
      rw [← hx', hF t]
      exact (hM.isOpen_image (win t).isOpen (hJ.mono inter_subset_left) (hwi t)).2
        (mem_image_of_mem J (hpw t)))
    isOpen_univ (fun _ ↦ mem_univ _)
  have hrim : ∀ t (h : turnPolar (t, 1) ∈ D2), F' ⟨_, h⟩ = J (p t) := fun t h ↦ by
    rw [hF'L (show ‖(⟨_, h⟩ : D2).1‖ = 1 by simp [norm_turnPolar]), hF]
  -- the smooth neighbourhood
  set K₀ : Set M := (fun t ↦ J (p t)) '' Icc 0 1
  have hKc : IsCompact K₀ := isCompact_Icc.image_of_continuousOn
    (hJ.comp hp.continuousOn fun t _ ↦ (hpw t).1)
  have hcore : ∀ t, J (p t) ∈ K₀ := fun t ↦ by
    have hT : ∀ t, J (p (t + 1)) = J (p t) := fun t ↦ by
      rw [← hper (p t) (hpw t).1]
      congr 1
      ext i
      fin_cases i <;> simp [deckMap, p]
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    exact (Function.Periodic.sub_int_mul_eq (f := fun t ↦ J (p t)) (c := 1) hT ⌊t⌋).symm.trans
      (congrArg (fun s ↦ J (p s)) (by rw [mul_one]; exact Int.self_sub_floor t)) |>.symm
  obtain ⟨W, csW, hmW, hCW, V, g, hKV, hgj, hg⟩ := Smoothing.exists_smoothNeighbourhood H
    P.isOpen.isOpenEmbedding_subtypeVal (K := Subtype.val ⁻¹' K₀)
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hKc (by
      rintro _ ⟨t, -, rfl⟩
      simp only [Subtype.range_coe]
      exact hJP t))
    (C := range F') (isCompact_range F'.continuous) (by rintro _ ⟨x, rfl⟩; exact (hF'i x).1)
  have hpV : ∀ t, (⟨J (p t), hJP t⟩ : P) ∈ V := fun t ↦ hKV (hcore t)
  let G : C(D2, W) := ⟨fun x ↦ ⟨F' x, hCW (mem_range_self x)⟩, F'.continuous.subtype_mk _⟩
  let Ψ : E3 → W := fun z ↦
    if h : ∃ hz : J z ∈ P, (⟨J z, hz⟩ : P) ∈ V then g ⟨⟨J z, h.1⟩, h.2⟩
    else g ⟨⟨J (p 0), hJP 0⟩, hpV 0⟩
  have hΨv : ∀ z (hz : J z ∈ P) (hv : (⟨J z, hz⟩ : P) ∈ V), (Ψ z : M) = J z := fun z hz hv ↦ by
    simp only [Ψ, dif_pos (show ∃ hz, (⟨J z, hz⟩ : P) ∈ V from ⟨hz, hv⟩), hgj]
  have hΨ : ∀ t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ (p t) := fun t ↦ by
    let v₀ : V := ⟨⟨J (p t), hJP t⟩, hpV t⟩
    -- the chart of the window, from the slab to the piece
    let lift : E3 → V := fun z ↦
      if h : ∃ hz : J z ∈ P, (⟨J z, hz⟩ : P) ∈ V then ⟨⟨J z, h.1⟩, h.2⟩ else v₀
    have hv₀ : lift (p t) = v₀ := by
      simp only [lift, dif_pos (show ∃ hz, (⟨J (p t), hz⟩ : P) ∈ V from ⟨hJP t, hpV t⟩), v₀]
    have hnhds : ∀ᶠ z in 𝓝 (p t), z ∈ win t ∧ ∃ hz : J z ∈ P, (⟨J z, hz⟩ : P) ∈ V := by
      have ho : IsOpen ((win t : Set E3) ∩ J ⁻¹' (Subtype.val '' (V : Set P))) :=
        (hJ.mono inter_subset_left).isOpen_inter_preimage (win t).isOpen
          (P.isOpen.isOpenMap_subtype_val _ V.isOpen)
      filter_upwards [ho.mem_nhds ⟨hpw t, _, hpV t, rfl⟩] with z hz
      obtain ⟨hzw, w, hwV, hw⟩ := hz
      exact ⟨hzw, hw ▸ w.2, (show w = ⟨J z, hw ▸ w.2⟩ from Subtype.ext hw) ▸ hwV⟩
    have hlc : ContinuousAt lift (p t) := by
      refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.continuousAt_iff.2 ?_
      refine ((hJ.continuousAt (stripSlab.isOpen.mem_nhds (hpw t).1))).congr ?_
      filter_upwards [hnhds] with z hz
      simp only [Function.comp_apply, lift, dif_pos hz.2]
    have hlift : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ lift (p t) := by
      have hA : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v : V ↦ e t ((v : P) : M)) v₀ :=
        (V.isLocalDiffeomorph_val v₀).comp (K := 𝓡 3) (P := E3)
          (hLD ⟨J (p t), hJP t⟩ (e t) (mem_range_self t) (mem_image_of_mem J (hpw t)))
      refine (hv₀.symm ▸ hA : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun v : V ↦ e t ((v : P) : M)) (lift (p t))).of_comp hlc ?_
      refine ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph _).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with z hz
      simp only [Function.comp_apply, lift, dif_pos hz.2]
      exact heJ t z hz.1
    refine (hlift.comp (K := 𝓡 3) (P := W) (hg _)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz
    simp only [Function.comp_apply, lift, Ψ, dif_pos hz.2]
  have hG : ∀ t (h : turnPolar (t, 1) ∈ D2), G ⟨_, h⟩ = Ψ (p t) := fun t h ↦
    Subtype.ext ((hrim t h).trans (hΨv _ (hJP t) (hpV t)).symm)
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_deckMap 1 ε (p 0)
  have hp01 : deckMap 1 ε (p 0) = p 1 := by
    ext i
    fin_cases i <;> simp [deckMap, p]
  have hdeck : Ψ ∘ deckMap 1 ε =ᶠ[𝓝 (p 0)] Ψ := by
    filter_upwards [stripSlab.isOpen.mem_nhds (hpw 0).1] with z hz
    simp only [Function.comp_apply, Ψ, hper z hz]
  have hpos := det_pos_of_loop_disc G hp hΨ hG hL hp01 hdeck
  rw [hdet] at hpos
  rcases hε with h | h
  · exact h
  · linarith

end Canon.DehnLemma
