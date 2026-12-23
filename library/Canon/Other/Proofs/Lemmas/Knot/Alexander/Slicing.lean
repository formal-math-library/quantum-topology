import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Shear
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Straighten
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Surfaces cut into graphical slabs

A slicing of a surface consists of levels between which shears make it a graph over the plane, near
which it is vertical, and of the circles in which it meets them. A compact surface with finitely
many critical points of the height, at different heights, has one after a diffeomorphism of space
that keeps heights.

## Main definitions

* `Canon.Alexander.SeparatedByCircles`: every embedded circle separates the set;
* `Canon.Alexander.Slicing`.

## Main results

* `Canon.Alexander.exists_slicing`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- Every embedded circle in the set separates it. -/
def SeparatedByCircles (S : Set (ℂ × ℝ)) : Prop :=
  ∀ γ : ℂ → ℂ × ℝ, ContinuousOn γ (sphere 0 1) → InjOn γ (sphere 0 1) → γ '' sphere 0 1 ⊆ S →
    ¬ IsPreconnected (S \ γ '' sphere 0 1)

/-- The property passes to images under diffeomorphisms. -/
lemma SeparatedByCircles.image {S : Set (ℂ × ℝ)} (h : SeparatedByCircles S)
    (Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : SeparatedByCircles (Φ '' S) := fun γ hγ hinj hsub hpre => by
  refine h (Φ.symm ∘ γ) (Φ.symm.continuous.comp_continuousOn hγ)
    (Φ.symm.injective.comp_injOn hinj) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, e⟩ := hsub ⟨z, hz, rfl⟩
    simp only [comp_apply, ← e, Φ.symm_apply_apply]
    exact hp
  · have := hpre.image Φ.symm Φ.symm.continuous.continuousOn
    have e : ∀ T U : Set (ℂ × ℝ), Φ.symm '' (T \ U) = Φ.symm '' T \ Φ.symm '' U := fun T U =>
      image_sdiff Φ.symm.injective T U
    rw [e, ← image_comp, ← image_comp] at this
    simpa [comp_def] using this

/-- Levels cutting a surface into slabs over each of which a shear makes it a graph, with the
surface vertical near each level, and the circles in which it meets the levels. -/
structure Slicing (S : Set (ℂ × ℝ)) where
  /-- A defining function of the surface. -/
  defFun : DefiningFunction S
  isCompact : IsCompact S
  isConnected : IsConnected S
  separated : SeparatedByCircles S
  /-- The number of slabs. -/
  numSlabs : ℕ
  /-- The levels. -/
  level : ℕ → ℝ
  /-- The half-width of the bands around the levels. -/
  width : ℝ
  width_pos : 0 < width
  gap : ∀ i, level i + 2 * width < level (i + 1)
  mem_slabs : ∀ x ∈ S, x.2 ∈ Ioo (level 0) (level numSlabs)
  vertical : ∀ i ≤ numSlabs, ∀ x z, |z - level i| ≤ width → ((x, z) ∈ S ↔ (x, level i) ∈ S)
  exists_shear : ∀ i < numSlabs, ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, (G p).2 = p.2) ∧
    InjOn (fun p => (G p).1) (S ∩ Prod.snd ⁻¹' Icc (level i) (level (i + 1))) ∧
    ∀ x ∈ S, x.2 ∈ Icc (level i) (level (i + 1)) → ∀ v, fderiv ℝ defFun.toFun x v = 0 →
      fderiv ℝ (fun p => (G p).1) x v = 0 → v = 0
  /-- The number of circles in the levels. -/
  numCircles : ℕ
  /-- The level of a circle. -/
  circleLevel : Fin numCircles → ℕ
  circleLevel_le : ∀ j, circleLevel j ≤ numSlabs
  /-- A chart of the plane in which a circle is the unit circle. -/
  chart : Fin numCircles → ℂ ≃ₘ[ℝ] ℂ
  mem_level_iff : ∀ i ≤ numSlabs, ∀ x,
    (x, level i) ∈ S ↔ ∃ j, circleLevel j = i ∧ x ∈ chart j '' sphere 0 1
  disjoint_circles : ∀ j k, j ≠ k → circleLevel j = circleLevel k →
    Disjoint (chart j '' sphere 0 1) (chart k '' sphere 0 1)

/-- An increasing sequence of points, with steps between bounds, avoiding a finite set. -/
lemma exists_levels {C : Set ℝ} (hC : C.Finite) (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ → ℝ, ∀ i, a i ∉ C ∧ a i + ε / 8 ≤ a (i + 1) ∧ a (i + 1) < a i + ε ∧
      l + i * (ε / 4) ≤ a i ∧ a i < l + i * (ε / 4) + ε / 8 := by
  have h : ∀ i : ℕ, ∃ t ∈ Ioo (l + i * (ε / 4)) (l + i * (ε / 4) + ε / 8), t ∉ C := fun i =>
    (Ioo_infinite (by linarith)).exists_notMem_finset hC.toFinset |>.imp
      fun t ht => ⟨ht.1, by simpa using ht.2⟩
  choose a ha haC using h
  refine ⟨a, fun i => ⟨haC i, ?_, ?_, (ha i).1.le, (ha i).2⟩⟩ <;>
    have h1 := (ha i) <;> have h2 := ha (i + 1) <;> push_cast [mem_Ioo] at h1 h2 <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- A compact surface with finitely many critical points of the height, at different heights, gets
a slicing after a diffeomorphism of space that keeps heights. -/
theorem exists_slicing {S : Set (ℂ × ℝ)} (u : DefiningFunction S) (hS : IsCompact S)
    (hconn : IsConnected S) (hsep : SeparatedByCircles S)
    (hfin : {x ∈ S | u.IsCritical x}.Finite)
    (hone : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → u.IsCritical x → u.IsCritical y → x = y) :
    ∃ L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), Nonempty (Slicing (L '' S)) := by
  classical
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have hRz : ∀ x ∈ S, |x.2| ≤ |R| := fun x hx =>
    (Real.norm_eq_abs x.2).symm.le.trans ((norm_snd_le x).trans ((hR x hx).trans (le_abs_self R)))
  set l : ℝ := -|R| - 1
  set m : ℝ := |R| + 1
  choose G I hIo hcI hG2 hGinj hGd using fun c => u.exists_shear hS (c := c)
    fun x hx y hy hxc hyc => hone x hx y hy (hxc.trans hyc.symm)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := l) (b := m + 1))
    hIo fun c _ => mem_iUnion.2 ⟨c, hcI c⟩
  set ε' := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  obtain ⟨a, ha⟩ := exists_levels (hfin.image Prod.snd) l hε'
  obtain ⟨n, hn⟩ := exists_nat_gt ((m - l) / (ε' / 4))
  have hn' : m < a n := by
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith [(ha n).2.2.2.1]
  -- straighten at the levels up to the first one above the surface
  have hex : ∃ k, m < a k := ⟨n, hn'⟩
  set N := Nat.find hex
  set A : Finset ℝ := (Finset.range (N + 1)).image a
  have hA : ∀ i ≤ N, a i ∈ A := fun i hi =>
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨L, δ, hδ, hL2, hLfix, hLvert⟩ := u.exists_straighten A
    (fun a _ => ⟨1, one_pos, hS.inter_right (isClosed_Icc.preimage continuous_snd)⟩)
    fun x hx hxA hcrit => by
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 hxA
    exact (ha i).1 ⟨x, ⟨hx, hcrit⟩, e.symm⟩
  set v := u.map L
  have hlev : ∀ i ≤ N, ∀ x, (x, a i) ∈ L '' S ↔ (x, a i) ∈ S := fun i hi x =>
    hLvert (a i) (hA i hi) x (a i) (by simpa using hδ.le)
  -- the circles
  have hcirc : ∀ i : Fin (N + 1), ∃ (k : ℕ) (ψ : Fin k → ℂ ≃ₘ[ℝ] ℂ),
      Pairwise (Disjoint on fun j => ψ j '' sphere 0 1) ∧
      ⋃ j, ψ j '' sphere 0 1 = {x | (x, a i) ∈ S} := fun i => by
    have hmk : Continuous fun x : ℂ => (x, a i) := Continuous.prodMk_left _
    refine exists_circles (h := fun x => u.toFun (x, a i)) (N := {x | (x, a i) ∈ u.dom})
      (u.isOpen_dom.preimage hmk) ?_ (fun x hx => u.subset_dom hx)
      (u.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx)
      (fun x hx => u.mem_iff _ hx) fun x hx h0 => ?_
    · exact (hS.image continuous_fst).of_isClosed_subset (hS.isClosed.preimage hmk)
        fun x hx => ⟨(x, a i), hx, rfl⟩
    · refine (ha i).1 ⟨(x, a i), ⟨hx, fun b => ?_⟩, rfl⟩
      have hd : HasFDerivAt (fun y => u.toFun (y, a i))
          ((fderiv ℝ u.toFun (x, a i)).comp (.inl ℝ ℂ ℝ)) x :=
        (((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt).comp x
          (hasFDerivAt_prodMk_left x (a i))
      rw [hd.fderiv] at h0
      simpa using DFunLike.congr_fun h0 b
  choose k ψ hψd hψU using hcirc
  let e := (Fintype.equivFin (Σ i : Fin (N + 1), Fin (k i))).symm
  refine ⟨L, ⟨{
    defFun := v
    isCompact := hS.image L.continuous
    isConnected := hconn.image _ L.continuous.continuousOn
    separated := hsep.image L
    numSlabs := N
    level := a
    width := min δ (ε' / 32)
    width_pos := lt_min hδ (by linarith)
    gap := fun i => by linarith [(ha i).2.1, min_le_right δ (ε' / 32)]
    mem_slabs := ?_
    vertical := fun i hi x z hz => (hLvert (a i) (hA i hi) x z
      (hz.trans (min_le_left _ _))).trans (hlev i hi x).symm
    exists_shear := ?_
    numCircles := _
    circleLevel := fun j => (e j).1
    circleLevel_le := fun j => Nat.lt_succ_iff.1 (e j).1.2
    chart := fun j => ψ (e j).1 (e j).2
    mem_level_iff := fun i hi x => ?_
    disjoint_circles := ?_ }⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hL2]
    have h0 := (ha 0).2.2.2.2
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at h0
    have := abs_le.1 (hRz p hp)
    have hN : m < a N := Nat.find_spec hex
    exact ⟨by linarith [min_le_right ε 1], by linarith⟩
  · intro i hi
    have hle : a i ≤ m := not_lt.1 (Nat.find_min hex hi)
    obtain ⟨c, hc⟩ := hball (a i) ⟨by
      have := (ha i).2.2.2.1
      have : (0 : ℝ) ≤ i * (ε' / 4) := by positivity
      linarith, by linarith⟩
    have hsub : Icc (a i) (a (i + 1)) ⊆ I c := fun z hz => hc (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2, (ha i).2.2.1, min_le_left ε 1])
    refine ⟨L.symm.trans (G c), fun p => ?_, ?_, ?_⟩
    · show (G c (L.symm p)).2 = p.2
      rw [hG2, ← hL2 (L.symm p), L.apply_symm_apply]
    · rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩ _ ⟨⟨q, hq, rfl⟩, hq'⟩ heq
      simp only [mem_preimage, hL2] at hp' hq'
      simp only [Diffeomorph.coe_trans, comp_apply, L.symm_apply_apply] at heq
      rw [hGinj c ⟨hp, hsub hp'⟩ ⟨hq, hsub hq'⟩ heq]
    · rintro _ ⟨p, hp, rfl⟩ hp' w hw hw'
      rw [hL2] at hp'
      have hsd : HasFDerivAt L.symm (fderiv ℝ L.symm (L p)) (L p) :=
        (L.symm.contDiff.differentiable (by simp) _).hasFDerivAt
      have hu : HasFDerivAt u.toFun (fderiv ℝ u.toFun p) (L.symm (L p)) := by
        rw [L.symm_apply_apply]
        exact ((u.contDiffAt (u.subset_dom hp)).differentiableAt (by simp)).hasFDerivAt
      have hg : HasFDerivAt (fun q => (G c q).1) (fderiv ℝ (fun q => (G c q).1) p)
          (L.symm (L p)) := by
        rw [L.symm_apply_apply]
        exact (contDiff_fst.comp (G c).contDiff).differentiable (by simp) p |>.hasFDerivAt
      have h1 : fderiv ℝ v.toFun (L p) = (fderiv ℝ u.toFun p).comp (fderiv ℝ L.symm (L p)) :=
        (hu.comp (L p) hsd).fderiv
      have h2 : fderiv ℝ (fun q => ((L.symm.trans (G c)) q).1) (L p) =
          (fderiv ℝ (fun q => (G c q).1) p).comp (fderiv ℝ L.symm (L p)) :=
        (hg.comp (L p) hsd).fderiv
      rw [h1] at hw
      rw [h2] at hw'
      have hz := hGd c p hp (hsub hp') _ hw hw'
      have h3 : (fderiv ℝ L (L.symm (L p))).comp (fderiv ℝ L.symm (L p)) =
          ContinuousLinearMap.id ℝ _ :=
        ((L.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ hsd).unique
          ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall L.apply_symm_apply))
      have := DFunLike.congr_fun h3 w
      rw [ContinuousLinearMap.comp_apply, show fderiv ℝ L.symm (L p) w = 0 from hz,
        map_zero] at this
      exact this.symm
  · rw [hlev i hi]
    have hU := Set.ext_iff.1 (hψU ⟨i, Nat.lt_succ_of_le hi⟩) x
    simp only [mem_iUnion, mem_ofPred_eq] at hU
    rw [← hU]
    refine ⟨fun ⟨j, hj⟩ => ⟨e.symm ⟨_, j⟩, by simp, by rw [e.apply_symm_apply]; exact hj⟩, ?_⟩
    rintro ⟨j, hj, hx⟩
    generalize e j = p at hj hx
    obtain ⟨i', j'⟩ := p
    obtain rfl : i' = ⟨i, Nat.lt_succ_of_le hi⟩ := Fin.ext hj
    exact ⟨j', hx⟩
  · intro j j' hne heq
    have hne' : e j ≠ e j' := e.injective.ne hne
    show Disjoint (ψ (e j).1 (e j).2 '' sphere 0 1) (ψ (e j').1 (e j').2 '' sphere 0 1)
    generalize e j = p, e j' = q at heq hne'
    obtain ⟨i, s⟩ := p
    obtain ⟨i', t⟩ := q
    obtain rfl : i = i' := Fin.ext heq
    exact hψd i fun h => hne' (congrArg (Sigma.mk i) h)

end Canon.Alexander

end
