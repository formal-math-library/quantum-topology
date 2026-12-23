import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SpatialFamily
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.States
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.PairDeletion

/-!
# Y-graphs with the first ellipse lifted off are deleted

A link in space with the six curves of some Y-graphs, read in space, the first ellipse lifted off
and the ellipses framed zero, loses these curves by Kirby moves: the next ellipse with its leaf,
then the third with its leaf, then the first with its own.

## Main definitions

* `Canon.YGraphModel.stateRegion`: what the states fill.
* `Canon.YGraphModel.IsStateLink`: the link with some of these curves added, with given numbers.

## Main results

* `Canon.YGraphModel.IsSpatialFamily.exists_isStateLink`
* `Canon.YGraphModel.IsSpatialFamily.isKirbyEquivalent_off`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.YGraphModel

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The part of the handlebody filled by the discs and leaves of all states. -/
def stateRegion : Set V :=
  (⋃ j, (fun q : ℝ × ℂ => stateDisc q.1 j q.2) '' Icc 0 1 ×ˢ closedBall 0 1) ∪
    ⋃ j, range (stateCurve 0 (true, j))

/-- The region is compact. -/
theorem isCompact_stateRegion : IsCompact stateRegion :=
  (isCompact_iUnion fun j => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (contDiff_stateDisc j).continuous).union (isCompact_iUnion fun j =>
      (periodic_stateCurve 0 (true, j)).compact_of_continuous one_ne_zero
        (contDiff_stateCurve_apply 0 (true, j)).continuous)

/-- The region lies in the handlebody. -/
theorem stateRegion_subset_domain : stateRegion ⊆ yGraphDomain := by
  refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
  · rintro _ ⟨⟨h, z⟩, ⟨hh, hz⟩, rfl⟩
    exact stateDisc_mem_domain hh j (mem_closedBall_zero_iff.1 hz)
  · rintro _ ⟨t, rfl⟩
    exact stateCurve_mem_domain (by simp) _ t

/-- The discs lie in the region. -/
theorem stateDisc_mem_region {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (j : Fin 3) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stateDisc h j z ∈ stateRegion :=
  .inl (mem_iUnion.2 ⟨j, (h, z), ⟨hh, mem_closedBall_zero_iff.2 hz⟩, rfl⟩)

/-- The curves lie in the region. -/
theorem stateCurve_mem_region {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (c : Bool × Fin 3) (t : ℝ) :
    stateCurve h c t ∈ stateRegion := by
  obtain ⟨_ | _, j⟩ := c
  · exact stateDisc_mem_region hh j (norm_rimPoint _).le
  · exact .inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The components of a link together with the curves of Y-graphs in given states, read in
space. -/
def stateComponents (K : Link) {d : ℕ} (E : Fin d → V → V) (h : Fin d → ℝ) :
    Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℝ → V :=
  Sum.elim K.curve fun a t => E a.1 (stateCurve (h a.1) a.2 t)

/-- The framed link consists of `K` and the curves in `A`, with the framing numbers `φ`. -/
def IsStateLink (K : Link) {d : ℕ} (E : Fin d → V → V) (h : Fin d → ℝ)
    (φ : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ) (A : Finset (Fin d × Bool × Fin 3))
    (F : SpatialFramedLink) : Prop :=
  ∃ e : Fin K.numComponents ⊕ A ≃ Fin F.numComponents, ∀ x,
    F.curve (e x) = stateComponents K E h (x.map id Subtype.val) ∧
      F.framingNumber (e x) = φ (x.map id Subtype.val)

namespace IsSpatialFamily

variable {K : Link} {d : ℕ} {W : Set V} {E : Fin d → V → V} {h : Fin d → ℝ}

/-- A spatial family is smooth where it is defined. -/
theorem contDiffAt (hE : IsSpatialFamily K W E) (i : Fin d) {x : V} (hx : x ∈ W) :
    ContDiffAt ℝ ∞ (E i) x :=
  contMDiffAt_iff_contDiffAt.1 (hE.isLocalDiffeomorphAt i x hx).contMDiffAt

/-- The derivatives of a spatial family are injective. -/
theorem injective_fderiv (hE : IsSpatialFamily K W E) (i : Fin d) {x : V} (hx : x ∈ W) :
    Injective (fderiv ℝ (E i) x) := by
  have h := ((hE.isLocalDiffeomorphAt i x hx).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [← mfderiv_eq_fderiv]
  exact h

variable (hE : IsSpatialFamily K W E) (hW : stateRegion ⊆ W)

include hE hW

/-- The curves read in space, in states `0` and `1`, form with `K` a link. -/
theorem exists_isStateLink (hh : ∀ i, h i = 0 ∨ h i = 1)
    (φ : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ) (A : Finset (Fin d × Bool × Fin 3)) :
    ∃ F, IsStateLink K E h φ A F := by
  classical
  have hI : ∀ i, h i ∈ Icc (0 : ℝ) 1 := fun i => by rcases hh i with e | e <;> simp [e]
  have hmem : ∀ (a : Fin d × Bool × Fin 3) t, stateCurve (h a.1) a.2 t ∈ W :=
    fun a t => hW (stateCurve_mem_region (hI _) _ t)
  let c := stateComponents K E h
  let σ := (Fintype.equivFin (Fin K.numComponents ⊕ A)).symm
  let L : Link :=
    { numComponents := Fintype.card (Fin K.numComponents ⊕ A)
      curve := fun k => c ((σ k).map id Subtype.val)
      smooth := fun k => by
        rcases σ k with i | a
        · exact K.smooth i
        · exact contDiff_iff_contDiffAt.2 fun t =>
            (hE.contDiffAt _ (hmem _ t)).comp t (contDiff_stateCurve_apply _ _).contDiffAt
      periodic := fun k t => by
        rcases σ k with i | a
        · exact K.periodic i t
        · exact congrArg (E _) (periodic_stateCurve _ _ t)
      deriv_ne_zero := fun k t => by
        rcases σ k with i | a
        · exact K.deriv_ne_zero i t
        · intro e
          have hd := ((hE.contDiffAt a.1.1 (hmem a.1 t)).differentiableAt (by simp)).hasFDerivAt
          have := hd.comp_hasDerivAt t
            ((contDiff_stateCurve_apply (h a.1.1) a.1.2).differentiable (by simp) t).hasDerivAt
          exact deriv_stateCurve_ne_zero _ _ t (hE.injective_fderiv _ (hmem a.1 t)
            ((this.deriv.symm.trans e).trans (map_zero _).symm))
      eq_imp := fun k l s t e => by
        suffices hxy : σ k = σ l ∧ ∃ n : ℤ, t = s + n from ⟨σ.injective hxy.1, hxy.2⟩
        generalize σ k = x, σ l = y at e ⊢
        rcases x with i | a <;> rcases y with j | b
        · obtain ⟨rfl, hn⟩ := K.eq_imp i j s t e
          exact ⟨rfl, hn⟩
        · exact (hE.notMem _ _ (hmem b.1 t) (mem_iUnion.2 ⟨i, s, e⟩)).elim
        · exact (hE.notMem _ _ (hmem a.1 s) (mem_iUnion.2 ⟨j, t, e.symm⟩)).elim
        · obtain ⟨⟨i, c⟩, ha⟩ := a
          obtain ⟨⟨i', c'⟩, hb⟩ := b
          obtain rfl : i = i' := by
            by_contra hne
            exact (hE.disjoint hne).le_bot
              ⟨⟨_, hmem (i, c) s, rfl⟩, _, hmem (i', c') t, e.symm⟩
          obtain ⟨rfl, hn⟩ := stateCurve_eq_imp (hh i)
            (hE.injOn i (hmem (i, c) s) (hmem (i, c') t) e)
          exact ⟨rfl, hn⟩ }
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L fun k =>
    φ ((σ k).map id Subtype.val)
  exact ⟨⟨L, v, hv⟩, σ.symm, fun x => ⟨by simp [L, c], by simp [hn]⟩⟩

/-- One ellipse and its leaf are deleted when its disc misses the other ellipses still there. -/
theorem isKirbyEquivalent_erase (hh : ∀ i, h i = 0 ∨ h i = 1)
    {φ : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ} {A : Finset (Fin d × Bool × Fin 3)}
    {F G : SpatialFramedLink} (hF : IsStateLink K E h φ A F) {i : Fin d} {j : Fin 3}
    (ha : (i, false, j) ∈ A) (hb : (i, true, j) ∈ A)
    (hG : IsStateLink K E h φ ((A.erase (i, false, j)).erase (i, true, j)) G)
    (h0 : φ (.inr (i, false, j)) = 0)
    (hclear : ∀ k, k ≠ j → (i, false, k) ∈ A → ∀ z w, ‖z‖ ≤ 1 → ‖w‖ = 1 →
      stateDisc (h i) j z ≠ stateDisc (h i) k w) :
    F.IsKirbyEquivalent G := by
  classical
  have hI : ∀ i, h i ∈ Icc (0 : ℝ) 1 := fun i => by rcases hh i with e | e <;> simp [e]
  set B := (A.erase (i, false, j)).erase (i, true, j) with hB
  obtain ⟨eF, heF⟩ := hF
  obtain ⟨eG, heG⟩ := hG
  have hsub : ∀ a ∈ B, a ∈ A := fun a ha => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  let g : Option (Option (Fin K.numComponents ⊕ B)) → Fin K.numComponents ⊕ A := fun x =>
    x.elim (.inr ⟨_, ha⟩) fun y => y.elim (.inr ⟨_, hb⟩)
      (Sum.map id fun a => ⟨a.1, hsub a.1 a.2⟩)
  have hg : Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (_ | _ | x | ⟨a, ha'⟩) (_ | _ | y | ⟨b, hb'⟩) e <;>
        simp [g, Subtype.ext_iff] at e ⊢ <;>
        first
        | exact e
        | (subst e; simp [hB] at ha')
        | (subst e; simp [hB] at hb')
    · rintro (k | ⟨a, haA⟩)
      · exact ⟨some (some (.inl k)), rfl⟩
      · by_cases h1 : a = (i, false, j)
        · exact ⟨none, by simp [g, h1]⟩
        by_cases h2 : a = (i, true, j)
        · exact ⟨some none, by simp [g, h2]⟩
        exact ⟨some (some (.inr ⟨a, by simp [hB, h1, h2, haA]⟩)), rfl⟩
  let e : Option (Option (Fin G.numComponents)) ≃ Fin F.numComponents :=
    ((eG.symm.optionCongr).optionCongr.trans (Equiv.ofBijective g hg)).trans eF
  have hring : F.curve (e none) = fun t => E i (stateCurve (h i) (false, j) t) :=
    (heF (.inr ⟨_, ha⟩)).1
  have hleaf : F.curve (e (some none)) = fun t => E i (stateCurve (h i) (true, j) t) :=
    (heF (.inr ⟨_, hb⟩)).1
  obtain ⟨hp, hpd⟩ := piercedDisc_crosses (h i) j
  have hdW : ∀ z ∈ closedBall (0 : ℂ) 1, piercedDisc (h i) j z ∈ W := fun z hz =>
    hW (stateDisc_mem_region (hI i) j (norm_discShift (mem_closedBall_zero_iff.1 hz)).1)
  set U : Set ℂ := ball 0 (4 / 3) ∩ piercedDisc (h i) j ⁻¹' W
  have hU : IsOpen U :=
    (contDiffOn_piercedDisc (h i) j).continuousOn.isOpen_inter_preimage isOpen_ball hE.isOpen
  have hsmall : closedBall (0 : ℂ) 1 ⊆ ball 0 (4 / 3) := closedBall_subset_ball (by norm_num)
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ (E i ∘ piercedDisc (h i) j) z =
      (fderiv ℝ (E i) (piercedDisc (h i) j z)).comp (fderiv ℝ (piercedDisc (h i) j) z) :=
    fun z hz => fderiv_comp z ((hE.contDiffAt i (hdW z hz)).differentiableAt (by simp))
      (((contDiffOn_piercedDisc (h i) j).contDiffAt
        (isOpen_ball.mem_nhds (hsmall hz))).differentiableAt (by simp))
  refine SpatialFramedLink.isKirbyEquivalent_of_meridianDisc e (fun k => ?_)
    ((heF (.inr ⟨_, ha⟩)).2.trans h0) hU (fun z hz => ⟨hsmall hz, hdW z hz⟩)
    (η := E i ∘ piercedDisc (h i) j) (fun z hz => ((hE.contDiffAt i hz.2).comp z
      ((contDiffOn_piercedDisc (h i) j).contDiffAt (isOpen_ball.mem_nhds hz.1))).contDiffWithinAt)
    (fun z hz => ?_) (fun z hz w hw he => injOn_piercedDisc _ _ (hsmall hz) (hsmall hw)
      (hE.injOn i (hdW z hz) (hdW w hw) he)) ?_ ⟨1 / 2, ?_, fun v hv => ?_⟩ fun z hz hz0 x => ?_
  · obtain ⟨y, rfl⟩ := eG.surjective k
    have h1 : e (some (some (eG y))) = eF (y.map id fun a => ⟨a.1, hsub a.1 a.2⟩) := by
      show eF (g (some (some (eG.symm (eG y))))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [h1, (heF _).1, (heF _).2, (heG y).1, (heG y).2, Sum.map_map]
    exact ⟨rfl, rfl⟩
  · rw [hd z hz]
    exact (hE.injective_fderiv i (hdW z hz)).comp
      (injective_fderiv_piercedDisc _ _ (mem_ball_zero_iff.1 (hsmall hz)))
  · rw [hring]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have hlt : rimPoint (if j = 0 then t else 1 / 4 - t) ∈ discShift '' sphere 0 1 := by
        set w := rimPoint (if j = 0 then t else 1 / 4 - t)
        have hw : ‖w‖ = 1 := norm_rimPoint _
        refine ⟨(w - 3 / 4) / (1 - 3 / 4 * w), mem_sphere_zero_iff_norm.2 ?_, ?_⟩
        · rw [norm_div, div_eq_one_iff_eq]
          · rw [← Real.sqrt_sq (norm_nonneg (w - 3 / 4)),
              ← Real.sqrt_sq (norm_nonneg (1 - 3 / 4 * w))]
            congr 1
            simp only [Complex.sq_norm, Complex.normSq_apply]
            have hn := congrArg (fun r : ℝ => r ^ 2) hw
            simp only [one_pow, Complex.sq_norm, Complex.normSq_apply] at hn
            norm_num
            nlinarith
          · intro e0
            have := congrArg norm (sub_eq_zero.1 (norm_eq_zero.1 e0))
            simp [hw] at this
            norm_num at this
        · have hne : (1 : ℂ) - 3 / 4 * w ≠ 0 := fun e0 => by
            have := congrArg norm (sub_eq_zero.1 e0)
            simp [hw] at this
            norm_num at this
          rw [discShift, div_add' _ _ _ hne,
            show (1 : ℂ) + 3 / 4 * ((w - 3 / 4) / (1 - 3 / 4 * w)) = 7 / 16 / (1 - 3 / 4 * w) by
              rw [eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]; ring,
            div_div_div_cancel_right₀ hne, div_eq_iff (by norm_num)]
          ring
      obtain ⟨z, hz, hzw⟩ := hlt
      exact ⟨z, hz, by simp [piercedDisc, hzw, stateCurve]⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨s, hs⟩ : discShift z ∈ range rimPoint := by
        rw [range_rimPoint]
        exact mem_sphere_zero_iff_norm.2 ((norm_discShift hz'.le).2.2 hz')
      refine ⟨if j = 0 then s else 1 / 4 - s, ?_⟩
      simp only [stateCurve, piercedDisc, comp_apply, ← hs]
      split_ifs <;> simp
  · rw [hleaf]
    exact congrArg (E i) hp
  · have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    rw [hd 0 h0m, hleaf] at hv
    have hl := ((hE.contDiffAt i (hp ▸ hdW 0 h0m)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      ((contDiff_stateCurve_apply (h i) (true, j)).differentiable (by simp) _).hasDerivAt
    rw [show deriv (fun t => E i (stateCurve (h i) (true, j) t)) (1 / 2) = _ from hl.deriv,
      ContinuousLinearMap.comp_apply, hp] at hv
    exact hpd v (hE.injective_fderiv i (hp ▸ hdW 0 h0m) hv)
  · rintro ⟨t, ht⟩
    rcases x with _ | k
    · rw [hleaf] at ht
      have he := hE.injOn i (hW (stateCurve_mem_region (hI i) _ t)) (hdW z hz) ht
      have hz1 := mem_closedBall_zero_iff.1 hz
      obtain ⟨-, hzc⟩ := stateDisc_notMem_leaf (hI i) (norm_discShift hz1).1 (norm_rimPoint t)
        he.symm
      refine hz0 (injOn_discShift (hsmall hz) (hsmall (mem_closedBall_self zero_le_one)) ?_)
      rw [hzc]; simp [discShift]
    obtain ⟨y, rfl⟩ := eG.surjective k
    have h1 : e (some (some (eG y))) = eF (y.map id fun a => ⟨a.1, hsub a.1 a.2⟩) := by
      show eF (g (some (some (eG.symm (eG y))))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [h1, (heF _).1] at ht
    rcases y with k | ⟨⟨i', c⟩, hc⟩
    · exact hE.notMem i _ (hdW z hz) (mem_iUnion.2 ⟨k, t, ht⟩)
    · have hi : i' = i := by
        by_contra hne
        exact (hE.disjoint hne).le_bot
          ⟨⟨_, hW (stateCurve_mem_region (hI i') c t), ht⟩, _, hdW z hz, rfl⟩
      subst hi
      have he := hE.injOn i' (hW (stateCurve_mem_region (hI i') c t)) (hdW z hz) ht
      have hz1 := mem_closedBall_zero_iff.1 hz
      obtain ⟨_ | _, k⟩ := c
      · refine hclear k ?_ (hsub _ hc) _ _ (norm_discShift hz1).1 (norm_rimPoint _) he.symm
        rintro rfl
        simp [hB] at hc
      · obtain ⟨rfl, -⟩ := stateDisc_notMem_leaf (hI i') (norm_discShift hz1).1 (norm_rimPoint t)
          he.symm
        simp [hB] at hc

/-- The curves of the Y-graphs outside `S`, their first ellipses lifted off, are deleted. -/
theorem isKirbyEquivalent_off {S : Finset (Fin d)}
    {φ : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) → ℤ}
    (hS : ∀ i ∈ S, h i = 0) (hS' : ∀ i ∉ S, h i = 1)
    (hφ : ∀ i j, φ (.inr (i, false, j)) = 0) {F G : SpatialFramedLink}
    (hF : IsStateLink K E h φ Finset.univ F) (hG : IsStateLink K E h φ (S ×ˢ Finset.univ) G) :
    F.IsKirbyEquivalent G := by
  classical
  have hh : ∀ i, h i = 0 ∨ h i = 1 := fun i =>
    if hi : i ∈ S then .inl (hS i hi) else .inr (hS' i hi)
  suffices key : ∀ T : Finset (Fin d), Disjoint S T → ∀ {F G : SpatialFramedLink},
      IsStateLink K E h φ ((S ∪ T) ×ˢ Finset.univ) F →
      IsStateLink K E h φ (S ×ˢ Finset.univ) G → F.IsKirbyEquivalent G by
    refine key Sᶜ disjoint_compl_right ?_ hG
    rwa [Finset.union_compl, Finset.univ_product_univ]
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _ F G hF hG
    rw [Finset.union_empty] at hF
    obtain ⟨eF, heF⟩ := hF
    obtain ⟨eG, heG⟩ := hG
    refine .rel _ _ (.inl (SpatialFramedLink.isIsotopicUnoriented_of_image (eF.symm.trans eG)
      .refl (fun k => ?_) fun k => ?_))
    · show id '' _ = _
      rw [image_id]
      obtain ⟨x, rfl⟩ := eF.surjective k
      simp [(heF x).1, (heG x).1]
    · obtain ⟨x, rfl⟩ := eF.surjective k
      simp [(heF x).2, (heG x).2]
  | @insert i T hi ih =>
    intro hd F G hF hG
    rw [Finset.disjoint_insert_right] at hd
    have h1 : h i = 1 := hS' i hd.1
    set A₀ := (S ∪ insert i T) ×ˢ (Finset.univ : Finset (Bool × Fin 3)) with hA₀
    set A₁ := (A₀.erase (i, false, 1)).erase (i, true, 1) with hA₁
    set A₂ := (A₁.erase (i, false, 2)).erase (i, true, 2) with hA₂
    set A₃ := (A₂.erase (i, false, 0)).erase (i, true, 0) with hA₃
    obtain ⟨F₁, hF₁⟩ := hE.exists_isStateLink hW hh φ A₁
    obtain ⟨F₂, hF₂⟩ := hE.exists_isStateLink hW hh φ A₂
    obtain ⟨F₃, hF₃⟩ := hE.exists_isStateLink hW hh φ A₃
    have hring : ∀ {j k : Fin 3}, k ≠ j → ∀ {z w : ℂ}, ‖z‖ ≤ 1 → ‖w‖ = 1 →
        stateDisc (h i) j z = stateDisc (h i) k w → j ≠ 1 ∧ k = 1 ∨ j = 0 ∧ k = 2 := by
      intro j k hkj z w hz hw e
      rcases stateDisc_notMem_ring (by simp [h1]) hkj hz hw e with h | ⟨-, -, hlt⟩ | h
      · exact .inl h
      · rw [h1] at hlt; norm_num at hlt
      · exact .inr h
    have s₁ : F.IsKirbyEquivalent F₁ := hE.isKirbyEquivalent_erase hW hh hF
      (by simp [hA₀]) (by simp [hA₀]) hF₁ (hφ _ _) fun k hk hm z w hz hw e => by
        rcases hring hk hz hw e with h | h <;> simp at h
    have s₂ : F₁.IsKirbyEquivalent F₂ := hE.isKirbyEquivalent_erase hW hh hF₁
      (by simp [hA₁, hA₀]) (by simp [hA₁, hA₀]) hF₂ (hφ _ _) fun k hk hm z w hz hw e => by
        rcases hring hk hz hw e with ⟨-, rfl⟩ | ⟨h, -⟩
        · simp [hA₁] at hm
        · exact absurd h (by decide)
    have s₃ : F₂.IsKirbyEquivalent F₃ := hE.isKirbyEquivalent_erase hW hh hF₂
      (by simp [hA₂, hA₁, hA₀]) (by simp [hA₂, hA₁, hA₀]) hF₃ (hφ _ _)
      fun k hk hm z w hz hw e => by
        rcases hring hk hz hw e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hA₂, hA₁] at hm
    refine ((s₁.trans _ _ _ s₂).trans _ _ _ s₃).trans _ _ _ (ih hd.2 ?_ hG)
    suffices A₃ = (S ∪ T) ×ˢ Finset.univ from this ▸ hF₃
    ext ⟨i', b, j⟩
    by_cases hii : i' = i
    · subst hii
      fin_cases j <;> cases b <;> simp [hA₃, hA₂, hA₁, hA₀, hd.1, hi]
    · simp [hA₃, hA₂, hA₁, hA₀, hii]

end IsSpatialFamily

end Canon.YGraphModel

end
