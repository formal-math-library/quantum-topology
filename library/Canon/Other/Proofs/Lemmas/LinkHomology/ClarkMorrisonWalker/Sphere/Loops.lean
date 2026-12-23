import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The classes of loops of the pole about a link in space

A loop of the pole that misses a link gives a loop of rotations of the link; seen from a drawn
link along an isotopy, its class may be trivial. This depends only on the continuous loop near
it, is kept by homotopies, passes to composites, and moves along isotopies.

## Main definitions

* `Link.IsLoopOff`; `SphereTurn.joinLoops`;
* `ClarkMorrisonWalker.IsTrivialLoop`, `ClarkMorrisonWalker.IsTrivialNear`.

## Main results

* `ClarkMorrisonWalker.isTrivialNear_iff_isTrivialLoop`,
  `ClarkMorrisonWalker.isTrivialNear_iff_of_family`;
* `ClarkMorrisonWalker.isTrivialNear_join_iff`, `ClarkMorrisonWalker.isTrivialNear_iff_transport`.
-/

noncomputable section

open Set Function Filter Metric CategoryTheory
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon

open SphereIsotopy SphereTurn

namespace SphereTurn

/-- The unit vector towards a non-zero vector. -/
def unitVector (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := ‖x‖⁻¹ • x

theorem norm_unitVector {x : EuclideanSpace ℝ (Fin 4)} (h : x ≠ 0) : ‖unitVector x‖ = 1 := by
  rw [unitVector, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem unitVector_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ = 1) :
    unitVector x = x := by
  simp [unitVector, h]

/-- Near the sphere the unit vector is at most twice as far from a point of it. -/
theorem norm_unitVector_sub_le {x y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (h : ‖x - y‖ < 1) : ‖unitVector x - y‖ ≤ 2 * ‖x - y‖ := by
  have hx : x ≠ 0 := fun e => by simp [e, hy] at h
  have h1 : ‖unitVector x - x‖ = |1 - ‖x‖| := by
    rw [show unitVector x - x = (‖x‖⁻¹ - 1) • x by rw [sub_smul, one_smul]; rfl, norm_smul,
      Real.norm_eq_abs, ← abs_of_pos (norm_pos_iff.2 hx), ← abs_mul, abs_of_pos (norm_pos_iff.2 hx),
      sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have h2 : |1 - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm, ← hy]
    exact abs_norm_sub_norm_le x y
  calc ‖unitVector x - y‖ ≤ ‖unitVector x - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 2 * ‖x - y‖ := by linarith

theorem contDiff_unitVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 4)} (hf : ContDiff ℝ ∞ f) (h : ∀ x, f x ≠ 0) :
    ContDiff ℝ ∞ fun x => unitVector (f x) :=
  ((hf.norm ℝ h).inv fun x => norm_ne_zero_iff.2 (h x)).smul hf

/-- One loop and then another, each at twice the speed. -/
def joinLoops (γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if s ≤ 1 / 2 then γ (2 * s) else γ' (2 * s - 1)

theorem joinLoops_eq_add_sub {γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)}
    (h : ∀ s, 1 ≤ s → γ s = pole) (h' : ∀ s, s ≤ 0 → γ' s = pole) :
    joinLoops γ γ' = fun s => γ (2 * s) + γ' (2 * s - 1) - pole := by
  funext s
  unfold joinLoops
  split_ifs with hs
  · rw [h' _ (by linarith), add_sub_cancel_right]
  · rw [h _ (by linarith), add_sub_cancel_left]

end SphereTurn

namespace Link

/-- A continuous loop of the sphere at the pole that misses the link. -/
structure IsLoopOff (A : Link) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  continuous : Continuous γ
  norm_eq : ∀ s, ‖γ s‖ = 1
  eq_of_nonpos : ∀ s, s ≤ 0 → γ s = pole
  eq_of_one_le : ∀ s, 1 ≤ s → γ s = pole
  ne_curve : ∀ i s t, A.toSphereLink.curve i t ≠ γ s

variable {A : Link} {γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)}

theorem isLoopOff_of_isPolePath
    (h : (SphereIsotopy.refl A.toSphereLink).IsPolePath γ) : A.IsLoopOff γ :=
  ⟨h.smooth.continuous, h.norm_eq, h.eq_of_nonpos, h.eq_of_one_le, h.ne_curve⟩

theorem IsLoopOff.join (h : A.IsLoopOff γ) (h' : A.IsLoopOff γ') :
    A.IsLoopOff (joinLoops γ γ') where
  continuous := by
    rw [joinLoops_eq_add_sub h.eq_of_one_le h'.eq_of_nonpos]
    exact ((h.continuous.comp (continuous_const.mul continuous_id)).add
      (h'.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const))).sub
        continuous_const
  norm_eq s := by
    unfold joinLoops
    split
    exacts [h.norm_eq _, h'.norm_eq _]
  eq_of_nonpos s hs := by
    rw [joinLoops, if_pos (by linarith), h.eq_of_nonpos _ (by linarith)]
  eq_of_one_le s hs := by
    rw [joinLoops, if_neg (by linarith), h'.eq_of_one_le _ (by linarith)]
  ne_curve i s t := by
    unfold joinLoops
    split
    exacts [h.ne_curve i _ t, h'.ne_curve i _ t]

/-- What is near enough to a loop off the link is off it. -/
theorem IsLoopOff.exists_margin (h : A.IsLoopOff γ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ i s t, δ ≤ ‖A.toSphereLink.curve i t - γ s‖ := by
  have himg : ∀ s, γ s ∈ γ '' Icc 0 1 := fun s => by
    rcases le_total s 0 with hs | hs
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h.eq_of_nonpos 0 le_rfl, h.eq_of_nonpos s hs]⟩
    rcases le_total s 1 with hs' | hs'
    · exact ⟨s, ⟨hs, hs'⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h.eq_of_one_le 1 le_rfl, h.eq_of_one_le s hs']⟩
  have hB : IsCompact (⋃ i, range (A.toSphereLink.curve i)) := isCompact_iUnion fun i =>
    (A.toSphereLink.periodic i).compact_of_continuous one_ne_zero
      (A.toSphereLink.smooth i).continuous
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image h.continuous).exists_thickening_subset_open
    hB.isClosed.isOpen_compl (by
      rintro _ ⟨s, -, rfl⟩ hs
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hs
      exact h.ne_curve i s t ht)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun i s t => ?_⟩
  by_contra hlt
  exact hsub (mem_thickening_iff.2 ⟨γ s, himg s,
    (dist_eq_norm _ _).trans_lt ((not_le.1 hlt).trans_le (min_le_left _ _))⟩)
    (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- There are smooth loops off the link as near as desired. -/
theorem IsLoopOff.exists_isPolePath_near (h : A.IsLoopOff γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, (SphereIsotopy.refl A.toSphereLink).IsPolePath q ∧ ∀ s, ‖q s - γ s‖ < ε := by
  obtain ⟨δ, hδ, hδ1, hne⟩ := h.exists_margin
  set η := min ε δ / 4
  have hη : 0 < η := by positivity
  obtain ⟨g, hg, hgd, hgs⟩ := (h.continuous.sub continuous_const :
    Continuous fun s => γ s - pole).exists_contDiff_approx (n := (⊤ : ℕ∞)) (continuous_const
      (y := η)) fun _ => hη
  have hclose : ∀ s, ‖g s + pole - γ s‖ < η := fun s => by
    simpa [dist_eq_norm, sub_sub_eq_add_sub] using hgd s
  have hη1 : η < 1 := by
    have : min ε δ ≤ 1 := (min_le_right _ _).trans hδ1
    simp only [η]; linarith
  have hne0 : ∀ s, g s + pole ≠ 0 := fun s e => by
    have := hclose s
    rw [e, zero_sub, norm_neg, h.norm_eq] at this
    linarith
  have hrest : ∀ s, s ≤ 0 ∨ 1 ≤ s → unitVector (g s + pole) = pole := fun s hs => by
    have h0 : g s = 0 := notMem_support.1 fun hmem => hgs hmem (by
      rcases hs with hs | hs
      · simp [h.eq_of_nonpos s hs]
      · simp [h.eq_of_one_le s hs])
    rw [h0, zero_add, unitVector_of_norm_eq_one norm_pole]
  have hd : ∀ s, ‖unitVector (g s + pole) - γ s‖ < min ε δ := fun s => by
    have := norm_unitVector_sub_le (h.norm_eq s) ((hclose s).trans hη1)
    have := hclose s
    have : 0 < min ε δ := lt_min hε hδ
    simp only [η] at *
    linarith
  exact ⟨fun s => unitVector (g s + pole), ⟨⟨contDiff_unitVector (hg.add contDiff_const) hne0,
    fun s => norm_unitVector (hne0 s), fun s hs => hrest s (.inl hs),
    fun s hs => hrest s (.inr hs)⟩, fun i s t e => by
      have h1 : δ ≤ ‖unitVector (g s + pole) - γ s‖ := e ▸ hne i s t
      linarith [hd s, min_le_right ε δ]⟩, fun s => (hd s).trans_le (min_le_left _ _)⟩

end Link

namespace SphereIsotopy

/-- The rotations along two smooth loops joined off a link are isotopic off the pole. -/
theorem isIsotopicOff_turn_of_near {A : Link} {γ q q' : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ}
    (hγ : A.IsLoopOff γ) (hδ : δ ≤ 1) (hne : ∀ i s t, δ ≤ ‖A.toSphereLink.curve i t - γ s‖)
    (hq : (SphereIsotopy.refl A.toSphereLink).IsPolePath q)
    (hq' : (SphereIsotopy.refl A.toSphereLink).IsPolePath q') (h : ∀ s, ‖q s - γ s‖ < δ / 4)
    (h' : ∀ s, ‖q' s - γ s‖ < δ / 4) :
    ((SphereIsotopy.refl A.toSphereLink).turn hq.toIsRestingPath).IsIsotopicOff
      ((SphereIsotopy.refl A.toSphereLink).turn hq'.toIsRestingPath) := by
  let mix : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun u s =>
    (1 - smoothTransition u) • q s + smoothTransition u • q' s
  have hmix : ∀ u s, ‖mix u s - γ s‖ < δ / 4 := fun u s => by
    refine mem_ball_iff_norm.1 (convex_ball (γ s) (δ / 4) (mem_ball_iff_norm.2 (h s))
      (mem_ball_iff_norm.2 (h' s)) (sub_nonneg.2 (smoothTransition.le_one u))
        (smoothTransition.nonneg u) (sub_add_cancel _ _))
  have hne0 : ∀ u s, mix u s ≠ 0 := fun u s e => by
    have := hmix u s
    rw [e, zero_sub, norm_neg, hγ.norm_eq] at this
    linarith
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => unitVector (mix z.1 z.2) :=
    contDiff_unitVector (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
      (hq.smooth.comp contDiff_snd)).add ((smoothTransition.contDiff.comp contDiff_fst).smul
        (hq'.smooth.comp contDiff_snd))) fun z => hne0 z.1 z.2
  have hp : ∀ u, (SphereIsotopy.refl A.toSphereLink).IsPolePath fun s => unitVector (mix u s) :=
    fun u => ⟨⟨(hc.comp ((contDiff_const (c := u)).prodMk contDiff_id) :),
      fun s => norm_unitVector (hne0 u s),
      fun s hs => by
        simp only [mix, hq.eq_of_nonpos s hs, hq'.eq_of_nonpos s hs, ← add_smul, sub_add_cancel,
          one_smul, unitVector_of_norm_eq_one norm_pole],
      fun s hs => by
        simp only [mix, hq.eq_of_one_le s hs, hq'.eq_of_one_le s hs, ← add_smul, sub_add_cancel,
          one_smul, unitVector_of_norm_eq_one norm_pole]⟩, fun i s t e => by
      have hδ' := hmix u s
      have h2 := norm_unitVector_sub_le (hγ.norm_eq s) (by linarith)
      have h1 := hne i s t
      rw [show A.toSphereLink.curve i t = unitVector (mix u s) from e] at h1
      linarith [norm_nonneg (mix u s - γ s)]⟩
  have := isIsotopicOff_turn (F := fun _ => SphereIsotopy.refl A.toSphereLink) hp hc (fun _ => rfl)
    fun i => (A.toSphereLink.smooth i).comp (contDiff_snd.comp contDiff_snd)
  refine (IsIsotopicIn.of_curve_eq (U := {pole}ᶜ) ?_ (avoidsPole_turn _ hq)).trans
    (this.trans (.of_curve_eq ?_ (avoidsPole_turn _ (hp 1))))
  all_goals
    funext i s t
    simp [turn, mix, unitVector_of_norm_eq_one, hq.norm_eq, hq'.norm_eq]

end SphereIsotopy

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

variable (cls) in
/-- The rotations of `A` along the smooth loop `q`, seen from `X` along `a`, act as the identity. -/
def IsTrivialLoop (X : DrawnDiagram) {A : Link}
    (a : SphereIsotopy X.link.toSphereLink A.toSphereLink)
    (q : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ (hq : (SphereIsotopy.refl A.toSphereLink).IsPolePath q)
    (h : ((a.trans ((SphereIsotopy.refl A.toSphereLink).turn hq.toIsRestingPath)).trans
      a.reverse).AvoidsPole), cls X X (trackHom _ h) = 𝟙 _

variable (cls) in
/-- The smooth loops near the continuous one are trivial. -/
def IsTrivialNear (X : DrawnDiagram) {A : Link}
    (a : SphereIsotopy X.link.toSphereLink A.toSphereLink)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ δ > 0, ∀ q, (SphereIsotopy.refl A.toSphereLink).IsPolePath q → (∀ s, ‖q s - γ s‖ < δ) →
    IsTrivialLoop cls X a q

variable {X : DrawnDiagram} {A : Link} {a : SphereIsotopy X.link.toSphereLink A.toSphereLink}
  (ha : a.AvoidsPole) {γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)}

include ha

theorem isTrivialLoop_iff_of_isIsotopicOff {q q' : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hq : (SphereIsotopy.refl A.toSphereLink).IsPolePath q)
    (hq' : (SphereIsotopy.refl A.toSphereLink).IsPolePath q')
    (h : ((SphereIsotopy.refl A.toSphereLink).turn hq.toIsRestingPath).IsIsotopicOff
      ((SphereIsotopy.refl A.toSphereLink).turn hq'.toIsRestingPath)) :
    IsTrivialLoop cls X a q ↔ IsTrivialLoop cls X a q' := by
  have ha' : a.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  have hh := IsIsotopicIn.congr_right (U := {pole}ᶜ) ha' (h.congr_left ha)
  have e := trackHom_eq_of_isIsotopicOff hh.staysIn_left hh.staysIn_right hh
  exact ⟨fun H hp _ => by rw [← e]; exact H hq _, fun H hp _ => by rw [e]; exact H hq' _⟩

/-- Whether the loops near a continuous one are trivial does not change nearby. -/
theorem exists_isTrivialNear_iff (hγ : A.IsLoopOff γ) :
    ∃ δ > 0, ∀ γ', A.IsLoopOff γ' → (∀ s, ‖γ' s - γ s‖ < δ) →
      ((IsTrivialNear cls X a γ' ↔ IsTrivialNear cls X a γ) ∧
        ∀ q, (SphereIsotopy.refl A.toSphereLink).IsPolePath q → (∀ s, ‖q s - γ s‖ < δ) →
          (IsTrivialLoop cls X a q ↔ IsTrivialNear cls X a γ)) := by
  obtain ⟨δ, hδ, hδ1, hne⟩ := hγ.exists_margin
  have key : ∀ q, (SphereIsotopy.refl A.toSphereLink).IsPolePath q → (∀ s, ‖q s - γ s‖ < δ / 4) →
      (IsTrivialLoop cls X a q ↔ IsTrivialNear cls X a γ) := fun q hq hd =>
    ⟨fun hK => ⟨δ / 4, by linarith, fun q' hq' hd' => (isTrivialLoop_iff_of_isIsotopicOff ha hq hq'
      (isIsotopicOff_turn_of_near hγ hδ1 hne hq hq' hd hd')).1 hK⟩, fun ⟨ε, hε, hK⟩ => by
      obtain ⟨q', hq', hd'⟩ := hγ.exists_isPolePath_near (lt_min hε (by linarith : 0 < δ / 4))
      exact (isTrivialLoop_iff_of_isIsotopicOff ha hq hq' (isIsotopicOff_turn_of_near hγ hδ1 hne hq
        hq' hd fun s => (hd' s).trans_le (min_le_right _ _))).2
          (hK q' hq' fun s => (hd' s).trans_le (min_le_left _ _))⟩
  refine ⟨δ / 8, by linarith, fun γ' hγ' hd => ⟨?_, fun q hq hq' =>
    key q hq fun s => (hq' s).trans (by linarith)⟩⟩
  have sum : ∀ (q : ℝ → EuclideanSpace ℝ (Fin 4)), (∀ s, ‖q s - γ' s‖ < δ / 8) →
      ∀ s, ‖q s - γ s‖ < δ / 4 := fun q h s => by
    linarith [norm_sub_le_norm_sub_add_norm_sub (q s) (γ' s) (γ s), h s, hd s]
  refine ⟨fun ⟨ε, hε, hK⟩ => ?_, fun hN =>
    ⟨δ / 8, by linarith, fun q hq hd' => (key q hq (sum q hd')).2 hN⟩⟩
  obtain ⟨q, hq, hd'⟩ := hγ'.exists_isPolePath_near (lt_min hε (by linarith : 0 < δ / 8))
  exact (key q hq (sum q fun s => (hd' s).trans_le (min_le_right _ _))).1
    (hK q hq fun s => (hd' s).trans_le (min_le_left _ _))

/-- A smooth loop is trivial when the loops near it are. -/
theorem isTrivialNear_iff_isTrivialLoop
    (hγ : (SphereIsotopy.refl A.toSphereLink).IsPolePath γ) :
    IsTrivialNear cls X a γ ↔ IsTrivialLoop cls X a γ := by
  obtain ⟨δ, hδ, h⟩ := exists_isTrivialNear_iff (cls := cls) ha (Link.isLoopOff_of_isPolePath hγ)
  exact ((h γ (Link.isLoopOff_of_isPolePath hγ) fun s => by simpa using hδ).2 γ hγ
    fun s => by simpa using hδ).symm

/-- Along a continuous family of loops triviality does not change. -/
theorem isTrivialNear_iff_of_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hc : Continuous (uncurry Γ)) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, A.IsLoopOff (Γ x)) :
    IsTrivialNear cls X a (Γ 0) ↔ IsTrivialNear cls X a (Γ 1) := by
  let P : Icc (0 : ℝ) 1 → Prop := fun x => IsTrivialNear cls X a (Γ x)
  have hloc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun x₀ => ?_
    obtain ⟨δ, hδ, h⟩ := exists_isTrivialNear_iff (cls := cls) ha (hΓ x₀ x₀.2)
    have hev : ∀ᶠ x : ℝ in 𝓝 (x₀ : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ‖Γ x s - Γ x₀ s‖ < δ :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
        have hcont : Continuous fun z : ℝ × ℝ => ‖Γ z.1 z.2 - Γ x₀ z.2‖ :=
          (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
        exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with x hx
    refine propext (h (Γ x) (hΓ x x.2) fun s => ?_).1
    rcases le_total s 0 with hs | hs
    · simp [(hΓ x x.2).eq_of_nonpos s hs, (hΓ x₀ x₀.2).eq_of_nonpos s hs, hδ]
    rcases le_total s 1 with hs' | hs'
    · exact hx s ⟨hs, hs'⟩
    · simp [(hΓ x x.2).eq_of_one_le s hs', (hΓ x₀ x₀.2).eq_of_one_le s hs', hδ]
  exact Eq.to_iff (hloc.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩)

variable (hF : IsMovieFunctor hsq cls)

include hF

/-- The loop at rest is trivial. -/
theorem isTrivialNear_const : IsTrivialNear cls X a fun _ => pole := by
  have hp := (avoidsPole_refl (Link.avoidsPole_toSphereLink A)).isPolePath
  rw [isTrivialNear_iff_isTrivialLoop ha hp]
  intro _ h
  have ha' : a.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  refine Eq.trans ?_ (hF.cls_refl X (avoidsPole_refl (Link.avoidsPole_toSphereLink _)))
  refine congrArg (cls X X) (trackHom_eq_of_isIsotopicOff _ _ ?_)
  refine IsIsotopicIn.trans (IsIsotopicIn.congr_right (U := {pole}ᶜ) ha'
    ((IsIsotopicIn.congr_left (U := {pole}ᶜ) ha
      (.of_curve_eq ?_ (avoidsPole_turn _ hp))).trans (isIsotopicIn_trans_refl ha)))
        (isIsotopicIn_trans_reverse ha)
  funext i s t
  exact turnPoint_pole_left _

/-- A trivial loop does not change another that it follows. -/
theorem isTrivialNear_join_iff (hγ : A.IsLoopOff γ) (hγ' : A.IsLoopOff γ')
    (h' : IsTrivialNear cls X a γ') :
    IsTrivialNear cls X a (joinLoops γ γ') ↔ IsTrivialNear cls X a γ := by
  obtain ⟨δ, hδ, hJ⟩ := exists_isTrivialNear_iff (cls := cls) ha (hγ.join hγ')
  obtain ⟨ε, hε, hK⟩ := exists_isTrivialNear_iff (cls := cls) ha hγ
  obtain ⟨ε', hε', hK'⟩ := h'
  obtain ⟨q, hq, hd⟩ := hγ.exists_isPolePath_near (lt_min hε hδ)
  obtain ⟨q', hq', hd'⟩ := hγ'.exists_isPolePath_near (lt_min hε' hδ)
  have hqq := (Link.isLoopOff_of_isPolePath hq).join (Link.isLoopOff_of_isPolePath hq')
  have hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath (joinLoops q q') :=
    ⟨⟨by
      rw [joinLoops_eq_add_sub hq.eq_of_one_le hq'.eq_of_nonpos]
      exact ((hq.smooth.comp (contDiff_const.mul contDiff_id)).add
        (hq'.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const,
      hqq.norm_eq, hqq.eq_of_nonpos, hqq.eq_of_one_le⟩, hqq.ne_curve⟩
  refine ((hJ _ (hγ.join hγ') fun s => by simpa using hδ).2 _ hp fun s => ?_).symm.trans ?_
  · unfold joinLoops
    split
    exacts [(hd _).trans_le (min_le_right _ _), (hd' _).trans_le (min_le_right _ _)]
  have k' := hK' q' hq' fun s => (hd' s).trans_le (min_le_left _ _)
  refine Iff.trans ?_ ((hK γ hγ fun s => by simpa using hε).2 q hq fun s =>
    (hd s).trans_le (min_le_left _ _))
  have ha' : a.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  have t₁ := avoidsPole_turn _ hq
  have t₂ := avoidsPole_turn _ hq'
  have e : ((a.trans (((SphereIsotopy.refl A.toSphereLink).turn hq.toIsRestingPath).trans
      ((SphereIsotopy.refl A.toSphereLink).turn hq'.toIsRestingPath))).trans a.reverse).IsIsotopicIn
        {pole}ᶜ (((a.trans ((SphereIsotopy.refl A.toSphereLink).turn hq.toIsRestingPath)).trans
          a.reverse).trans ((a.trans ((SphereIsotopy.refl A.toSphereLink).turn
            hq'.toIsRestingPath)).trans a.reverse)) := by
    refine IsIsotopicIn.symm ?_
    -- the middle `a.reverse.trans a` cancels
    have c : (a.reverse.trans (a.trans ((SphereIsotopy.refl A.toSphereLink).turn
        hq'.toIsRestingPath))).IsIsotopicIn {pole}ᶜ
          ((SphereIsotopy.refl A.toSphereLink).turn hq'.toIsRestingPath) :=
      ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha' ha t₂).symm.trans
        (IsIsotopicIn.congr_right (U := {pole}ᶜ) t₂ (isIsotopicIn_reverse_trans ha))).trans
          (isIsotopicIn_refl_trans t₂)
    exact ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ((ha.trans t₁).trans ha') (ha.trans t₂)
      ha').symm.trans (IsIsotopicIn.congr_right (U := {pole}ᶜ) ha'
        (((isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans t₁) ha' (ha.trans t₂)).trans
          (c.congr_left (ha.trans t₁))).trans (isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha t₁ t₂))))
  have hk : cls X X (trackHom _ e.staysIn_left) =
      cls X X (trackHom _ ((ha.trans t₁).trans ha')) := by
    rw [trackHom_eq_of_isIsotopicOff e.staysIn_left e.staysIn_right e,
      hF.cls_trans ((ha.trans t₁).trans ha') ((ha.trans t₂).trans ha'), k' hq' _,
      Category.comp_id]
  have he : ((a.trans ((SphereIsotopy.refl A.toSphereLink).turn hp.toIsRestingPath)).trans
      a.reverse).IsIsotopicIn {pole}ᶜ ((a.trans (((SphereIsotopy.refl A.toSphereLink).turn
        hq.toIsRestingPath).trans ((SphereIsotopy.refl A.toSphereLink).turn
          hq'.toIsRestingPath))).trans a.reverse) := by
    refine IsIsotopicIn.congr_right (U := {pole}ᶜ) ha'
      (IsIsotopicIn.congr_left ha (.of_curve_eq ?_ (avoidsPole_turn _ hp)))
    funext i s t
    simp only [turn, SphereIsotopy.trans, SphereIsotopy.refl, joinLoops, CircleReparam.id,
      Equiv.refl_apply]
    split_ifs <;> rfl
  have hj := trackHom_eq_of_isIsotopicOff he.staysIn_left he.staysIn_right he
  exact ⟨fun H _ _ => hk.symm.trans ((congrArg (cls X X) hj).symm.trans (H hp he.staysIn_left)),
    fun H _ _ => (congrArg (cls X X) hj).trans (hk.trans (H hq _))⟩

omit hF in
/-- A loop moved along an isotopy, off its stages, stays trivial or not. -/
theorem isTrivialNear_iff_transport {B : Link}
    {g : SphereIsotopy A.toSphereLink B.toSphereLink} (hg : g.AvoidsPole)
    {P : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} (hP : ContDiff ℝ ∞ (uncurry P))
    (hn : ∀ τ s, ‖P τ s‖ = 1) (h0 : ∀ τ s, s ≤ 0 → P τ s = pole)
    (h1 : ∀ τ s, 1 ≤ s → P τ s = pole) (hne : ∀ i τ s t, g.curve i τ t ≠ P τ s)
    (hlow : ∀ τ, τ ≤ 0 → P τ = P 0) (hhigh : ∀ τ, 1 ≤ τ → P τ = P 1) :
    IsTrivialNear cls X (a.trans g) (P 1) ↔ IsTrivialNear cls X a (P 0) := by
  have hp₀ : (SphereIsotopy.refl A.toSphereLink).IsPolePath (P 0) :=
    ⟨⟨hP.comp (contDiff_const.prodMk contDiff_id), hn 0, h0 0, h1 0⟩, fun i s t => by
      simpa [SphereIsotopy.refl, g.start_eq i 0 le_rfl] using hne i 0 s t⟩
  have hp₁ : (SphereIsotopy.refl B.toSphereLink).IsPolePath (P 1) :=
    ⟨⟨hP.comp (contDiff_const.prodMk contDiff_id), hn 1, h0 1, h1 1⟩, fun j s t => by
      obtain ⟨i, rfl⟩ := g.component.surjective j
      obtain ⟨t', rfl⟩ := (g.reparam i).surjective t
      simpa [SphereIsotopy.refl, g.final_eq i 1 t' le_rfl] using hne i 1 s t'⟩
  -- the loop first and the isotopy after it, turning into the isotopy first
  let F : ℝ → SphereIsotopy A.toSphereLink B.toSphereLink := fun v =>
    g.retime (fun s => 2 * s - 1 + smoothTransition v)
      (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const)
      (fun s hs => by linarith [smoothTransition.le_one v])
      fun s hs => by linarith [smoothTransition.nonneg v]
  let p : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun v s =>
    P (2 * s - 1 + smoothTransition v) (2 * s - smoothTransition v)
  have hpp : ∀ v, (F v).IsPolePath (p v) := fun v =>
    ⟨⟨hP.comp ((((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const).prodMk
      ((contDiff_const.mul contDiff_id).sub contDiff_const)), fun s => hn _ _,
      fun s hs => h0 _ _ (by linarith [smoothTransition.nonneg v]),
      fun s hs => h1 _ _ (by linarith [smoothTransition.le_one v])⟩,
      fun i s t => hne i _ _ t⟩
  have hoff : ((F 0).turn (hpp 0).toIsRestingPath).IsIsotopicOff
      ((F 1).turn (hpp 1).toIsRestingPath) :=
    isIsotopicOff_turn hpp (hP.comp ((((contDiff_const.mul contDiff_snd).sub contDiff_const).add
      (smoothTransition.contDiff.comp contDiff_fst)).prodMk ((contDiff_const.mul contDiff_snd).sub
        (smoothTransition.contDiff.comp contDiff_fst)))) (fun _ => rfl) fun i => (g.smooth i).comp
      ((((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).sub contDiff_const).add
        (smoothTransition.contDiff.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_snd))
  have t₀ := avoidsPole_turn _ hp₀
  have t₁ := avoidsPole_turn _ hp₁
  have key : (g.trans ((SphereIsotopy.refl B.toSphereLink).turn hp₁.toIsRestingPath)).IsIsotopicIn
      {pole}ᶜ (((SphereIsotopy.refl A.toSphereLink).turn hp₀.toIsRestingPath).trans g) := by
    refine ((IsIsotopicIn.of_curve_eq (U := {pole}ᶜ) ?_ (hg.trans t₁)).trans hoff.symm).trans
      (.of_curve_eq ?_ (avoidsPole_turn _ (hpp 0)))
    · funext i s t
      simp only [SphereIsotopy.trans, turn, F, p, retime, smoothTransition.one,
        SphereIsotopy.refl, sub_add_cancel]
      split_ifs with hs
      · rw [h0 _ _ (by linarith), turnPoint_pole_left]
      · rw [hhigh (2 * s) (by linarith), g.final_eq i _ t (by linarith)]
    · funext i s t
      simp only [SphereIsotopy.trans, turn, F, p, retime, smoothTransition.zero,
        SphereIsotopy.refl, sub_zero, add_zero, Equiv.refl_apply, CircleReparam.id]
      split_ifs with hs
      · rw [hlow (2 * s - 1) (by linarith), congrFun (g.start_eq i _ (by linarith)) t]
      · rw [h1 _ _ (by linarith), turnPoint_pole_left]
  have ha' : a.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  have hag' : (a.trans g).reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) (ha.trans hg)
  -- `g` followed by the reversal of `a.trans g` is the reversal of `a`
  have hgr : (g.trans (a.trans g).reverse).IsIsotopicIn {pole}ᶜ a.reverse :=
    ((((isIsotopicIn_refl_trans (U := {pole}ᶜ) (hg.trans hag')).symm.trans
      (IsIsotopicIn.congr_right (U := {pole}ᶜ) (hg.trans hag')
        (isIsotopicIn_reverse_trans (U := {pole}ᶜ) ha).symm)).trans
          (isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha' ha (hg.trans hag'))).trans
            (((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hg hag').symm.trans
              (isIsotopicIn_trans_reverse (U := {pole}ᶜ) (ha.trans hg))).congr_left ha')).trans
                (isIsotopicIn_trans_refl ha')
  have e : (((a.trans g).trans ((SphereIsotopy.refl B.toSphereLink).turn
      hp₁.toIsRestingPath)).trans (a.trans g).reverse).IsIsotopicIn {pole}ᶜ
        ((a.trans ((SphereIsotopy.refl A.toSphereLink).turn hp₀.toIsRestingPath)).trans
          a.reverse) :=
    ((IsIsotopicIn.congr_right (U := {pole}ᶜ) hag'
      (((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hg t₁).trans (key.congr_left ha)).trans
        (isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha t₀ hg).symm)).trans
          (isIsotopicIn_trans_assoc (U := {pole}ᶜ) (ha.trans t₀) hg hag')).trans
            (hgr.congr_left (ha.trans t₀))
  rw [isTrivialNear_iff_isTrivialLoop ha hp₀, isTrivialNear_iff_isTrivialLoop (ha.trans hg) hp₁]
  have he := trackHom_eq_of_isIsotopicOff e.staysIn_left e.staysIn_right e
  exact ⟨fun H _ _ => he ▸ H hp₁ e.staysIn_left, fun H _ _ => he.symm ▸ H hp₀ e.staysIn_right⟩

end ClarkMorrisonWalker

end Canon

end
