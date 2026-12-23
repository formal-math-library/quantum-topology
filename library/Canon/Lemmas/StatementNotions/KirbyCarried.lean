/-
Kirby tangles carried by maps of space.
-/
import Canon.Lemmas.StatementNotions.KirbyIsotopy
import Canon.Lemmas.Tangle.FramedMapImage

/-!
# Kirby tangles carried by maps of space

A map of space that is the identity near the disks carries the undotted tangle of a Kirby tangle.
When the image projects to the plane of the diagram without cusps, it has a blackboard framing.

## Main definitions

* `StatementNotions.KirbyTangle.IsCarriedBy`: the map carries the Kirby tangle and fixes its disks.
* `StatementNotions.KirbyTangle.IsCarriedBy.image`: the image.

## Main results

* `StatementNotions.KirbyTangle.isCarriedBy_of_proj`: a criterion.
* `StatementNotions.KirbyTangle.freeEndIsotopic_image`: families of such maps are isotopies.
-/

open Filter Function Metric Set TangleB Topology
open scoped ContDiff

noncomputable section

namespace StatementNotions.KirbyTangle

variable {a c m : ℕ} {K : KirbyTangle a c m} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The map `Φ` carries the undotted tangle of `K` to a tangle with the blackboard framing.  It
moves no point of `K` to a disk, and it is the identity near the points of `K` on the disks. -/
structure IsCarriedBy (K : KirbyTangle a c m) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  toFramedTangleB : K.toFramedTangleB.IsCarriedBy Φ Prod.snd
  eventually_eq : ∀ p ∈ K.carrier, ∀ i, Φ p ∈ K.disk i '' closedBall 0 1 → ∀ᶠ q in 𝓝 p, Φ q = q

/-- A map that carries the undotted tangle to a tangle whose diagram has no cusps. -/
theorem isCarriedBy_of_proj (h : K.toTangleB.IsCarriedBy Φ)
    (hv : ∀ j ∈ K.jets, proj (fderiv ℝ Φ j.1 j.2) ≠ 0)
    (hd : ∀ p ∈ K.carrier, ∀ i, Φ p ∈ K.disk i '' closedBall 0 1 → ∀ᶠ q in 𝓝 p, Φ q = q) :
    K.IsCarriedBy Φ where
  toFramedTangleB :=
    { toTangleB := h
      contDiff := contDiff_snd
      not_tangent := fun p ν v hν hpv r e => by
        obtain ⟨u, hu, k, hk, rfl⟩ := K.exists_mem_jets_of_mem_orientedCarrier hpv
        rw [FramedTangleB.framing_eq_of_isBlackboard _ K.isBlackboard] at hν
        obtain ⟨p, -, e'⟩ := hν
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        have e1 : 0 = r * (fderiv ℝ Φ p v).1 := congrArg Prod.fst e
        have e2 : -1 = r * (fderiv ℝ Φ p v).2.1 := congrArg (fun q => q.2.1) e
        have e3 : 0 = r * (fderiv ℝ Φ p v).2.2 := congrArg (fun q => q.2.2) e
        have hr : r ≠ 0 := by
          rintro rfl
          simp at e2
        refine hv _ hu ?_
        simp [proj, (mul_eq_zero.1 e1.symm).resolve_left hr,
          (mul_eq_zero.1 e3.symm).resolve_left hr]
      arc_zero := fun _ => rfl
      arc_one := fun _ => rfl }
  eventually_eq := hd

/-- The image of a Kirby tangle under a map that fixes its disks. -/
def IsCarriedBy.image (h : K.IsCarriedBy Φ) : KirbyTangle a c m :=
  .ofDisks h.toFramedTangleB.image K.disk K.isBlackboard
    ⟨K.areSpanningDisks.1, K.areSpanningDisks.2.1, K.areSpanningDisks.2.2.1, fun i w hw v hv => by
      rw [FramedTangleB.IsCarriedBy.image_toTangle, TangleB.IsCarriedBy.orientedCarrier_image] at hv
      obtain ⟨⟨p, v⟩, hq, e'⟩ := hv
      obtain ⟨e, rfl⟩ : Φ p = K.disk i w ∧ fderiv ℝ Φ p v = _ := Prod.mk.inj e'
      have hp := h.eventually_eq p (K.mem_carrier_iff_exists.2 ⟨v, hq⟩) i
        (e ▸ mem_image_of_mem _ hw)
      obtain rfl : p = K.disk i w := hp.self_of_nhds.symm.trans e
      have hd : fderiv ℝ Φ (K.disk i w) v = v := by
        rw [EventuallyEq.fderiv_eq (f := fun y => y) hp, fderiv_fun_id]
        rfl
      exact hd.symm ▸ K.areSpanningDisks.2.2.2 i w hw v hq⟩

theorem isSmoothFamily_const (K : KirbyTangle a c m) : IsSmoothFamily fun _ => K :=
  ⟨FramedTangleB.isSmoothFamily_const _, fun i => (K.areSpanningDisks.1 i).comp contDiff_snd⟩

theorem FreeEndIsotopic.of_isRescaling {K' : KirbyTangle a c m} (h : K.IsRescaling K') :
    K.FreeEndIsotopic K' :=
  ⟨K', _, h, isSmoothFamily_const K', .refl K', .refl K'⟩

/-- The images of the Kirby tangles of a smooth family under a smooth family of maps form a smooth
family. -/
theorem IsSmoothFamily.image {T : ℝ → KirbyTangle a c m} {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : IsSmoothFamily T) (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => Φ p.1 p.2)
    (h : ∀ s, (T s).IsCarriedBy (Φ s)) : IsSmoothFamily fun s => (h s).image :=
  ⟨⟨⟨hT.1.1.1, hT.1.1.2.1, fun i => hΦ.comp (contDiff_fst.prodMk (hT.1.1.contDiff_arc i)),
    fun j => hΦ.comp (contDiff_fst.prodMk (hT.1.1.contDiff_circle j))⟩, hT.1.2⟩, hT.2⟩

/-- A Kirby tangle all of whose points are fixed is its image. -/
theorem IsCarriedBy.isReparam_image (h : K.IsCarriedBy Φ) (h0 : ∀ p ∈ K.carrier, Φ p = p) :
    K.IsReparam h.image :=
  ⟨FramedTangleB.isReparam_of_eqOn rfl rfl (fun i _ ht => h0 _ (K.arc_mem_carrier i ht))
    (fun j t => h0 _ (K.circle_mem_carrier j t)) (fun _ _ _ => rfl) fun _ _ => rfl, rfl⟩

/-- **Families of maps that fix the disks are isotopies.** -/
theorem freeEndIsotopic_image {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2) (h0 : ∀ p ∈ K.carrier, H 0 p = p)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, K.IsCarriedBy (H u)) :
    K.FreeEndIsotopic (hc 1 ⟨zero_le_one, le_rfl⟩).image := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨K, _, KirbyDrawing.isRescaling_refl K,
    (isSmoothFamily_const K).image (Φ := fun s => H s.smoothTransition) (hH.comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)) fun s =>
        hc _ (hσ s), (hc _ (hσ 0)).isReparam_image fun p hp => ?_, ?_⟩
  · rw [Real.smoothTransition.zero, h0 p hp]
  · simp only [Real.smoothTransition.one]
    exact .refl _

end StatementNotions.KirbyTangle

end
