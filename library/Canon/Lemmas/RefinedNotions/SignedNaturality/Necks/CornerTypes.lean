/-
The signs of corners depend on the chambers of the angles alone.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.CornerSigns

/-!
# The signs of corners and the chambers of the angles

The signs of the ends by which two steady systems differ depend only on the chambers of the ends
between the multiples of `π`.  So the sign of a corner of two families of circles does not change
with the complex structure of the surface.

## Main results

* `RefinedNotions.SignedNecks.cornerSign_eq_of_floor_eq`: the sign of a corner and the chambers.
* `RefinedNotions.SignedNecks.cornerSign_eq_of_floor_eq_left`: the chamber of the crossing added.
-/

open Set HeegaardFloer FloerAnalysis.Orientation FarFloer.Signs RefinedNotions.SignedNaturality
open Supplements.ContactIndependence (withAngle angleSigns anglePotential diagI_withAngle
  isGeneric_withAngle isSignSystem_angleSigns isPotential_angle isModelFraming_liftBorder_angle)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {s s' : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {μ μ' : (Fin d → ℝ) → ℤˣ}
  {a b : Fin d → ℝ} {p q : ℝ}

/-- The signs of the ends by which two steady systems differ depend on the chambers alone. -/
theorem IsSystemSign.eq_of_floor_eq (h : IsSystemSign s s' μ) (hs : IsSignSystem s)
    (hs' : IsSignSystem s') (hst : IsSteady s) (hst' : IsSteady s') (ha : IsGeneric a)
    (hb : IsGeneric b) (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) : μ a = μ b := by
  have e := h.2 a b ha hb _ _ (isPotential_stdPotential a b).1
    (isModelFraming_noBorder_stdPotential ha hb hab)
  rw [show s a b _ _ = 1 from hst.endSign_eq_one hs ha hb hab,
    show s' a b _ _ = 1 from hst'.endSign_eq_one hs' ha hb hab, mul_one, ← Units.val_mul] at e
  exact (mul_eq_one_iff_eq_inv.1 (Units.ext e.symm)).trans (Int.units_inv_eq_self _)

/-- A steady system with one more crossing is steady. -/
theorem isSteady_angleSigns (hp : IsGeneric fun _ : Fin 1 => p)
    {s : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)} (hs : IsSteady s) :
    IsSteady (angleSigns p s) := fun a₀ ha₀ => by
  obtain ⟨r, hr, h⟩ := hs _ (isGeneric_withAngle hp ha₀)
  refine ⟨r, hr, fun a ha hd => ?_⟩
  have e : anglePotential p (stdPotential a a₀) =
      stdPotential (withAngle p a) (withAngle p a₀) := by
    funext q
    simp only [anglePotential, stdPotential, diagI_withAngle]
    ext v : 1
    simp only [blockMap, add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul]
    module
  have h := h _ (isGeneric_withAngle hp ha) ((dist_pi_le_iff hr.le).2 fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [withAngle] using hr.le
    · simpa [withAngle] using (dist_le_pi_dist a a₀ i).trans hd)
  rw [endSign, angleSigns, e, show liftBorder (lastSplitting d) (noBorder d) = noBorder (d + 1)
    from eq_noBorder rfl rfl]
  exact h

/-- **The sign of a corner** depends on the chambers of its angles alone. -/
theorem cornerSign_eq_of_floor_eq [NeZero d] (hp : IsGeneric fun _ : Fin 1 => p) (ha : IsGeneric a)
    (hb : IsGeneric b) (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) :
    cornerSign d p a = cornerSign d p b :=
  (isSystemSign_cornerSign d hp).eq_of_floor_eq (isSignSystem_stripSigns d)
    (isSignSystem_angleSigns hp (NeZero.pos d) (isSignSystem_stripSigns _))
    (isSteady_stripSigns d) (isSteady_angleSigns hp (isSteady_stripSigns _)) ha hb hab

/-- **A crossing that moves in its chamber** keeps the signs of a steady system restricted to the
normal forms with this crossing added. -/
theorem angleSigns_eq_of_floor_eq (hp : IsGeneric fun _ : Fin 1 => p)
    (hq : IsGeneric fun _ : Fin 1 => q) (h : ⌊p / Real.pi⌋ = ⌊q / Real.pi⌋)
    {s : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)} (hs : IsSignSystem s)
    (hst : IsSteady s) (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) {f : StripBorder d}
    (hf : IsModelFraming f S) : angleSigns q s a b S f = angleSigns p s a b S f := by
  have hI {l : ℝ} (hl : IsGeneric fun _ : Fin 1 => l) :
      l ∈ Ioo (⌊l / Real.pi⌋ * Real.pi) ((⌊l / Real.pi⌋ + 1) * Real.pi) :=
    ⟨((le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)).lt_of_ne fun h => hl 0 _ h.symm,
      (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)⟩
  have hγ {t : ℝ} (ht : t ∈ uIcc p q) : IsGeneric fun _ : Fin 1 => t := fun _ n hn => by
    have h1 := (convex_Ioo _ _).ordConnected.uIcc_subset (hI hp) (h ▸ hI hq) ht
    rw [show t = n * Real.pi from hn] at h1
    have h2 := lt_of_mul_lt_mul_right h1.1 Real.pi_pos.le
    have h3 := lt_of_mul_lt_mul_right h1.2 Real.pi_pos.le
    norm_cast at h2 h3
    omega
  have hc : ContinuousOn (fun t => angleSigns t s a b S f) (uIcc p q) := fun t₀ ht₀ => by
    obtain ⟨r, hr, h'⟩ := hst.exists_sign_eq_strip hs (isGeneric_withAngle (hγ ht₀) ha)
      (isGeneric_withAngle (hγ ht₀) hb) (isPotential_angle hS)
      (isModelFraming_liftBorder_angle (hγ ht₀) hf)
    refine continuousWithinAt_const.congr_of_eventuallyEq
      (f := fun _ => angleSigns t₀ s a b S f) ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds _ hr)] with t ht hd
    have hd' (c : Fin d → ℝ) : dist (withAngle t c) (withAngle t₀ c) ≤ r :=
      (dist_pi_le_iff hr.le).2 fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simpa [withAngle] using hd
        · simpa [withAngle] using hr.le
    refine (h' _ _ _ (isGeneric_withAngle (hγ ht) ha) (isGeneric_withAngle (hγ ht) hb) (hd' a)
      (hd' b) (isPotential_angle hS) fun x _ => ?_).2
    have e (t : ℝ) : anglePotential t S x =
        blockMap (lastSplitting d) (S x) 0 + diagI (withAngle t (0 : Fin d → ℝ)) := by
      rw [diagI_withAngle, show diagI (0 : Fin d → ℝ) = 0 by ext v k; simp [diagI], anglePotential]
      ext v : 1
      simp [blockMap]
    rw [e, e, add_sub_add_left_eq_sub]
    exact (norm_diagI_sub_le _ _).trans (hd' 0)
  exact (isPreconnected_uIcc.constant hc left_mem_uIcc right_mem_uIcc).symm

/-- **The sign of a corner** depends on the chamber of the crossing that is added alone. -/
theorem cornerSign_eq_of_floor_eq_left (hp : IsGeneric fun _ : Fin 1 => p)
    (hq : IsGeneric fun _ : Fin 1 => q) (h : ⌊p / Real.pi⌋ = ⌊q / Real.pi⌋) :
    cornerSign d q = cornerSign d p := by
  refine congrArg Classical.epsilon (funext fun μ => ?_)
  simp only [IsSystemSign]
  refine congrArg _ (propext (forall₂_congr fun a b => forall₂_congr fun ha hb =>
    forall₂_congr fun S f => forall₂_congr fun hS hf => ?_))
  rw [angleSigns_eq_of_floor_eq hp hq h (isSignSystem_stripSigns _) (isSteady_stripSigns _) ha hb hS
    hf]

end RefinedNotions.SignedNecks

end
