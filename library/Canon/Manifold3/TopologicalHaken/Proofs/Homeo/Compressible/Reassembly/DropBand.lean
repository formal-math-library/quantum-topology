/-
A band with a ball at one end is dropped.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BallBottom
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndPlane

/-!
# Dropping a band at a ball

When one end of a band is on a ball component of the core, the system without the band has a core
homeomorphic to the rest of the core: the band and the ball make a product over the disc, which
is squeezed into the band beyond the other end.  Nothing else moves.

## Main definitions and results

* `LowDimensionalTopology.DiscSystem.restrict`: some of the bands.
* `LowDimensionalTopology.DiscSystem.band_mem_of_one_le`.
* `LowDimensionalTopology.DiscSystem.exists_homeomorph_drop`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc Cylinder)

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- Some of the bands. -/
def restrict {m : ℕ} (f : Fin m → Fin D.num) (hf : Injective f) : DiscSystem X where
  num := m
  band p := D.band (f p.1, p.2)
  isOpenEmbedding := D.isOpenEmbedding.comp
    ((IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hf
      fun _ _ => isOpen_discrete _).prodMap IsOpenEmbedding.id)
  band_mem_boundary _ := D.band_mem_boundary _

/-- The centre of the disc. -/
def centre : Disc := ⟨0, mem_closedBall_self zero_le_one⟩

variable {D}

/-- A band beyond its end lies in the part of the core with the centre of the end. -/
theorem band_mem_of_one_le {R : Set D.core} (hR : IsClopen R) {d : Fin D.num}
    (hd : (⟨D.band (d, centre, 1), D.band_mem_core_iff.2 (le_of_eq abs_one.symm)⟩ : D.core) ∈ R)
    {z : Disc} {t : ℝ} (ht : 1 ≤ t) {x : D.core} (hx : (x : X) = D.band (d, z, t)) : x ∈ R := by
  let e : Disc × Ici (1 : ℝ) → D.core := fun p => ⟨D.band (d, p.1, (p.2 : ℝ)),
    D.band_mem_core_iff.2 (le_trans p.2.2 (le_abs_self _))⟩
  have hc : Continuous e := (D.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
  have : PreconnectedSpace Disc :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have : PreconnectedSpace (Ici (1 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Ici (1 : ℝ)).isPreconnected
  rw [show x = e (z, ⟨t, ht⟩) from Subtype.ext hx]
  exact (isPreconnected_range hc).subset_isClopen hR
    ⟨_, ⟨(centre, ⟨1, show (1 : ℝ) ≤ 1 from le_rfl⟩), rfl⟩, hd⟩ (mem_range_self _)

/-- **A band with a ball at its lower end is dropped.** -/
theorem exists_homeomorph_drop [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    {m : ℕ} {f : Fin m → Fin D.num} (hf : Injective f) {d : Fin D.num} (hfd : range f = {d}ᶜ)
    {R : Set D.core} (hR : IsClopen R)
    (hball : Nonempty (↥Rᶜ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hd : (⟨D.band (d, centre, 1), D.band_mem_core_iff.2 (le_of_eq abs_one.symm)⟩ : D.core) ∈ R)
    (hd' : (⟨D.band (d, centre, -1), D.band_mem_core_iff.2
      (le_of_eq (by rw [abs_neg, abs_one]))⟩ : D.core) ∉ R) :
    ∃ g : R ≃ₜ (D.restrict f hf).core, ∀ x : R,
      ((x : D.core) : X) ∉ D.band '' {p | p.1 = d ∧ p.2.2 ∈ Icc (1 : ℝ) 3} →
        (g x : X) = (x : D.core) := by
  classical
  have := hX.t2Space
  obtain ⟨hb⟩ := hball
  -- the plane around the lower end, in the ball
  have hpl : ∀ w, ((D.endPlane hX d false w : manifoldBoundary 3 D.core) : D.core) ∈ Rᶜ :=
    fun w => by
      refine (isPreconnected_range (continuous_subtype_val.comp
        (D.continuous_endPlane hX d false))).subset_isClopen hR.compl ⟨_, ⟨0, rfl⟩, fun h => hd' ?_⟩
        (mem_range_self w)
      convert h using 1
      refine Subtype.ext (congrArg D.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))) <;>
        simp [endCoord, clampDisc, centre, height]
  have hbd : ∀ x : ↥Rᶜ, x ∈ manifoldBoundary 3 ↥Rᶜ ↔ (x : D.core) ∈ manifoldBoundary 3 D.core :=
    fun x => by
      have : Nonempty ↥Rᶜ := ⟨x⟩
      exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
        (hR.compl.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (mem_univ x)
  let p : ℂ → manifoldBoundary 3 ↥Rᶜ := fun w =>
    ⟨⟨_, hpl w⟩, (hbd _).2 (D.endPlane hX d false w).2⟩
  have hp : IsOpenEmbedding p := by
    refine .of_comp (g := fun y : manifoldBoundary 3 ↥Rᶜ =>
      (⟨y.1.1, (hbd y.1).1 y.2⟩ : manifoldBoundary 3 D.core)) _ ?_
      (D.isOpenEmbedding_endPlane hX d false)
    refine ⟨(IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal
      (p := (· ∈ manifoldBoundary 3 D.core)))).1
      ((IsEmbedding.subtypeVal (p := (· ∈ Rᶜ))).comp IsEmbedding.subtypeVal), ?_⟩
    convert hR.compl.isOpen.preimage (continuous_subtype_val (p := (· ∈ manifoldBoundary 3 D.core)))
    ext y
    exact ⟨fun ⟨y', e⟩ => e ▸ y'.1.2, fun hy => ⟨⟨⟨y.1, hy⟩, (hbd _).2 y.2⟩, rfl⟩⟩
  obtain ⟨β, hβ⟩ := exists_ballCylinder_bottom hb hp
  -- the product of the ball and the band
  let c : Disc × ℝ → X := fun q => if q.2 ≤ 2
    then (((β (q.1, projIcc 0 1 zero_le_one (2 - q.2))) : D.core) : X)
    else D.band (d, q.1, 4 * q.2 - 9)
  have hc : Continuous c := by
    refine Continuous.if_le ((continuous_subtype_val.comp continuous_subtype_val).comp
      (β.continuous.comp (by fun_prop))) (D.isOpenEmbedding.continuous.comp (by fun_prop))
      continuous_snd continuous_const fun q hq => ?_
    rw [hq, sub_self, projIcc_left, hβ]
    refine congrArg D.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
    · show (max 1 ‖(q.1 : ℂ)‖)⁻¹ • (q.1 : ℂ) = q.1
      rw [max_eq_left (mem_closedBall_zero_iff.1 q.1.2), inv_one, one_smul]
    · show height false * max 1 ‖(q.1 : ℂ)‖ = 4 * 2 - 9
      rw [max_eq_left (mem_closedBall_zero_iff.1 q.1.2)]
      norm_num [height]
  -- where it is squeezed to
  let q : Disc × Icc (1 : ℝ) 3 → R := fun r =>
    ⟨⟨D.band (d, r.1, (r.2 : ℝ)), D.band_mem_core_iff.2 (le_trans r.2.2.1 (le_abs_self _))⟩,
      band_mem_of_one_le hR hd r.2.2.1 rfl⟩
  have hqc : Continuous q := ((D.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    |>.subtype_mk _)
  have hqi : Injective q := fun r s h => by
    have h' := D.isOpenEmbedding.injective
      (congrArg (fun x : R => ((x : D.core) : X)) h)
    simp only [Prod.mk.injEq, true_and] at h'
    exact Prod.ext h'.1 (Subtype.ext h'.2)
  have : CompactSpace R := by
    have : CompactSpace D.core := isCompact_iff_compactSpace.1 D.isClosed_core.isCompact
    exact isCompact_iff_compactSpace.1 hR.isClosed.isCompact
  let g : R → X := extend q (fun r => c (r.1, (r.2 : ℝ))) fun x => ((x : D.core) : X)
  have hgq : ∀ r, g (q r) = c (r.1, (r.2 : ℝ)) := fun r => hqi.extend_apply _ _ r
  have hgo : ∀ x, x ∉ range q → g x = ((x : D.core) : X) := fun x hx => extend_apply' _ _ _ hx
  -- the values of the product
  have hcase : ∀ r : Disc × Icc (1 : ℝ) 3, (∃ y : ↥Rᶜ, g (q r) = ((y : D.core) : X)) ∨
      ∃ s ∈ Ioc (-1 : ℝ) 3, g (q r) = D.band (d, r.1, s) := fun r => by
    rw [hgq]
    by_cases h : (r.2 : ℝ) ≤ 2
    · exact Or.inl ⟨_, if_pos h⟩
    · exact Or.inr ⟨_, ⟨by linarith [not_le.1 h], by linarith [r.2.2.2]⟩, if_neg h⟩
  have hband : ∀ {x : R} {z : Disc} {s : ℝ}, s ∈ Ioc (-1 : ℝ) 3 →
      ((x : D.core) : X) = D.band (d, z, s) → x ∈ range q := fun {x z s} hs e => by
    have h1 : 1 ≤ |s| := D.band_mem_core_iff.1 (e ▸ (x : D.core).2)
    have h1' : 1 ≤ s := (le_abs.1 h1).resolve_right fun h => by linarith [hs.1]
    exact ⟨(z, ⟨s, h1', hs.2⟩), Subtype.ext (Subtype.ext e.symm)⟩
  have hball' : ∀ {y : ↥Rᶜ} {z : Disc} {s : ℝ}, s ∈ Ioc (-1 : ℝ) 3 →
      ((y : D.core) : X) ≠ D.band (d, z, s) := fun {y z s} hs e => by
    have h1 : 1 ≤ |s| := D.band_mem_core_iff.1 (e ▸ (y : D.core).2)
    exact y.2 (band_mem_of_one_le hR hd ((le_abs.1 h1).resolve_right fun h => by linarith [hs.1]) e)
  have hmem : ∀ x, g x ∈ (D.restrict f hf).core := fun x => by
    rintro ⟨⟨i, z, t⟩, ht, e⟩
    have hne : f i ≠ d := hfd.le (mem_range_self i)
    change D.band (f i, z, t) = g x at e
    have hcore : ∀ y : D.core, D.band (f i, z, t) ≠ (y : X) := fun y e => by
      exact not_le.2 (show |t| < 1 from ht) (D.band_mem_core_iff.1 (e ▸ y.2))
    by_cases hx : x ∈ range q
    · obtain ⟨r, rfl⟩ := hx
      rcases hcase r with ⟨y, h⟩ | ⟨s, -, h⟩ <;> rw [h] at e
      · exact hcore _ e
      · exact hne (congrArg Prod.fst (D.isOpenEmbedding.injective e))
    · rw [hgo x hx] at e
      exact hcore _ e
  have hcont : Continuous g := by
    let O : Set R := (fun x : R => ((x : D.core) : X)) ⁻¹'
      (D.band '' {p | p.1 = d ∧ p.2.2 ∈ Ioo (0 : ℝ) 3})
    have hO : IsOpen O := (D.isOpenEmbedding.isOpenMap _
      (((isOpen_discrete {d}).preimage continuous_fst).inter
        (isOpen_Ioo.preimage (f := fun p : Fin D.num × Disc × ℝ => p.2.2) (by fun_prop)))).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
    rw [← continuousOn_univ, show (univ : Set R) = range q ∪ Oᶜ from (eq_univ_of_forall fun x =>
      or_iff_not_imp_right.2 fun hx => by
        obtain ⟨⟨_, z, s⟩, ⟨rfl, hs⟩, e⟩ := not_not.1 hx
        exact hband (z := z) ⟨by linarith [hs.1], hs.2.le⟩ e.symm).symm]
    refine ContinuousOn.union_of_isClosed ?_
      ((continuous_subtype_val.comp continuous_subtype_val).continuousOn.congr fun x hx => ?_)
      (isCompact_range hqc).isClosed hO.isClosed_compl
    · rw [← image_univ]
      refine ((hqc.isClosedEmbedding hqi).isInducing.continuousOn_image_iff).2
        (Continuous.continuousOn ?_)
      rw [show g ∘ q = fun r => c (r.1, (r.2 : ℝ)) from funext hgq]
      exact hc.comp (by fun_prop)
    · by_cases hx' : x ∈ range q
      · obtain ⟨⟨z, t, ht⟩, rfl⟩ := hx'
        obtain rfl : t = 3 := le_antisymm ht.2 (not_lt.1 fun h => hx
          ⟨(d, z, t), ⟨rfl, by linarith [ht.1], h⟩, rfl⟩)
        rw [hgq]
        show c (z, 3) = D.band (d, z, 3)
        norm_num [c]
      · exact hgo x hx'
  have hinj : Injective g := fun x y h => by
    by_cases hx : x ∈ range q <;> by_cases hy : y ∈ range q
    · obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      rw [hgq, hgq] at h
      refine congrArg q ?_
      by_cases hr : (r.2 : ℝ) ≤ 2 <;> by_cases hs : (s.2 : ℝ) ≤ 2 <;> simp only [c, hr, hs,
        if_true, if_false] at h
      · have h' := β.injective (Subtype.ext (Subtype.ext h))
        simp only [Prod.mk.injEq] at h'
        refine Prod.ext h'.1 (Subtype.ext ?_)
        have h2 := congrArg Subtype.val h'.2
        rw [projIcc_of_mem _ ⟨by linarith, by linarith [r.2.2.1]⟩,
          projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2.1]⟩] at h2
        simp only at h2
        linarith
      · exact absurd h (hball' ⟨by linarith, by linarith [s.2.2.2]⟩)
      · exact absurd h.symm (hball' ⟨by linarith, by linarith [r.2.2.2]⟩)
      · have h' := D.isOpenEmbedding.injective h
        simp only [Prod.mk.injEq, true_and] at h'
        exact Prod.ext h'.1 (Subtype.ext (by linarith [h'.2]))
    · obtain ⟨r, rfl⟩ := hx
      rw [hgo y hy] at h
      rcases hcase r with ⟨w, hw⟩ | ⟨s, hs, hw⟩ <;> rw [hw] at h
      · exact absurd y.2 (Subtype.ext h ▸ w.2)
      · exact absurd (hband hs h.symm) hy
    · obtain ⟨r, rfl⟩ := hy
      rw [hgo x hx] at h
      rcases hcase r with ⟨w, hw⟩ | ⟨s, hs, hw⟩ <;> rw [hw] at h
      · exact absurd x.2 (Subtype.ext h.symm ▸ w.2)
      · exact absurd (hband hs h) hx
    · rw [hgo x hx, hgo y hy] at h
      exact Subtype.ext (Subtype.ext h)
  have hsurj : ∀ y ∈ (D.restrict f hf).core, ∃ x, g x = y := fun y hy => by
    by_cases hyc : y ∈ D.core
    · by_cases hyR : (⟨y, hyc⟩ : D.core) ∈ R
      · by_cases hx : (⟨⟨y, hyc⟩, hyR⟩ : R) ∈ range q
        · obtain ⟨r, hr⟩ := hx
          have hy' : D.band (d, r.1, (r.2 : ℝ)) = y :=
            congrArg (fun x : R => ((x : D.core) : X)) hr
          refine ⟨q (r.1, ⟨((r.2 : ℝ) + 9) / 4, by linarith [r.2.2.1], by linarith [r.2.2.2]⟩), ?_⟩
          rw [hgq]
          simp only [c, show ¬ ((r.2 : ℝ) + 9) / 4 ≤ 2 by linarith [r.2.2.1], if_false]
          rw [← hy']
          congr 3
          ring
        · exact ⟨_, hgo _ hx⟩
      · obtain ⟨⟨z, u⟩, hzu⟩ := β.surjective ⟨⟨y, hyc⟩, hyR⟩
        refine ⟨q (z, ⟨2 - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩), ?_⟩
        rw [hgq]
        simp only [c, show (2 : ℝ) - u ≤ 2 by linarith [u.2.1], if_true, sub_sub_cancel,
          projIcc_val]
        rw [hzu]
    · obtain ⟨⟨i, z, t⟩, ht, rfl⟩ := not_not.1 hyc
      obtain rfl : i = d := by
        by_contra hi
        obtain ⟨i, rfl⟩ := hfd.ge hi
        exact hy ⟨(i, z, t), ht, rfl⟩
      have ht' := abs_lt.1 (show |t| < 1 from ht)
      refine ⟨q (z, ⟨(t + 9) / 4, by linarith, by linarith⟩), ?_⟩
      rw [hgq]
      simp only [c, show ¬ (t + 9) / 4 ≤ 2 by linarith, if_false]
      congr 3
      ring
  let G : R → (D.restrict f hf).core := fun x => ⟨g x, hmem x⟩
  refine ⟨(hcont.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective G
    ⟨fun x y h => hinj (congrArg Subtype.val h),
      fun y => (hsurj y y.2).imp fun x hx => Subtype.ext hx⟩), fun x hx => hgo x ?_⟩
  rintro ⟨r, rfl⟩
  exact hx ⟨(d, r.1, (r.2 : ℝ)), ⟨rfl, r.2.2⟩, rfl⟩

end DiscSystem

end LowDimensionalTopology

end
