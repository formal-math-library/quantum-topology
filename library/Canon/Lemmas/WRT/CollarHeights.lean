/-
Heegaard splittings of the 3-sphere with the heights of their collar changed.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.CollarPush
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.WRT.SkeinOperator

/-!
# The heights of the collar of a Heegaard splitting

The operators of the curves on the surface of a Heegaard splitting are formed in its collar.  They
do not depend on the heights at which the collar runs through the parallels of the surface.

## Main definitions

* `WRT.HeegaardSplitting.changeHeights`: the splitting with other heights of the collar.

## Main results

* `WRT.HeegaardSplitting.collarAction_changeHeights`: the skeins of the surface act alike.
* `WRT.HeegaardSplitting.skeinOperator_changeHeights`: they have the same operators.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace WRT.HeegaardSplitting

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {φ : ℝ → ℝ}

/-- The Heegaard splitting `s` with the heights of its collar changed by the increasing function
`φ`, which keeps the height `0` of the Heegaard surface. -/
abbrev changeHeights (hφ : IsReparam φ) (h0 : φ 0 = 0) : HeegaardSplitting oF g where
  __ := s
  bicollar p := s.bicollar (p.1, φ p.2)
  isLocalDiffeomorph p := IsLocalDiffeomorphAt.comp (𝓡 3) _
    (IsLocalDiffeomorph.prodMap (Diffeomorph.refl J F ∞).isLocalDiffeomorph
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hφ.1 fun t => (hφ.2 t).ne') p)
    (s.isLocalDiffeomorph _)
  injective p q h := by
    have h' := Prod.ext_iff.1 (s.injective h)
    exact Prod.ext h'.1 (hφ.strictMono.injective h'.2)
  preserves := Collar.preserves_level s.isLocalDiffeomorph.contMDiff s.preserves hφ.1 hφ.2
  image_zero := by
    rw [← s.image_zero]
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, by simp [show t = 0 from ht, h0]⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(p, 0), ⟨trivial, rfl⟩, by simp [show t = 0 from ht, h0]⟩
  mem_lower p t ht := s.mem_lower p _ ((hφ.strictMono ht).trans_eq h0)
  mem_upper p t ht := s.mem_upper p _ (h0.symm.trans_lt (hφ.strictMono ht))

/-- The part of the collar below the Heegaard surface. -/
def lowerSide (p : F × ℝ) : s.lower :=
  ⟨s.bicollar (p.1, Height.down p.2), s.mem_lower _ _ (Height.down_neg _)⟩

/-- A negative reparametrisation of the line is one of the heights in the part below the
surface. -/
theorem exists_down_comp {κ : ℝ → ℝ} (hκ : IsReparam κ) (hneg : ∀ t, κ t < 0) :
    ∃ a : ℝ → ℝ, IsReparam a ∧ ∀ t, Height.down (a t) = κ t := by
  have hpos : ∀ t, 0 < -κ t := fun t => neg_pos.2 (hneg t)
  refine ⟨fun t => -Real.log (-κ t), ⟨(hκ.1.neg.log fun t => (hpos t).ne').neg, fun t => ?_⟩,
    fun t => ?_⟩
  · have h : HasDerivAt (fun t => -Real.log (-κ t)) (-(-deriv κ t / -κ t)) t :=
      ((hκ.differentiable t).hasDerivAt.neg.log (hpos t).ne').neg
    rw [h.deriv, neg_div, neg_neg]
    exact div_pos (hκ.2 t) (hpos t)
  · rw [Height.down, neg_neg, Real.exp_log (hpos t), neg_neg]

variable (hφ : IsReparam φ) (h0 : φ 0 = 0)

include hφ h0 in
/-- The collars of the first handlebody for the two heights are in the part of the collar between
the height `min (-1) (φ (-1))` and the surface, and a framed link can be pushed off that part. -/
theorem exists_isotopic_off (L : FramedLink (𝓡 3) s.lower) :
    ∃ L' : FramedLink (𝓡 3) s.lower, L.IsotopicB L' ∧
      Disjoint (s.lowerSide '' {p | min (-1) (φ (-1)) < Height.down p.2})
        (L' : Set s.lower) := by
  have := s.compactSpace
  rcases le_total (-1) (φ (-1)) with h | h
  · obtain ⟨L', hL, hd⟩ := s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower
      s.coe_collar L
    refine ⟨L', hL, hd.mono_left ?_⟩
    rintro _ ⟨⟨p, r⟩, hr, rfl⟩
    rw [min_eq_left h] at hr
    obtain ⟨t, ht⟩ := exists_lowerCollar_eq hr (Height.down_neg r)
    exact ⟨(p, t), Subtype.ext (by rw [coe_collar, ht]; rfl)⟩
  · obtain ⟨L', hL, hd⟩ := (s.changeHeights hφ h0).isSplittingCollar.exists_isotopic_disjoint_collar
      (s.changeHeights hφ h0).preserves_lower (s.changeHeights hφ h0).coe_collar L
    refine ⟨L', hL, hd.mono_left ?_⟩
    rintro _ ⟨⟨p, r⟩, hr, rfl⟩
    rw [min_eq_right h] at hr
    obtain ⟨q, hq, hqr⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0)
      hφ.1.continuous.continuousOn ⟨hr, h0.symm ▸ Height.down_neg r⟩
    obtain ⟨t, rfl⟩ := exists_lowerCollar_eq hq.1 hq.2
    exact ⟨(p, t), Subtype.ext (congrArg (fun h => s.bicollar (p, h)) hqr)⟩

/-- The skeins of the surface act on the skein module of the first handlebody alike for all heights
of the collar. -/
theorem collarAction_changeHeights (R : Type*) [CommRing R] (A : Rˣ) :
    BHMVSpace.collarAction (s.changeHeights hφ h0) R A = BHMVSpace.collarAction s R A := by
  have := s.compactSpace
  refine SkeinModule.hom_ext _ R A fun L => SkeinModule.hom_ext _ R A fun L₁ => ?_
  obtain ⟨L', hL, hd⟩ := s.exists_isotopic_off hφ h0 L₁
  obtain ⟨a, ha, ha'⟩ := exists_down_comp isReparam_lowerCollar lowerCollar_neg
  obtain ⟨b, hb, hb'⟩ := exists_down_comp (hφ.comp isReparam_lowerCollar)
    fun t => (hφ.strictMono (lowerCollar_neg t)).trans_eq h0
  have ea : s.collar = fun p => s.lowerSide (p.1, a p.2) :=
    funext fun p => Subtype.ext (by rw [coe_collar, ← ha']; rfl)
  have eb : (s.changeHeights hφ h0).collar = fun p => s.lowerSide (p.1, b p.2) :=
    funext fun p => Subtype.ext (congrArg (fun h => s.bicollar (p.1, h)) (hb' p.2).symm)
  have la : ∀ t, min (-1) (φ (-1)) < Height.down (a t) := fun t =>
    (min_le_left _ _).trans_lt ((neg_one_lt_lowerCollar t).trans_eq (ha' t).symm)
  have lb : ∀ t, min (-1) (φ (-1)) < Height.down (b t) := fun t =>
    (min_le_right _ _).trans_lt ((hφ.strictMono (neg_one_lt_lowerCollar t)).trans_eq (hb' t).symm)
  have da : Disjoint (range s.collar) (L' : Set s.lower) := hd.mono_left <| by
    rw [ea]
    rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, a p.2), la p.2, rfl⟩
  have db : Disjoint (range (s.changeHeights hφ h0).collar) (L' : Set s.lower) :=
    hd.mono_left <| by
      rw [eb]
      rintro _ ⟨p, rfl⟩
      exact ⟨(p.1, b p.2), lb p.2, rfl⟩
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    L da
  obtain ⟨K', hK'⟩ := (s.changeHeights hφ h0).isSplittingCollar.exists_coe_eq_collar_union
    (s.changeHeights hφ h0).preserves_lower (s.changeHeights hφ h0).coe_collar L db
  rw [SkeinModule.mk_eq_of_isotopic _ R A hL]
  refine ((s.changeHeights hφ h0).isCollarAction_collarAction R A L L' K' db hK').trans
    (Eq.trans ?_ (s.isCollarAction_collarAction R A L L' K da hK).symm)
  have hsm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ s.lowerSide :=
    contMDiff_of_coe_eq (fun _ => rfl)
      (contMDiff_bicollar_comp s.isLocalDiffeomorph.contMDiff isReparam_down.1)
  refine Collar.mk_eq_of_level_family R A hsm
    (injective_of_coe_eq (fun _ => rfl) (Manifold.injective_bicollar_comp s.injective
      isReparam_down.strictMono.injective))
    (preserves_of_coe_eq s.preserves_lower (fun _ => rfl)
      (contMDiff_bicollar_comp s.isLocalDiffeomorph.contMDiff isReparam_down.1)
      (preserves_bicollar_comp s.isLocalDiffeomorph s.preserves isReparam_down))
    hb.1 ha.1 hb.2 ha.2 (S := {r | min (-1) (φ (-1)) < Height.down r}) (fun u t => ?_) hd L
    (by rw [hK', eb]) (by rw [hK, ea])
  have h₀ := Real.smoothTransition.nonneg u
  have h₁ := Real.smoothTransition.le_one u
  rcases le_total (a t) (b t) with h | h
  · exact (la t).trans_le (isReparam_down.strictMono.monotone (by
      unfold Height.mix
      nlinarith))
  · exact (lb t).trans_le (isReparam_down.strictMono.monotone (by
      unfold Height.mix
      nlinarith))

/-- **The heights of the collar do not matter.**  The operators of the skeins of the surface on the
space of a Heegaard splitting are the same for all heights of its collar. -/
theorem skeinOperator_changeHeights (R : Type*) [CommRing R] (A : Rˣ) (x : SkeinAlgebra oF R A) :
    skeinOperator (s.changeHeights hφ h0) R A x = skeinOperator s R A x := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
  exact congrArg (BHMVSpace.mk s R A)
    (LinearMap.congr_fun (LinearMap.congr_fun (s.collarAction_changeHeights hφ h0 R A) x) u)

end WRT.HeegaardSplitting
