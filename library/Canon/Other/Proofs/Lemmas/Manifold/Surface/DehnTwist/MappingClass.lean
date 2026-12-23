import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup

/-!
# Mapping classes of twists

The twist along a band of an oriented manifold is an orientation preserving diffeomorphism, so it
has a mapping class. This class depends only on the band up to isotopy through bands, and
conjugating it by a mapping class gives the class of the twist along the image band.

## Main results

* `Canon.Band.twistClass_eq_of_family`: bands joined by a smooth family have equal twist classes.
* `Canon.Band.conj_twistClass`: conjugation moves the twist to the image band.
* `Canon.Band.twistClass_add`: the classes of the twists along one band form a cyclic group.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The image of a band under a diffeomorphism is a band. -/
theorem IsAnnularBand.comp_diffeomorphism {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {φ : M ≃ₜ M}
    (hφ : φ ∈ diffeomorphismGroup I M) : IsAnnularBand I (φ ∘ e) where
  contMDiff := hφ.1.comp he.contMDiff
  periodic x s := congrArg φ (he.periodic x s)
  injective_mod p q h := he.injective_mod p q (φ.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q ((hφ.1.mdifferentiable (by simp)) _)
      ((he.contMDiff.mdifferentiable (by simp)) q)]
    exact (bijective_differential_of_leftInverse ((hφ.1.mdifferentiable (by simp)) _)
      ((hφ.2.mdifferentiable (by simp)) _) φ.symm_apply_apply).comp (he.bijective_mfderiv q)

namespace Band

variable [I.Boundaryless] [T2Space M] {e : ℝ × ℝ → M}

/-- The twist along a band as a self-homeomorphism. -/
def twistHomeomorph (he : IsAnnularBand I e) (n : ℤ) : M ≃ₜ M where
  toFun := twist e n
  invFun := twist e (-n)
  left_inv x := by rw [← twist_add he, neg_add_cancel, twist_zero he]
  right_inv x := by rw [← twist_add he, add_neg_cancel, twist_zero he]
  continuous_toFun := (contMDiff_twist he n).continuous
  continuous_invFun := (contMDiff_twist he (-n)).continuous

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- Off the middle strip of a band every point has a neighbourhood fixed by the twist. -/
lemma differential_twist_of_notMem [IsManifold I 1 M] (he : IsAnnularBand I e) (n : ℤ) {x : M}
    (hcl : IsClosed (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))))
    (hx : x ∉ e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :
    twist e n x = x ∧ differential I I (twist e n) x = ContinuousLinearMap.id ℝ E := by
  have hev : twist e n =ᶠ[𝓝 x] id := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    by_cases hyr : y ∈ range e
    · obtain ⟨q, rfl⟩ := hyr
      exact twist_apply_of_notMem_Icc he n fun hq => hy ⟨q, ⟨trivial, hq⟩, rfl⟩
    · exact twist_of_notMem hyr n
  refine ⟨hev.self_of_nhds, ?_⟩
  show mfderiv I I (twist e n) x = ContinuousLinearMap.id ℝ E
  rw [hev.mfderiv_eq, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The middle strip of a band is closed. -/
lemma isClosed_image_strip (he : IsAnnularBand I e) :
    IsClosed (e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) := by
  have : e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) =
      e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨(Int.fract u, s), ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, ?_⟩
    rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
  rw [this]
  exact ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed

/-- The twist along a band preserves every orientation. -/
theorem isOrientationPreserving_twist (o : ManifoldOrientation I M) (he : IsAnnularBand I e)
    (n : ℤ) :
    IsOrientationPreserving o o (twist e n) := fun x => by
  by_cases hx : x ∈ e '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  · obtain ⟨q, -, rfl⟩ := hx
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 e := he.contMDiff.of_le (by simp)
    let oe := o.comap e hsm he.bijective_mfderiv
    have hoe := o.isOrientationPreserving_comap e hsm he.bijective_mfderiv
    let g : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun z => (z.2.1 + z.1 * n * step z.2.2, z.2.2)
    have hg : ContDiff ℝ ∞ g := by
      exact ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul
        (contDiff_step.comp (contDiff_snd.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)
    have hgt : ∀ t : ℝ, ContDiff ℝ ∞ fun w => g (t, w) := fun t =>
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hinv : ∀ t : ℝ, LeftInverse (fun w => g (-t, w)) fun w => g (t, w) := fun t w => by
      simp only [g]; exact Prod.ext (by simp) rfl
    have h1 : IsOrientationPreserving oe oe (shear n) := fun w => by
      have h := preservesOrientation_family (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ)) (x := w) (f := g)
        (fun t => ((hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).of_le
          (by simp)).contMDiffAt)
        (fun t => bijective_differential_of_leftInverse
          ((hgt t).contMDiff.mdifferentiableAt (by simp))
          ((hgt (-t)).contMDiff.mdifferentiableAt (by simp)) (hinv t))
        (oe.orient w) oe ?_
      · have e1 : (fun z => g (1, z)) = shear n := funext fun z => by simp [g, shear]
        have e1' : g (1, w) = shear n w := congrFun e1 w
        rwa [e1, e1'] at h
      · have e0 : (fun z => g (0, z)) = id := funext fun z => by simp [g]
        have e0' : g (0, w) = w := congrFun e0 w
        rw [e0, e0']
        exact isOrientationPreserving_id oe w
    have hsh : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shear n) :=
      (contDiff_shear n).contMDiff.mdifferentiable (by simp)
    have hed : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I e := he.contMDiff.mdifferentiable (by simp)
    have hl := hoe.comp h1 hed hsh q
    rw [show e ∘ shear n = twist e n ∘ e from funext fun z => (twist_apply he n z).symm] at hl
    have hc : differential 𝓘(ℝ, ℝ × ℝ) I (twist e n ∘ e) q =
        (differential I I (twist e n) (e q)).comp (differential 𝓘(ℝ, ℝ × ℝ) I e q) :=
      mfderiv_comp q ((contMDiff_twist he n).mdifferentiable (by simp) _) (hed q)
    rw [hc] at hl
    exact (hoe q).of_comp_right hl
  · obtain ⟨hfix, hd⟩ := differential_twist_of_notMem he n (isClosed_image_strip he) hx
    rw [hd, hfix]
    exact preservesOrientation_id _

variable (o : ManifoldOrientation I M)

/-- The twist by `n` turns along a band as a diffeomorphism preserving the orientation. -/
def twistDiffeo (he : IsAnnularBand I e) (n : ℤ) : markedDiffeomorphismGroup o (∅ : Set M) :=
  ⟨twistHomeomorph he n, ⟨contMDiff_twist he n, contMDiff_twist he (-n)⟩,
    isOrientationPreserving_twist o he n, image_empty _⟩

/-- The mapping class of the twist by `n` turns along a band. -/
def twistClass (he : IsAnnularBand I e) (n : ℤ) : MappingClassGroup o (∅ : Set M) :=
  MappingClassGroup.mk o ∅ (twistDiffeo o he n)

/-- The twist classes along one band compose by adding the numbers of turns. -/
theorem twistClass_add (he : IsAnnularBand I e) (m n : ℤ) :
    twistClass o he (m + n) = twistClass o he m * twistClass o he n := by
  rw [twistClass, twistClass, twistClass, ← map_mul]
  exact congrArg _ (Subtype.ext (Homeomorph.ext fun x => twist_add he m n x))

/-- Bands with the same twist map have the same twist class. -/
theorem twistClass_congr {e' : ℝ × ℝ → M} (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    {n : ℤ}
    (h : twist e n = twist e' n) : twistClass o he n = twistClass o he' n :=
  congrArg _ (Subtype.ext (Homeomorph.ext (congrFun h)))

/-- Conjugating the twist class along a band by the class of a diffeomorphism gives the twist
class along the image band. -/
theorem conj_twistClass (he : IsAnnularBand I e) (n : ℤ)
    (φ : markedDiffeomorphismGroup o (∅ : Set M)) :
    MappingClassGroup.mk o ∅ φ * twistClass o he n * (MappingClassGroup.mk o ∅ φ)⁻¹ =
      twistClass o (he.comp_diffeomorphism φ.2.1) n := by
  rw [mul_inv_eq_iff_eq_mul, twistClass, twistClass, ← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (Homeomorph.ext fun x =>
    comp_twist (φ : M ≃ₜ M).bijective he (he.comp_diffeomorphism φ.2.1) n x))

/-- Bands joined by a smooth family of bands have the same twist class. -/
theorem twistClass_eq_of_family {e : ℝ → ℝ × ℝ → M}
    (hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞ fun p : ℝ × (ℝ × ℝ) => e p.1 p.2)
    (he : ∀ t, IsAnnularBand I (e t)) (n : ℤ) :
    twistClass o (he 0) n = twistClass o (he 1) n := by
  rw [twistClass, twistClass, MappingClassGroup.mk_eq_mk_iff]
  have h0 : ∀ m : ℤ, ContMDiff I I ∞ (twist (e 0) m) := fun m => contMDiff_twist (he 0) m
  refine ⟨fun p => twist (e 0) (-n) (twist (e p.1) n p.2),
    fun p => twist (e p.1) (-n) (twist (e 0) n p.2),
    (h0 (-n)).comp (contMDiff_twist_family hs he n),
    (contMDiff_twist_family hs he (-n)).comp
      (contMDiff_fst.prodMk ((h0 n).comp contMDiff_snd)), fun t x => ?_, fun t x => ?_,
    fun t p hp => hp.elim, fun x => ?_, fun x => rfl⟩
  · show twist (e t) (-n) (twist (e 0) n (twist (e 0) (-n) (twist (e t) n x))) = x
    rw [← twist_add (he 0), add_neg_cancel, twist_zero (he 0), ← twist_add (he t),
      neg_add_cancel, twist_zero (he t)]
  · show twist (e 0) (-n) (twist (e t) n (twist (e t) (-n) (twist (e 0) n x))) = x
    rw [← twist_add (he t), add_neg_cancel, twist_zero (he t), ← twist_add (he 0),
      neg_add_cancel, twist_zero (he 0)]
  · show twist (e 0) (-n) (twist (e 0) n x) = x
    rw [← twist_add (he 0), neg_add_cancel, twist_zero (he 0)]

end Band

end Canon
