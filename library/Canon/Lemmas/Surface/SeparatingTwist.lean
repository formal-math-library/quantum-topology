/-
The twist of an embedded annulus that separates a surface acts as the identity on the first
homology of the punctured surface.
-/
import Canon.Surface.Torelli
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.SingularHomology.CoverIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Twists of separating annuli act trivially on homology

Let `e` be a smooth embedding of the closed annulus `Circle × [0, 1]` into an oriented surface
`S` off the marked points `P`, and suppose that the annulus separates `S`: there is a continuous
function `h` on `S` which on the annulus is the height and which takes its values in `[0, 1]`
only on the annulus, so that `S` without the annulus falls into the parts `h < 0` and `h > 1`.
Then a diffeomorphism `f` of `S` which is the twist of the annulus, read through `e`, and the
identity elsewhere, induces the identity on `H₁(S ∖ P; ℤ)`
(`Surface.homologyAction_eq_one_of_separating_twist`).

The twist turns the circles at the heights between `1/3` and `2/3`.  On the part `h < 7/9` of
the surface it agrees with the diffeomorphism which in addition turns the circles back between
the heights `7/9` and `8/9`, and this one is isotopic to the identity by turning both ways less
and less.  In the same way the twist agrees on the part `h > 2/9` with a diffeomorphism isotopic
to the identity.  The two parts cover the surface and meet in a band round the core of the
annulus, which is path-connected; the Mayer-Vietoris sequence gives the claim.
-/

universe u

open scoped Manifold ContDiff
open Set Function CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

namespace SeparatingTwist

/-- The angle functions, with parameter `τ`, of the rotations which turn the circles of the
annulus as the twist does between the heights `1/3` and `2/3` and turn them back between the
heights `α + 1/(3β)` and `α + 2/(3β)`, both `τ` times as much. -/
def angle (α β τ : ℝ) : C(ℝ, ℝ) where
  toFun s := 2 * Real.pi * τ * (AnnulusTwist.profile s - AnnulusTwist.profile (β * (s - α)))
  continuous_toFun := by
    have := AnnulusTwist.contDiff_profile.continuous
    fun_prop

/-- The angle functions depend smoothly on the parameter and the height together. -/
theorem contDiff_angle (α β : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => angle α β q.1 q.2 := by
  have hρ := AnnulusTwist.contDiff_profile
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => AnnulusTwist.profile q.2 := hρ.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => AnnulusTwist.profile (β * (q.2 - α)) :=
    hρ.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  exact ((contDiff_const.mul contDiff_fst).mul (h1.sub h2))

end SeparatingTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

open SeparatingTwist in
/-- **The twist of a separating annulus acts as the identity on homology.**  Let `e` be an
injective smooth map of the closed annulus `Circle × [0, 1]` into the surface `S`, with
invertible differential, whose image misses the marked points `P`, and let `h` be a continuous
function on `S` which is the height on the annulus and takes values in `[0, 1]` only there.  If
the diffeomorphism `f` is the twist of the annulus, read through `e`, and the identity off the
annulus, then `f` induces the identity on the first homology of the complement of `P`. -/
theorem homologyAction_eq_one_of_separating_twist (o : Manifold.Orientation I S) {P : Set S}
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (range e) P) {h : S → ℝ} (hc : Continuous h)
    (hhe : ∀ p, h (e p) = p.2) (hrange : ∀ x, h x ∈ Icc (0 : ℝ) 1 → x ∈ range e)
    (f : diffeoGroup o P)
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) :
    homologyAction o P f = 𝟙 _ := by
  -- the two families of diffeomorphisms
  obtain ⟨F₁, hF₁, hF₁s, hF₁e, hF₁o⟩ := AnnulusExtension.exists_rotation_family o he hsm hbij hP
    (a := 1 / 3) (b := 8 / 9) (by norm_num) (by norm_num) (Θ := angle (2 / 3) 3)
    (contDiff_angle _ _)
    (fun τ s hs => by
      change Circle.exp (2 * Real.pi * τ *
        (AnnulusTwist.profile s - AnnulusTwist.profile (3 * (s - 2 / 3)))) = 1
      rw [AnnulusTwist.profile_of_le hs, AnnulusTwist.profile_of_le (by linarith), sub_zero,
        mul_zero, Circle.exp_zero])
    (fun τ s hs => by
      change Circle.exp (2 * Real.pi * τ *
        (AnnulusTwist.profile s - AnnulusTwist.profile (3 * (s - 2 / 3)))) = 1
      rw [AnnulusTwist.profile_of_ge (by linarith), AnnulusTwist.profile_of_ge (by linarith),
        sub_self, mul_zero, Circle.exp_zero])
  obtain ⟨F₂, hF₂, hF₂s, hF₂e, hF₂o⟩ := AnnulusExtension.exists_rotation_family o he hsm hbij hP
    (a := 1 / 9) (b := 2 / 3) (by norm_num) (by norm_num) (Θ := angle 0 3)
    (contDiff_angle _ _)
    (fun τ s hs => by
      change Circle.exp (2 * Real.pi * τ *
        (AnnulusTwist.profile s - AnnulusTwist.profile (3 * (s - 0)))) = 1
      rw [AnnulusTwist.profile_of_le (by linarith), AnnulusTwist.profile_of_le (by linarith),
        sub_zero, mul_zero, Circle.exp_zero])
    (fun τ s hs => by
      change Circle.exp (2 * Real.pi * τ *
        (AnnulusTwist.profile s - AnnulusTwist.profile (3 * (s - 0)))) = 1
      rw [AnnulusTwist.profile_of_ge hs, AnnulusTwist.profile_of_ge (by linarith),
        sub_self, mul_zero, Circle.exp_zero])
  -- a smooth family through the identity gives a homotopy to the identity off `P`
  have key : ∀ (F : ℝ → S ≃ₜ S) (hF : ∀ τ, F τ ∈ diffeoGroup o P),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) → (∀ x, F 0 x = x) →
      (Homeomorph.complRestrict (F 1) (hF 1).2).Homotopic (ContinuousMap.id ↥Pᶜ) := by
    intro F hF hs h0
    have hcont : Continuous (fun p : ℝ × S => F p.1 p.2) := hs.continuous
    refine ⟨⟨⟨fun p => ⟨F (1 - (p.1 : ℝ)) p.2,
      Homeomorph.mapsTo_compl_of_mem_preserving (hF _).2 p.2.2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (hcont.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    · intro x
      apply Subtype.ext
      change F (1 - ((0 : unitInterval) : ℝ)) x = F 1 x
      rw [Set.Icc.coe_zero, sub_zero]
    · intro x
      apply Subtype.ext
      change F (1 - ((1 : unitInterval) : ℝ)) x = x
      rw [Set.Icc.coe_one, sub_self, h0]
  have hzero : ∀ (F : ℝ → S ≃ₜ S) (α β : ℝ),
      (∀ τ p, F τ (e p) = e (AnnulusSpin.rotation (angle α β τ) p)) →
      (∀ τ x, x ∉ range e → F τ x = x) → ∀ x, F 0 x = x := by
    intro F α β hFe hFo x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hFe, AnnulusSpin.rotation_apply]
      have : angle α β 0 p.2 = 0 := by
        change 2 * Real.pi * 0 * _ = 0
        ring
      rw [this, Circle.exp_zero, mul_one]
    · exact hFo 0 x hx
  have h₁ := key F₁ hF₁ hF₁s (hzero F₁ _ _ hF₁e hF₁o)
  have h₂ := key F₂ hF₂ hF₂s (hzero F₂ _ _ hF₂e hF₂o)
  -- the two pieces
  let U : Set ↥Pᶜ := {x | h x < 7 / 9}
  let V : Set ↥Pᶜ := {x | 2 / 9 < h x}
  have hhc : Continuous fun x : ↥Pᶜ => h x := hc.comp continuous_subtype_val
  have hUo : IsOpen U := isOpen_lt hhc continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const hhc
  have hUV : interior U ∪ interior V = Set.univ := by
    rw [hUo.interior_eq, hVo.interior_eq]
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : h x < 7 / 9
    · exact Or.inl hx
    · exact Or.inr (show 2 / 9 < h x by linarith [not_lt.1 hx])
  -- they meet in a band round the core of the annulus
  have hconn : PathConnectedSpace ↥(U ∩ V) := by
    rw [← isPathConnected_iff_pathConnectedSpace]
    let G : ℝ × ℝ → ↥Pᶜ := fun q =>
      ⟨e (Circle.exp q.1, Set.projIcc 0 1 zero_le_one q.2),
        fun hq => Set.disjoint_left.1 hP (mem_range_self _) hq⟩
    have hG : Continuous G := by
      refine Continuous.subtype_mk (hsm.continuous.comp ?_) _
      exact (Circle.exp.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)
    have himage : U ∩ V = G '' (Set.univ ×ˢ Set.Ioo (2 / 9 : ℝ) (7 / 9)) := by
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        have hx1' : h x < 7 / 9 := hx1
        have hx2' : 2 / 9 < h x := hx2
        obtain ⟨p, hp⟩ := hrange x ⟨by linarith, by linarith⟩
        have hp2 : (p.2 : ℝ) = h x := by rw [← hp, hhe]
        refine ⟨(Complex.arg (p.1 : ℂ), h x), ⟨Set.mem_univ _, hx2', hx1'⟩, ?_⟩
        apply Subtype.ext
        change e (Circle.exp (Complex.arg (p.1 : ℂ)), Set.projIcc 0 1 zero_le_one (h x)) = x
        rw [Circle.exp_arg, ← hp]
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        change ((Set.projIcc 0 1 zero_le_one (h (e p)) : Icc (0 : ℝ) 1) : ℝ) = p.2
        rw [hhe, Set.projIcc_of_mem zero_le_one p.2.2]
      · rintro ⟨q, ⟨-, hq1, hq2⟩, rfl⟩
        have hq : h (G q) = q.2 := by
          change h (e (Circle.exp q.1, Set.projIcc 0 1 zero_le_one q.2)) = q.2
          rw [hhe, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
        exact ⟨show h (G q) < 7 / 9 by rw [hq]; exact hq2,
          show 2 / 9 < h (G q) by rw [hq]; exact hq1⟩
    rw [himage]
    refine IsPathConnected.image ?_ hG
    exact (convex_univ.prod (convex_Ioo (2 / 9 : ℝ) (7 / 9))).isPathConnected
      ⟨(0, 1 / 2), Set.mem_univ _, by norm_num, by norm_num⟩
  -- on each piece the twist is one of the two diffeomorphisms
  have hU : Set.EqOn (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2)
      (Homeomorph.complRestrict (F₁ 1) (hF₁ 1).2) U := by
    intro x hx
    have hx' : h x < 7 / 9 := hx
    apply Subtype.ext
    change (f : S ≃ₜ S) x = F₁ 1 x
    by_cases hxe : (x : S) ∈ range e
    · obtain ⟨p, hp⟩ := hxe
      have hp2 : (p.2 : ℝ) < 7 / 9 := by rw [← hhe, hp]; exact hx'
      rw [← hp, hfe, hF₁e, AnnulusSpin.rotation_apply, AnnulusTwist.twist_apply]
      have : angle (2 / 3) 3 1 p.2 = 2 * Real.pi * 1 * AnnulusTwist.profile p.2 := by
        change 2 * Real.pi * 1 * (AnnulusTwist.profile p.2 -
          AnnulusTwist.profile (3 * ((p.2 : ℝ) - 2 / 3))) = _
        rw [AnnulusTwist.profile_of_le (t := 3 * ((p.2 : ℝ) - 2 / 3)) (by linarith), sub_zero]
      rw [this]
    · rw [hfo _ hxe, hF₁o _ _ hxe]
  have hV : Set.EqOn (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2)
      (Homeomorph.complRestrict (F₂ 1) (hF₂ 1).2) V := by
    intro x hx
    have hx' : 2 / 9 < h x := hx
    apply Subtype.ext
    change (f : S ≃ₜ S) x = F₂ 1 x
    by_cases hxe : (x : S) ∈ range e
    · obtain ⟨p, hp⟩ := hxe
      have hp2 : 2 / 9 < (p.2 : ℝ) := by rw [← hhe, hp]; exact hx'
      rw [← hp, hfe, hF₂e, AnnulusSpin.rotation_apply, AnnulusTwist.twist_apply]
      have : Circle.exp (angle 0 3 1 p.2) =
          Circle.exp (2 * Real.pi * 1 * AnnulusTwist.profile p.2) := by
        change Circle.exp (2 * Real.pi * 1 * (AnnulusTwist.profile p.2 -
          AnnulusTwist.profile (3 * ((p.2 : ℝ) - 0)))) = _
        rw [AnnulusTwist.profile_of_ge (t := 3 * ((p.2 : ℝ) - 0)) (by linarith),
          show 2 * Real.pi * 1 * (AnnulusTwist.profile p.2 - 1) =
            2 * Real.pi * 1 * AnnulusTwist.profile p.2 - 2 * Real.pi by ring,
          Circle.exp_sub_two_pi]
      rw [this]
    · rw [hfo _ hxe, hF₂o _ _ hxe]
  exact SingularHomology.map_one_eq_id_of_eqOn_cover (ModuleCat.of ℤ (ULift.{u} ℤ)) U V hUV
    h₁ h₂ hU hV

end Surface
