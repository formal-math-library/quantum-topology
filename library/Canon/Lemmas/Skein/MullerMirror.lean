/-
The mirror map of the skein algebra of a marked surface.
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.StatedReflection.Tangle

/-!
# The mirror map of the skein algebra of a marked surface

The reflection `(x, h) ↦ (x, -h)` of the thickened surface exchanges over and under.  Its action
`Skein.StatedTangle.reflect` on tangles carries isotopies to isotopies, a skein triple to a skein
triple with the two smoothings exchanged, a union with a trivial loop or a trivial arc to a union
of the same kind, and a stack to the stack of the images in the other order.  So, along a
homomorphism of the ground rings that sends `q` to the inverse of the new parameter, it gives a
semilinear map of skein algebras that reverses products.  For Laurent polynomials in a root of
`q` this is Muller's bar involution of the skein algebra.

## Main statements

* `Skein.StatedTangle.IsContractibleArcUnion.reflect`: the mirror image of a union with a trivial
  arc.
* `Skein.MullerSkein.exists_mirror`: the semilinear anti-homomorphism.
* `Skein.MullerSkein.mirror_involutive`: for an involution of the ground ring it is an involution.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

omit [TopologicalSpace S] in
/-- The image of the rectangle under a mirrored band is the reflected image. -/
theorem image_mirroredBand_bandRect (b : ℝ × ℝ → S × ℝ) :
    mirroredBand b '' bandRect = heightMirror '' (b '' bandRect) := by
  simp only [mirroredBand, image_comp, image_acrossReversal_bandRect]

namespace StatedTangle

variable {X : Set S} {L : Type*}

/-- The mirror image of a union with a trivial arc is a union with a trivial arc. -/
theorem IsContractibleArcUnion.reflect {T T' : StatedTangle I X L}
    (h : T.IsContractibleArcUnion T') : T.reflect.IsContractibleArcUnion T'.reflect := by
  obtain ⟨n, m, c, a, σ, k, D, hc, hT', hT, hD, htop, hside, hDinj, hdisj⟩ := h
  have hinj := injective_heightMirror (F := S)
  have hmid : ∀ t : ℝ, mirroredBand (a k) (t, 0) = heightMirror (a k (t, 0)) := fun t => by
    simp [mirroredBand]
  refine ⟨n, m, fun i => mirroredBand (c i), fun j => mirroredBand (a j), σ, k, heightMirror ∘ D,
    isTangleParam_mirroredBand hc, ?_, ?_,
    (contMDiff_heightMirror (I := I)).continuous.comp_continuousOn hD, fun t ht => ?_,
    fun u hu => ?_, fun p hp p' hp' e => hDinj p hp p' hp' (hinj e), ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [reflect_fst, hT', bandSystemSet_mirroredBand]
    · rw [reflect_snd, hT']
      exact (bandEnds_mirroredBand a σ l).symm
  · refine Prod.ext ?_ (funext fun l => ?_)
    · rw [reflect_fst, hT, bandSystemSet_mirroredBand, image_mirroredBand_bandRect,
        ← image_sdiff hinj]
    · rw [reflect_snd, hT]
      dsimp only
      rw [bandEnds_mirroredBand, image_mirroredBand_bandRect, ← image_sdiff hinj]
  · exact ⟨((congrArg heightMirror (htop t ht).1).trans (hmid t).symm), (htop t ht).2⟩
  · exact ⟨(congrArg heightMirror (hside u hu).1).trans (hmid 0).symm,
      (congrArg heightMirror (hside u hu).2).trans (hmid 1).symm⟩
  · rw [reflect_fst, image_comp]
    exact (disjoint_image_iff hinj).2 hdisj

end StatedTangle

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

namespace MullerSkein

variable (o : Manifold.Orientation I S) (P : Set S) {R R' : Type*} [CommRing R] [CommRing R']
  {q : Rˣ} {q' : R'ˣ} (σ : R →+* R')

/-- **The mirror map of the skein algebra of a marked surface.**  Along a homomorphism `σ` of
ground rings with `σ q = q'⁻¹` the reflection in the height induces an additive map of skein
algebras that is `σ`-semilinear, reverses products, keeps the unit and sends the class of a
tangle to the class of its mirror image. -/
theorem exists_mirror (hq : σ (q : R) = ((q'⁻¹ : R'ˣ) : R')) :
    ∃ F : MullerSkein o P R q →+ MullerSkein o P R' q',
      (∀ T, F (mk o P R q T) = mk o P R' q' T.reflect) ∧
      (∀ (r : R) x, F (r • x) = σ r • F x) ∧ (∀ x y, F (x * y) = F y * F x) ∧ F 1 = 1 := by
  have hq' : σ ((q⁻¹ : Rˣ) : R) = (q' : R') := by
    have h : Units.map (σ : R →* R') q = q'⁻¹ := Units.ext hq
    have h2 := congrArg (fun u : R'ˣ => ((u⁻¹ : R'ˣ) : R')) h
    simpa using h2
  let _ : Module R (MullerSkein o P R' q') := Module.compHom _ σ
  have hs : ∀ (r : R) (x : MullerSkein o P R' q'), r • x = σ r • x := fun _ _ => rfl
  obtain ⟨F, hF⟩ := exists_lift o P R q (fun T => mk o P R' q' T.reflect)
    (fun T T' h => mk_eq_of_isotopic o P R' q' h.reflect)
    (fun Tp T0 Ti h => by
      rw [hs, hs, hq, hq', mk_skein o P R' q' h.reflect, add_comm])
    (fun T T' h => by
      rw [hs, mk_trivialLoop o P R' q' h.reflect, map_add, map_mul, map_mul, hq, hq',
        add_comm (((q'⁻¹ : R'ˣ) : R') * _)])
    (fun T T' h => mk_contractibleArc o P R' q' h.reflect)
  have hsmul : ∀ (r : R) x, F (r • x) = σ r • F x := fun r x => map_smul F r x
  refine ⟨F.toAddMonoidHom, hF, hsmul, ?_, ?_⟩
  · intro x y
    change F (x * y) = F y * F x
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ => rw [mk_mul_mk, hF, hF, hF, mk_mul_mk, StatedTangle.reflect_stack]
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
      | hsmul r y hy => rw [mul_smul_comm, hsmul, hsmul, smul_mul_assoc, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
    | hsmul r x hx => rw [smul_mul_assoc, hsmul, hsmul, mul_smul_comm, hx]
  · change F 1 = 1
    rw [one_def, hF, StatedTangle.reflect_empty, ← one_def]

variable {o P}

/-- For an involution `σ` of the ground ring the mirror map is an involution. -/
theorem mirror_involutive {σ : R →+* R} {q : Rˣ}
    {F : MullerSkein o P R q →+ MullerSkein o P R q}
    (hF : ∀ T, F (mk o P R q T) = mk o P R q T.reflect)
    (hsmul : ∀ (r : R) x, F (r • x) = σ r • F x) (hσ : Function.Involutive σ) :
    Function.Involutive F := fun x => by
  induction x using induction_on with
  | hmk T => rw [hF, hF, StatedTangle.reflect_reflect]
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [hsmul, hsmul, hσ r, hx]

end MullerSkein

end Skein
