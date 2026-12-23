/-
The classes of the empty link and of the framed core circle of projective space are linearly
independent.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.Fibred.SectionedBasis
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Skein.Framing

/-!
# Independence of the empty link and the framed core of projective space

Projective space without the point `[0, 0, 0, 1]` is fibred over the projective plane by the
lines through that point, with the plane `x₃ = 0` as a section.  By the basis theorem for a
fibred map with a section (`Skein.Fibred.exists_basis_mk_of_isSectioned`), framings of the
copies in the section of the smooth multicurves of the plane, one for each isotopy class, form a
basis of the skein module of the punctured space.  The empty multicurve and a projective line
are two different classes, the copy of the line is the circle `w = 0`, and the band around this
circle misses the removed point; so the classes of the empty link and of the framed core are two
members of a basis of the skein module of the punctured space.  Removing a point does not change
the skein module, which gives their independence in the skein module of projective space.

The inputs proved elsewhere are hypotheses here: that the projection is fibred with a section,
that the line is a smooth multicurve whose copy in the section is the circle `w = 0`, that the
framed core is a framing of this circle, and that the inclusion of the punctured space induces
an injective map of skein modules.

## Main results

* `Skein.RP3.coreBand_ne_basePoint`: the band around the circle `w = 0` misses the point
  `[0, 0, 0, 1]`.
* `Skein.RP3.exists_framing_punctured`: the framed core is the image of a framed link of the
  punctured space which is a framing of the copy of the line in the section.
* `Skein.FramedLink.isFramingOf_empty`: the empty link is a framing of the empty set.
* `Skein.RP3.linearIndependent_mk_empty_coreLink_of`: the independence, from the inputs.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### The band around the circle `w = 0` misses the removed point -/

/-- A point `[v]` with a nonzero coordinate other than the last is not the point
`[0, 0, 0, 1]`. -/
theorem point_ne_basePoint_of_apply_ne {v : EuclideanSpace ℝ (Fin 4)} {i : Fin 4} (hi : i ≠ 3)
    (hv : v i ≠ 0) : point v ≠ basePoint := by
  intro h
  have hv0 : v ≠ 0 := fun h0 => hv (by rw [h0]; rfl)
  have h1 : (unitize v : EuclideanSpace ℝ (Fin 4)) i ≠ 0 := by
    unfold unitize
    rw [dif_neg hv0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv0)) hv
  have h2 : (unitize (EuclideanSpace.single 3 1) : EuclideanSpace ℝ (Fin 4)) i = 0 := by
    rw [unitize_single_three]
    simp [hi]
  rcases Manifold3.projectiveCover_eq_iff.1 h with h3 | h3
  · exact h1 (by rw [← h3]; exact h2)
  · rw [h3] at h2
    simp only [coe_neg_sphere, PiLp.neg_apply, neg_eq_zero] at h2
    exact h1 h2

/-- The band around the circle `w = 0` misses the point `[0, 0, 0, 1]`. -/
theorem coreBand_ne_basePoint {s t : ℝ} (ht : |t| ≤ 1) : coreBand (s, t) ≠ basePoint := by
  have hcos : 0 < Real.cos (Real.pi / 8 * t) := by
    have hpi := Real.pi_pos
    have h1 := abs_le.1 ht
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith
  have hnorm : (Circle.exp (Real.pi * s) : ℂ).re ≠ 0 ∨ (Circle.exp (Real.pi * s) : ℂ).im ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : (Circle.exp (Real.pi * s) : ℂ) = 0 := Complex.ext hcon.1 hcon.2
    exact Circle.coe_ne_zero _ h0
  rcases hnorm with hre | him
  · refine point_ne_basePoint_of_apply_ne (i := 0) (by decide) ?_
    simp only [torusVec]
    simpa using mul_ne_zero hcos.ne' hre
  · refine point_ne_basePoint_of_apply_ne (i := 1) (by decide) ?_
    simp only [torusVec]
    simpa using mul_ne_zero hcos.ne' him

/-- The framed core lies in the punctured projective space. -/
theorem coreLink_subset_punctured : (coreLink : Set Space) ⊆ (punctured : Set Space) := by
  intro x hx
  obtain ⟨i, s, t, ht, rfl⟩ := FramedLink.coe_ofSet_subset (bandSet coreBands) hx
  exact coreBand_ne_basePoint ht

/-! ### The framed core as a framed link of the punctured space -/

/-- The framed core is the image of a framed link of the punctured projective space, which is a
framing of every set whose image is the circle `w = 0`. -/
theorem exists_framing_punctured (hcore : coreLink.IsFramingOf coreA) {K : Set punctured}
    (hK : Subtype.val '' K = coreA) :
    ∃ L : FramedLink (𝓡 3) punctured, L.IsFramingOf K ∧
      (coreLink : Set Space) = Subtype.val '' (L : Set punctured) := by
  obtain ⟨-, -, n, b, hb, hLb, hAb⟩ := hcore
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ punctured := fun i s t ht =>
    coreLink_subset_punctured (hLb ▸ ⟨i, s, t, ht, rfl⟩)
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens hmem
  refine ⟨⟨bandSet b', n, b', hb', rfl⟩,
    ⟨inferInstance, inferInstance, n, b', hb', rfl, ?_⟩, ?_⟩
  · refine Subtype.val_injective.image_injective ?_
    rw [hK, hAb]
    ext x
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨b' i (s, 0), ⟨i, s, rfl⟩, hbb' i s 0 (by simp)⟩
    · rintro ⟨y, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, (hbb' i s 0 (by simp)).symm⟩
  · rw [hLb]
    exact (image_val_bandSet hbb').symm

/-- In a Hausdorff smooth manifold the empty framed link is a framing of the empty set. -/
theorem _root_.Skein.FramedLink.isFramingOf_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] :
    (∅ : FramedLink I M).IsFramingOf ∅ := by
  refine ⟨inferInstance, inferInstance, 0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
  · ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  · ext x
    simp only [mem_empty_iff_false, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0

/-- The circle `w = 0` is not empty. -/
theorem coreA_nonempty : coreA.Nonempty :=
  ⟨Manifold3.projectiveCover ⟨EuclideanSpace.single 0 1, by simp⟩,
    ⟨EuclideanSpace.single 0 1, by simp⟩, ⟨by simp, by simp⟩, rfl⟩

/-! ### Independence -/

/-- **The classes of the empty link and of the framed core of projective space are linearly
independent**, if the projection of the punctured projective space onto the projective plane is
fibred with the section `sect`, the subset `ℓ` of the plane is a smooth multicurve whose copy in
the section is the circle `w = 0`, the framed core is a framing of this circle, and the
inclusion of the punctured space induces an injective map of skein modules.  The two classes
are the images of two members of the basis of the skein module of the punctured space given by
the basis theorem for a fibred map with a section. -/
theorem linearIndependent_mk_empty_coreLink_of
    (hps : Fibred.IsSectioned (𝓡 3) (𝓡∂ 2) proj sect)
    (hfib : Fibred.IsFibred (modelOrientation.restrictOpens punctured) proj) {ℓ : Set Plane}
    (hℓ : Surface.IsSmoothMulticurve ℓ) (hℓA : Subtype.val '' (sect '' ℓ) = coreA)
    (hcore : coreLink.IsFramingOf coreA) (R : Type*) [CommRing R] (A : Rˣ)
    (hinj : Injective (SkeinModule.map (modelOrientation.restrictOpens punctured)
      modelOrientation R A (Subtype.val : punctured → Space))) :
    LinearIndependent R ![SkeinModule.mk modelOrientation R A ∅,
      SkeinModule.mk modelOrientation R A coreLink] := by
  classical
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨K, hKfr, hKcoe⟩ := exists_framing_punctured hcore hℓA
  -- the two classes of multicurves
  set c₀ : Surface.SmoothMulticurveClass Plane :=
    Surface.SmoothMulticurveClass.mk ∅ Surface.isSmoothMulticurve_empty with hc₀
  set c₁ : Surface.SmoothMulticurveClass Plane := Surface.SmoothMulticurveClass.mk ℓ hℓ with hc₁
  have hℓne : ℓ ≠ ∅ := by
    rintro rfl
    rw [image_empty, image_empty] at hℓA
    exact coreA_nonempty.ne_empty hℓA.symm
  have hne : c₀ ≠ c₁ := fun h =>
    hℓne ((Surface.SmoothMulticurveClass.mk_empty_eq_mk_iff _ hℓ).1 h)
  -- a framing for every class, the empty link and the framed core among them
  have hex : ∀ c : Surface.SmoothMulticurveClass Plane,
      ∃ L : FramedLink (𝓡 3) punctured, ∃ C ∈ c, L.IsFramingOf (sect '' C) := fun c => by
    obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨L, hL⟩ := Fibred.exists_framedLink_isFramingOf hE hps hC
    exact ⟨L, C, ⟨hC, rfl⟩, hL⟩
  choose L₀ hL₀ using hex
  set L : Surface.SmoothMulticurveClass Plane → FramedLink (𝓡 3) punctured :=
    Function.update (Function.update L₀ c₁ K) c₀ ∅ with hLdef
  have hL0 : L c₀ = ∅ := by rw [hLdef, Function.update_self]
  have hL1 : L c₁ = K := by
    rw [hLdef, Function.update_of_ne hne.symm, Function.update_self]
  have hL : ∀ c, ∃ C ∈ c, (L c).IsFramingOf (sect '' C) := fun c => by
    by_cases h0 : c = c₀
    · subst h0
      exact ⟨∅, ⟨Surface.isSmoothMulticurve_empty, rfl⟩, by
        rw [hL0, image_empty]; exact FramedLink.isFramingOf_empty⟩
    · by_cases h1 : c = c₁
      · subst h1
        exact ⟨ℓ, ⟨hℓ, rfl⟩, by rw [hL1]; exact hKfr⟩
      · rw [hLdef, Function.update_of_ne h0, Function.update_of_ne h1]
        exact hL₀ c
  obtain ⟨b, hb⟩ := Fibred.exists_basis_mk_of_isSectioned hE hps
    (modelOrientation.restrictOpens punctured) hfib R A hL
  -- two members of the basis
  have hinj2 : Injective ![c₀, c₁] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hli := b.linearIndependent.comp ![c₀, c₁] hinj2
  -- transport to projective space
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : punctured → Space) := contMDiff_subtype_val
  have ho := modelOrientation.restrictOpens_preserves punctured
  have hmap := hli.map' (SkeinModule.map (modelOrientation.restrictOpens punctured)
    modelOrientation R A (Subtype.val : punctured → Space)) (LinearMap.ker_eq_bot.2 hinj)
  have heq : ![SkeinModule.mk modelOrientation R A ∅,
      SkeinModule.mk modelOrientation R A coreLink] =
      SkeinModule.map (modelOrientation.restrictOpens punctured) modelOrientation R A
        (Subtype.val : punctured → Space) ∘ b ∘ ![c₀, c₁] := by
    funext i
    fin_cases i
    · simp only [Function.comp_apply, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hb c₀, hL0, SkeinModule.map_mk hval Subtype.val_injective ho, FramedLink.map_empty]
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hb c₁, hL1]
      exact (SkeinModule.map_mk_of_coe_eq hval Subtype.val_injective ho hKcoe).symm
  rw [heq]
  exact hmap

end Skein.RP3
