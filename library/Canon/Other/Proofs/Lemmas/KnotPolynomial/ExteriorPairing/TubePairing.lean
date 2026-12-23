import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CollarPairing
import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue

/-!
# The pairing of the complement of a tube with its coloured core

A positively embedded solid torus in a three-manifold and a linear form on the skein module of
the manifold pair the complement of a thinner tube about its core with the colours of the core. A
skein of the collar between the two tubes, united with one outside the wider tube, pairs as the
collar pairing of a form on the solid torus.

## Main results

* `Canon.KnotPolynomial.union₂_collarUnion`
* `Canon.KnotPolynomial.tubePairing_collarUnion`
* `Canon.KnotPolynomial.tubePairing_collarUnion_meridian`
-/

noncomputable section

open Set Function
open Canon.Skein (raise lower lower_injective contMDiff_lower thickeningOrientation)
open Canon.Skein.Torus (threaded)
open Canon.SolidTorus (outside shell tube contMDiff_tube tube_injective
  isOrientationPreserving_tube disjoint_range_outside outerUnion)
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- An orientation preserving map into an open subset, read in that subset. -/
lemma IsOrientationPreserving.codRestrict {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : ManifoldOrientation I' M'} {f : M' → M} (hf : ContMDiff I' I ∞ f)
    (ho : IsOrientationPreserving o' o f) (U : TopologicalSpace.Opens M) (hU : ∀ x, f x ∈ U) :
    IsOrientationPreserving o' (o.restrict U) fun x => (⟨f x, hU x⟩ : U) := fun x =>
  PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o)
    (o.isOrientationPreserving_restrict U _) (ho x)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (((ContMDiff.subtypeVal_comp_iff _ fun y => (⟨f y, hU y⟩ : U)).1 hf).mdifferentiableAt
      (by simp))

namespace KnotPolynomial

variable [T2Space M] {τ : Circle × ℂ → M}

/-- The closed tube of radius one about the core is the closure of the thinner tube. -/
lemma closure_range_comp_tube_subset (hτ : Continuous τ) :
    closure (range (τ ∘ tube)) ⊆ τ '' (univ ×ˢ Metric.closedBall 0 1) := by
  refine closure_minimal ?_ ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ).isClosed
  rintro _ ⟨x, rfl⟩
  exact ⟨tube x, ⟨trivial, mem_closedBall_zero_iff.2 (SolidTorus.norm_tube_snd_lt_one x).le⟩, rfl⟩

/-- The lower half of the shell lies off the closed thinner tube. -/
lemma shell_lower_mem_outside (hτ : Continuous τ) (hi : Injective τ)
    (p : Torus × openUnitInterval) :
    τ (shell (lower (F := Torus) p)) ∈ outside (τ ∘ tube) := fun h => by
  obtain ⟨x, ⟨-, hx⟩, he⟩ := closure_range_comp_tube_subset hτ h
  rw [hi he, mem_closedBall_zero_iff, SolidTorus.norm_shell_snd] at hx
  refine not_lt.2 hx ?_
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  simp only [lower, SolidTorus.shellRadius]
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
  linarith

omit [T2Space M] in
/-- The complement of the closed wide tube lies in that of the closed thin one. -/
lemma outside_le (τ : Circle × ℂ → M) : outside τ ≤ outside (τ ∘ tube) := fun _ hx h =>
  hx (closure_mono (range_comp_subset_range _ _) h)

/-- The complement of the closed wide tube in that of the closed thin one. -/
def thinInclusion (τ : Circle × ℂ → M) (x : outside τ) : outside (τ ∘ tube) :=
  ⟨x.1, outside_le τ x.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma contMDiff_thinInclusion (τ : Circle × ℂ → M) : ContMDiff I I ∞ (thinInclusion τ) :=
  (ContMDiff.subtypeVal_comp_iff _ (thinInclusion τ)).1 contMDiff_subtype_val

omit [T2Space M] in
lemma thinInclusion_injective (τ : Circle × ℂ → M) : Injective (thinInclusion τ) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : outside (τ ∘ tube) => (z : M)) h)

omit [T2Space M] in
lemma isOrientationPreserving_thinInclusion (τ : Circle × ℂ → M) :
    IsOrientationPreserving (o.restrict (outside τ)) (o.restrict (outside (τ ∘ tube)))
      (thinInclusion τ) :=
  IsOrientationPreserving.codRestrict contMDiff_subtype_val
    (o.isOrientationPreserving_restrict (outside τ)) _ _

variable {R : Type*} [CommRing R] {A : Rˣ} (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ)
  (hτi : Injective τ) (hτo : IsOrientationPreserving SolidTorus.orientation o τ)
  (G : SkeinModule o R A →ₗ[R] R)

omit [T2Space M] in
lemma isOrientationPreserving_comp_tube (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ)
    (hτo : IsOrientationPreserving SolidTorus.orientation o τ) :
    IsOrientationPreserving SolidTorus.orientation o (τ ∘ tube) := fun x =>
  PreservesOrientationAt.comp (hτo _) (isOrientationPreserving_tube x)
    (hτ.mdifferentiableAt (by simp)) (contMDiff_tube.mdifferentiableAt (by simp))

/-- The pairing of the complement of the thin tube with the colours of its core. -/
def tubePairing : SkeinModule (o.restrict (outside (τ ∘ tube))) R A →ₗ[R] ℤ → R :=
  LinearMap.pi fun n => (colourSign n : R) • G ∘ₗ
    SkeinModule.union₂ R A (hτ.comp contMDiff_tube) (hτi.comp tube_injective)
      (isOrientationPreserving_comp_tube hτ hτo) contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (outside (τ ∘ tube)))
      (disjoint_range_outside (τ ∘ tube))
      (LensSpace.shellMap R A (coreElement A (n - 1)))

/-- The form on the solid torus obtained by a skein outside the wide tube. -/
def sideForm (s : SkeinModule (o.restrict (outside τ)) R A) :
    SkeinModule SolidTorus.orientation R A →ₗ[R] R :=
  G ∘ₗ (SkeinModule.union₂ R A hτ hτi hτo contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict (outside τ)) (disjoint_range_outside τ)).flip s

/-- The collar between the tubes as a map into the complement of the thin one. -/
def collar (p : Torus × openUnitInterval) : outside (τ ∘ tube) :=
  ⟨τ (shell (lower (F := Torus) p)), shell_lower_mem_outside hτ.continuous hτi p⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma contMDiff_collar :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (collar hτ hτi) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (hτ.comp SolidTorus.contMDiff_shell_lower)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma collar_injective : Injective (collar hτ hτi) := fun _ _ h =>
  lower_injective (SolidTorus.shell_injective (hτi (congrArg Subtype.val h)))

lemma isOrientationPreserving_collar (hτo : IsOrientationPreserving SolidTorus.orientation o τ) :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation)
      (o.restrict (outside (τ ∘ tube))) (collar hτ hτi) :=
  IsOrientationPreserving.codRestrict (hτ.comp SolidTorus.contMDiff_shell_lower)
    (fun p => PreservesOrientationAt.comp (hτo _) (SolidTorus.isOrientationPreserving_shell_lower p)
      (hτ.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_shell_lower.mdifferentiableAt (by simp))) _ _

/-- A skein of the collar united with one outside the wide tube. -/
def collarUnion : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule (o.restrict (outside τ)) R A →ₗ[R]
      SkeinModule (o.restrict (outside (τ ∘ tube))) R A :=
  SkeinModule.union₂ R A (contMDiff_collar hτ hτi) (collar_injective hτ hτi)
    (isOrientationPreserving_collar hτ hτi hτo)
    (contMDiff_thinInclusion τ) (thinInclusion_injective τ)
    (isOrientationPreserving_thinInclusion τ)
    (disjoint_left.2 fun _ ⟨p, hp⟩ ⟨x, hx⟩ => disjoint_left.1 (disjoint_range_outside τ)
      (mem_range_self (shell (lower (F := Torus) p)))
      ⟨x, by rw [← hp] at hx; exact congrArg Subtype.val hx⟩)

/-- A skein of the thinner tube united with one of the collar and one outside is the union of the
first two in the wide tube united with the third. -/
theorem union₂_collarUnion (c : SkeinModule SolidTorus.orientation R A)
    (y : SkeinAlgebra Skein.Torus.orientation R A)
    (s : SkeinModule (o.restrict (outside τ)) R A) :
    SkeinModule.union₂ R A (hτ.comp contMDiff_tube) (hτi.comp tube_injective)
        (isOrientationPreserving_comp_tube hτ hτo) contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside (τ ∘ tube)))
        (disjoint_range_outside (τ ∘ tube)) c (collarUnion hτ hτi hτo y s) =
      SkeinModule.union₂ R A hτ hτi hτo contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside τ)) (disjoint_range_outside τ)
        (outerUnion R A c y) s := by
  induction c using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r C =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r' L =>
  induction s using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r'' K =>
  change SkeinModule.union₂ R A _ _ _ _ _ _ _ (r • SkeinModule.mk _ R A C)
      (SkeinModule.union₂ R A _ _ _ _ _ _ _ (r' • SkeinModule.mk _ R A L)
        (r'' • SkeinModule.mk _ R A K)) =
    SkeinModule.union₂ R A _ _ _ _ _ _ _
      (SkeinModule.union₂ R A _ _ _ _ _ _ _ (r • SkeinModule.mk _ R A C)
        (r' • SkeinModule.mk _ R A L)) (r'' • SkeinModule.mk _ R A K)
  simp only [map_smul, LinearMap.smul_apply, SkeinModule.union₂_mk]
  congr 3
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [FramedLink.support_union, FramedLink.support_map, image_union, image_image]
  have e₁ : ∀ v, tangentMap I I (Subtype.val : outside (τ ∘ tube) → M)
      (tangentMap _ I (collar hτ hτi) v) =
        tangentMap _ I τ (tangentMap _ _ (shell ∘ lower (F := Torus)) v) := fun v => by
    rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_collar hτ hτi).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (hτ.mdifferentiableAt (by simp))
        (SolidTorus.contMDiff_shell_lower.mdifferentiableAt (by simp))]
    rfl
  have e₂ : ∀ v, tangentMap _ I (τ ∘ tube) v = tangentMap _ I τ (tangentMap _ _ tube v) :=
    fun v => tangentMap_comp_at v (hτ.mdifferentiableAt (by simp))
      (contMDiff_tube.mdifferentiableAt (by simp))
  have e₃ : ∀ v, tangentMap I I (Subtype.val : outside (τ ∘ tube) → M)
      (tangentMap I I (thinInclusion τ) v) =
        tangentMap I I (Subtype.val : outside τ → M) v := fun v => by
    rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_thinInclusion τ).mdifferentiableAt (by simp))]
    rfl
  simp only [e₁, e₂, e₃, union_assoc]

/-- Skeins of the collar pair as the collar pairing of the form given by the skein outside. -/
theorem tubePairing_collarUnion (y : SkeinAlgebra Skein.Torus.orientation R A)
    (s : SkeinModule (o.restrict (outside τ)) R A) :
    tubePairing hτ hτi hτo G (collarUnion hτ hτi hτo y s) =
      collarPairing (sideForm hτ hτi hτo G s) y := by
  funext n
  rw [collarPairing_apply, SolidTorus.shellMap_mul]
  exact congrArg (colourSign n * G ·) (union₂_collarUnion hτ hτi hτo _ y s)

/-- A meridian in the collar multiplies the pairing of a skein outside the wide tube by its
eigenvalue. -/
theorem tubePairing_collarUnion_meridian (s : SkeinModule (o.restrict (outside τ)) R A) (n : ℤ) :
    tubePairing hτ hτi hτo G (collarUnion hτ hτi hτo (threaded A 0 1) s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) *
        tubePairing hτ hτi hτo G (collarUnion hτ hτi hτo 1 s) n := by
  rw [tubePairing_collarUnion, tubePairing_collarUnion, ← mul_one (threaded A 0 1)]
  exact (isPeripheralPairing_collarPairing _).apply_meridian_mul 1 n

end KnotPolynomial

end Canon

end
