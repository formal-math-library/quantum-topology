/-
Diffeomorphisms of a marked surface act on the thickened punctured surface.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The thickened punctured surface and its diffeomorphisms

Let `S` be a manifold with a set `P` of marked points.  The punctured manifold is the open
subset of the points outside the closure of `P`, and the thickened punctured manifold is its
product with the real line.  A homeomorphism `f` of `S` that maps `P` onto itself restricts to
the punctured manifold, and `f × id` acts on its thickening.  This file shows that these
restrictions are smooth and preserve orientation when `f` does, that they are compatible with
composition, and that a smooth family of such `f` gives a smooth family of restrictions.

## Main definitions

* `QuantumRep.punctured P`: the open subset of the points outside the closure of `P`.
* `QuantumRep.puncturedHomeo f hf`: the restriction of `f` to the punctured manifold.
* `QuantumRep.thickenedHomeo f hf`: the homeomorphism `f × id` of the thickened punctured
  manifold.
-/

open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The manifold `S` without its marked points: the open subset of the points of `S` outside
the closure of `P`. -/
def punctured (P : Set S) : TopologicalSpace.Opens S :=
  ⟨(closure P)ᶜ, isClosed_closure.isOpen_compl⟩

/-- A point lies in the punctured manifold exactly when it is not in the closure of the marked
points. -/
theorem mem_punctured {P : Set S} {x : S} : x ∈ punctured P ↔ x ∉ closure P :=
  Iff.rfl

/-- A homeomorphism that maps `P` onto itself maps the closure of `P` onto itself. -/
theorem image_closure_of_image_eq {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) :
    f '' closure P = closure P := by
  rw [f.image_closure, hf]

/-- A homeomorphism that maps `P` onto itself maps the punctured manifold to itself. -/
theorem mem_punctured_iff_apply_mem {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) (x : S) :
    x ∈ punctured P ↔ f x ∈ punctured P := by
  rw [mem_punctured, mem_punctured, not_iff_not]
  constructor
  · intro hx
    rw [← image_closure_of_image_eq f hf]
    exact Set.mem_image_of_mem f hx
  · intro hx
    rw [← image_closure_of_image_eq f hf] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← f.injective hyx]

/-- The restriction to the punctured manifold of a homeomorphism that maps the set of marked
points onto itself. -/
def puncturedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) : punctured P ≃ₜ punctured P :=
  f.subtype (mem_punctured_iff_apply_mem f hf)

/-- The restriction of `f` to the punctured manifold is `f` on underlying points. -/
@[simp]
theorem coe_puncturedHomeo_apply {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) (x : punctured P) :
    ((puncturedHomeo f hf x : punctured P) : S) = f x :=
  rfl

/-- The inverse of the restriction is the restriction of the inverse, on underlying points. -/
@[simp]
theorem coe_puncturedHomeo_symm_apply {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (x : punctured P) : (((puncturedHomeo f hf).symm x : punctured P) : S) = f.symm x :=
  rfl

/-- The homeomorphism `f × id` of the thickened punctured manifold, for a homeomorphism `f` that
maps the set of marked points onto itself. -/
def thickenedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) :
    (punctured P × ℝ) ≃ₜ (punctured P × ℝ) :=
  (puncturedHomeo f hf).prodCongr (Homeomorph.refl ℝ)

/-- The homeomorphism `f × id` of the thickened punctured manifold, on underlying points. -/
@[simp]
theorem thickenedHomeo_apply {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P) (q : punctured P × ℝ) :
    thickenedHomeo f hf q = (puncturedHomeo f hf q.1, q.2) :=
  rfl

/-- The inverse of `f × id` is `f⁻¹ × id`. -/
@[simp]
theorem thickenedHomeo_symm_apply {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (q : punctured P × ℝ) :
    (thickenedHomeo f hf).symm q = ((puncturedHomeo f hf).symm q.1, q.2) :=
  rfl

/-- The image under `f × id` of a subset of the thickened punctured manifold, read in `S × ℝ`,
is the image under `f × id` of the subset read in `S × ℝ`. -/
theorem image_thickenedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (X : Set (punctured P × ℝ)) :
    Prod.map Subtype.val id '' (thickenedHomeo f hf '' X) =
      Prod.map f id '' (Prod.map Subtype.val id '' X) := by
  rw [Set.image_image, Set.image_image]
  rfl

/-- Restriction to the punctured manifold is compatible with composition. -/
theorem puncturedHomeo_mul {P : Set S} (f g : S ≃ₜ S) (hf : f '' P = P) (hg : g '' P = P)
    (hfg : (f * g) '' P = P) :
    puncturedHomeo (f * g) hfg = (puncturedHomeo g hg).trans (puncturedHomeo f hf) :=
  rfl

/-- Thickening is compatible with composition. -/
theorem thickenedHomeo_mul {P : Set S} (f g : S ≃ₜ S) (hf : f '' P = P) (hg : g '' P = P)
    (hfg : (f * g) '' P = P) :
    thickenedHomeo (f * g) hfg = (thickenedHomeo g hg).trans (thickenedHomeo f hf) :=
  rfl

/-- The thickening of the identity is the identity. -/
theorem thickenedHomeo_one {P : Set S} (h1 : (1 : S ≃ₜ S) '' P = P) :
    thickenedHomeo (1 : S ≃ₜ S) h1 = Homeomorph.refl (punctured P × ℝ) :=
  rfl

/-- The restriction of a smooth homeomorphism to the punctured manifold is smooth. -/
theorem contMDiff_puncturedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (hs : ContMDiff I I ∞ f) : ContMDiff I I ∞ (puncturedHomeo f hf) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact hs.comp contMDiff_subtype_val

/-- The map `f × id` of the thickened punctured manifold is smooth when `f` is. -/
theorem contMDiff_thickenedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (hs : ContMDiff I I ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (thickenedHomeo f hf) :=
  (contMDiff_puncturedHomeo f hf hs).prodMap contMDiff_id

/-- The inverse of `f × id` is smooth when the inverse of `f` is. -/
theorem contMDiff_thickenedHomeo_symm {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (hs : ContMDiff I I ∞ f.symm) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (thickenedHomeo f hf).symm := by
  have h : ContMDiff I I ∞ (puncturedHomeo f hf).symm := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hs.comp contMDiff_subtype_val
  exact h.prodMap contMDiff_id

/-- A smooth family of homeomorphisms of `S` that map `P` onto itself gives a smooth family of
homeomorphisms of the thickened punctured manifold. -/
theorem contMDiff_thickenedHomeo_family {P : Set S} (F : ℝ → S ≃ₜ S) (hF : ∀ t, F t '' P = P)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × (punctured P × ℝ) => thickenedHomeo (F p.1) (hF p.1) p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) I ∞
      (fun p : ℝ × (punctured P × ℝ) => puncturedHomeo (F p.1) (hF p.1) p.2.1) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hs.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp
      (contMDiff_fst.comp contMDiff_snd)))
  exact h1.prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The differential of the restriction of a smooth map to the punctured manifold is the
differential of the map. -/
theorem mfderiv_puncturedHomeo {P : Set S} (f : S ≃ₜ S) (hf : f '' P = P)
    (hs : ContMDiff I I ∞ f) (x : punctured P) :
    mfderiv I I (puncturedHomeo f hf) x = mfderiv I I f (x : S) := by
  have hg : MDifferentiableAt I I (puncturedHomeo f hf) x :=
    (contMDiff_puncturedHomeo f hf hs).mdifferentiableAt (by simp)
  have hv : ∀ y : punctured P, MDifferentiableAt I I (Subtype.val : punctured P → S) y :=
    fun y => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hfd : MDifferentiableAt I I f (x : S) := hs.mdifferentiableAt (by simp)
  have h1 : mfderiv I I ((Subtype.val : punctured P → S) ∘ puncturedHomeo f hf) x =
      mfderiv I I (puncturedHomeo f hf) x := by
    rw [mfderiv_comp x (hv _) hg, Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have h2 : mfderiv I I (f ∘ (Subtype.val : punctured P → S)) x = mfderiv I I f (x : S) := by
    rw [mfderiv_comp x hfd (hv x), Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  rw [← h1, ← h2]
  rfl

section Smooth

variable [IsManifold I ∞ S]

/-- The restriction of an orientation-preserving smooth homeomorphism to the punctured manifold
preserves the restricted orientation. -/
theorem preserves_puncturedHomeo {P : Set S} (o : Manifold.Orientation I S) (f : S ≃ₜ S)
    (hf : f '' P = P) (hs : ContMDiff I I ∞ f) (ho : o.Preserves o f) :
    (o.restrictOpens (punctured P)).Preserves (o.restrictOpens (punctured P))
      (puncturedHomeo f hf) := by
  rw [Manifold.Orientation.preserves_iff] at ho ⊢
  intro x
  obtain ⟨A, hA, hAo⟩ := ho (x : S)
  refine ⟨A, fun v => ?_, hAo⟩
  rw [mfderiv_puncturedHomeo f hf hs]
  exact hA v

/-- The map `f × id` of the thickened punctured manifold preserves the product orientation when
`f` preserves the orientation of the manifold. -/
theorem preserves_thickenedHomeo [FiniteDimensional ℝ E] {P : Set S}
    (o : Manifold.Orientation I S) (f : S ≃ₜ S) (hf : f '' P = P) (hs : ContMDiff I I ∞ f)
    (ho : o.Preserves o f) :
    ((o.restrictOpens (punctured P)).prod Manifold3.realLine).Preserves
      ((o.restrictOpens (punctured P)).prod Manifold3.realLine) (thickenedHomeo f hf) :=
  Manifold.Orientation.Preserves.prodMap (preserves_puncturedHomeo o f hf hs ho)
    (Manifold.Orientation.Preserves.id Manifold3.realLine)
    ((contMDiff_puncturedHomeo f hf hs).mdifferentiable (by simp)) mdifferentiable_id

end Smooth

end QuantumRep
