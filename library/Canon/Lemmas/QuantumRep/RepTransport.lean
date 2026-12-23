/-
The kernel of the quantum representation read on a diffeomorphic surface.
-/
import Canon.Lemmas.QuantumRep.RepKernel
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# The kernel of the quantum representation on a diffeomorphic surface

An orientation preserving diffeomorphism of oriented manifolds, possibly over different models,
induces an isomorphism of skein modules which carries radical to radical.  Applied to `Φ × id`
for a diffeomorphism `Φ : S → T` of surfaces without boundary, this reads the condition that the
class of a diffeomorphism `f` of `S` acts as the identity on the operator space as a condition on
the skeins of `T × ℝ` and the conjugate `Φ f Φ⁻¹`.

## Main results

* `QuantumRep.map_mem_radical_iff`: diffeomorphisms carry radical to radical.
* `QuantumRep.forgetDiffeomorph`: the diffeomorphism `(S ∖ ∅) × ℝ → T × ℝ` given by `Φ`.
* `QuantumRep.rep_mk_eq_one_iff_of_diffeomorph`: the criterion on `T × ℝ`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [T2Space M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {A : ℂˣ}

omit [T2Space M] in
/-- The map induced by an orientation preserving diffeomorphism sends the radical into the
radical. -/
theorem map_mem_radical_diffeomorph (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ)
    {x : Skein.SkeinModule o ℂ A} (hx : x ∈ radical o A) :
    Skein.SkeinModule.map o o' ℂ A Φ x ∈ radical o' A := by
  refine mem_radical_iff.2 fun j L' hj hinj ho hdisj => ?_
  have hrange : range (j ∘ Φ) = range j := by
    rw [range_comp, (show Surjective Φ from Φ.surjective).range_eq, image_univ]
  have hjo : o.Preserves (Manifold.Orientation.euclidean 3) (j ∘ Φ) := fun x =>
    Manifold.Orientation.PreservesAt.comp (ho (Φ x)) (hΦ x)
      (hj.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))
  have key : (Skein.SkeinModule.unionRight o' (Manifold.Orientation.euclidean 3) ℂ A j L').comp
      (Skein.SkeinModule.map o o' ℂ A Φ) =
      Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A (j ∘ Φ) L' := by
    refine Skein.SkeinModule.hom_ext o ℂ A fun L => ?_
    have hL := Skein.FramedLink.coe_map Φ.contMDiff Φ.injective hΦ L
    rw [LinearMap.comp_apply, Skein.SkeinModule.map_mk Φ.contMDiff Φ.injective hΦ,
      Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.SkeinModule.unionRight_mk (hj.comp Φ.contMDiff) (hinj.comp Φ.injective) hjo
        (by rw [hrange]; exact hdisj),
      Skein.FramedLink.map_map hL]
  have h := mem_radical_iff.1 hx (j ∘ Φ) L' (hj.comp Φ.contMDiff) (hinj.comp Φ.injective) hjo
    (by rw [hrange]; exact hdisj)
  rw [← key] at h
  exact h

/-- An orientation preserving diffeomorphism carries the radical onto the radical. -/
theorem map_mem_radical_iff (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ)
    {x : Skein.SkeinModule o ℂ A} :
    Skein.SkeinModule.map o o' ℂ A Φ x ∈ radical o' A ↔ x ∈ radical o A := by
  refine ⟨fun h => ?_, map_mem_radical_diffeomorph Φ hΦ⟩
  have h' := map_mem_radical_diffeomorph Φ.symm hΦ.diffeomorph_symm h
  rwa [← LinearMap.comp_apply, Skein.SkeinModule.map_comp_map_of_leftInverse Φ.symm.contMDiff
    Φ.symm.injective hΦ.diffeomorph_symm Φ.contMDiff Φ.injective hΦ Φ.symm_apply_apply] at h'

end Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {T : Type*} [TopologicalSpace T] [ChartedSpace H' T]

/-- A diffeomorphism `Φ : S → T` gives a diffeomorphism of the thickened unmarked surface
`(S ∖ ∅) × ℝ` onto `T × ℝ`. -/
def forgetDiffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ T) :
    (punctured (∅ : Set S) × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), I'.prod 𝓘(ℝ, ℝ)⟯ (T × ℝ) :=
  Diffeomorph.prodCongr
    { toFun := fun x => Φ x.1
      invFun := fun y => ⟨Φ.symm y, by simp [mem_punctured]⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y => Φ.apply_symm_apply y
      contMDiff_toFun := Φ.contMDiff.comp contMDiff_subtype_val
      contMDiff_invFun := by
        rw [← ContMDiff.subtypeVal_comp_iff]
        exact Φ.symm.contMDiff }
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)

/-- The diffeomorphism onto `T × ℝ` on points. -/
theorem forgetDiffeomorph_apply (Φ : S ≃ₘ^∞⟮I, I'⟯ T)
    (p : punctured (∅ : Set S) × ℝ) : forgetDiffeomorph Φ p = (Φ p.1, p.2) :=
  rfl

variable [IsManifold I ∞ S] [IsManifold I' ∞ T] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [T2Space S] [T2Space T]
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' T}

omit [T2Space S] [T2Space T] in
/-- The diffeomorphism onto `T × ℝ` preserves the product orientations. -/
theorem preserves_forgetDiffeomorph (Φ : S ≃ₘ^∞⟮I, I'⟯ T) (hΦ : o.Preserves o' Φ) :
    (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))).Preserves
      (Skein.thickenedOrientation o') (forgetDiffeomorph Φ) :=
  Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.PreservesAt.comp (g := Φ)
      (f := (Subtype.val : punctured (∅ : Set S) → S)) (hΦ x.1)
      (o.restrictOpens_preserves (punctured (∅ : Set S)) x)
      (Φ.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
    (Manifold.Orientation.Preserves.id Manifold3.realLine)
    ((Φ.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp) : MDifferentiable I I'
      (fun x : punctured (∅ : Set S) => Φ x.1)) mdifferentiable_id

omit [T2Space T] in
/-- An orientation preserving smooth map of a surface gives one of its thickening. -/
theorem preserves_prodMap_id {f : T → T} (hf : ContMDiff I' I' ∞ f) (ho : o'.Preserves o' f) :
    (Skein.thickenedOrientation o').Preserves (Skein.thickenedOrientation o') (Prod.map f id) :=
  Manifold.Orientation.Preserves.prodMap ho (Manifold.Orientation.Preserves.id Manifold3.realLine)
    (hf.mdifferentiable (by simp)) mdifferentiable_id

/-- The class of `f` acts as the identity on the operator space exactly when, on `T × ℝ`, the
conjugate `Φ f Φ⁻¹`, times the identity of the line, moves every skein by a skein of the
radical. -/
theorem rep_mk_eq_one_iff_of_diffeomorph [BoundarylessManifold I S] [BoundarylessManifold I' T]
    (Φ : S ≃ₘ^∞⟮I, I'⟯ T) (hΦ : o.Preserves o' Φ) (A : ℂˣ)
    {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
    (f : Surface.diffeoGroup o (∅ : Set S)) (g : T ≃ₜ T)
    (hg : g ∈ Surface.diffeoGroup o' (∅ : Set T)) (hfg : ∀ x, g (Φ x) = Φ ((f : S ≃ₜ S) x)) :
    rep o ∅ A c d (QuotientGroup.mk f) = 1 ↔
      ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation o') (Skein.thickenedOrientation o')
          ℂ A (Prod.map g id) x - x ∈ radical (Skein.thickenedOrientation o') A := by
  have : IsEmpty (I.boundary S) :=
    isEmpty_coe_sort.2 (ModelWithCorners.Boundaryless.boundary_eq_empty)
  have hgs : ContMDiff I' I' ∞ g := Surface.contMDiff_of_mem_diffeoGroup hg
  have hgo : o'.Preserves o' g := hg.1.1.2.2
  set Ψ := forgetDiffeomorph Φ
  have hΨ := preserves_forgetDiffeomorph Φ hΦ
  set oS := Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))
  set oT := Skein.thickenedOrientation o'
  set F := thickenedHomeo (f : S ≃ₜ S) f.2.2
  have hF := contMDiff_thickenedHomeo (f : S ≃ₜ S) f.2.2 f.2.1.1.1
  have hFo : oS.Preserves oS F :=
    preserves_thickenedHomeo o (f : S ≃ₜ S) f.2.2 f.2.1.1.1 f.2.1.1.2.2
  have hG : ContMDiff (I'.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map g (id : ℝ → ℝ)) :=
    hgs.prodMap contMDiff_id
  have hcomm : (Skein.SkeinModule.map oS oT ℂ A Ψ).comp (Skein.SkeinModule.map oS oS ℂ A F) =
      (Skein.SkeinModule.map oT oT ℂ A (Prod.map g id)).comp
        (Skein.SkeinModule.map oS oT ℂ A Ψ) := by
    rw [← Skein.SkeinModule.map_comp Ψ.contMDiff Ψ.injective hΨ hF F.injective hFo,
      ← Skein.SkeinModule.map_comp hG (g.injective.prodMap injective_id)
        (preserves_prodMap_id hgs hgo) Ψ.contMDiff Ψ.injective hΨ]
    refine congrArg (Skein.SkeinModule.map oS oT ℂ A) (funext fun p => ?_)
    exact Prod.ext (hfg p.1).symm rfl
  have heq : ∀ x, Skein.SkeinModule.map oT oT ℂ A (Prod.map g id)
        (Skein.SkeinModule.map oS oT ℂ A Ψ x) - Skein.SkeinModule.map oS oT ℂ A Ψ x =
      Skein.SkeinModule.map oS oT ℂ A Ψ (Skein.SkeinModule.map oS oS ℂ A F x - x) := fun x => by
    rw [map_sub, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply]
  rw [rep_mk_eq_one_iff f]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := (Skein.SkeinModule.mapEquiv (R := ℂ) (A := A) Ψ hΨ).surjective y
    change Skein.SkeinModule.map oT oT ℂ A (Prod.map g id)
      (Skein.SkeinModule.map oS oT ℂ A Ψ x) - Skein.SkeinModule.map oS oT ℂ A Ψ x ∈ _
    rw [heq]
    exact map_mem_radical_diffeomorph Ψ hΨ (h x)
  · intro h x
    have hx := h (Skein.SkeinModule.map oS oT ℂ A Ψ x)
    rw [heq] at hx
    exact (map_mem_radical_iff Ψ hΨ).1 hx

end QuantumRep
