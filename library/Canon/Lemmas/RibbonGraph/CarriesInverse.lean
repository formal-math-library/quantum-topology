/-
Maps that carry a ribbon graph onto another one: inverses and composites.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.RibbonGraph.Carries
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Maps that carry a ribbon graph onto another one: inverses and composites

* `RibbonGraphB.InManifold.Drawing.isOpen_image_chart`: in a manifold without boundary, modelled
  on a complete space, the embedding of a drawing has an open image;
* `RibbonGraphB.InManifold.Carries.symm`: the inverse of a diffeomorphism that carries a ribbon
  graph onto another one carries the second onto the first;
* `RibbonGraphB.InManifold.Carries.trans`: smooth maps that carry ribbon graphs compose.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace InManifold

section Open

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, F) M}

omit [CompleteSpace F] in
/-- The embedding of a drawing is smooth at every point of its domain. -/
theorem Drawing.contMDiffAt_chart (P : Drawing C o) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) ∞ P.chart p :=
  (P.contMDiffOn_chart p hp).contMDiffAt (P.isOpen_nhd.mem_nhds hp)

omit [CompleteSpace F] in
/-- The differential of the embedding of a drawing is bijective at every point of its domain. -/
theorem Drawing.bijective_mfderiv_chart (P : Drawing C o) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) P.chart p) := by
  obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp
  have h : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) P.chart p) = ⇑A := funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- In a manifold without boundary, the image of the domain of the embedding of a drawing is
open. -/
theorem Drawing.isOpen_image_chart (P : Drawing C o) : IsOpen (P.chart '' P.nhd) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((P.contMDiffAt_chart hp).of_le (by simp))
    (P.bijective_mfderiv_chart hp)]
  exact Filter.image_mem_map (P.isOpen_nhd.mem_nhds hp)

end Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M''] [IsManifold I'' ∞ M''] {o'' : Manifold.Orientation I'' M''}

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The differential of the inverse of a diffeomorphism undoes the differential of the
diffeomorphism. -/
theorem mfderiv_symm_mfderiv (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) (v : TangentSpace I x) :
    (mfderiv I' I f.symm (f x) (mfderiv I I' f x v) : E) = v := by
  have h1 : MDifferentiableAt I I' f x := f.mdifferentiable (by simp) x
  have h2 : MDifferentiableAt I' I f.symm (f x) := f.symm.mdifferentiable (by simp) (f x)
  have h3 := mfderiv_comp x h2 h1
  have h4 : (f.symm ∘ f) = id := funext f.symm_apply_apply
  rw [h4, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 v).symm

/-- **Inverse.**  If a diffeomorphism carries a ribbon graph onto another one, its inverse
carries the second onto the first. -/
theorem Carries.symm {f : M ≃ₘ^∞⟮I, I'⟯ M'} {T : InManifold C o} {T' : InManifold C o'}
    (hC : T.Carries f T') : T'.Carries f.symm T := by
  obtain ⟨hs, hc⟩ := carries_iff.1 hC
  refine carries_iff.2 ⟨?_, ?_⟩
  · rw [hs, image_image]
    ext z
    have key : ∀ z : Σ x : M, TangentSpace I x × TangentSpace I x × C,
        (⟨f.symm (f z.1), mfderiv I' I f.symm (f z.1) (mfderiv I I' f z.1 z.2.1),
          mfderiv I' I f.symm (f z.1) (mfderiv I I' f z.1 z.2.2.1), z.2.2.2⟩ :
            Σ x : M, TangentSpace I x × TangentSpace I x × C) = z := by
      rintro ⟨x, v, n, c⟩
      exact sigma_tangent_ext (f.symm_apply_apply x)
        (Prod.ext (mfderiv_symm_mfderiv f x v) (Prod.ext (mfderiv_symm_mfderiv f x n) rfl))
    constructor
    · intro hz
      exact ⟨z, hz, key z⟩
    · rintro ⟨z', hz', rfl⟩
      exact (congrArg (fun y => y ∈ T.strands) (key z')).mpr hz'
  · rw [hc, image_image]
    ext w
    have key : ∀ w : (unitSquare → M) × Arrow C, ((f.symm ∘ (f ∘ w.1), w.2) :
        (unitSquare → M) × Arrow C) = w := fun w =>
      Prod.ext (funext fun q => f.symm_apply_apply (w.1 q)) rfl
    constructor
    · intro hw
      exact ⟨w, hw, key w⟩
    · rintro ⟨w', hw', rfl⟩
      exact (congrArg (fun y => y ∈ T.coupons) (key w')).mpr hw'

/-- **Composite.**  If a smooth map carries a ribbon graph onto a second one, and another smooth
map carries the second onto a third one, the composite carries the first onto the third. -/
theorem Carries.trans {f : M → M'} {g : M' → M''} (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) {T : InManifold C o} {T' : InManifold C o'}
    {T'' : InManifold C o''} (h₁ : T.Carries f T') (h₂ : T'.Carries g T'') :
    T.Carries (g ∘ f) T'' := by
  obtain ⟨hs₁, hc₁⟩ := carries_iff.1 h₁
  obtain ⟨hs₂, hc₂⟩ := carries_iff.1 h₂
  refine carries_iff.2 ⟨?_, ?_⟩
  · rw [hs₂, hs₁, image_image]
    refine image_congr fun z _ => ?_
    have h1 : MDifferentiableAt I I' f z.1 := (hf z.1).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I' I'' g (f z.1) := (hg (f z.1)).mdifferentiableAt (by simp)
    rw [mfderiv_comp z.1 h2 h1]
    rfl
  · rw [hc₂, hc₁, image_image]
    rfl

end InManifold

end RibbonGraphB
