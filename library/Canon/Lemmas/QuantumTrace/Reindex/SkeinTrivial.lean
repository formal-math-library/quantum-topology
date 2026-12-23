/-
Diffeomorphisms which keep every closed curve in its free homotopy class act as the identity on
the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurveClass
import Canon.Lemmas.Surface.NormalCurveCores
import Canon.Topology.Isotopy

/-!
# Diffeomorphisms acting trivially on the skein algebra

Let `φ` be an orientation-preserving diffeomorphism of an oriented surface which carries every
smooth closed curve to a freely homotopic curve; a diffeomorphism isotopic to the identity
through homeomorphisms is one.  Then `φ` acts as the identity on the Kauffman bracket skein
algebra of the thickened surface.  Indeed the classes of the smooth multicurves are a basis of
this algebra (`Skein.exists_basis_curveClass_smoothMulticurveClass`); the image of a multicurve
is swept out by curves freely homotopic to those of the multicurve, hence is smoothly isotopic
to it (`Surface.IsCurveSystem.smoothIsotopic_of_homotopic`), and isotopic multicurves have the
same class.

On a surface without boundary every stated tangle is a framed link, so the image of a stated
tangle under the thickened diffeomorphism has the same class in the skein algebra of stated
tangles.

## Main statements

* `Surface.LoopHomotopic.comp_of_homotopic`, `Surface.LoopHomotopic.comp_of_isotopicB`:
  homotopic maps carry a closed curve to freely homotopic curves.
* `Surface.IsCurveSystem.comp_diffeomorph`: the image of a curve system under a
  diffeomorphism is a curve system.
* `Skein.SkeinModule.map_prodMap_id_eq_id_of_loopHomotopic`: the induced map of the skein
  algebra is the identity.
* `Skein.CoarseStatedSkein.mk_eq_mk_of_image_of_loopHomotopic`,
  `Skein.CoarseStatedSkein.mk_eq_mk_of_image_of_isotopicB`: on a surface without boundary, a
  stated tangle and its image have the same class.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

/-- Homotopic continuous maps carry a continuous closed curve of period `1` to freely homotopic
closed curves. -/
theorem LoopHomotopic.comp_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) {γ : ℝ → X} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) : LoopHomotopic (f ∘ γ) (g ∘ γ) := by
  obtain ⟨G⟩ := h
  refine ⟨fun p => G (projIcc 0 1 zero_le_one p.1, γ p.2), by fun_prop, fun t => ?_,
    fun t => ?_, fun u t => ?_⟩
  · show G (projIcc 0 1 zero_le_one 0, γ t) = f (γ t)
    rw [projIcc_left]
    exact G.apply_zero (γ t)
  · show G (projIcc 0 1 zero_le_one 1, γ t) = g (γ t)
    rw [projIcc_right]
    exact G.apply_one (γ t)
  · show G (_, γ (t + 1)) = G (_, γ t)
    rw [hp t]

/-- A homeomorphism which is isotopic to the identity carries every continuous closed curve of
period `1` to a freely homotopic curve. -/
theorem LoopHomotopic.comp_of_isotopicB {X : Type*} [TopologicalSpace X] {φ : X ≃ₜ X}
    (h : (Homeomorph.refl X).IsotopicB φ) {γ : ℝ → X} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) : LoopHomotopic γ (φ ∘ γ) := by
  obtain ⟨G⟩ := h
  exact LoopHomotopic.comp_of_homotopic ⟨G.toHomotopy⟩ hγ hp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']

/-- The image of a curve system under a diffeomorphism of surfaces is a curve system. -/
theorem IsCurveSystem.comp_diffeomorph {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') : IsCurveSystem fun i => φ ∘ γ i where
  contMDiff i := φ.contMDiff.comp (hγ.contMDiff i)
  periodic i t := congrArg φ (hγ.periodic i t)
  mfderiv_ne_zero i t h0 := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (φ ∘ γ i) t =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (γ i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t) :=
      mfderiv_comp t (φ.contMDiff.mdifferentiable (by simp) _)
        ((hγ.contMDiff i).mdifferentiable (by simp) t)
    rw [h1] at h0
    refine hγ.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => ?_)
    have h2 := congrArg (fun f => f v) h0
    exact (φ.mfderivToContinuousLinearEquiv (by simp) (γ i t)).injective
      (h2.trans (map_zero _).symm)
  eq_imp i j t t' h := hγ.eq_imp i j t t' (φ.injective h)
  isInteriorPoint i t := by
    have h1 : γ i t ∈ (𝓡∂ 2).interior S := hγ.isInteriorPoint i t
    rw [← φ.preimage_interior (by simp)] at h1
    exact h1

end Surface

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A diffeomorphism which keeps closed curves in their free homotopy classes acts trivially
on the skein algebra.**  Let `φ` be an orientation-preserving diffeomorphism of an oriented
surface which carries every smooth closed curve of period `1` to a freely homotopic curve.
Then the homomorphism of the Kauffman bracket skein algebra induced by `φ` is the identity,
over every commutative ring and for every unit `A`. -/
theorem SkeinModule.map_prodMap_id_eq_id_of_loopHomotopic (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : ∀ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → Function.Periodic γ 1 →
      LoopHomotopic γ (φ ∘ γ)) :
    SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) R A (Prod.map φ id) =
      LinearMap.id := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  refine b.ext fun c => ?_
  obtain ⟨C, hCc⟩ := c.exists_mem
  obtain ⟨n, γ, hγ, rfl⟩ :=
    (SmoothMulticurveClass.isSmoothMulticurve_of_mem hCc).exists_isCurveSystem
  have hC := SmoothMulticurveClass.isSmoothMulticurve_of_mem hCc
  have hγ' : IsCurveSystem fun i => φ ∘ γ i := hγ.comp_diffeomorph φ
  obtain ⟨-, hiso⟩ := hγ.smoothIsotopic_of_homotopic o hγ' hC
    fun i => hφ (γ i) (hγ.contMDiff i) (hγ.periodic i)
  obtain ⟨L, -, hL, -, -⟩ := hγ.exists_framedLink_hasCores
  obtain ⟨L', -, hL', -, -⟩ := hγ'.exists_framedLink_hasCores
  have hset : (L' : Set (S × ℝ)) = Prod.map φ id '' (L : Set (S × ℝ)) := by
    rw [hL', hL]
    ext ⟨x, t⟩
    simp only [mem_prod, mem_iUnion, mem_range, Function.comp_apply, mem_image, Prod.map_apply,
      id_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨i, s, rfl⟩, ht⟩
      exact ⟨γ i s, t, ⟨⟨i, s, rfl⟩, ht⟩, rfl, rfl⟩
    · rintro ⟨y, t', ⟨⟨i, s, rfl⟩, ht⟩, rfl, rfl⟩
      exact ⟨⟨i, s, rfl⟩, ht⟩
  rw [hb c _ hCc, LinearMap.id_apply, curveClass_eq_mk_of_coe_eq o R A hL,
    SkeinModule.map_prodMap_id_mk_of_coe_eq φ.contMDiff φ.injective ho hset,
    ← curveClass_eq_mk_of_coe_eq o R A hL', ← curveClass_eq_mk_of_coe_eq o R A hL]
  exact (curveClass_eq_of_smoothIsotopic o R A (fun i => hγ.isSmoothSimpleClosedCurve i)
    hγ.pairwise_disjoint_range hiso).symm

/-- **On a surface without boundary, a stated tangle and its image under a diffeomorphism
which keeps closed curves in their free homotopy classes have the same class.**  Let `φ` be an
orientation-preserving diffeomorphism of an oriented surface without boundary which carries
every smooth closed curve of period `1` to a freely homotopic curve, and let `K`, `K'` be
stated tangles such that the points of `K'` are the images of the points of `K` under
`(x, t) ↦ (φ x, t)`.  Then `K` and `K'` have the same class in the skein algebra of stated
tangles. -/
theorem CoarseStatedSkein.mk_eq_mk_of_image_of_loopHomotopic [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : ∀ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → Function.Periodic γ 1 →
      LoopHomotopic γ (φ ∘ γ))
    {K K' : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K'.1.1 = Prod.map φ id '' K.1.1) :
    CoarseStatedSkein.mk o R A K' = CoarseStatedSkein.mk o R A K := by
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R A
  obtain ⟨L, rfl⟩ := StatedTangle.exists_ofLink_eq ℤˣ K
  have hL : ((L.map (Prod.map φ id) : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
      Set (S × ℝ)) = Prod.map φ id '' (L : Set (S × ℝ)) :=
    FramedLink.coe_map_prodMap_id φ.contMDiff φ.injective ho L
  rw [← hB (L.map (Prod.map φ id)) K' (hK.trans hL.symm), ← hB L _ rfl,
    ← SkeinModule.map_prodMap_id_mk φ.contMDiff φ.injective ho,
    SkeinModule.map_prodMap_id_eq_id_of_loopHomotopic o R A φ ho hφ, LinearMap.id_apply]

/-- **On a surface without boundary, a stated tangle and its image under a diffeomorphism
isotopic to the identity have the same class.**  Let `φ` be an orientation-preserving
diffeomorphism of an oriented surface without boundary which is isotopic to the identity
through homeomorphisms, and let `K`, `K'` be stated tangles such that the points of `K'` are
the images of the points of `K` under `(x, t) ↦ (φ x, t)`.  Then `K` and `K'` have the same
class in the skein algebra of stated tangles. -/
theorem CoarseStatedSkein.mk_eq_mk_of_image_of_isotopicB [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o.Preserves o φ)
    (hφ : (Homeomorph.refl S).IsotopicB φ.toHomeomorph)
    {K K' : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K'.1.1 = Prod.map φ id '' K.1.1) :
    CoarseStatedSkein.mk o R A K' = CoarseStatedSkein.mk o R A K :=
  CoarseStatedSkein.mk_eq_mk_of_image_of_loopHomotopic o R A φ ho
    (fun _ hγ hp => LoopHomotopic.comp_of_isotopicB hφ hγ.continuous hp) hK

end Skein
