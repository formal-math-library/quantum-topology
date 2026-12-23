/-
Systems of essential curves in the level `0` of a thickened surface: their classes in the module
of link diagrams, and isotopy of systems with proportional classes.
-/
import Canon.Lemmas.Skein.Fibred.ThickenedIndependent

/-!
# Systems of curves of a thickened surface with proportional classes are isotopic

Let `F'` be an oriented surface without boundary which is diffeomorphic to a surface `F`
charted over the half-plane.  The diagram map of the thickened surface `F' × ℝ` sends an element
which spans the submodule of the framed links on a system of non-contractible curves in the
level `F' × {0}` to a unit multiple of the basis vector of the multicurve formed by the curves.
Hence, over a ring which is not the zero ring, two such systems whose elements are proportional
are carried to each other by an isotopy of the surface.

## Main results

* `Skein.Fibred.exists_linearMap_basis_of_thickened`: the diagram map and the basis of
  multicurves, with the value of the map on every system of non-contractible curves.
* `Skein.Fibred.exists_isotopy_of_thickened_smul_eq`: systems with proportional classes are
  isotopic.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F' : Type*}
  [TopologicalSpace F'] [T2Space F'] [ChartedSpace H' F'] [IsManifold J ∞ F'] {F : Type*}
  [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **The diagram map on systems of essential curves.**  Let `F'` be an oriented surface without
boundary which is diffeomorphic to a surface `F` charted over the half-plane.  There are a linear
map `Φ` from the skein module of `F' × ℝ` to the module of link diagrams of `F` and a basis `b₀`
of that module, indexed by the multicurves up to isotopy, such that for every system `c` of
non-contractible curves forming a core system in the level `F' × {0}`, and every element `x`
spanning the submodule of the framed links with these cores, `Φ x` is a unit multiple of the
basis vector of a multicurve whose underlying set is the image of the curves. -/
theorem exists_linearMap_basis_of_thickened (hE : Module.finrank ℝ E' = 2)
    [BoundarylessManifold J F'] (o' : Manifold.Orientation J F') (j : F' ≃ₘ^∞⟮J, 𝓡∂ 2⟯ F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (Φ : SkeinModule (thickenedOrientation o') R A →ₗ[R]
        LoopSkein Surface.IsContractibleCurve R A (∅ : Set F))
      (b₀ : Module.Basis (Quotient (multicurveSetoid Surface.IsContractibleCurve (∅ : Set F))) R
        (LoopSkein Surface.IsContractibleCurve R A (∅ : Set F))),
      ∀ (n : ℕ) (c : Fin n → ℝ → F') (x : SkeinModule (thickenedOrientation o') R A),
        IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) (fun i s => (c i s, (0 : ℝ))) →
        coreSpan (thickenedOrientation o') R A (fun i s => (c i s, (0 : ℝ))) =
          Submodule.span R {x} →
        (∀ i, ¬ Surface.IsContractibleCurve (range (c i))) →
        ∃ (D : SurfaceDiagram (∅ : Set F)) (hD : IsMulticurveOf Surface.IsContractibleCurve D)
          (u : Rˣ), D.carrier = j '' ⋃ i, range (c i) ∧
            Φ x = (u : R) • b₀ (Quotient.mk (multicurveSetoid Surface.IsContractibleCurve ∅)
              ⟨D, hD⟩) := by
  classical
  have hE3 : Module.finrank ℝ (E' × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have hp := isSmoothlyFibred_thickened hE o' j
  obtain ⟨Φ, -, hΦ⟩ := exists_linearMap_shadow hp R A (T := Surface.IsContractibleCurve)
    fun C hC => hC.isContractibleCurve
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_quotient (F := F) (B := ∅)
    (T := Surface.IsContractibleCurve) R A (empty_subset _) isotopyInvariant_isContractibleCurve
  refine ⟨Φ, b₀, fun n c x hc hx hess => ?_⟩
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE3
  obtain ⟨L, hL⟩ : ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F' × ℝ),
      (L : Set (F' × ℝ)) = bandSet b := ⟨⟨bandSet b, _, b, hb, rfl⟩, rfl⟩
  have hspan := coreSpan_eq_span_singleton (thickenedOrientation o') hE3 R A hb hbc hL
  rw [hx] at hspan
  obtain ⟨hreg, hcross⟩ := isRegularOver_thickened_level o' j hc
  have hcore : (fun i s => b i (s, 0)) = fun i s => (c i s, (0 : ℝ)) :=
    funext fun i => funext fun s => hbc i s
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hc hreg
  have hD0 : D.crossings = ∅ := hD.crossings_eq_empty hp hc hreg hcross
  obtain ⟨k, hk⟩ := hΦ _ b L D hb hL (hcore ▸ hreg) (hcore ▸ hD)
  have hcar : D.carrier = j '' ⋃ i, range (c i) := by
    rw [hD.1]
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨c i s, ⟨i, s, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, rfl⟩
  obtain ⟨hconn, hclosed, hdisj⟩ := isConnected_range_of_isCoreSystem_level hc
  have hmc : IsMulticurveOf Surface.IsContractibleCurve D := by
    refine ⟨hD0, fun y hy hT => ?_⟩
    rw [hcar, image_iUnion] at hy hT
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (K := fun i => j '' range (c i))
      (fun i => (hconn i).image _ j.continuous.continuousOn)
      (fun i => j.toHomeomorph.isClosedMap _ (hclosed i))
      (fun i i' hne => (disjoint_image_iff j.injective).2 (hdisj hne)) hi] at hT
    exact hess i ((Surface.isContractibleCurve_image_homeomorph j.toHomeomorph _).1 hT)
  -- the class of the framed link is a unit multiple of `x`
  have hcls : Φ (SkeinModule.mk (thickenedOrientation o') R A L) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • b₀ (Quotient.mk
        (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hmc⟩) := by
    rw [hk, hb₀ D hmc]
  obtain ⟨r, hr⟩ : ∃ r : R, r • SkeinModule.mk (thickenedOrientation o') R A L = x :=
    Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_span_singleton_self x)
  obtain ⟨s, hs⟩ : ∃ s : R, s • x = SkeinModule.mk (thickenedOrientation o') R A L :=
    Submodule.mem_span_singleton.1 (hspan.symm ▸ Submodule.mem_span_singleton_self _)
  have hsr : s * r = 1 := by
    have h1 : (s * r) • Φ (SkeinModule.mk (thickenedOrientation o') R A L) =
        Φ (SkeinModule.mk (thickenedOrientation o') R A L) := by
      rw [← map_smul, mul_smul, hr, hs]
    rw [hcls, smul_smul] at h1
    have h2 := congrArg (fun v => b₀.repr v (Quotient.mk
      (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hmc⟩)) h1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h2
    exact (Units.mul_left_inj _).1 (h2.trans (one_mul _).symm)
  obtain ⟨ur, rfl⟩ : IsUnit r := IsUnit.of_mul_eq_one s (by rwa [mul_comm] at hsr)
  refine ⟨D, hmc, ur * (-(A ^ 3)) ^ k, hcar, ?_⟩
  rw [← hr, map_smul, hcls, smul_smul, Units.val_mul]

/-- **Systems of essential curves with proportional classes are isotopic.**  Let `F'` be an
oriented surface without boundary which is diffeomorphic, by `j`, to a surface `F` charted over
the half-plane, and let `c` and `c'` be two systems of non-contractible curves of `F'` forming
core systems in the level `F' × {0}` of the thickened surface, with elements `x` and `x'`
spanning the submodules of the framed links on these cores.  If `x` is a multiple of `x'` and
the ring is not the zero ring, an isotopy of `F` carries the image of the first system onto the
image of the second: there is a diffeomorphism `Ψ` of `ℝ × F` which preserves the first
coordinate, is the identity at the time `0`, and whose time-one map carries `j '' ⋃ i, c i` onto
`j '' ⋃ i, c' i`. -/
theorem exists_isotopy_of_thickened_smul_eq (hE : Module.finrank ℝ E' = 2)
    [BoundarylessManifold J F'] (o' : Manifold.Orientation J F') (j : F' ≃ₘ^∞⟮J, 𝓡∂ 2⟯ F)
    (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) {n n' : ℕ} {c : Fin n → ℝ → F'}
    {c' : Fin n' → ℝ → F'}
    (hc : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c i s, (0 : ℝ)))
    (hc' : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c' i s, (0 : ℝ)))
    {x x' : SkeinModule (thickenedOrientation o') R A}
    (hx : coreSpan (thickenedOrientation o') R A (fun i s => (c i s, (0 : ℝ))) =
      Submodule.span R {x})
    (hx' : coreSpan (thickenedOrientation o') R A (fun i s => (c' i s, (0 : ℝ))) =
      Submodule.span R {x'})
    (hess : ∀ i, ¬ Surface.IsContractibleCurve (range (c i)))
    (hess' : ∀ i, ¬ Surface.IsContractibleCurve (range (c' i))) {r : R} (hr : x = r • x') :
    ∃ Ψ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ q, (Ψ q).1 = q.1) ∧ (∀ p, Ψ (0, p) = (0, p)) ∧
        (fun p => (Ψ (1, p)).2) '' (j '' ⋃ i, range (c i)) = j '' ⋃ i, range (c' i) := by
  classical
  obtain ⟨Φ, b₀, key⟩ := exists_linearMap_basis_of_thickened hE o' j R A
  obtain ⟨D, hD, u, hcar, hval⟩ := key n c x hc hx hess
  obtain ⟨D', hD', u', hcar', hval'⟩ := key n' c' x' hc' hx' hess'
  have h1 : (u : R) • b₀ (Quotient.mk (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hD⟩) =
      (r * u') • b₀ (Quotient.mk (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D', hD'⟩) := by
    rw [← hval, hr, map_smul, hval', smul_smul]
  have hq : Quotient.mk (multicurveSetoid Surface.IsContractibleCurve (∅ : Set F)) ⟨D, hD⟩ =
      Quotient.mk (multicurveSetoid Surface.IsContractibleCurve (∅ : Set F)) ⟨D', hD'⟩ := by
    by_contra hne
    have h2 := congrArg (fun v => b₀.repr v (Quotient.mk
      (multicurveSetoid Surface.IsContractibleCurve ∅) ⟨D, hD⟩)) h1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h2
    rw [Finsupp.single_apply, if_neg (Ne.symm hne)] at h2
    exact u.ne_zero h2
  obtain ⟨Ψ, h1, h0, -, himg, -⟩ : D.IsotopicB D' := Quotient.exact hq
  exact ⟨Ψ, h1, h0, by rw [← hcar, ← hcar', himg]⟩

end Skein.Fibred
