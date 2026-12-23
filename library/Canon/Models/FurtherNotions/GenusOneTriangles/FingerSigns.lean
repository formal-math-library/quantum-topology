/-
The triangles next to the fingers of the standard diagram, counted with their signs.
-/
import Canon.Models.StatementNotions.SignedTriangleMap.LowerFinger

/-!
# The signs of the triangles next to the fingers

On the standard diagram of genus one of the three-sphere the longitude, or the meridian, moves to
its finger.  For the complex structure the three circles have one holomorphic triangle with the top
generator in its corner.  It is not constant, has a sign, and is counted with this sign at
multiplicity zero.

## Main results

* `FloerTheory.ContactIndependence.exists_sign_upperFinger`: the finger of the longitude, with the top
  generator in the middle corner.
* `FloerTheory.ContactIndependence.exists_sign_lowerFinger`: the finger of the meridian, with the top
  generator in the first corner.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer FloerAnalysis StatementNotions
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle
open FloerTheory.CliffordMoves
open FarFloer.ContactIndependence
open StabilisationExample (baseSphere)

noncomputable section

namespace FloerTheory.ContactIndependence

section Unique

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {z : S}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- When three corners have one holomorphic triangle in all classes together, and it is counted
modulo two at multiplicity zero, it is counted with its sign there and nothing is elsewhere. -/
theorem exists_levelCount_eq_triangleSign {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} (h1 : triangleLevelCount a b c z K x.1 y.1 v.1 0 = 1)
    (huniq : ∀ (ψ ψ' : TriangleClass (torus a) (torus b) (torus c)
      (x : SymmetricProductSpace S d) y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        ∀ u' ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ', u = u') :
    ∃ (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
      ∃ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        ∀ n, τ.levelCount z K x y v n = if n = 0 then τ.triangleSign K ψ u else 0 := by
  obtain ⟨u, ψ, hμ, hm, hu⟩ : {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ}.Nonempty := by
    by_contra h
    unfold triangleLevelCount at h1
    rw [not_nonempty_iff_eq_empty.1 h, ncard_empty] at h1
    exact zero_ne_one h1
  have hψ : ∀ ψ', ψ' ≠ ψ → triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ' = ∅ := fun ψ' hne =>
    eq_empty_of_forall_notMem fun u' hu' => hne (by
      obtain rfl := huniq _ _ _ hu' _ hu
      exact hu'.2.1.symm.trans hu.2.1)
  have hmod : triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ = {u} :=
    eq_singleton_iff_unique_mem.2 ⟨hu, fun u' hu' => huniq _ _ _ hu' _ hu⟩
  refine ⟨ψ, u, hu, fun n => ?_⟩
  unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
  rw [finsum_eq_single _ ψ fun ψ' hne => by rw [hψ ψ' hne, finsum_mem_empty, ite_self], hmod,
    finsum_mem_singleton]
  rcases eq_or_ne n 0 with rfl | hn
  · exact (if_pos ⟨hμ, hm⟩).trans (if_pos rfl).symm
  · exact (if_neg fun h => hn ((h.2 0).1 ((hm 0).2 rfl)).symm).trans (if_neg hn).symm

end Unique

/-- **The triangle at the finger of the longitude**, with the top generator in its middle corner. -/
theorem exists_sign_upperFinger :
    ∃ (σ : TripleData upperBase) (o : upperBase.Orientations)
      (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ upperBase.lower)) (torus (range ∘ σ.third)))
      (τ : TriangleOrientation o oβ oγ (complexStructurePath upperBase.SymProduct)
        (complexStructurePath upperBase.SymProduct) (complexStructurePath upperBase.SymProduct)
        (triangleFamilies (range ∘ upperBase.lower) (range ∘ upperBase.upper) (range ∘ σ.third)
          σ.marked σ.nearDiagonal σ.metric (complexStructurePath upperBase.SymProduct)
          (complexStructurePath upperBase.SymProduct)
          (complexStructurePath upperBase.SymProduct)) ∅)
      (x : upperBase.Generator)
      (q : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third)))
      (v : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third))) (c : ℤˣ),
      σ.third = finger ∧
      IsIntegralTopGenerator _ _ upperBase.basepoint σ.marked oβ
        (complexStructurePath upperBase.SymProduct) (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) ∧
      (∃ (ψ : TriangleClass (torus (range ∘ upperBase.lower)) (torus (range ∘ upperBase.upper))
          (torus (range ∘ σ.third)) x.1 q.1 v.1),
        ∃ u ∈ triangleModuli 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ)
          (fun _ => complexStructure upperBase.SymProduct) ψ, (∃ w w', u w ≠ u w') ∧
            τ.HasTriangleSign (fun _ => complexStructure upperBase.SymProduct) ψ u c) ∧
      ∀ n, τ.levelCount upperBase.basepoint
        (fun _ => complexStructure upperBase.SymProduct) x q v n =
          if n = 0 then (c : ℤ) else 0 := by
  obtain ⟨-, σ, -, x, y, hσ, -⟩ :=
    TriangleStepSanity.exists_fingerStep .hat SphereVertices.frameClass
  obtain ⟨o, oβ, oγ, hθ, τ, htop, hfam, htame, hsign⟩ :=
    exists_systems_upper (σ := σ.toTripleData) hσ
  have hlow : range ∘ lowerCircle = range ∘ upperImage.lower := eq_of_range_eq ranges_upperImage.1
  have hup : range ∘ finger = range ∘ upperImage.upper := eq_of_range_eq ranges_upperImage.2
  have hv : vCorner ∈ torus (range ∘ upperBase.lower) ∩ torus (range ∘ σ.third) := by
    have h : y.1.1 ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ finger) :=
      ⟨(congrArg torus hlow).ge y.1.2.1, (congrArg torus hup).ge y.1.2.2⟩
    rw [eq_vCorner h, ← hσ] at h
    exact h
  have hx : x.1.1 = xCorner := eq_xCorner x.1.2
  have h1 : triangleLevelCount (range ∘ upperBase.lower) (range ∘ upperBase.upper)
      (range ∘ σ.third) upperBase.basepoint (fun _ => complexStructure upperBase.SymProduct) x.1.1
      thetaCorner vCorner 0 = 1 := by
    rw [hσ, hx]
    exact (triangleLevelCount_finger 0).trans (if_pos rfl)
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, -⟩ := exists_planeRegion
  have huniq : ∀ u, IsWhitneyTriangle (torus (range ∘ upperBase.lower))
      (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third)) x.1.1 thetaCorner vCorner u →
      IsHolomorphicDisk 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) StandardDisk.smulI u →
        ∀ z, u z = single (AngleTorus.proj (Ψ z)) := by
    rw [hσ, hx]
    exact fun u => eq_of_holomorphic hR v0 v1 v2
  obtain ⟨ψ, u, hu, hcount⟩ := exists_levelCount_eq_triangleSign τ (z := upperBase.basepoint)
    (K := fun _ => complexStructure upperBase.SymProduct) (x := x.1) (y := ⟨_, hθ⟩) (v := ⟨_, hv⟩)
    h1 fun _ _ u ⟨h, _, hs, he⟩ u' ⟨h', _, hs', he'⟩ => ContinuousMap.ext fun z =>
      (huniq u h ⟨hs, he⟩ z).trans (huniq u' h' ⟨hs', he'⟩ z).symm
  obtain ⟨ε, hε, hs, he⟩ := hsign _ _ _ ψ u hu
  obtain ⟨c, rfl⟩ : ∃ c : ℤˣ, (c : ℤ) = ε := hε.elim (fun h => ⟨1, h.symm⟩) fun h => ⟨-1, h.symm⟩
  refine ⟨σ.toTripleData, o, oβ, oγ, τ, x.1, ⟨_, hθ⟩, ⟨_, hv⟩, c, hσ, htop,
    ⟨ψ, u, hu, ⟨⟨-Complex.I, by simp⟩, ⟨-1, by simp⟩, fun h => ?_⟩, hs⟩,
    fun n => by rw [hcount, he]⟩
  have h2 : xCorner = thetaCorner :=
    hx.symm.trans ((hu.1.1 _ rfl).symm.trans (h.trans (hu.1.2.1 _ rfl)))
  have h3 := congrArg (fun p : AngleTorus => (p.2 : ℂ).im) (SineBigon.single_injective h2)
  norm_num [AngleTorus.mk, Circle.coe_exp, Complex.exp_im] at h3

/-- **The triangle at the finger of the meridian**, with the top generator in its first corner. -/
theorem exists_sign_lowerFinger :
    ∃ (σ : TripleData lowerBase) (o : lowerBase.Orientations)
      (oα : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower)))
      (oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
        (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.upper)))
      (q : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower)))
      (τ : TriangleOrientation oα o oγ (complexStructurePath lowerBase.SymProduct)
        (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct)
        (triangleFamilies (range ∘ σ.third) (range ∘ lowerBase.lower) (range ∘ lowerBase.upper)
          σ.marked σ.nearDiagonal σ.metric (complexStructurePath lowerBase.SymProduct)
          (complexStructurePath lowerBase.SymProduct) (complexStructurePath lowerBase.SymProduct))
        {p | ∃ k, (p, k) ∈ (Finsupp.single (q, (⟨0, self_mem_Iic⟩ : ↥(Iic (0 : ℤ))))
          (1 : ℤ)).support})
      (x : lowerBase.Generator)
      (v : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper))) (c : ℤˣ),
      σ.third = finger' ∧
      IsIntegralTopGenerator _ _ lowerBase.basepoint σ.marked oα
        (complexStructurePath lowerBase.SymProduct) (Finsupp.single (q, ⟨0, self_mem_Iic⟩) 1) ∧
      (∃ (ψ : TriangleClass (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))
          (torus (range ∘ lowerBase.upper)) q.1 x.1 v.1),
        ∃ u ∈ triangleModuli 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ)
          (fun _ => complexStructure lowerBase.SymProduct) ψ, (∃ w w', u w ≠ u w') ∧
            τ.HasTriangleSign (fun _ => complexStructure lowerBase.SymProduct) ψ u c) ∧
      ∀ n, τ.levelCount lowerBase.basepoint
        (fun _ => complexStructure lowerBase.SymProduct) q x v n =
          if n = 0 then (c : ℤ) else 0 := by
  obtain ⟨-, σ, -, x, y, hσ, -⟩ :=
    TriangleStepSanity.exists_fingerStep' .hat SphereVertices.frameClass
  obtain ⟨o, oα, oγ, hθ, τ, htop, hfam, htame, hsign⟩ :=
    exists_systems_lower (σ := σ.toTripleData) hσ
  have hlow : range ∘ finger' = range ∘ lowerImage.lower := eq_of_range_eq ranges_lowerImage.1
  have hup : range ∘ upperCircle = range ∘ lowerImage.upper := eq_of_range_eq ranges_lowerImage.2
  have hv : lowerVCorner ∈ torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.upper) := by
    have h : y.1.1 ∈ torus (range ∘ finger') ∩ torus (range ∘ upperCircle) :=
      ⟨(congrArg torus hlow).ge y.1.2.1, (congrArg torus hup).ge y.1.2.2⟩
    rw [eq_lowerVCorner h, ← hσ] at h
    exact h
  have hx : x.1.1 = xCorner := eq_xCorner x.1.2
  have h1 : triangleLevelCount (range ∘ σ.third) (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) lowerBase.basepoint (fun _ => complexStructure lowerBase.SymProduct)
      lowerThetaCorner x.1.1 lowerVCorner 0 = 1 := by
    rw [hσ, hx]
    exact (triangleLevelCount_lowerFinger 0).trans (if_pos rfl)
  obtain ⟨ψ, u, hu, hcount⟩ := exists_levelCount_eq_triangleSign τ (z := lowerBase.basepoint)
    (K := fun _ => complexStructure lowerBase.SymProduct) (x := ⟨_, hθ⟩) (y := x.1) (v := ⟨_, hv⟩)
    h1 fun _ _ u ⟨h, _, hs, he⟩ u' ⟨h', _, hs', he'⟩ =>
      eq_of_holomorphic_lower hσ x.1.2 hv h ⟨hs, he⟩ h' ⟨hs', he'⟩
  obtain ⟨ε, hε, hs, he⟩ := hsign _ _ _ ψ u hu
  obtain ⟨c, rfl⟩ : ∃ c : ℤˣ, (c : ℤ) = ε := hε.elim (fun h => ⟨1, h.symm⟩) fun h => ⟨-1, h.symm⟩
  refine ⟨σ.toTripleData, o, oα, oγ, ⟨_, hθ⟩, τ, x.1, ⟨_, hv⟩, c, hσ, htop,
    ⟨ψ, u, hu, ⟨⟨-1, by simp⟩, ⟨-Complex.I, by simp⟩, fun h => ?_⟩, hs⟩,
    fun n => by rw [hcount, he]⟩
  have h2 : xCorner = lowerThetaCorner :=
    hx.symm.trans ((hu.1.2.1 _ rfl).symm.trans (h.trans (hu.1.1 _ rfl)))
  have h3 := congrArg (fun p : AngleTorus => (p.1 : ℂ).im) (SineBigon.single_injective h2)
  norm_num [AngleTorus.mk, Circle.coe_exp, Complex.exp_im] at h3

end FloerTheory.ContactIndependence

end
