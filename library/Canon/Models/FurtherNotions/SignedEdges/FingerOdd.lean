/-
The triangle maps over the integers of the finger moves of the standard torus.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FurtherNotions.SignedEdges.RegularSigns
import Canon.Models.FurtherNotions.GenusOneTriangles.StepMaps
import Canon.Models.FurtherNotions.SignedEdges.TopGenerator

/-!
# Triangle maps over the integers of the finger moves in genus one

Every triangle map over the integers of the finger of the longitude, or of the meridian, carries the
one generator of the standard diagram to an odd multiple of the one generator of the diagram with
the finger: the rigid triangles of a regular family are odd in number and each has a sign.

## Main results

* `FurtherNotions.SignedEdges.exists_odd_of_isUpperTriangleMap`: the finger of the longitude.
* `FurtherNotions.SignedEdges.exists_odd_of_isLowerTriangleMap`: the finger of the meridian.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FingerSteps FloerTheory.TriangleEdges
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FurtherNotions.UnbrokenTriangles FurtherNotions.GenusOneTriangles
open FarFloer.ContactIndependence
open StabilisationExample (baseSphere)

noncomputable section

namespace FurtherNotions.SignedEdges

/-- `D'` with `J'` is the diagram of the families `a` and `b` with `out`, through `e`. -/
private def IsOutputDiagram {D D' : type_of% upperBase} (e : D.Surface ≃ₜ D'.Surface)
    (a b : Fin (D.genus + 1 - 1) → Circle → D.Surface) (out : D.StructurePath)
    (J' : D'.StructurePath) : Prop :=
  (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) ∧
    e D.basepoint = D'.basepoint ∧
    (Set.range fun i => Set.range (e ∘ a i)) = Set.range (Set.range ∘ D'.lower) ∧
    (Set.range fun i => Set.range (e ∘ b i)) = Set.range (Set.range ∘ D'.upper) ∧
    IntertwinesPaths e out J'

/-- `m` is a triangle map over the integers of a change of the upper circles, with triangles
oriented for a set `𝒦` of families that holds the generic ones. -/
private def IsUpperTriangleMap {D D' : type_of% upperBase} (σ : TripleData D)
    (out : D.StructurePath)
    (e : D.Surface ≃ₜ D'.Surface) (o : D.Orientations) (o' : D'.Orientations) (f : Flavour)
    (J : D.StructurePath) (J' : D'.StructurePath) (G : Set D.Generator) (G' : Set D'.Generator)
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') : Prop :=
  IsOutputDiagram e D.lower σ.third out J' ∧
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ D.upper) (b := Set.range ∘ σ.third)
    (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
    ∃ (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
          (torus (Set.range ∘ D.upper)) (torus (Set.range ∘ σ.third)))
      (oout : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
          (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ σ.third)))
      (F : D.SymProduct → D'.SymProduct)
      (ε : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ σ.third)) → ℤˣ),
      (∀ x, Carries e x (F x)) ∧
      CarriesOrientation univ F (fun _ => out) J' oout o' ε ∧
      (∃ θ, IsIntegralTopGenerator _ _ D.basepoint σ.marked oβ J₂ θ) ∧
      ∀ θ, IsIntegralTopGenerator _ _ D.basepoint σ.marked oβ J₂ θ →
        ∃ (𝒦 : Set _) (τ : TriangleOrientation o oβ oout J J₂ out 𝒦 G),
          HoldsForGenericTriangleFamily (a := Set.range ∘ D.lower) (b := Set.range ∘ D.upper)
            (c := Set.range ∘ σ.third) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
            J J₂ out fun A => A ∈ 𝒦 ∧
            InducesOnHomology (levelMap (fun (x : G) (y : G') =>
              middleCoefficient τ D.basepoint A e θ ε x.1 y.1.1) f.levels) m

/-- `m` is a triangle map over the integers of a change of the lower circles, with triangles
oriented for a set `𝒦` of families that holds the generic ones. -/
private def IsLowerTriangleMap {D D' : type_of% lowerBase} (σ : TripleData D)
    (out : D.StructurePath)
    (e : D.Surface ≃ₜ D'.Surface) (o : D.Orientations) (o' : D'.Orientations) (f : Flavour)
    (J : D.StructurePath) (J' : D'.StructurePath) (G : Set D.Generator) (G' : Set D'.Generator)
    (m : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G') : Prop :=
  IsOutputDiagram e σ.third D.upper out J' ∧
  HeegaardFloer.HoldsForGenericPath (a := Set.range ∘ σ.third) (b := Set.range ∘ D.lower)
    (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
    ∃ (oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
          (torus (Set.range ∘ σ.third)) (torus (Set.range ∘ D.lower)))
      (oout : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
          (torus (Set.range ∘ σ.third)) (torus (Set.range ∘ D.upper)))
      (F : D.SymProduct → D'.SymProduct)
      (ε : ↥(torus (Set.range ∘ σ.third) ∩ torus (Set.range ∘ D.upper)) → ℤˣ),
      (∀ x, Carries e x (F x)) ∧
      CarriesOrientation univ F (fun _ => out) J' oout o' ε ∧
      (∃ θ, IsIntegralTopGenerator _ _ D.basepoint σ.marked oβ J₂ θ) ∧
      ∀ θ, IsIntegralTopGenerator _ _ D.basepoint σ.marked oβ J₂ θ →
        ∃ (𝒦 : Set _) (τ : TriangleOrientation oβ o oout J₂ J out 𝒦 {x | ∃ i, θ (x, i) ≠ 0}),
          HoldsForGenericTriangleFamily (a := Set.range ∘ σ.third) (b := Set.range ∘ D.lower)
            (c := Set.range ∘ D.upper) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
            J₂ J out fun A => A ∈ 𝒦 ∧
            InducesOnHomology (levelMap (fun (x : G) (y : G') =>
              firstCoefficient τ D.basepoint A e θ ε x.1 y.1.1) f.levels) m

/-- With one generator on each side a count with coefficient `k` at level difference zero alone
carries the generator to its `k`-fold at each level. -/
theorem levelMap_eq_smul_lmapDomain {G G' : Type*} {L : Set ℤ} {x : G} {y : G'}
    (hx : ∀ x', x' = x) (hy : ∀ y', y' = y) {c : G → G' → ℤ → ℤ} {k : ℤ}
    (hc : ∀ n, c x y n = if n = 0 then k else 0) :
    levelMap c L = k • Finsupp.lmapDomain ℤ ℤ fun p : G × L => (y, p.2) := by
  refine Finsupp.lhom_ext' fun ⟨x', i⟩ => LinearMap.ext_ring ?_
  obtain rfl := hx x'
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, levelMap, Finsupp.linearCombination_single,
    one_smul, finsum_eq_single _ (y, i)]
  · simp [hc]
  · rintro ⟨y', j⟩ hne
    obtain rfl := hy y'
    have : (i : ℤ) - j ≠ 0 := fun h => hne (Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h).symm))
    simp [hc, this]

/-- A unit of the integers is odd. -/
theorem odd_units (ε : ℤˣ) : Odd (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

section Upper

variable {f : Flavour} {s : baseSphere.SpinClass} {J K : upperBase.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
    upperData.metric J)
  (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
    upperData.metric K)
  {o : upperBase.Orientations} {o' : upperImage.Orientations}

variable {𝒥ab 𝒥bc 𝒥ac : Set upperBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ upperBase.lower))
    (torus (range ∘ upperBase.upper))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ upperBase.upper))
    (torus (range ∘ upperData.third))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ upperBase.lower))
    (torus (range ∘ upperData.third))}
  {J₁ J₂ J₃ : upperBase.StructurePath}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) upperBase.SymProduct)}
  {P : Set upperBase.Generator} (τ : TriangleOrientation oab obc oac J₁ J₂ J₃ 𝒦 P)
  (A : EndomorphismFamily 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) upperBase.SymProduct)
  (hv : vCorner ∈ torus (range ∘ upperBase.lower) ∩ torus (range ∘ upperData.third))

/-- The coefficient of the finger of the longitude is the signed count at its corner. -/
theorem middleCoefficient_upper (r : ℤ)
    (ε : ↥(torus (range ∘ upperBase.lower) ∩ torus (range ∘ upperData.third)) → ℤˣ) (n : ℤ) :
    middleCoefficient τ upperBase.basepoint A (upperStep f s hJ hK).surfaceEquiv
        (Finsupp.single (upperTheta, ⟨0, self_mem_Iic⟩) r) ε (upperSource s).1 (upperTarget s).1.1
        n =
      ε ⟨vCorner, hv⟩ * (r * τ.levelCount upperBase.basepoint A (upperSource s).1 upperTheta
        ⟨vCorner, hv⟩ n) := by
  have hcarries : Carries (upperStep f s hJ hK).surfaceEquiv vCorner (upperTarget s).1.1 :=
    ⟨fun _ => _, Equiv.refl _, rfl, rfl⟩
  refine (finsum_eq_single _ ⟨vCorner, hv⟩ fun v hne =>
    absurd (Subtype.ext (eq_vCorner v.2)) hne).trans ?_
  refine (if_pos hcarries).trans (congrArg _ ((Finsupp.sum_single_index (zero_mul _)).trans ?_))
  rw [add_zero]

/-- Triangles of the finger of the longitude are off the basepoint, so the signed count vanishes at
all other level differences. -/
theorem levelCount_upper_eq_zero (hx : xCorner ∈ torus (range ∘ upperBase.lower) ∩
      torus (range ∘ upperBase.upper))
    (hy : thetaCorner ∈ torus (range ∘ upperBase.upper) ∩ torus (range ∘ upperData.third)) {n : ℤ}
    (hn : n ≠ 0) :
    τ.levelCount upperBase.basepoint A ⟨xCorner, hx⟩ ⟨thetaCorner, hy⟩ ⟨vCorner, hv⟩ n = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun h => hn ?_
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  exact ((h.2 0).1 (isTriangleMultiplicity_point hu)).symm

/-- **The finger of the longitude over the integers**: each of its triangle maps carries the one
generator to an odd multiple of the other, at each level. -/
theorem exists_odd_of_isUpperTriangleMap
    {m : upperBase.integralHomology o J f (upperBase.spinGenerators s) →ₗ[ℤ[X]]
      upperImage.integralHomology o' K f (upperImage.spinGenerators s)}
    (h : IsUpperTriangleMap (upperStep f s hJ hK).toTripleData
      (upperStep f s hJ hK).output
      (upperStep f s hJ hK).surfaceEquiv o o' f J K (upperBase.spinGenerators s)
      (upperImage.spinGenerators s) m) :
    ∃ k : ℤ, Odd k ∧ InducesOnHomology (k • Finsupp.lmapDomain ℤ ℤ
      fun p : upperBase.spinGenerators s × f.levels => (upperTarget s, p.2)) m := by
  have : CompactSpace upperBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  set Δ := tripleData upperData (by norm_num [upperBase, diagramAt])
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨J₂, oβ, oout, F, ε, -, -, ⟨θ, hθ⟩, hτ⟩ := h.2.exists_path
  obtain ⟨𝒦, τ, hm⟩ := hτ θ hθ
  obtain ⟨r, rfl⟩ := exists_eq_single_finger (o := oβ) upperTheta.2 hθ
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      ((![J, J₂, K] : Fin 3 → upperBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨hJ, Fin.forall_fin_succ.2 ⟨hθ.1.1.1, Fin.forall_fin_one.2 hK⟩⟩
  obtain ⟨A, ⟨T, hA, hreg⟩, hmem, hind⟩ := exists_family_and
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.2.1)
    (holdsForGenericTriangleFamily_regular Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) (p := 4) (by norm_num) (by norm_num) hL) hm
  obtain ⟨u, k, hk, -⟩ := exists_unique_triangle_finger
  have hv := ((hk k u).2 ⟨rfl, rfl⟩).1.vertices_mem.2.2
  have hc := fun n => triangleLevelCount_upper _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num)
    (by norm_num) hL hA hreg n
  refine ⟨ε ⟨vCorner, hv⟩ * (r * τ.levelCount upperBase.basepoint A (upperSource s).1 upperTheta
    ⟨vCorner, hv⟩ 0), ?_, ?_⟩
  · refine (odd_units _).mul ((odd_units r).mul (odd_levelCount τ ((hc 0).trans (if_pos rfl))
      fun ψ hψ u hu => ?_))
    obtain ⟨ε, hε, -, h⟩ := exists_hasTriangleSign_of_regular Δ (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (p := 4) (by norm_num) (by norm_num) (hL 0) (hL 1) (hL 2)
      hA τ hmem hψ hu (hreg _ _ _ _ u hu)
    exact hε.imp h.trans h.trans
  · rw [levelMap_eq_smul_lmapDomain (x := upperSource s) (fun x => eq_upperSource x)
      (fun y => eq_upperTarget y) (k := _) fun n => ?_] at hind
    · exact hind
    · refine (middleCoefficient_upper hJ hK τ A hv r ε n).trans ?_
      split_ifs with hn
      · subst hn
        rfl
      · refine (congrArg (fun k => (ε ⟨vCorner, hv⟩ : ℤ) * (r * k))
          (levelCount_upper_eq_zero τ A hv _ _ hn)).trans ?_
        rw [mul_zero, mul_zero]

end Upper

section Lower

variable {f : Flavour} {s : baseSphere.SpinClass} {J K : lowerBase.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
    lowerData.metric J)
  (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
    lowerData.metric K)
  {o : lowerBase.Orientations} {o' : lowerImage.Orientations}

variable {𝒥ab 𝒥bc 𝒥ac : Set lowerBase.StructurePath}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ lowerData.third))
    (torus (range ∘ lowerBase.lower))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ lowerBase.lower))
    (torus (range ∘ lowerBase.upper))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ lowerData.third))
    (torus (range ∘ lowerBase.upper))}
  {J₁ J₂ J₃ : lowerBase.StructurePath}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct)}
  {P : Set ↥(torus (range ∘ lowerData.third) ∩ torus (range ∘ lowerBase.lower))}
  (τ : TriangleOrientation oab obc oac J₁ J₂ J₃ 𝒦 P)
  (A : EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct)
  (hv : lowerVCorner ∈ torus (range ∘ lowerData.third) ∩ torus (range ∘ lowerBase.upper))

/-- The coefficient of the finger of the meridian is the signed count at its corner. -/
theorem firstCoefficient_lower (r : ℤ)
    (ε : ↥(torus (range ∘ lowerData.third) ∩ torus (range ∘ lowerBase.upper)) → ℤˣ) (n : ℤ) :
    firstCoefficient τ lowerBase.basepoint A (lowerStep f s hJ hK).surfaceEquiv
        (Finsupp.single (lowerTheta, ⟨0, self_mem_Iic⟩) r) ε (lowerSource s).1 (lowerTarget s).1.1
        n =
      ε ⟨lowerVCorner, hv⟩ * (r * τ.levelCount lowerBase.basepoint A lowerTheta (lowerSource s).1
        ⟨lowerVCorner, hv⟩ n) := by
  have hcarries : Carries (lowerStep f s hJ hK).surfaceEquiv lowerVCorner (lowerTarget s).1.1 :=
    ⟨fun _ => _, Equiv.refl _, rfl, rfl⟩
  refine (finsum_eq_single _ ⟨lowerVCorner, hv⟩ fun v hne =>
    absurd (Subtype.ext (eq_lowerVCorner v.2)) hne).trans ?_
  refine (if_pos hcarries).trans (congrArg _ ((Finsupp.sum_single_index (zero_mul _)).trans ?_))
  rw [add_zero]

/-- Triangles of the finger of the meridian are off the basepoint, so the signed count vanishes at
all other level differences. -/
theorem levelCount_lower_eq_zero (hx : lowerThetaCorner ∈ torus (range ∘ lowerData.third) ∩
      torus (range ∘ lowerBase.lower))
    (hy : xCorner ∈ torus (range ∘ lowerBase.lower) ∩ torus (range ∘ lowerBase.upper)) {n : ℤ}
    (hn : n ≠ 0) :
    τ.levelCount lowerBase.basepoint A ⟨lowerThetaCorner, hx⟩ ⟨xCorner, hy⟩ ⟨lowerVCorner, hv⟩ n =
      0 :=
  finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun h => hn
    ((h.2 0).1 (isTriangleMultiplicity_swap_point ψ)).symm

/-- **The finger of the meridian over the integers**: each of its triangle maps carries the one
generator to an odd multiple of the other, at each level. -/
theorem exists_odd_of_isLowerTriangleMap
    {m : lowerBase.integralHomology o J f (lowerBase.spinGenerators s) →ₗ[ℤ[X]]
      lowerImage.integralHomology o' K f (lowerImage.spinGenerators s)}
    (h : IsLowerTriangleMap (lowerStep f s hJ hK).toTripleData
      (lowerStep f s hJ hK).output
      (lowerStep f s hJ hK).surfaceEquiv o o' f J K (lowerBase.spinGenerators s)
      (lowerImage.spinGenerators s) m) :
    ∃ k : ℤ, Odd k ∧ InducesOnHomology (k • Finsupp.lmapDomain ℤ ℤ
      fun p : lowerBase.spinGenerators s × f.levels => (lowerTarget s, p.2)) m := by
  have : CompactSpace lowerBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  set Δ := tripleData lowerData (by norm_num [lowerBase, diagramAt])
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨J₂, oβ, oout, F, ε, -, -, ⟨θ, hθ⟩, hτ⟩ := h.2.exists_path
  obtain ⟨𝒦, τ, hm⟩ := hτ θ hθ
  obtain ⟨r, rfl⟩ := exists_eq_single_finger' (o := oβ) lowerTheta.2 hθ
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      ((![J₂, J, K] : Fin 3 → lowerBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨hθ.1.1.1, Fin.forall_fin_succ.2 ⟨hJ, Fin.forall_fin_one.2 hK⟩⟩
  obtain ⟨A, ⟨T, hA, hreg⟩, hmem, hind⟩ := exists_family_and
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (holdsForGenericTriangleFamily_regular Δ (i := 2) (j := 0) (l := 1) (by decide) (by decide)
      (by decide) (p := 4) (by norm_num) (by norm_num) hL) hm
  obtain ⟨u, k, hk, -⟩ := exists_unique_triangle_finger'
  have hv := ((hk k u).2 ⟨rfl, rfl⟩).1.vertices_mem.2.2
  have hc := fun n => triangleLevelCount_lower _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num)
    (by norm_num) hL hA hreg n
  refine ⟨ε ⟨lowerVCorner, hv⟩ * (r * τ.levelCount lowerBase.basepoint A lowerTheta
    (lowerSource s).1 ⟨lowerVCorner, hv⟩ 0), ?_, ?_⟩
  · refine (odd_units _).mul ((odd_units r).mul (odd_levelCount τ ((hc 0).trans (if_pos rfl))
      fun ψ hψ u hu => ?_))
    obtain ⟨ε, hε, -, h⟩ := exists_hasTriangleSign_of_regular Δ (i := 2) (j := 0) (l := 1)
      (by decide) (by decide) (by decide) (p := 4) (by norm_num) (by norm_num) (hL 0) (hL 1) (hL 2)
      hA τ hmem hψ hu (hreg _ _ _ _ u hu)
    exact hε.imp h.trans h.trans
  · rw [levelMap_eq_smul_lmapDomain (x := lowerSource s) (fun x => eq_lowerSource x)
      (fun y => eq_lowerTarget y) (k := _) fun n => ?_] at hind
    · exact hind
    · refine (firstCoefficient_lower hJ hK τ A hv r ε n).trans ?_
      split_ifs with hn
      · subst hn
        rfl
      · refine (congrArg (fun k => (ε ⟨lowerVCorner, hv⟩ : ℤ) * (r * k))
          (levelCount_lower_eq_zero τ A hv _ _ hn)).trans ?_
        rw [mul_zero, mul_zero]

end Lower

end FurtherNotions.SignedEdges

end
