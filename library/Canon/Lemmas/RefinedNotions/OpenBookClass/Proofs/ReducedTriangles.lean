/-
Isotopies and handleslides over the integers, modulo two.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PointMoves
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepTriangles
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedChoice

/-!
# Counts of triangles over the integers reduce to moves

The isomorphisms over the integers of isotopies and handleslides of the upper or lower circles count
triangles with signs. Modulo two they count the triangles of the same regular data with the
reduction of the top generator. So they reduce to triangle maps over the field with two elements.

## Main results

* `RefinedNotions.OpenBookClass.reducesToMoves_of_isSignedUpperMap`: changes of the upper circles.
* `RefinedNotions.OpenBookClass.reducesToMoves_of_isSignedLowerMap`: changes of the lower circles.
-/

open Set Function HeegaardFloer FloerAnalysis StatementNotions
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality RefinedNotions.SignedNaturality
open FurtherProofs.FloerNaturality
open FloerTheory.CorrectionTerm (reduceTwo)
open FloerTheory.TriangleEdges (triple tripleData genus_eq_of_homeomorph isTransport_upperOutput
  isTransport_lowerOutput lowerOutput)
open FloerTheory.TriangleLevels (HasTriangleAntichain)
open FurtherTheory.TriangleEdges (isRegularPath_upper isRegularPath_lower)
open FurtherProofs.OpenBook (cast_finsum_of_sign isRegularPath_of_isTransverse
  isRegularFamily_of_hasRegularTriangles)
open FurtherProofs.ContactClass (levelCount_eq_signedTriangles)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Sums over a chain reduce to sums over its reduction, when the summands do. -/
theorem cast_sum_reduceTwo {Q : Type*} (θ : Q →₀ ℤ) {F : Q → ℤ} {F₂ : Q → ZMod 2}
    (h : ∀ q ∈ θ.support, (F q : ZMod 2) = F₂ q) :
    ((θ.sum fun q k => k * F q : ℤ) : ZMod 2) = (reduceTwo _ θ).sum fun q k => k * F₂ q := by
  rw [reduceTwo, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.sum_mapRange_index fun q => zero_mul _]
  simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun q hq => congrArg (_ * ·) (h q hq)

/-- **Signed counts of triangles** reduce to counts modulo two, when their domains have no infinite
antichains. -/
theorem cast_triangleCount {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hk : D.k = 1) (m : Fin D.k) {J : Fin N → Fin N → D.PathOn}
    (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
    (hJil : Δ.IsRegularPath p i l hil (J i l)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily p J i j l K)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)}
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hmem : K ∈ 𝒦)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (h : HasTriangleAntichain ∅ x y v) (n : ℤ) :
    (τ.levelCount (D.w m) K x y v n : ZMod 2) = triangleLevelCount (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1 y.1 v.1 n := by
  have := FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' hJij hJjl
    hJil hK hk m h n
  rw [levelCount_eq_signedTriangles Δ hij hjl hil hp hp' hJij hJjl hJil hK τ hk m h n,
    MinusTriangle.triangleLevelCount_eq_natCard (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
      fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩]
  exact cast_finsum_of_sign fun t => FarFloer.Signs.triangleSign_eq_one_or τ
    (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil hK
      τ hmem t.1.1.2 t.1.2.2)

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- **The coefficients** of the map of a change of the upper circles reduce. -/
theorem cast_upperCoefficient [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < n.diagram.genus + 1 - 1)
    (σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path)
    {J₂ : n.diagram.StructurePath}
    (hQ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K)
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {oβ : CoherentOrientation 𝒥 (torus (range ∘ n.diagram.upper)) (torus (range ∘ σ.third))}
    {oγ : CoherentOrientation 𝒥' (torus (range ∘ n.diagram.lower)) (torus (range ∘ σ.third))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {G : Set n.diagram.Generator} (τ : TriangleOrientation o oβ oγ n.path J₂ σ.output 𝒦 G)
    (hmem : K ∈ 𝒦)
    {θ : ↥(torus (range ∘ n.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : ∀ q ∈ θ.support, IsTorsionGenerator (range ∘ n.diagram.upper) (range ∘ σ.third)
      n.diagram.basepoint q.1) (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s)
    (k : ℤ) :
    (middleCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1 k : ZMod 2) =
      σ.coefficient K (reduceTwo _ θ) x y k := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hP, hR⟩ := isRegularPath_upper σ hd n.mem_generic n'.mem_generic
  obtain ⟨e, he, -⟩ := exists_relabel_upperStep σ hd
  have hv : Carries σ.surfaceEquiv (e.symm y).1.1 y.1.1 := by simpa using he (e.symm y)
  have hanti := ((isHalfSetting_upper hd σ).product_upper (tripleData σ.toTripleData hd) (by simp)
    (by simp) h12).triangles
  refine Eq.trans (congrArg Int.cast ((finsum_eq_single _ (e.symm y).1 fun w hw =>
    if_neg fun h => hw (Subtype.ext (h.symm.unique hv.symm))).trans (if_pos hv))) ?_
  refine Eq.trans ?_ (finsum_carries_eq hv _).symm
  rw [Pi.one_apply, Units.val_one, one_mul]
  exact cast_sum_reduceTwo θ fun q hq => cast_triangleCount (tripleData σ.toTripleData hd) h01 h12
    h02 (p := 3) (by norm_num) ENNReal.ofNat_ne_top rfl 0
    (J := trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) hP hQ hR hK τ hmem
    (hanti x.1 x.2 q.1 (hθ q hq) _ (e.symm y).2) _

/-- A homotopy equivalence of Floer complexes induces an isomorphism of Floer groups. -/
theorem exists_equiv_of_hasHomotopyInverse {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : HasHomotopyInverse n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ) :
    ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ m.toLinearMap := by
  obtain ⟨ψ, h, h', h₁, h₂⟩ := h
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.2 h.1
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology h'.2 h'.1
  exact ⟨.ofLinearMap m m' ((inducesOnHomology_of_areHomotopic (hm.comp hm') h₂).unique .id)
    ((inducesOnHomology_of_areHomotopic (hm'.comp hm) h₁).unique .id), hm⟩

/-- **Changes of the upper circles** reduce to moves. -/
theorem reducesToMoves_of_isSignedUpperMap
    (σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedUpperMap σ o o' e.toLinearMap) : ReducesToMoves e := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  swap
  · have hg := genus_eq_of_homeomorph σ.surfaceEquiv
    exact reducesToMoves_of_genus_eq_zero (by omega) (by omega) e
  have := AnalyticBridge.finite_generator n'.diagram
  have H := isHalfSetting_upper hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_upper σ hd n.mem_generic n'.mem_generic
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Φ, hθ, hK, hreg, -, -, hc⟩ := he
  let Δ := tripleData σ.toTripleData hd
  have hQ : Δ.IsRegularPath 3 1 2 h12 J₂ :=
    isRegularPath_of_isTransverse Δ hp hp' h12 hθ.1.1.1 hθ.1.2
  have hK' : Δ.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K :=
    isRegularFamily_of_hasRegularTriangles Δ hp hp' h01 h12 h02
      (J := trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) hP.path hQ.path hR.path hK hreg
  obtain ⟨θ₂, hθ₂⟩ := H.side.exists_isTopGenerator H.one h12 (by simp) (by simp) hQ
  have htop := isTopGenerator_of_isIntegralTopGenerator (Δ := Δ) rfl 0 h12 (isAdmissible_upper hd σ)
    hQ hθ hθ₂
  obtain ⟨φ, hφ, hinv⟩ := exists_isUpperChainMap σ
  obtain ⟨m, hm⟩ := exists_equiv_of_hasHomotopyInverse hinv
  have hhom : n.AreHomotopic n' φ
      (levelMap (σ.coefficient K (reduceTwo _ θ)) Flavour.hat.levels) := by
    obtain ⟨Q, η, L, hQ', hη, hL, hh⟩ := exists_upperTriangles hd hφ
    obtain ⟨r, hr, hσ⟩ := exists_relabel_upperStep σ hd
    have ht := isTransport_upperOutput hd σ
    have hrel : IsEquivariantChainMap (lowerLevel (ZMod 2) (upperSets hd σ 2) Flavour.hat.levels)
        (pathDifferential (D := triple σ.toTripleData hd) 0 .hat (upperSets hd σ 2) σ.output)
        n'.chainU n'.chainDifferential (relabel (ZMod 2) Flavour.hat.levels r) :=
      isEquivariantChainMap_relabel r fun v w k => FurtherTheory.Naturality.levelCount_eq ht
        σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (hr v) (hr w) k
    have key := ((isUpperMap_rightProduct h01 h12 hL hη hQ').areHomotopicAt
      (H.product_upper Δ (by simp) (by simp) h12) hP hR
        (isUpperMap_rightProduct h01 h12 hK' htop hQ)).comp_left hrel
    exact hh.trans (((congrArg (n.AreHomotopic n' _) (hσ K _)).mpr <|
      (congrArg (n.AreHomotopic n' · _) (hσ L η)).mpr key))
  refine .of_isStepMap (.upper σ _ (isMap_of_isUpperChainMap hφ hm)) m.bijective fun h g hg => ?_
  obtain ⟨-, -, M, k, hM, hgen, -⟩ := id hθ
  exact isModTwoReduction_of_inducesOnHomology (fun x y => cast_upperCoefficient hd σ hQ hK' τ hK
    (fun q hq => (hgen q hq).1) x y 0) hc (inducesOnHomology_of_areHomotopic hm hhom) hg

/-- **The coefficients** of the map of a change of the lower circles reduce. -/
theorem cast_lowerCoefficient [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < n.diagram.genus + 1 - 1)
    (σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path)
    {J₂ : n.diagram.StructurePath}
    (hQ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct}
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) 2 0 1 K)
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {oα : CoherentOrientation 𝒥 (torus (range ∘ σ.third)) (torus (range ∘ n.diagram.lower))}
    {oγ : CoherentOrientation 𝒥' (torus (range ∘ σ.third)) (torus (range ∘ n.diagram.upper))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
    {G : Set ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower))}
    (τ : TriangleOrientation oα o oγ J₂ n.path σ.output 𝒦 G) (hmem : K ∈ 𝒦)
    {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ n.diagram.lower)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : ∀ q ∈ θ.support, IsTorsionGenerator (range ∘ σ.third) (range ∘ n.diagram.lower)
      n.diagram.basepoint q.1) (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s)
    (k : ℤ) :
    (firstCoefficient τ n.diagram.basepoint K σ.surfaceEquiv θ 1 x.1 y.1.1 k : ZMod 2) =
      σ.coefficient K (reduceTwo _ θ) x y k := by
  classical
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨hP, hR⟩ := isRegularPath_lower σ hd n.mem_generic n'.mem_generic
  obtain ⟨e, he, -⟩ := exists_relabel_lowerStep σ hd
  have hv : Carries σ.surfaceEquiv (e.symm y).1.1 y.1.1 := by simpa using he (e.symm y)
  have hanti := ((isHalfSetting_lower hd σ).product_lower (tripleData σ.toTripleData hd) (by simp)
    (by simp) h20).triangles
  refine Eq.trans (congrArg Int.cast ((finsum_eq_single _ (e.symm y).1 fun w hw =>
    if_neg fun h => hw (Subtype.ext (h.symm.unique hv.symm))).trans (if_pos hv))) ?_
  refine Eq.trans ?_ (finsum_carries_eq hv _).symm
  rw [Pi.one_apply, Units.val_one, one_mul]
  exact cast_sum_reduceTwo θ fun q hq => cast_triangleCount (tripleData σ.toTripleData hd) h20 h01
    h21 (p := 3) (by norm_num) ENNReal.ofNat_ne_top rfl 0
    (J := trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) hQ hP hR hK τ hmem
    (hanti q.1 (hθ q hq) x.1 x.2 _ (e.symm y).2) _

/-- **Changes of the lower circles** reduce to moves. -/
theorem reducesToMoves_of_isSignedLowerMap
    (σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedLowerMap σ o o' e.toLinearMap) : ReducesToMoves e := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  swap
  · have hg := genus_eq_of_homeomorph σ.surfaceEquiv
    exact reducesToMoves_of_genus_eq_zero (by omega) (by omega) e
  have := AnalyticBridge.finite_generator n'.diagram
  have H := isHalfSetting_lower hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_lower σ hd n.mem_generic n'.mem_generic
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Φ, hθ, hK, hreg, -, -, hc⟩ := he
  let Δ := tripleData σ.toTripleData hd
  have hQ : Δ.IsRegularPath 3 2 0 h20 J₂ :=
    isRegularPath_of_isTransverse Δ hp hp' h20 hθ.1.1.1 hθ.1.2
  have hK' : Δ.IsRegularFamily 3 (trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) 2 0 1 K :=
    isRegularFamily_of_hasRegularTriangles Δ hp hp' h20 h01 h21
      (J := trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) hQ.path hP.path hR.path hK hreg
  obtain ⟨θ₂, hθ₂⟩ := H.side.exists_isTopGenerator H.one h20 (by simp) (by simp) hQ
  have htop := isTopGenerator_of_isIntegralTopGenerator (Δ := Δ) rfl 0 h20 (isAdmissible_lower hd σ)
    hQ hθ hθ₂
  obtain ⟨φ, hφ, hinv⟩ := exists_isLowerChainMap σ
  obtain ⟨m, hm⟩ := exists_equiv_of_hasHomotopyInverse hinv
  have hhom : n.AreHomotopic n' φ
      (levelMap (σ.coefficient K (reduceTwo _ θ)) Flavour.hat.levels) := by
    obtain ⟨Q, η, L, hQ', hη, hL, hh⟩ := exists_lowerTriangles hd hφ
    obtain ⟨r, hr, hσ⟩ := exists_relabel_lowerStep σ hd
    have ht := isTransport_lowerOutput hd σ
    have hrel : IsEquivariantChainMap
        (lowerLevel (ZMod 2) ((lowerOutput hd σ).spinGenerators s) Flavour.hat.levels)
        (pathDifferential (D := triple σ.toTripleData hd) (a := 2) (b := 1) 0 .hat
          ((lowerOutput hd σ).spinGenerators s) σ.output)
        n'.chainU n'.chainDifferential (relabel (ZMod 2) Flavour.hat.levels r) :=
      isEquivariantChainMap_relabel r fun v w k => FurtherTheory.Naturality.levelCount_eq ht
        σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (hr v) (hr w) k
    have key := ((isLowerMap_leftProduct h20 h01 hL hη hQ').areHomotopicAt
      (H.product_lower Δ (by simp) (by simp) h20) hP hR
        (isLowerMap_leftProduct h20 h01 hK' htop hQ)).comp_left hrel
    exact hh.trans (((congrArg (n.AreHomotopic n' _) (hσ K _)).mpr <|
      (congrArg (n.AreHomotopic n' · _) (hσ L η)).mpr key))
  refine .of_isStepMap (.lower σ _ (isMap_of_isLowerChainMap hφ hm)) m.bijective fun h g hg => ?_
  obtain ⟨-, -, M, k, hM, hgen, -⟩ := id hθ
  exact isModTwoReduction_of_inducesOnHomology (fun x y => cast_lowerCoefficient hd σ hQ hK' τ hK
    (fun q hq => (hgen q hq).1) x y 0) hc (inducesOnHomology_of_areHomotopic hm hhom) hg

end RefinedNotions.OpenBookClass

end
