/-
Naturality maps of hat complexes carry elements of one parity to elements of one parity.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StripMoves
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.TriangleMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity
import Canon.StatementNotions.ChainNaturality

/-!
# The parity of naturality maps

The differential over the field with two elements changes the parity of the generators, the sign of
the intersection of the two tori there.  So a hat class has an even and an odd part, and the maps of
hat groups that naturality maps induce carry the two parts of a class to those of its image.

## Main definition

* `RefinedNotions.OpenBookClass.KeepsParity m`: the map carries parts of one parity to such parts.

## Main results

* `RefinedNotions.OpenBookClass.lowersByOne`: the differential modulo two.
* `RefinedNotions.OpenBookClass.keepsParity_of_isNaturalityMap`: naturality maps.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity FloerAnalysis
  FloerTheory.SignedRectangles FloerTheory.ConjugationDegree StatementNotions StatementNotions.StepParity
  StatementNotions.TorusSigns FurtherProofs.OpenBook FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- The coefficients of the differential modulo two. -/
abbrev twoCoefficient (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (G : Set D.Generator) (x y : G) (k : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    (x.1 : D.SymProduct) y.1 k

/-- The differential modulo two changes the signs. -/
theorem torusSign_eq_neg {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {G : Set D.Generator} {x y : G} {k : ℤ} (h0 : twoCoefficient D J G x y k ≠ 0) :
    torusSign D.lower D.upper y.1 = -torusSign D.lower D.upper x.1 := by
  have hn : ¬ k < 0 := fun hn => h0 (if_pos hn)
  obtain ⟨φ, hφ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    (((if_neg hn).symm.trans_ne h0 :))
  have h1 := congrArg (torusSign D.lower D.upper x.1 * ·) (negOnePow_eq hφ)
  rw [Int.negOnePow_one, ← mul_assoc, Int.units_mul_self, one_mul, mul_neg_one] at h1
  exact h1.symm

/-- **The differential modulo two changes the parity.** -/
theorem lowersByOne (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (G : Set D.Generator) : LowersByOne (fun x : G => parity x.1) 2 (twoCoefficient D J G) := by
  intro x y k h0
  rw [modEq_two_iff, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
    negOnePow_parity, negOnePow_parity, Int.negOnePow_neg, Int.negOnePow_one, torusSign_eq_neg h0,
    mul_neg_one]

/-- **Maps that are induced by coefficients** that change all signs alike. -/
theorem shiftsParts_of_levelMap {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {J' : D'.StructurePath} {G : Set D.Generator} {G' : Set D'.Generator}
    {c : G → G' → ℤ → ZMod 2} {m : D.homology J .hat G →ₗ[(ZMod 2)[X]] D'.homology J' .hat G'}
    (hm : InducesOnHomology (levelMap c Flavour.hat.levels) m) (h : ∃ C : ℤˣ, ∀ x y k, c x y k ≠ 0 →
      torusSign D'.lower D'.upper y.1 = C * torusSign D.lower D.upper x.1) :
    ShiftsParts (lowersByOne D J G) (lowersByOne D' J' G') m := by
  obtain ⟨C, hC⟩ := h
  refine ShiftsParts.of_inducesOnHomology (s := if C = 1 then 0 else 1) hm fun x y k hne => ?_
  rw [modEq_two_iff, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one,
    negOnePow_parity, negOnePow_parity, hC x y k hne, mul_comm]
  congr 1
  split_ifs with h
  · simp [h]
  · simp [(Int.units_eq_one_or _).resolve_left h]

/-- Maps of hat groups that carry the parts of one parity to parts of one parity. -/
abbrev KeepsParity {n n' : FloerVertex X .hat s}
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ShiftsParts (lowersByOne n.diagram n.path (n.diagram.spinGenerators s))
    (lowersByOne n'.diagram n'.path (n'.diagram.spinGenerators s)) m

variable {n n' : FloerVertex X .hat s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
  {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- Maps that are homotopic to one given by coefficients that change all signs alike. -/
theorem keepsParity_of_levelMap
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (hφ : n.AreHomotopic n' φ (levelMap c Flavour.hat.levels)) (hm : InducesOnHomology φ m)
    (h : ∃ C : ℤˣ, ∀ x y k, c x y k ≠ 0 →
      torusSign n'.diagram.lower n'.diagram.upper y.1 =
        C * torusSign n.diagram.lower n.diagram.upper x.1) : KeepsParity m :=
  shiftsParts_of_levelMap (inducesOnHomology_of_areHomotopic hm hφ) h

/-- A non-zero coefficient of a relation matches its generators. -/
theorem of_pointCoefficient_ne_zero {G G' : Type*} {r : G → G' → Prop} {x : G} {y : G'} {k : ℤ}
    (h : pointCoefficient r x y k ≠ 0) : r x y := by
  classical
  exact not_not.1 fun h0 => h (if_neg fun h' => h0 h'.2)

/-- Maps that match the generators of an image diagram. -/
theorem keepsParity_of_carries {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hI : IsImageDiagram d n.diagram n'.diagram h)
    (hk : KeepsCrossings h n.diagram.lower n.diagram.upper)
    (hφ : n.AreHomotopic n' φ (sameGenerators .hat s h)) (hm : InducesOnHomology φ m) :
    KeepsParity m := by
  obtain ⟨-, -, ha, hb, -⟩ := circles n.diagram
  obtain ⟨-, -, ha', hb', -⟩ := circles n'.diagram
  obtain ⟨hl, hu⟩ := StepParity.range_eq_of_isImageDiagram hI
  obtain ⟨C, hC⟩ := exists_torusSign_of_carries ha hb ha' hb' hk hl hu
  exact keepsParity_of_levelMap (c := pointCoefficient fun (x : n.diagram.spinGenerators s)
    (y : n'.diagram.spinGenerators s) => Carries h x.1.1 y.1.1) hφ hm
    ⟨C, fun x y k hne => hC _ x.1.2 _ (of_pointCoefficient_ne_zero hne)⟩

/-- Two generators joined by strips of index zero have one parity. -/
theorem torusSign_eq_of_continuationCount {D : AnalyticDiagram X.orientation}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {x y : D.Generator} {k : ℤ}
    (h : continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 k ≠ 0) :
    torusSign D.lower D.upper y = torusSign D.lower D.upper x := by
  obtain ⟨φ, hφ, -⟩ := exists_class_of_continuationCount h
  have h1 := negOnePow_eq (x := x) (y := y) hφ
  rw [Int.negOnePow_zero] at h1
  rw [← one_mul (torusSign D.lower D.upper y.1), h1, mul_assoc, Int.units_mul_self, mul_one]

/-- **Triangle maps of the upper circles.** -/
theorem keepsParity_of_isUpperChainMap
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hφ : IsUpperChainMap n n' σ φ) (hm : InducesOnHomology φ m) : KeepsParity m := by
  classical
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, ⟨θ, hθ⟩, hfam⟩ := hφ.exists_path
  obtain ⟨K, e⟩ := FloerTheory.TriangleEdges.exists_family (hfam θ hθ)
  obtain ⟨hone, M, d, hM, hθM, -⟩ := hθ
  obtain ⟨hal, -, ha, hb, hab⟩ := circles n.diagram
  obtain ⟨-, -, ha', hb', -⟩ := circles n'.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  obtain ⟨C₁, h₁⟩ := exists_torusSign_eq_of_isTorsionDegree hb hc σ.transverse_upper hone hM hθM
  obtain ⟨C₂, h₂⟩ := exists_torusSign_of_carries ha hc ha' hb'
    (.of_piece (e := σ.surfaceEquiv.toOpenPartialHomeomorph) σ.holomorphic.1.mdifferentiableOn hal
      σ.third_isSmoothEmbedding ha.disjoint hc.disjoint σ.transverse_lower (fun _ _ => trivial)
      fun _ _ => trivial) σ.lower_eq σ.upper_eq
  refine keepsParity_of_levelMap e hm ⟨C₂ * C₁, fun x y k hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  rw [ite_eq_right_iff, not_forall] at hv
  obtain ⟨hcv, hv⟩ := hv
  obtain ⟨q, hq, hqn⟩ := exists_mem_support_of_sum_ne_zero hv
  obtain ⟨ψ, hψ, -⟩ := exists_class_of_triangleLevelCount hqn
  have h3 := negOnePow_eq_torusSign_triangle ha hb hc hab σ.transverse_upper σ.transverse_lower hψ
  rw [Int.negOnePow_zero, h₁ q hq] at h3
  rw [h₂ _ v.2 _ hcv, mul_assoc, mul_comm C₁, ← one_mul (torusSign _ _ v.1), h3, mul_assoc,
    Int.units_mul_self, mul_one]

/-- **Triangle maps of the lower circles.** -/
theorem keepsParity_of_isLowerChainMap
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (hφ : IsLowerChainMap n n' σ φ) (hm : InducesOnHomology φ m) : KeepsParity m := by
  classical
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, ⟨θ, hθ⟩, hfam⟩ := hφ.exists_path
  obtain ⟨K, e⟩ := FloerTheory.TriangleEdges.exists_family (hfam θ hθ)
  obtain ⟨hone, M, d, hM, hθM, -⟩ := hθ
  obtain ⟨-, hau, ha, hb, hab⟩ := circles n.diagram
  obtain ⟨-, -, ha', hb', -⟩ := circles n'.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hca : Crosses σ.third n.diagram.lower := Duality.crosses_symm σ.transverse_lower
  have hcb : Crosses σ.third n.diagram.upper := Duality.crosses_symm σ.transverse_upper
  obtain ⟨C₁, h₁⟩ := exists_torusSign_eq_of_isTorsionDegree hc ha hca hone hM hθM
  obtain ⟨C₂, h₂⟩ := exists_torusSign_of_carries hc hb ha' hb'
    (.of_piece (e := σ.surfaceEquiv.toOpenPartialHomeomorph) σ.holomorphic.1.mdifferentiableOn
      σ.third_isSmoothEmbedding hau hc.disjoint hb.disjoint hcb (fun _ _ => trivial)
      fun _ _ => trivial) σ.lower_eq σ.upper_eq
  refine keepsParity_of_levelMap e hm ⟨C₂ * C₁, fun x y k hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  rw [ite_eq_right_iff, not_forall] at hv
  obtain ⟨hcv, hv⟩ := hv
  obtain ⟨q, hq, hqn⟩ := exists_mem_support_of_sum_ne_zero hv
  obtain ⟨ψ, hψ, -⟩ := exists_class_of_triangleLevelCount hqn
  have h3 := negOnePow_eq_torusSign_triangle hc ha hb hca hab hcb hψ
  rw [Int.negOnePow_zero, h₁ q hq] at h3
  rw [h₂ _ v.2 _ hcv, mul_assoc, ← one_mul (torusSign _ _ v.1), h3, mul_assoc, Int.units_mul_self,
    mul_one]

/-- **Stabilisation maps.** -/
theorem keepsParity_of_isStabilisationChainMap {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} (hlong : IsLongNeck K ε s J')
    (hφ : IsStabilisationChainMap n n' K ε J' φ) (hm : InducesOnHomology φ m) :
    KeepsParity m := by
  obtain ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg, hhom⟩ := hφ
  obtain ⟨c, hc, -⟩ := exists_bijective_continuationChainMap hlong hL hreg
  obtain rfl := (inducesOnHomology_of_areHomotopic hm hhom).unique (hc.comp hσ)
  obtain ⟨C, hC⟩ := exists_torusSign_of_appendsCrossing hlong.1.1 hp
  refine ShiftsParts.comp (shiftsParts_of_levelMap
    (continuationChainMap_eq_levelMap n'.diagram .hat s L ▸ hc) ⟨1, fun x y k hne => ?_⟩)
    (shiftsParts_of_levelMap hσ ⟨C, fun x y k hne => hC x.1 y.1 (of_pointCoefficient_ne_zero hne)⟩)
  exact (torusSign_eq_of_continuationCount hne).trans (one_mul _).symm

/-- **The maps of hat groups that naturality maps induce** keep the parity. -/
theorem keepsParity_of_isNaturalityMap (h : IsNaturalityMap n n' φ) (hm : InducesOnHomology φ m) :
    KeepsParity m := by
  induction h with
  | refl n =>
    obtain rfl := hm.unique .id
    exact .id fun _ _ => rfl
  | @lower n n' σ φ hφ => exact keepsParity_of_isLowerChainMap hφ hm
  | @upper n n' σ φ hφ => exact keepsParity_of_isUpperChainMap hφ hm
  | @stabilisation n n' K hs hK ε J' stretched long φ hφ =>
    exact keepsParity_of_isStabilisationChainMap long hφ hm
  | @diffeomorphism n n' d hd h hh φ hφ =>
    obtain ⟨hal, hau, ha, hb, hab⟩ := circles n.diagram
    exact keepsParity_of_carries hh.1 (.of_piece (e := h.toOpenPartialHomeomorph)
      hh.2.1.mdifferentiableOn hal hau ha.disjoint hb.disjoint hab (fun _ _ => trivial)
      fun _ _ => trivial) hφ hm
  | @continuation n J hJ φ hφ =>
    obtain ⟨-, -, T, K, -, -, e⟩ := hφ
    exact keepsParity_of_levelMap (n := n) (n' := { n with path := J, mem_generic := hJ })
      (continuationChainMap_eq_levelMap n.diagram .hat s K ▸ e) hm ⟨1, fun x y k hne =>
        (torusSign_eq_of_continuationCount hne).trans (one_mul _).symm⟩
  | @perturbation n n' hp h hh φ hφ =>
    exact keepsParity_of_carries hh (.of_inclusion hh.1 (by simpa using hh.2.1.symm)
      (by simpa using hh.2.2.1.symm) (hh.2.2.2.1.trans rfl)) hφ hm
  | @symm n n' φ _ ψ hψ ih =>
    obtain ⟨m', hm'⟩ := exists_inducesOnHomology hψ.1.2 hψ.1.1
    have h1 : m ∘ₗ m' = LinearMap.id :=
      (inducesOnHomology_of_areHomotopic (hm.comp hm') hψ.2.2.1).unique .id
    have h2 : m' ∘ₗ m = LinearMap.id :=
      (inducesOnHomology_of_areHomotopic (hm'.comp hm) hψ.2.2.2).unique .id
    exact ShiftsParts.symm (m := .ofLinearMap m' m h2 h1) (ih hm')
  | @trans n n' n'' φ φ' h h' ih ih' =>
    have hφ := ((hasNaturalityMaps s).areHomotopic _ _ _ _ h h).1
    have hφ' := ((hasNaturalityMaps s).areHomotopic _ _ _ _ h' h').1
    obtain ⟨m₁, h₁⟩ := exists_inducesOnHomology hφ.2 hφ.1
    obtain ⟨m₂, h₂⟩ := exists_inducesOnHomology hφ'.2 hφ'.1
    obtain rfl := hm.unique (h₂.comp h₁)
    exact (ih' h₂).comp (ih h₁)

end RefinedNotions.OpenBookClass

end
