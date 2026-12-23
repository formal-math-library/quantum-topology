/-
An injective map of a two-handle turned around carries the generator of the plus group to that of
the other manifold.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InjectiveHat
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.GeneratorLimit
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ModelTriples

/-!
# Injective maps of two-handles turned around

The map of a two-handle turned around comes from the triangles of a triple diagram with one top
generator.  These triangles give a chain map of every flavour and multiply the signs of all
generators by one sign.  So when the map of the hat groups is injective, it carries a homogeneous
generator of the plus group that is not zero to a homogeneous class that is not zero in the plus
group of the other manifold.  If the value lies in the part of one class whose plus group has two
elements, it is the homogeneous generator of this part.

## Main results

* `RefinedNotions.ClosedTwist.eq_of_injective`: the algebra, for matrices of counts over the field of
  two elements.
* `RefinedNotions.ClosedTwist.exists_torusSign_of_triangle`: the triangles multiply the signs by one
  sign.
* `RefinedNotions.ClosedTwist.eq_of_isMap_of_injective`: the value at the generator.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open HeegaardFloer.AnalyticDiagram FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open HeegaardFloer.MaslovParity FloerTheory.ConjugationDegree StatementNotions StatementNotions.StepParity
open StatementNotions.TorusSigns RefinedNotions.OpenBookClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

open private commute_hat_plus from Canon.Lemmas.RefinedNotions.ClosedTwist.InjectiveHat

noncomputable section

namespace RefinedNotions.ClosedTwist

section Classes

variable {G G' G₁ : Type*} {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
  {c₁ : G₁ → G₁ → ℤ → ZMod 2} {ν : G₁ → G'} {f : G → G' → ℤ → ZMod 2}

/-- The inclusion of the level zero on a generator. -/
private theorem hatPlus_single_level {R H : Type*} [CommRing R] (p : H × Flavour.hat.levels) (r : R)
    (h : (p.2 : ℤ) + 0 ∈ Flavour.plus.levels) :
    hatPlus R H (Finsupp.single p r) = Finsupp.single (p.1, ⟨(p.2 : ℤ) + 0, h⟩) r := by
  first
  | refine Eq.trans (Finsupp.linearCombination_single ..) ?_
    rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]
  | have h0 : (p.2 : ℤ) ∈ Flavour.plus.levels := by rwa [add_zero] at h
    have e : (⟨(p.2 : ℤ) + 0, h⟩ : Flavour.plus.levels) = ⟨p.2, h0⟩ := Subtype.ext (add_zero _)
    rw [e]
    first
    | exact Finsupp.mapDomain_single
    | refine Eq.trans (Finsupp.linearCombination_single ..) ?_
      first
      | rw [dif_pos h0, Finsupp.smul_single, smul_eq_mul, mul_one]
      | rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The inclusion of the level zero and that of some generators. -/
theorem hatPlus_chainsOn {R : Type*} [CommRing R] (v : G₁ × Flavour.hat.levels →₀ R) :
    hatPlus R G' (chainsOn R Flavour.hat.levels ν v) =
      chainsOn R Flavour.plus.levels ν (hatPlus R G₁ v) := by
  have key : hatPlus R G' ∘ₗ chainsOn R Flavour.hat.levels ν =
      chainsOn R Flavour.plus.levels ν ∘ₗ hatPlus R G₁ := by
    refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
    have hi : (i : ℤ) + 0 ∈ Flavour.plus.levels := (add_zero (i : ℤ)).ge.trans' (le_of_eq i.2.symm)
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Prod.map_apply, id_eq]
    rw [hatPlus_single_level (x, i) r hi, Finsupp.mapDomain_single]
    exact hatPlus_single_level (ν x, i) r hi
  exact LinearMap.congr_fun key v

/-- **Injective maps of hat groups** that come from a matrix of counts.  They carry a homogeneous
generator of the plus group to the homogeneous generator of a direct summand, if the value lies in
this summand. -/
theorem eq_of_injective [Finite G] [Finite G'] (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (hsq' : levelDifferential c' Flavour.plus.levels ∘ₗ
      levelDifferential c' Flavour.plus.levels = 0)
    (hν : Injective ν) (hcν : ∀ x y i, c' (ν x) (ν y) i = c₁ x y i)
    (h0 : ∀ x, ∀ z ∉ range ν, ∀ i, c' (ν x) z i = 0 ∧ c' z (ν x) i = 0)
    (hf0 : ∀ x y n, n < 0 → f x y n = 0)
    (hf : IsEquivariantChainMap (lowerLevel (ZMod 2) G _) (levelDifferential c Flavour.plus.levels)
      (lowerLevel (ZMod 2) G' _) (levelDifferential c' Flavour.plus.levels)
      (levelMap f Flavour.plus.levels))
    {μ : levelHomology c Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c' Flavour.hat.levels}
    (hμ : InducesOnHomology (levelMap f Flavour.hat.levels) μ) (hi : Injective μ)
    {ι : levelHomology c₁ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c' Flavour.hat.levels}
    (hι : InducesOnHomology (chainsOn (ZMod 2) Flavour.hat.levels ν) ι)
    {p : G → ℤˣ} {p' : G' → ℤˣ} (hp' : ∀ x y n, c' x y n ≠ 0 → p' y = -p' x) {C : ℤˣ}
    (hC : ∀ x y n, f x y n ≠ 0 → p' y = C * p x) {r : G → G → Prop} (hr : ∀ x y, r x y → p x = p y)
    {r₁ : G₁ → G₁ → Prop} (hr₁ : ∀ x y, r₁ x y → p' (ν x) = p' (ν y))
    {a : levelHomology c Flavour.hat.levels} (ha : IsHomogeneousGenerator.model c r a) (ha0 : a ≠ 0)
    {b x : levelHomology c₁ Flavour.hat.levels} (hb : IsHomogeneousGenerator.model c₁ r₁ b)
    (hx : μ a = ι x) : x = b := by
  have : Finite G₁ := Finite.of_injective ν hν
  have hc₁ : ∀ x y n, n < 0 → c₁ x y n = 0 := fun x y n hn => (hcν x y n).symm.trans (hc' _ _ n hn)
  have H := fun L => isEquivariantChainMap_of_part (L := L) hν hcν h0
  obtain ⟨v, hv, rfl, hrv, hgen⟩ := (isHomogeneousGenerator_iff hc).1 ha
  -- the image of the generator is not zero in the plus homology
  have hh := hatPart_levelMap hf0
  have h1 := hatPlus_notMem_range hc hc' hsq hsq' hf (fun e he h => by
    obtain ⟨hw, e1⟩ := hμ.2.2 e ((mem_stableCycles (commute_hat_plus hc).1).2 he)
    refine (cycleClass_eq_zero (commute_hat_plus hc).1 (hv := he)).1 (hi ?_)
    refine e1.trans (((cycleClass_eq_zero (commute_hat_plus hc').1
      (hv := (mem_stableCycles (commute_hat_plus hc').1).1 hw)).2 ?_).trans (map_zero μ).symm)
    rwa [hh] at h) hv (fun h => ha0 ((cycleClass_eq_zero _ (hv := hv)).2 h)) hgen
  rw [hh] at h1
  set w := levelMap f Flavour.hat.levels v with hw
  -- its part in the generators of the second group is homologous to the cycle of the value
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ := (Module.AEval'.of _).surjective u
  obtain ⟨hw', e1⟩ := hμ.2.2 v ((mem_stableCycles (commute_hat_plus hc).1).2 hv)
  obtain ⟨hu', e2⟩ := hι.2.2 u hu
  obtain ⟨y, hy⟩ := PolynomialHomology.sub_mem_range (commute_hat_plus hc').1
    (hv := (mem_stableCycles (commute_hat_plus hc').1).1 hw')
    (hw := (mem_stableCycles (commute_hat_plus hc').1).1 hu') (e1.symm.trans (hx.trans e2))
  have hpart : ∀ t, partOn (ZMod 2) Flavour.hat.levels hν (levelDifferential c' _ t) =
      levelDifferential c₁ _ (partOn (ZMod 2) Flavour.hat.levels hν t) :=
    LinearMap.congr_fun (H Flavour.hat.levels).2.2
  have hchain : ∀ {L : Set ℤ} (t), chainsOn (ZMod 2) L ν (levelDifferential c₁ L t) =
      levelDifferential c' L (chainsOn (ZMod 2) L ν t) := fun {L} =>
    LinearMap.congr_fun (H L).1.2
  have hξ : levelDifferential c₁ Flavour.hat.levels (partOn (ZMod 2) Flavour.hat.levels hν y) =
      partOn (ZMod 2) Flavour.hat.levels hν w - u := by
    rw [← hpart, hy, map_sub]
    exact congrArg _ (LinearMap.congr_fun (partOn_comp_chainsOn hν) u)
  have hξ0 : levelDifferential c₁ Flavour.hat.levels
      (partOn (ZMod 2) Flavour.hat.levels hν w) = 0 := by
    rw [← hpart, (mem_stableCycles (commute_hat_plus hc').1).1 hw', map_zero]
  set ξ := partOn (ZMod 2) Flavour.hat.levels hν w
  -- so this part is not zero in the plus homology, which is that of the generator
  have h2 : hatPlus (ZMod 2) G₁ ξ ∉
      LinearMap.range (levelDifferential c₁ Flavour.plus.levels) := by
    rintro ⟨t, ht⟩
    refine h1 ⟨chainsOn (ZMod 2) Flavour.plus.levels ν t + hatPlus (ZMod 2) G'
      (y - chainsOn (ZMod 2) Flavour.hat.levels ν (partOn (ZMod 2) Flavour.hat.levels hν y)), ?_⟩
    rw [map_add, ← hchain, ht, ← hatPlus_levelDifferential hc', map_sub, ← hchain, hξ, hy,
      ← hatPlus_chainsOn, ← map_add]
    congr 1
    rw [map_sub]
    abel
  obtain ⟨z, hz, rfl, hrz, hgz⟩ := (isHomogeneousGenerator_iff hc₁).1 hb
  have h3 : hatPlus (ZMod 2) G₁ z - hatPlus (ZMod 2) G₁ ξ ∈
      LinearMap.range (levelDifferential c₁ Flavour.plus.levels) := by
    obtain ⟨k, hk⟩ := hgz (hatPlus (ZMod 2) G₁ ξ) (by
      rw [← hatPlus_levelDifferential hc₁, hξ0, map_zero])
    obtain rfl | rfl : k = 0 ∨ k = 1 := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k
    · exact absurd (by simpa using hk) h2
    · rw [← neg_sub]
      exact neg_mem (by simpa using hk)
  -- both are homogeneous, so they are equal
  refine eq_of_isHomogeneousGenerator (p := fun x => p' (ν x)) hc₁
    (fun x y n h => hp' _ _ n ((hcν x y n).trans_ne h)) ?_
    (r := fun x y => p' (ν x) = p' (ν y)) (fun _ _ => id) ((isHomogeneousGenerator_iff hc₁).2
      ⟨ξ, hξ0, cycleClass_eq _ (hw := (mem_stableCycles (commute_hat_plus hc₁).1).1 hu) ⟨_, hξ⟩,
        fun q hq q' hq' => ?_, fun t ht => ?_⟩) ((isHomogeneousGenerator_iff hc₁).2
          ⟨z, hz, rfl, fun q hq q' hq' => hr₁ _ _ (hrz q hq q' hq'), hgz⟩)
  · refine LinearMap.ext fun t => ?_
    have h4 := LinearMap.congr_fun
      (partOn_comp_chainsOn (R := ZMod 2) (L := Flavour.plus.levels) hν)
    refine (h4 _).symm.trans ?_
    rw [LinearMap.comp_apply, hchain, hchain]
    exact (congrArg _ (LinearMap.congr_fun hsq' _)).trans (map_zero _)
  · have key : ∀ q ∈ ξ.support, ∃ x ∈ v.support, p' (ν q.1) = C * p x.1 := fun q hq => by
      have h4 : ξ q ≠ 0 := Finsupp.mem_support_iff.1 hq
      change w (ν q.1, q.2) ≠ 0 at h4
      rw [hw, levelMap_apply (isSummable_hat f)] at h4
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
      exact ⟨x, hx, hC _ _ _ (right_ne_zero_of_mul hne)⟩
    obtain ⟨x, hx, h4⟩ := key q hq
    obtain ⟨x', hx', h5⟩ := key q' hq'
    rw [h4, h5, hr _ _ (hrv x hx x' hx')]
  · obtain ⟨k, hk⟩ := hgz t ht
    refine ⟨k, ?_⟩
    have h4 := add_mem hk (Submodule.smul_mem _ k h3)
    rwa [smul_sub, sub_add_sub_cancel] at h4

end Classes

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c}

/-- **The triangles of a two-handle turned around** change the signs of all generators alike, up to
those of the middle corner. -/
theorem exists_torusSign_of_triangle {D₀ : AnalyticDiagram (reversed X₀).orientation}
    {J₀ : D₀.StructurePath} {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ C : ℤˣ, ∀ {x : D₀.Generator} {q : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third))}
      {v : ↥(torus (range ∘ D₀.lower) ∩ torus (range ∘ σ.third))} {y : D.Generator}
      {ψ : TriangleClass (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper))
        (torus (range ∘ σ.third)) (x : D₀.SymProduct) q v},
      IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ 0 →
        Carries σ.surfaceEquiv.1 v.1 y.1 → torusSign D.lower D.upper y =
          C * torusSign D₀.upper σ.third q * torusSign D₀.lower D₀.upper x := by
  obtain ⟨hal, -, ha, hb, hab⟩ := circles D₀
  obtain ⟨-, -, ha', hb', -⟩ := circles D
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  obtain ⟨hl, hu, -, -, -, hσ, -⟩ := σ.surfaceEquiv.2.1
  obtain ⟨C, h₂⟩ := exists_torusSign_of_carries ha hc ha' hb'
    (.of_piece (e := σ.surfaceEquiv.1.toOpenPartialHomeomorph) hσ.mdifferentiableOn hal
      σ.third_isSmoothEmbedding ha.disjoint hc.disjoint σ.transverse_lower (fun _ _ => trivial)
      fun _ _ => trivial) hl hu
  refine ⟨C, fun {x q v y ψ} hψ hv => ?_⟩
  have h3 := negOnePow_eq_torusSign_triangle ha hb hc hab σ.transverse_upper σ.transverse_lower hψ
  rw [Int.negOnePow_zero] at h3
  rw [h₂ _ v.2 _ hv, ← one_mul (torusSign _ _ v.1), h3, mul_assoc _ _ (torusSign _ _ v.1),
    Int.units_mul_self, mul_one, mul_comm (torusSign _ _ x.1), mul_assoc]

/-- The triangles of regular data change the signs of all generators alike. -/
theorem exists_torusSign_of_coefficient {D₀ : AnalyticDiagram (reversed X₀).orientation}
    {J₀ : D₀.StructurePath} {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {J₂ θ L}
    (hL : IsTurnedTriangle σ hd J₂ θ L) (G₀ : Set D₀.Generator) (G : Set D.Generator) :
    ∃ C : ℤˣ, ∀ (x : G₀) (y : G) i, σ.coefficient L θ G₀ G x y i ≠ 0 →
      torusSign D.lower D.upper y.1 = C * torusSign D₀.lower D₀.upper x.1 := by
  classical
  obtain ⟨hone, M, d, hM, hθM, -⟩ := hL.top
  obtain ⟨-, -, -, hb, -⟩ := circles D₀
  obtain ⟨C₁, h₁⟩ := exists_torusSign_eq_of_isTorsionDegree hb
    (Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint)
    σ.transverse_upper hone hM hθM
  obtain ⟨C, hC⟩ := exists_torusSign_of_triangle σ
  refine ⟨C * C₁, fun x y i hne => ?_⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  rw [ite_eq_right_iff, not_forall] at hv
  obtain ⟨hcv, hv⟩ := hv
  obtain ⟨q, hq, hqn⟩ := exists_mem_support_of_sum_ne_zero hv
  obtain ⟨ψ, hψ, -⟩ := exists_class_of_triangleLevelCount hqn
  exact h₁ q hq ▸ hC hψ hcv

variable {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}

/-- The square of the differential of all generators is zero in the plus flavour. -/
theorem levelDifferential_comp_self (hadm : ∀ t, n.diagram.IsAdmissibleFor .hat t) :
    levelDifferential (twoCoefficient n.diagram n.path univ) Flavour.plus.levels ∘ₗ
      levelDifferential (twoCoefficient n.diagram n.path univ) Flavour.plus.levels = 0 := by
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram x.1
  have h1 := LinearMap.congr_fun (isEquivariantChainMap_of_part (L := Flavour.plus.levels)
    (c := twoCoefficient n.diagram n.path (n.diagram.spinGenerators t))
    (c' := twoCoefficient n.diagram n.path univ) (injective_member (withClass n (hadm t)))
    (fun _ _ _ => rfl) fun x _ hz => levelCount_member (withClass n (hadm t)) x hz).1.2
  have h2 := LinearMap.congr_fun (FloerTheory.GenericPaths.chainDifferential_mul_self
    (plusVertex (withClass n (hadm t)))) (Finsupp.single (⟨x.1, ht⟩, i) r)
  have e : chainsOn (ZMod 2) Flavour.plus.levels (member (withClass n (hadm t)))
      (Finsupp.single (⟨x.1, ht⟩, i) r) = Finsupp.single (x, i) r := Finsupp.mapDomain_single
  refine (congrArg _ e.symm).trans ((congrArg (levelDifferential (twoCoefficient n.diagram n.path
    univ) Flavour.plus.levels) (h1 _).symm).trans ((h1 _).symm.trans ((congrArg
      (chainsOn (ZMod 2) Flavour.plus.levels (member (withClass n (hadm t)))) h2).trans
        (map_zero _))))

/-- **Injective maps of two-handles turned around** carry the generator of the plus group of a class
to that of a class of the other manifold, if the value lies in the part of this class. -/
theorem eq_of_isMap_of_injective (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
    {μ} (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ) (hi : Injective μ) {a : n₀.floerGroup}
    (ha : IsPlusGenerator n₀.path (n₀.diagram.spinGenerators k) a) (h0 : a ≠ 0)
    {b x : n.floerGroup} (hb : IsPlusGenerator n.path (n.diagram.spinGenerators s) b)
    (hx : μ a = (homologyFunctor (ZMod 2)).map (inclusion n) x) : x = b := by
  have := AnalyticBridge.finite_generator n₀.diagram
  have := AnalyticBridge.finite_generator n.diagram
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle σ) n₀.mem_generic
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle' σ) n.mem_generic
  have hcl := HeegaardFloer.isClassClosed_spinGenerators (pos_of_turnedTwoHandle σ) k
  obtain ⟨J₂, θ, L, hL, hind⟩ := exists_turnedTriangles σ hJ₀ hJ hμ
  have hf := hL.isEquivariantChainMap σ hJ₀ hJ hcl (f := .plus)
    fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  obtain ⟨C, hC⟩ := exists_torusSign_of_coefficient σ hL (n₀.diagram.spinGenerators k) univ
  obtain ⟨ι, hι⟩ := exists_carriesCycles (C := vertexComplex n) (C' := totalComplex n)
    (isEquivariantChainMap_member n).1
  have e : (homologyFunctor (ZMod 2)).map (inclusion n) x = ι x := congrArg (fun g => g x)
    (homologyFunctor_map_homMk (C := vertexComplex n) (C' := totalComplex n) hι _)
  exact eq_of_injective (c := twoCoefficient n₀.diagram n₀.path (n₀.diagram.spinGenerators k))
    (c' := twoCoefficient n.diagram n.path univ) (fun _ _ _ h => if_pos h)
    (fun _ _ _ h => if_pos h)
    (FloerTheory.GenericPaths.chainDifferential_mul_self (plusVertex n₀))
    (levelDifferential_comp_self (isAdmissibleFor_hat (isAdmissible_turned σ).2))
    (injective_member n) (fun _ _ _ => rfl) (fun x _ hz => levelCount_member n x hz)
    (hL.coefficient_of_neg σ hcl) hf hind hi
    ⟨(isEquivariantChainMap_member n).1.2, (isEquivariantChainMap_member n).1.1, hι⟩
    (p := fun x => torusSign n₀.diagram.lower n₀.diagram.upper x.1)
    (p' := fun x => torusSign n.diagram.lower n.diagram.upper x.1) (fun _ _ _ => torusSign_eq_neg)
    hC (fun _ _ => torusSign_eq_of_sameDegree) (fun _ _ => torusSign_eq_of_sameDegree) ha h0 hb
    (hx.trans e)

end RefinedNotions.ClosedTwist

end
