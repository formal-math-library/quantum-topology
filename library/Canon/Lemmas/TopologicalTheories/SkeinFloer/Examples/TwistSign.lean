/-
The twist by spin structures: no generating section where the orienting form changes sign.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PulledGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.PointGenerator

/-!
# A twisted pair has no constant perverse sheaf

Suppose two open pieces of a clean intersection carry orienting forms which agree at one common
point and are opposite at another, both reached in the critical set of one family through connected
parts over the pieces.  Then a complex whose cohomology sheaf in the degree of the vanishing cycles
has a section generating every stalk, as a shifted constant sheaf has, is not the perverse sheaf
of the pair: the twist by the square roots of the ratio of the volume forms is seen.

## Main results

* `FarTopology.SkeinFloer.not_isPerverseSheafOfPair_of_sign_change`.
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite TopCat.Sheaf.Microlocal
open Matrix Set Filter AlgebraicTopology

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : PairData V} {k m : ℕ} {c : ChartFamily L} {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
  {ν ν' : V → V [⋀^Fin k]→ₗ[ℂ] ℂ}

/-- The orienting root is linear in the form at the point. -/
theorem orientingRoot_eq_mul_of_eq_smul {z : c.crit} {a : ℂ}
    (h : ν' (c.critPoint z) = a • ν (c.critPoint z)) (Y : Matrix (Fin m) (Fin L.halfDim) ℂ) :
    c.orientingRoot e ν' z Y = a * c.orientingRoot e ν z Y := by
  unfold ChartFamily.orientingRoot
  split_ifs with hY
  · simp only [ChartFamily.orientingValue, h, AlternatingMap.smul_apply, smul_eq_mul]
    ring
  · rw [mul_zero]

variable [FiniteDimensional ℂ V] {X X' : Opens L.intersection}
  (hν : IsOrientingForm L e (Subtype.val '' (X : Set L.intersection)) ν)
  (hν' : IsOrientingForm L e (Subtype.val '' (X' : Set L.intersection)) ν')
  (hclean : ∀ x ∈ X, IsCleanAt L k x.1) (hclean' : ∀ x ∈ X', IsCleanAt L k x.1)
  {z : c.crit} (hz : c.toIntersection z ∈ X) (hz' : c.toIntersection z ∈ X')

include hν hν' hclean hclean' hz hz'

/-- Forms equal at a point have the same generator there. -/
theorem pointGenerator_eq_of_eq (h : ν' (c.critPoint z) = ν (c.critPoint z)) :
    pointGenerator K e ν' z = pointGenerator K e ν z := by
  obtain ⟨D, hD, -⟩ := exists_datum_boxes K hν hclean hz
  let D' : OrientedDatum c e ν' z := ⟨D.coord, D.nhd, D.mem, D.root, D.analyticAt_coord,
    D.gen_eq, D.coord_eq_zero, D.root_sq, D.root_ne_zero, by
      rw [orientingRoot_eq_mul_of_eq_smul (ν := ν) (a := 1) (h.trans (one_smul ℂ _).symm),
        one_mul]
      exact D.root_eq⟩
  rw [← element_eq_pointGenerator K hν' hclean' hz' D', ← hD]
  rfl

/-- Forms opposite at a point have opposite generators there. -/
theorem pointGenerator_eq_neg_of_eq_neg (h : ν' (c.critPoint z) = -ν (c.critPoint z)) :
    pointGenerator K e ν' z = -pointGenerator K e ν z := by
  obtain ⟨D, hD, -⟩ := exists_datum_boxes K hν hclean hz
  let D' : OrientedDatum c e ν' z := ⟨D.coord, D.nhd, D.mem, -D.root, D.analyticAt_coord,
    D.gen_eq, D.coord_eq_zero, fun w => by simpa using D.root_sq w,
    fun w => by simpa using D.root_ne_zero w, by
      rw [orientingRoot_eq_mul_of_eq_smul (ν := ν) (a := -1) (h.trans (neg_one_smul ℂ _).symm),
        neg_one_mul]
      exact congrArg Neg.neg D.root_eq⟩
  rw [← element_eq_pointGenerator K hν' hclean' hz' D', ← hD]
  have hl : D'.localClass K = -D.localClass K :=
    sheetGenerator_neg (f := fun w : c.base => c.gen w.1)
      (φ := fun w : c.base => projectionRatio L c.map c.gen w.1)
      D.root D.root_sq D.root_ne_zero _ _ (D.coordWithin le_rfl) (D.sum_sq_coordWithin le_rfl)
  exact (congrArg (localConeClass K _ _ c.critIncl L.halfDim (degree_eq e) D.nhd (x := z) D.mem)
    hl).trans (map_neg _ _)

omit hν' hclean' hz hz' in
/-- Against the generators of an oriented piece a section has constant coefficients on connected
sets of critical points. -/
theorem exists_coefficient_of_isPreconnected {W : Set c.crit} (hW : IsPreconnected W)
    (hWX : ∀ y ∈ W, c.toIntersection y ∈ X) (hzW : z ∈ W)
    (t : ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.obj (op ⊤)) :
    ∃ a : K, ∀ y ∈ W,
      ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.germ ⊤ y (Opens.mem_top y) t =
        a • pointGenerator K e ν y := by
  let F := (c.vanishingCycles K).homology (-(k : ℤ))
  choose a ha using fun y : W =>
    (bijective_smul_pointGenerator (z := y.1) K hν hclean (hWX y.1 y.2)).2
      (F.presheaf.germ ⊤ y.1 (Opens.mem_top y.1) t)
  have := Subtype.preconnectedSpace hW
  have hloc : IsLocallyConstant a := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun y => ?_
    obtain ⟨O, hyO, s, hs⟩ :=
      exists_section_pointGenerator (z := y.1) K hν hclean (hWX y.1 y.2)
    have heq : F.presheaf.germ ⊤ y.1 (Opens.mem_top y.1) t =
        F.presheaf.germ O y.1 hyO (a y • s) := by
      rw [map_smul, hs y.1 hyO (hWX y.1 y.2)]
      exact (ha y).symm
    obtain ⟨W₀, hyW₀, _h₁, h₂, hW₀⟩ := exists_open_germ_eq _ _ heq
    refine ⟨Subtype.val ⁻¹' (W₀ : Set c.crit), W₀.isOpen.preimage continuous_subtype_val,
      hyW₀,
      fun u hu => (bijective_smul_pointGenerator (z := u.1) K hν hclean (hWX u.1 u.2)).1 ?_⟩
    refine (ha u).trans ((hW₀ u.1 hu).trans ?_)
    exact (map_smul _ _ _).trans (congrArg (a y • ·) (hs u.1 (h₂ hu) (hWX u.1 u.2)))
  refine ⟨a ⟨z, hzW⟩, fun y hy => ?_⟩
  rw [← hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hzW⟩]
  exact (ha ⟨y, hy⟩).symm

omit hz hz' in
/-- **The twist is seen**: with orienting forms equal at one point and opposite at another of two
connected sets of critical points, no section generates all stalks of a perverse sheaf of the
pair in the degree of the vanishing cycles. -/
theorem not_isPerverseSheafOfPair_of_sign_change (h2 : (2 : K) ≠ 0) {W W' : Set c.crit}
    (hW : IsPreconnected W) (hW' : IsPreconnected W') (hWX : ∀ y ∈ W, c.toIntersection y ∈ X)
    (hWX' : ∀ y ∈ W', c.toIntersection y ∈ X') {p q : c.crit} (hp : p ∈ W ∩ W')
    (hq : q ∈ W ∩ W') (hpν : ν' (c.critPoint p) = ν (c.critPoint p))
    (hqν : ν' (c.critPoint q) = -ν (c.critPoint q))
    (P : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} K)))
    (s : (P.obj.homology (-(k : ℤ))).presheaf.obj (op ⊤))
    (hs : ∀ x, Function.Bijective fun a : K =>
      a • (P.obj.homology (-(k : ℤ))).presheaf.germ ⊤ x (Opens.mem_top x) s) :
    ¬ IsPerverseSheafOfPair L K P := by
  rintro ⟨-, θ, -⟩
  let pb := TopCat.Sheaf.pullback (ModuleCat.{0} K) c.toIntersection
  let F := P.obj.homology (-(k : ℤ))
  let φ : pb.obj F ≅ (c.vanishingCycles K).homology (-(k : ℤ)) :=
    ((P.obj.sc _).mapHomologyIso pb).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors _ _).app
        ((pb.mapHomologicalComplex _).obj P.obj)).symm ≪≫
      (DerivedCategory.homologyFunctor _ _).mapIso (θ c) ≪≫
      (DerivedCategory.homologyFunctorFactors _ _).app _
  let t : ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.obj (op ⊤) :=
    φ.hom.hom.app (op ⊤) (pullSectionOn c.toIntersection F ⊤ s)
  have ht : ∀ y : c.crit, ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.germ ⊤ y
      (Opens.mem_top y) t ≠ 0 := fun y h0 => by
    have hiso : IsIso (pullbackStalkHom c.toIntersection F y ≫ (moduleStalk K y).map φ.hom) := by
      have := isIso_pullbackStalkHom c.toIntersection F y
      infer_instance
    have h1 : (pullbackStalkHom c.toIntersection F y ≫ (moduleStalk K y).map φ.hom)
        (F.presheaf.germ ⊤ (c.toIntersection y) (Opens.mem_top _) s) = 0 := by
      refine Eq.trans ?_ h0
      refine Eq.trans ?_ (moduleStalk_map_germ φ.hom ⊤ (Opens.mem_top y) _)
      exact congrArg ((moduleStalk K y).map φ.hom)
        (germ_pullSectionOn c.toIntersection F ⊤ s y (Opens.mem_top _)).symm
    have h2 := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1 (h1.trans (map_zero _).symm)
    exact one_ne_zero ((hs (c.toIntersection y)).1 (a₁ := 1) (a₂ := 0)
      ((one_smul K _).trans (h2.trans (zero_smul K _).symm)))
  obtain ⟨a, ha⟩ := exists_coefficient_of_isPreconnected K hν hclean hW hWX hp.1 t
  obtain ⟨a', ha'⟩ :=
    exists_coefficient_of_isPreconnected K hν' hclean' hW' hWX' hp.2 t
  have e₁ : a = a' := by
    refine (bijective_smul_pointGenerator (z := p) K hν hclean (hWX p hp.1)).1 ?_
    refine (ha p hp.1).symm.trans ((ha' p hp.2).trans ?_)
    rw [pointGenerator_eq_of_eq K hν hν' hclean hclean' (hWX p hp.1) (hWX' p hp.2) hpν]
  have e₂ : a = -a' := by
    refine (bijective_smul_pointGenerator (z := q) K hν hclean (hWX q hq.1)).1 ?_
    refine (ha q hq.1).symm.trans ((ha' q hq.2).trans ?_)
    rw [pointGenerator_eq_neg_of_eq_neg K hν hν' hclean hclean' (hWX q hq.1) (hWX' q hq.2) hqν,
      smul_neg]
    exact (neg_smul _ _).symm
  have h0 : a = 0 := (mul_eq_zero.1 (show (2 : K) * a = 0 by
    linear_combination e₁ + e₂)).resolve_left h2
  refine ht p ((ha p hp.1).trans ?_)
  rw [h0]
  exact zero_smul K _

end FarTopology.SkeinFloer

end
