import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes

/-!
# Sweeps along loops and linking numbers

The degree of the differences from a component is a homomorphism on the first homology of the
complement of a link. A positive meridian shows that it is the linking cocycle, so a chain bounded
by the component sweeps minus the linking cocycle along cycles and minus the linking number along
loops.

## Main results

* `Canon.FieldDegree.sweepDegree_eq_neg_linkingCocycle`
* `Canon.FieldDegree.sweepDegree_loop_eq_neg_linkingNumber`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The edge of a closed curve is a cycle of its class. -/
theorem exists_cycleClass_eq_loopHomologyClass (γ : C(Circle, X)) :
    ∃ z : singularCycles X 0,
      z.1 = SingularSimplex.toChain (Hurewicz.pathSimplex (circlePath.map γ.continuous)) ∧
      cycleClass X 0 z = loopHomologyClass γ := by
  let p : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  have hz : SingularSimplex.toChain (Hurewicz.pathSimplex p) ∈ singularCycles X 0 := by
    show singularBoundary X 0 (Canon.pathSimplex p.toContinuousMap).toChain = 0
    rw [singularBoundary_pathSimplex, show p.toContinuousMap 1 = p.toContinuousMap 0 from
      p.target.trans p.source.symm, sub_self]
  refine ⟨⟨_, hz⟩, rfl, EulerChain.homologyClassHom_injective ?_⟩
  rw [EulerChain.homologyClassHom_cycleClass]
  show _ = EulerChain.homologyClassHom (hurewiczHom _ _)
  rw [EulerSpider.homologyClassHom_hurewiczHom, Hurewicz.toOpcycles_abelianizedClass]
  rfl

namespace Link

variable (L : Link)

/-- The linking vector of a based loop in space consists of its angles. -/
theorem linkingEquiv_map_hurewiczHom (x : ↥L.complement) (g : FundamentalGroup ↥L.complement x)
    (i : Fin L.numComponents) :
    L.linkingEquiv (singularHomologyMap 1 L.complementMap (hurewiczHom x (abelianizedClass g))) i =
      (L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x g)).toAdd i := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g :=
    congrArg FundamentalGroup.fromPath hp
  have hz : SingularSimplex.toChain (Hurewicz.pathSimplex p) ∈ singularCycles ↥L.complement 0 := by
    show singularBoundary _ 0 (Canon.pathSimplex p.toContinuousMap).toChain = 0
    rw [singularBoundary_pathSimplex, show p.toContinuousMap 1 = p.toContinuousMap 0 from
      p.target.trans p.source.symm, sub_self]
  have e : hurewiczHom x (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk p))) = cycleClass _ 0 ⟨_, hz⟩ := by
    refine EulerChain.homologyClassHom_injective ?_
    rw [EulerSpider.homologyClassHom_hurewiczHom, Hurewicz.toOpcycles_abelianizedClass,
      EulerChain.homologyClassHom_cycleClass]
    rfl
  have hz' : pushChain L.complementMap 1 (SingularSimplex.toChain (Hurewicz.pathSimplex p)) ∈
      singularCycles ↥(L.sphereImage)ᶜ 0 := by
    show singularBoundary _ 0 _ = 0
    rw [← pushChain_singularBoundary,
      show singularBoundary _ 0 (SingularSimplex.toChain (Hurewicz.pathSimplex p)) = 0 from hz,
      map_zero]
  rw [e, singularHomologyMap_cycleClass L.complementMap ⟨_, hz⟩ hz', linkingEquiv_cycleClass]
  show evalChain _ (pushChain L.complementMap 1 _) = _
  rw [pushChain_toChain, evalChain_toChain]
  exact L.linkingCocycle_loop i (p.map L.complementMap.continuous)

/-- Linking with one component is the only homomorphism with its values on the meridians. -/
theorem hom_eq_linking (χ : singularHomology 1 ↥L.complement →+ ℤ) (i : Fin L.numComponents)
    {μ : Fin L.numComponents → C(Circle, ↥L.complement)}
    (hμ : ∀ j, IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ (μ j))
    (h : ∀ j, χ (loopHomologyClass (μ j)) = if j = i then 1 else 0)
    (u : singularHomology 1 ↥L.complement) :
    χ u = L.linkingEquiv (singularHomologyMap 1 L.complementMap u) i := by
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥L.complement)
  let φ : FundamentalGroup ↥L.complement x →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (χ (hurewiczHom x (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥L.complement x) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x φ
  have hv : ∀ v, χ v = ∑ j, L.linkingEquiv (singularHomologyMap 1 L.complementMap v) j *
      (k j).toAdd := by
    intro v
    obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := x)).2 v
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
    obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
    rw [show χ (hurewiczHom x (abelianizedClass g)) = (φ g).toAdd from rfl, hk g, toAdd_prod]
    exact Finset.sum_congr rfl fun j _ => by
      rw [toAdd_zpow, smul_eq_mul, linkingEquiv_map_hurewiczHom]
  have hkj : ∀ j, (k j).toAdd = if j = i then 1 else 0 := fun j => by
    classical
    rw [← h j, hv, singularHomologyMap_loopHomologyClass, L.linkingEquiv_meridian (hμ j)]
    simp [Pi.single_apply]
  rw [hv, Finset.sum_eq_single i (fun j _ hj => by rw [hkj, if_neg hj, mul_zero]) (by simp), hkj,
    if_pos rfl, mul_one]

end Link

namespace FieldDegree

/-! ### The circle and the triangle -/

/-- The unit circle as a periodic curve in the plane. -/
def circleCurve : C(ℝ, (EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun t => !₂[Real.cos (2 * π * t), Real.sin (2 * π * t)], by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop⟩

/-- The boundary of an edge is its end less its start. -/
theorem singularBoundary_edge {Y : Type} [TopologicalSpace Y] (e : SingularSimplex Y 1) :
    singularBoundary Y 0 e.toChain =
      SingularSimplex.toChain (ContinuousMap.const _ (e (stdSimplex.vertex 1)) :
          SingularSimplex Y 0) -
        SingularSimplex.toChain (ContinuousMap.const _ (e (stdSimplex.vertex 0)) :
          SingularSimplex Y 0) := by
  have h : ∀ (j : Fin 2) (k : Fin 2), j.succAbove 0 = k →
      e.face j = (ContinuousMap.const _ (e (stdSimplex.vertex k)) : SingularSimplex Y 0) := by
    rintro j k rfl
    refine ContinuousMap.ext fun t => ?_
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    simp [SingularSimplex.face, stdSimplex.map_vertex]
  rw [singularBoundary_toChain, Fin.sum_univ_two, h 0 1 rfl, h 1 0 rfl]
  simp [sub_eq_add_neg]

theorem straightSimplex_vertex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    straightSimplex v (stdSimplex.vertex i) = v i := by
  rw [straightSimplex_apply, Finset.sum_eq_single i] <;> simp +contextual

/-- The straight edge between two points of the plane. -/
def chord (p q : (EuclideanSpace ℝ (Fin 2))) : singularChains (EuclideanSpace ℝ (Fin 2)) 1 :=
  SingularSimplex.toChain (straightSimplex ![p, q])

/-- The part of a parametrised curve between two times. -/
def segmentChain {Y : Type} [TopologicalSpace Y] (G : C(ℝ, Y)) (a b : ℝ) : singularChains Y 1 :=
  pushChain G 1 (SingularSimplex.toChain (straightSimplex ![a, b]))

/-- The triangle with given times on a parametrised curve. -/
def segmentTriangle {Y : Type} [TopologicalSpace Y] (G : C(ℝ, Y)) (a b c : ℝ) :
    singularChains Y 2 :=
  pushChain G 2 (SingularSimplex.toChain (straightSimplex ![a, b, c]))

theorem segmentTriangle_mem {Y : Type} [TopologicalSpace Y] (G : C(ℝ, Y)) (a b c : ℝ) :
    segmentTriangle G a b c ∈ chainsWithin (range G) 2 :=
  pushChain_mem _ (fun t => mem_range_self t) _

theorem singularBoundary_segmentTriangle {Y : Type} [TopologicalSpace Y] (G : C(ℝ, Y))
    (a b c : ℝ) : singularBoundary Y 1 (segmentTriangle G a b c) =
      segmentChain G b c - segmentChain G a c + segmentChain G a b := by
  rw [segmentTriangle, ← pushChain_singularBoundary, singularBoundary_toChain,
    Fin.sum_univ_three]
  have hf : ∀ i : Fin 3, (straightSimplex ![a, b, c]).face i =
      straightSimplex (![a, b, c] ∘ i.succAbove) := fun i =>
    ContinuousMap.ext fun t => (straightSimplex_comp _ i.succAbove t).symm
  rw [hf, hf, hf,
    show ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] by funext k; fin_cases k <;> rfl,
    show ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] by funext k; fin_cases k <;> rfl,
    show ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] by funext k; fin_cases k <;> rfl]
  simp [segmentChain, sub_eq_add_neg]

/-- The arc of the unit circle between two angles in turns. -/
def arc (a b : ℝ) : singularChains (EuclideanSpace ℝ (Fin 2)) 1 := segmentChain circleCurve a b

/-- A cycle in an open half plane bounds off the origin. -/
theorem exists_boundary_of_halfPlane (m : (EuclideanSpace ℝ (Fin 2)))
    {z : singularChains (EuclideanSpace ℝ (Fin 2)) 1}
    (hz : z ∈ chainsWithin {x : (EuclideanSpace ℝ (Fin 2)) | 0 < inner ℝ m x} 1)
        (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 2)) 0 z = 0) :
    ∃ w ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) 2, singularBoundary
        (EuclideanSpace ℝ (Fin 2)) 1 w = z := by
  let H := {x : (EuclideanSpace ℝ (Fin 2)) | 0 < inner ℝ m x}
  have hconv : Convex ℝ H :=
    convex_halfSpace_gt (innerₛₗ ℝ m).isLinear 0
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  rcases H.eq_empty_or_nonempty with he | hne
  · have h0 : pushChain (subtypeInclusion H) 1 z' = 0 := by
      rw [← AddSubgroup.mem_bot, ← chainsWithin_empty, ← he]
      exact hz
    exact ⟨0, zero_mem _, by rw [map_zero, h0]⟩
  have : ContractibleSpace H := hconv.contractibleSpace hne
  have := subsingleton_reducedHomology_of_contractible (X := H) (n := 1)
  have hc : singularBoundary H 0 z' = 0 := pushChain_subtypeInclusion_injective H (by
    rw [pushChain_singularBoundary, hz0, map_zero])
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨z', hc⟩ : reducedCycles H _)) 0)
  exact ⟨pushChain (subtypeInclusion H) 2 w,
    pushChain_mem _ (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))))
      (fun x h => absurd x.2 (by simp [H, show (x : (EuclideanSpace ℝ (Fin 2))) = 0 from h])) _,
    by rw [← pushChain_singularBoundary, hw]⟩

theorem inner_circleCurve (a b : ℝ) :
    inner ℝ (circleCurve a) (circleCurve b) = Real.cos (2 * π * (a - b)) := by
  rw [mul_sub, Real.cos_sub]
  simp [circleCurve, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- A third of the circle and its chord differ by a boundary off the origin. -/
theorem exists_boundary_arc_sub_chord (a : ℝ) :
    ∃ w ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) 2, singularBoundary
        (EuclideanSpace ℝ (Fin 2)) 1 w =
      arc a (a + 1 / 3) - chord (circleCurve a) (circleCurve (a + 1 / 3)) := by
  let m := circleCurve (a + 1 / 6)
  have hm : ∀ u ∈ Icc a (a + 1 / 3), 0 < inner ℝ m (circleCurve u) := fun u hu => by
    rw [inner_circleCurve]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hu.2],
      by nlinarith [Real.pi_pos, hu.1]⟩
  refine exists_boundary_of_halfPlane m (sub_mem ?_ (toChain_mem_chainsOf ?_)) ?_
  · rw [arc, segmentChain, pushChain_toChain]
    refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩
    exact hm _ (straightSimplex_mem (convex_Icc _ _) (fun k => by fin_cases k <;> simp) t)
  · rintro _ ⟨t, rfl⟩
    refine straightSimplex_mem (convex_halfSpace_gt (innerₛₗ ℝ m).isLinear 0) (fun k => ?_) t
    fin_cases k
    · exact hm a ⟨le_rfl, by linarith⟩
    · exact hm _ ⟨by linarith, le_rfl⟩
  · rw [map_sub, arc, segmentChain, pushChain_toChain, chord, singularBoundary_edge,
      singularBoundary_edge]
    simp [straightSimplex_vertex]

/-- The circle and the boundary of the triangle differ by a boundary off the origin. -/
theorem exists_boundary_circle_sub_triangle :
    ∃ w ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) 2, singularBoundary
        (EuclideanSpace ℝ (Fin 2)) 1 w =
      arc 0 1 - singularBoundary (EuclideanSpace ℝ (Fin 2)) 1 triangle.toChain := by
  obtain ⟨w₀, h₀, e₀⟩ := exists_boundary_arc_sub_chord 0
  obtain ⟨w₁, h₁, e₁⟩ := exists_boundary_arc_sub_chord (1 / 3)
  obtain ⟨w₂, h₂, e₂⟩ := exists_boundary_arc_sub_chord (2 / 3)
  rw [zero_add] at e₀
  norm_num at e₁ e₂
  let p := circleCurve (2 / 3)
  let q := circleCurve 0
  have hv : ∀ k : Fin 3, triangleVertices k = circleCurve ((k : ℕ) / 3) := by
    have c1 : Real.cos (2 * π * 3⁻¹) = -1 / 2 := by
      rw [show 2 * π * 3⁻¹ = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have s1 : Real.sin (2 * π * 3⁻¹) = √3 / 2 := by
      rw [show 2 * π * 3⁻¹ = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have c2 : Real.cos (2 * π * (2 / 3)) = -1 / 2 := by
      rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    have s2 : Real.sin (2 * π * (2 / 3)) = -(√3 / 2) := by
      rw [show 2 * π * (2 / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    intro k
    ext m
    fin_cases k <;> fin_cases m <;> simp [triangleVertices, circleCurve, c1, s1, c2, s2]
  have hper : circleCurve 1 = circleCurve 0 := by
    ext m
    fin_cases m <;> simp [circleCurve]
  -- the chord back and forth
  obtain ⟨w₃, h₃, e₃⟩ := exists_boundary_of_halfPlane (circleCurve (5 / 6))
    (z := chord p q + chord q p) (by
      have hm : ∀ u ∈ ({2 / 3, 0} : Set ℝ), 0 < inner ℝ (circleCurve (5 / 6)) (circleCurve u) := by
        rintro u (rfl | rfl) <;> rw [inner_circleCurve]
        · exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        · rw [show 2 * π * (5 / 6 - 0) = 2 * π - π / 3 by ring, Real.cos_two_pi_sub,
            Real.cos_pi_div_three]
          norm_num
      refine add_mem ?_ ?_
      all_goals
        refine toChain_mem_chainsOf ?_
        rintro _ ⟨t, rfl⟩
        refine straightSimplex_mem (convex_halfSpace_gt (innerₛₗ ℝ _).isLinear 0) (fun k => ?_) t
        fin_cases k <;> exact hm _ (by simp))
    (by
      rw [map_add, chord, chord, singularBoundary_edge, singularBoundary_edge]
      simp [straightSimplex_vertex])
  have hT : ∀ a b c, segmentTriangle circleCurve a b c ∈ chainsWithin
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) 2 :=
    fun a b c => chainsWithin_mono (by
      rintro _ ⟨t, rfl⟩ h
      have := inner_circleCurve t t
      rw [show circleCurve t = 0 from h] at this
      simp at this) (segmentTriangle_mem _ a b c)
  have htri : singularBoundary (EuclideanSpace ℝ (Fin 2)) 1 triangle.toChain =
      chord (circleCurve (1 / 3)) p - chord q p + chord q (circleCurve (1 / 3)) := by
    have hf : ∀ i : Fin 3, triangle.face i = straightSimplex (triangleVertices ∘ i.succAbove) :=
      fun i => ContinuousMap.ext fun t => (straightSimplex_comp _ i.succAbove t).symm
    rw [singularBoundary_toChain, Fin.sum_univ_three, hf, hf, hf,
      show triangleVertices ∘ (0 : Fin 3).succAbove = ![circleCurve (1 / 3), p] by
        funext k; fin_cases k <;> simp [hv, p],
      show triangleVertices ∘ (1 : Fin 3).succAbove = ![q, p] by
        funext k; fin_cases k <;> simp [hv, p, q],
      show triangleVertices ∘ (2 : Fin 3).succAbove = ![q, circleCurve (1 / 3)] by
        funext k; fin_cases k <;> simp [hv, q, Fin.succAbove]]
    simp [chord, sub_eq_add_neg]
  refine ⟨w₀ + w₁ + w₂ + w₃ - segmentTriangle circleCurve 0 (2 / 3) 1 -
      segmentTriangle circleCurve 0 (1 / 3) (2 / 3),
    sub_mem (sub_mem (add_mem (add_mem (add_mem h₀ h₁) h₂) h₃) (hT _ _ _)) (hT _ _ _), ?_⟩
  rw [map_sub, map_sub, map_add, map_add, map_add, e₀, e₁, e₂, e₃,
    singularBoundary_segmentTriangle, singularBoundary_segmentTriangle, htri, hper]
  simp only [p, q, arc]
  abel

/-! ### The degree of the differences on homology -/

/-- A periodic curve over one period, as an edge. -/
def curveEdge (γ : ℝ → (EuclideanSpace ℝ (Fin 3))) (hγ : Continuous γ) : SingularSimplex
    (EuclideanSpace ℝ (Fin 3)) 1 :=
  Canon.pathSimplex ⟨fun t => γ (t : ℝ), hγ.comp continuous_subtype_val⟩

theorem curveEdge_mem {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} (hγ : Continuous γ) :
    (curveEdge γ hγ).toChain ∈ chainsWithin (range γ) 1 :=
  toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; exact mem_range_self _)

theorem singularBoundary_curveEdge {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0
        (curveEdge γ hγ).toChain = 0 := by
  rw [curveEdge, singularBoundary_pathSimplex]
  simp [show γ 1 = γ 0 by simpa using hp 0]

theorem curveEdge_shift_eq (G : C(ℝ, (EuclideanSpace ℝ (Fin 3)))) (c : ℝ)
    {δ : ℝ → (EuclideanSpace ℝ (Fin 3))} (hδ : Continuous δ)
    (h : ∀ t, δ t = G (t + c)) : (curveEdge δ hδ).toChain = segmentChain G c (1 + c) := by
  rw [segmentChain, pushChain_toChain]
  refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
  show δ (t 1) = G (straightSimplex ![c, 1 + c] t)
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at hs
  rw [h, straightSimplex_apply, Fin.sum_univ_two]
  refine congrArg G ?_
  simp
  linear_combination -c * hs

theorem segmentChain_add_period (G : C(ℝ, (EuclideanSpace ℝ (Fin 3)))) (hp : Function.Periodic G 1)
    (a b : ℝ) :
    segmentChain G (1 + a) (1 + b) = segmentChain G a b := by
  rw [segmentChain, segmentChain, pushChain_toChain, pushChain_toChain]
  refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
  show G (straightSimplex ![1 + a, 1 + b] t) = G (straightSimplex ![a, b] t)
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at hs
  rw [← hp (straightSimplex ![a, b] t), straightSimplex_apply, straightSimplex_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  refine congrArg G ?_
  simp
  linear_combination hs

/-- A curve moved along its period has a homologous edge. -/
theorem exists_boundary_curveEdge_shift {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (a : ℝ) (ha : Continuous fun t => γ (t + a)) :
    ∃ w ∈ chainsWithin (range γ) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w =
      (curveEdge (fun t => γ (t + a)) ha).toChain - (curveEdge γ hγ).toChain := by
  let G : C(ℝ, (EuclideanSpace ℝ (Fin 3))) := ⟨γ, hγ⟩
  refine ⟨segmentTriangle G 0 a (1 + a) - segmentTriangle G 0 1 (1 + a),
    sub_mem (segmentTriangle_mem G _ _ _) (segmentTriangle_mem G _ _ _), ?_⟩
  rw [curveEdge_shift_eq G a ha fun _ => rfl,
    curveEdge_shift_eq G 0 hγ fun t => congrArg γ (add_zero t).symm, map_sub,
    singularBoundary_segmentTriangle, singularBoundary_segmentTriangle, add_zero,
    show segmentChain G 1 (1 + a) = segmentChain G 0 a by
      simpa using segmentChain_add_period G hp 0 a]
  abel

variable (L : Link) (i : Fin L.numComponents)

/-- The differences of a component from a cycle in the complement. -/
theorem differenceChain_component (z : singularCycles ↥L.complement 0) :
    differenceChain (curveEdge (L.curve i) (L.smooth i).continuous).toChain
        (pushChain (subtypeInclusion L.complement) 1 z.1) ∈ chainsWithin
            ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
          (differenceChain (curveEdge (L.curve i) (L.smooth i).continuous).toChain
        (pushChain (subtypeInclusion L.complement) 1 z.1)) = 0 := by
  refine ⟨differenceChain_mem (curveEdge_mem _) (pushChain_mem _ (fun x => ?_) _),
    singularBoundary_differenceChain (singularBoundary_curveEdge _ (L.periodic i)) ?_⟩
  · rintro ⟨t, ht⟩
    exact x.2 (mem_iUnion.2 ⟨i, t, ht⟩)
  · rw [← pushChain_singularBoundary, show singularBoundary _ 0 z.1 = 0 from z.2, map_zero]

/-- The degree of the differences of a component from cycles in the complement. -/
def differenceDegree : singularCycles ↥L.complement 0 →+ ℤ :=
  AddMonoidHom.mk' (fun z => sphereDegree
      (differenceChain (curveEdge (L.curve i) (L.smooth i).continuous).toChain
        (pushChain (subtypeInclusion L.complement) 1 z.1)))
    fun x y => by
      show sphereDegree (differenceChain _ (pushChain _ 1 (x.1 + y.1))) = _
      rw [map_add, map_add]
      exact sphereDegree_add (differenceChain_component L i x).1 (differenceChain_component L i x).2
        (differenceChain_component L i y).1 (differenceChain_component L i y).2

/-- It is zero on boundaries. -/
theorem ker_cycleClass_le :
    (cycleClass ↥L.complement 0).ker ≤ (differenceDegree L i).ker := by
  intro z hz
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff z).1 hz
  show sphereDegree _ = 0
  rw [← hw, pushChain_singularBoundary]
  refine sphereDegree_differenceChain_boundary (curveEdge_mem _)
    (singularBoundary_curveEdge _ (L.periodic i)) (pushChain_mem _ (fun x => ?_) _)
  rintro ⟨t, ht⟩
  exact x.2 (mem_iUnion.2 ⟨i, t, ht⟩)

/-- It is one on a positive meridian of the component and zero on those of the others. -/
theorem differenceDegree_meridian {j : Fin L.numComponents} {μ : C(Circle, ↥L.complement)}
    (hμ : IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ μ)
    {z : singularCycles ↥L.complement 0}
    (hz : z.1 = SingularSimplex.toChain (Hurewicz.pathSimplex (circlePath.map μ.continuous))) :
    differenceDegree L i z = if j = i then 1 else 0 := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hμ
  have hsm : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 fun x => (hloc x).contMDiffAt
  have hdet : 0 < (fderiv ℝ φ 0).det := by
    have h := hor 0
    rw [differential, mfderiv_eq_fderiv] at h
    exact (preservesOrientation_self_iff_det_pos _ _).1 h
  let F : C((EuclideanSpace ℝ (Fin 2)), (EuclideanSpace ℝ (Fin 3))) :=
      (⟨φ, hsm.continuous⟩ : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))).comp planeInclusion
  let γ := L.curve i
  have hγ : Continuous γ := (L.smooth i).continuous
  let l := (curveEdge γ hγ).toChain
  have hmem : ∀ k u, L.curve k u ∈ L.image := fun k u => mem_iUnion.2 ⟨k, u, rfl⟩
  have hax : ∀ x, F x ∈ L.image → x = 0 := fun x hx => by
    obtain ⟨h0, h1⟩ := (hK _).1 hx
    simp [planeInclusion] at h0 h1
    ext m
    fin_cases m <;> simp [h0, h1]
  have hF0 : F 0 = L.curve j (s 0) := by
    rw [← (hsa 0).2]
    exact congrArg φ (by ext m; fin_cases m <;> simp [planeInclusion])
  have hoffγ : MapsTo F ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) (range γ)ᶜ := fun x hx ⟨u, hu⟩ =>
    hx (hax x (hu ▸ hmem i u))
  have hcircle : pushChain (subtypeInclusion L.complement) 1 z.1 = pushChain F 1 (arc 0 1) := by
    rw [hz, pushChain_toChain, arc, segmentChain, pushChain_toChain, pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    show (μ (Circle.exp (2 * π * t 1)) : (EuclideanSpace ℝ (Fin 3))) =
      φ (planeInclusion (circleCurve (straightSimplex ![(0 : ℝ), 1] t)))
    refine (hw _).trans ?_
    rw [straightSimplex_apply, Fin.sum_univ_two]
    refine congrArg φ ?_
    ext m
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fin_cases m <;> simp [planeInclusion, circleCurve]
  obtain ⟨W, hW, hWe⟩ := exists_boundary_circle_sub_triangle
  let D := pushChain F 2 triangle.toChain
  have hD : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D ∈ chainsWithin (range γ)ᶜ 1 := by
    rw [← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin _ hoffγ singularBoundary_triangle_mem
  have hl : l ∈ chainsWithin (range γ) 1 := curveEdge_mem hγ
  have hl0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 l = 0 := singularBoundary_curveEdge hγ
      (L.periodic i)
  have hsd : differenceDegree L i z =
      sphereDegree (differenceChain l (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D)) := by
    show sphereDegree (differenceChain l (pushChain (subtypeInclusion _) 1 z.1)) = _
    have hWm := pushChain_mem_chainsWithin F hoffγ hW
    have e : pushChain F 1 (arc 0 1) =
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain F 2 W) + singularBoundary
            (EuclideanSpace ℝ (Fin 3)) 1 D := by
      rw [← pushChain_singularBoundary, ← pushChain_singularBoundary, ← map_add, hWe,
        sub_add_cancel]
    rw [hcircle, e, map_add,
      sphereDegree_add (differenceChain_mem hl (singularBoundary_mem_chainsWithin hWm))
        (singularBoundary_differenceChain hl0 (singularBoundary_boundary _))
        (differenceChain_mem hl hD)
        (singularBoundary_differenceChain hl0 (singularBoundary_boundary _)),
      sphereDegree_differenceChain_boundary hl hl0 hWm, zero_add]
  rw [hsd]
  split_ifs with hji
  swap
  · refine sphereDegree_differenceChain_boundary hl hl0 (pushChain_mem _ ?_ _)
    rintro x ⟨u, hu⟩
    have hx := hax x (hu ▸ hmem i u)
    rw [hx, hF0] at hu
    exact hji (L.eq_imp i j u (s 0) hu).1.symm
  subst hji
  -- the curve is moved so that it crosses the triangle at the middle of its period
  let a := s 0 - 1 / 2
  let γa : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun t => γ (t + a)
  have hγa : Continuous γa := hγ.comp (continuous_id.add continuous_const)
  have hpa : Function.Periodic γa 1 := fun t => by
    show γ (t + 1 + a) = γ (t + a)
    rw [add_right_comm]
    exact L.periodic j _
  have hla : (curveEdge γa hγa).toChain ∈ chainsWithin (range γ) 1 :=
    chainsWithin_mono (range_subset_iff.2 fun t => mem_range_self _) (curveEdge_mem hγa)
  have hla0 := singularBoundary_curveEdge hγa hpa
  have hDK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D ∈ chainsWithin (range γ)ᶜ 1 := hD
  obtain ⟨w, hwm, hwe⟩ := exists_boundary_curveEdge_shift hγ (L.periodic j) a hγa
  have hshift :
      sphereDegree (differenceChain (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D)
          (curveEdge γa hγa).toChain) =
      sphereDegree (differenceChain (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D) l) := by
    have hwm' : w ∈ chainsWithin ((range γ)ᶜ)ᶜ 2 := by rwa [compl_compl]
    have h1 : (curveEdge γa hγa).toChain = singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 w + l := by
      rw [hwe, sub_add_cancel]
    rw [h1, map_add, sphereDegree_add
        (differenceChain_mem hDK (singularBoundary_mem_chainsWithin hwm'))
        (singularBoundary_differenceChain (singularBoundary_boundary D)
          (singularBoundary_boundary w))
        (differenceChain_mem hDK (by rwa [compl_compl]))
        (singularBoundary_differenceChain (singularBoundary_boundary D) hl0),
      sphereDegree_differenceChain_boundary hDK (singularBoundary_boundary D) hwm', zero_add]
  rw [sphereDegree_differenceChain_symm hl hl0 hD (singularBoundary_boundary D), ← hshift]
  have hm := differenceChain_mem hDK (z := (curveEdge γa hγa).toChain) (by rwa [compl_compl])
  have hm0 := singularBoundary_differenceChain (singularBoundary_boundary D) hla0
  have hC : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (pushChain (sweepMap (curveEdge γa hγa)) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 D)) =
        -differenceChain (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 D)
            (curveEdge γa hγa).toChain := by
    rw [singularBoundary_sweep, differenceChain_toChain,
      show curveEdge γa hγa (stdSimplex.vertex 1) = curveEdge γa hγa (stdSimplex.vertex 0) by
        show γa _ = γa _
        simpa [stdSimplex.vertex] using hpa 0,
      sub_self, zero_sub]
  have hcr := chainDegree_crossing (γ := γa) (s := fun u => s u - a) hsm hinj hdet hγa
    (fun u v huv => sub_lt_sub_right (hs huv) a) (hsc.sub continuous_const) (by simp [a])
    (fun u => by
      show _ = γ (s u - a + a)
      rw [sub_add_cancel]
      exact (hsa u).2)
    fun x u hu => by
      have hx := hax x (by
        show φ (planeInclusion x) ∈ L.image
        rw [hu]
        exact hmem j _)
      refine ⟨hx, ?_⟩
      have e : L.curve j (u + a) = L.curve j (s 0) := by
        rw [← hF0, ← hx]
        exact hu.symm
      obtain ⟨-, k, hk⟩ := L.eq_imp j j (u + a) (s 0) e
      exact ⟨-k, by push_cast; simp only [a] at hk; linarith⟩
  rw [show pushChain (sweepMap (Canon.pathSimplex ⟨fun t => γa (t : ℝ),
      hγa.comp continuous_subtype_val⟩)) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2
        (pushChain ((⟨φ, hsm.continuous⟩ : C((EuclideanSpace ℝ (Fin 3)),
            (EuclideanSpace ℝ (Fin 3)))).comp planeInclusion) 2 triangle.toChain)) =
      pushChain (sweepMap (curveEdge γa hγa)) 3 (prismChain (EuclideanSpace ℝ (Fin 3)) 1 2 D) from
          rfl,
    ← sphereDegree_eq (neg_mem hm) hC, sphereDegree_neg hm hm0] at hcr
  linarith

/-- The degree of the differences of a component from a cycle is its linking cocycle. -/
theorem differenceDegree_eq_linkingCocycle (z : singularCycles ↥L.complement 0) :
    differenceDegree L i z =
      evalChain (L.linkingCocycle i) (pushChain L.complementMap 1 z.1) := by
  have hex : ∀ j, ∃ μ : C(Circle, ↥L.complement),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ μ := fun j => by
    choose v hv using fun j => exists_forall_ne_smul_deriv (L.smooth j)
    obtain ⟨τ, hτ⟩ := SpatialFramedLink.exists_hasTubeFramings
      { toLink := L
        framing := fun j _ => v j
        isFraming := fun j => ⟨contDiff_const, fun _ => rfl, fun t c => hv j t c⟩ }
    obtain ⟨-, μ, -, hμ, -⟩ := hτ.1.exists_isMeridianLoop_tube j
    exact ⟨μ, hμ⟩
  choose μ hμ using hex
  let χ : singularHomology 1 ↥L.complement →+ ℤ :=
    (cycleClass ↥L.complement 0).liftOfSurjective cycleClass_surjective
      ⟨differenceDegree L i, ker_cycleClass_le L i⟩
  have hχ : ∀ u, χ (cycleClass _ 0 u) = differenceDegree L i u := fun u =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  have h := L.hom_eq_linking χ i hμ (fun j => by
    obtain ⟨u, hu, hclass⟩ := exists_cycleClass_eq_loopHomologyClass (μ j)
    rw [← hclass, hχ, differenceDegree_meridian L i (hμ j) hu]) (cycleClass _ 0 z)
  have hz' : pushChain L.complementMap 1 z.1 ∈ singularCycles ↥(L.sphereImage)ᶜ 0 := by
    show singularBoundary _ 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary _ 0 z.1 = 0 from z.2, map_zero]
  rw [← hχ, h, singularHomologyMap_cycleClass L.complementMap z hz', Link.linkingEquiv_cycleClass]

variable {A : Set (EuclideanSpace ℝ (Fin 3))} {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}

/-- On cycles off a link a chain bounded by a component sweeps minus the linking cocycle. -/
theorem sweepDegree_eq_neg_linkingCocycle (hS : S ∈ chainsWithin A 2)
    (hSL : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        (curveEdge (L.curve i) (L.smooth i).continuous).toChain)
    {z : singularChains ↥L.complement 1} (hz0 : singularBoundary _ 0 z = 0)
    (hz : z ∈ chainsOf fun e : SingularSimplex ↥L.complement 1 =>
      (e (stdSimplex.vertex 0) : (EuclideanSpace ℝ (Fin 3))) ∉ A ∧
          (e (stdSimplex.vertex 1) : (EuclideanSpace ℝ (Fin 3))) ∉ A) :
    sweepDegree S (pushChain (subtypeInclusion L.complement) 1 z) =
      -evalChain (L.linkingCocycle i) (pushChain L.complementMap 1 z) := by
  have hoff : ∀ x : ↥L.complement, (x : (EuclideanSpace ℝ (Fin 3))) ∈ (range (L.curve i))ᶜ := fun x
      ⟨t, ht⟩ =>
    x.2 (mem_iUnion.2 ⟨i, t, ht⟩)
  have hA : pushChain (subtypeInclusion L.complement) 1 z ∈
      chainsOf (IsSweepEdge A (range (L.curve i))) := by
    refine map_mem_of_mem_chainsOf _ (fun e he => ?_) hz
    rw [pushChain_toChain]
    exact toChain_mem_chainsOf ⟨he.1, he.2, fun t => hoff (e t)⟩
  rw [sweepDegree_eq_neg_sphereDegree hS (hSL ▸ curveEdge_mem _) (pushChain_mem _ hoff _) hA
    (by rw [← pushChain_singularBoundary, hz0, map_zero]), hSL]
  exact congrArg Neg.neg (differenceDegree_eq_linkingCocycle L i ⟨z, hz0⟩)

/-- On a loop a chain bounded by a component sweeps minus the linking number. -/
theorem sweepDegree_loop_eq_neg_linkingNumber {δ : ℝ → (EuclideanSpace ℝ (Fin 3))}
    (h : AreDisjointLoops δ (L.curve i))
    (hδL : ∀ t, δ t ∈ L.complement) (hS : S ∈ chainsWithin A 2)
    (hSL : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S =
        (curveEdge (L.curve i) (L.smooth i).continuous).toChain)
    (hδA : δ 0 ∉ A) :
    sweepDegree S (curveEdge δ h.contDiff_left.continuous).toChain = -Canon.linkingNumber h := by
  let γ : C(I, ↥L.complement) := ⟨fun t => ⟨δ t, hδL t⟩,
    (h.contDiff_left.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h1 : δ 1 = δ 0 := by simpa using h.periodic_left 0
  have hz0 : singularBoundary ↥L.complement 0 (Canon.pathSimplex γ).toChain = 0 := by
    rw [singularBoundary_pathSimplex, show γ 1 = γ 0 from Subtype.ext h1, sub_self]
  have hz : (Canon.pathSimplex γ).toChain ∈ chainsOf fun e : SingularSimplex ↥L.complement 1 =>
      (e (stdSimplex.vertex 0) : (EuclideanSpace ℝ (Fin 3))) ∉ A ∧
          (e (stdSimplex.vertex 1) : (EuclideanSpace ℝ (Fin 3))) ∉ A :=
    toChain_mem_chainsOf
      ⟨by show δ _ ∉ A; simpa [stdSimplex.vertex] using hδA,
        by show δ _ ∉ A; simpa [stdSimplex.vertex, h1] using hδA⟩
  have e := sweepDegree_eq_neg_linkingCocycle L i hS hSL hz0 hz
  rw [pushChain_toChain, pushChain_toChain, evalChain_toChain] at e
  rw [← L.linkingCocycle_eq_linkingNumber i (L.complementMap.comp γ) h fun t => rfl]
  exact e

end FieldDegree

end Canon

end
