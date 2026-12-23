/-
A section of the tautological line bundle over the Riemann sphere with one zero, and the cycles
of the sphere that cover a point once.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.SectionWithoutZeros
import Canon.Lemmas.RelativeCohomology.SphereLineBundle

/-!
# A section of the tautological bundle with one zero

The section `x ↦ conj x / (1 + |x|²)` of the tautological line bundle over the Riemann sphere
extends to infinity without a zero there, so it vanishes at `0` alone, where it turns once
clockwise.  A class that is the absolute class of a class relative to the complement of `0` takes
on a cycle which near `0` is the square around `0` run counterclockwise the value of the relative
class on that square.

* `Bundle.sphereSquare`: the square around `0`.
* `Bundle.exists_cycle_homologousRel_sphereSquare`: cycles that near `0` are the square exist.
* `Bundle.sphereSection`: the section.
* `AlgebraicTopology.evalChain_map_id_of_homologousRel`: the value on such a cycle.
-/

open AlgebraicTopology Set OnePoint CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

/-- **A one-cycle in a contractible space bounds.**  If the identity of `Y` is homotopic to a
constant map, every singular cycle of degree one of `Y` is a boundary. -/
theorem exists_boundary_eq_of_contractible_one {Y : Type} [TopologicalSpace Y] {y₀ : Y}
    (H : (ContinuousMap.id Y).Homotopy (ContinuousMap.const Y y₀))
    {v : singularChain Y 1} (hv : singularChainBoundary Y 1 v = 0) :
    ∃ w : singularChain Y 2, singularChainBoundary Y 2 w = v := by
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H v hv
  obtain ⟨m, hm⟩ := exists_singularChainPush_const_eq (X := Y) y₀ 1 v
  have hδ : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of Y)).δ i
      (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 3)) y₀)) =
      SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 2)) y₀) := fun i => rfl
  have hid : singularChainPush 1 (ContinuousMap.id Y) v = v := by
    have h : singularSimplexMap 1 (ContinuousMap.id Y) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  refine ⟨-w + Finsupp.single
    (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 3)) y₀)) m, ?_⟩
  rw [map_add, map_neg, hw, singularChainBoundary_single_succ, Fin.sum_univ_three]
  simp only [hδ]
  change -(singularChainPush 1 (ContinuousMap.const Y y₀) v -
    singularChainPush 1 (ContinuousMap.id Y) v) + _ = v
  rw [hm, hid]
  simp

/-- A class of `X` that comes from a class `w` relative to `S` takes on a cycle that is
homologous relative to `S` to a chain `c` with boundary in `S` the value of `w` on `c`. -/
theorem evalChain_map_id_of_homologousRel {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {c z : singularChain X n} (hc : singularChainBoundary X n c ∈ singularChainsIn X S (n - 1))
    (hz : singularChainBoundary X n z ∈ singularChainsIn X (∅ : Set X) (n - 1))
    (h : HomologousRel S c z) (w : relativeCohomology ℤ X ℤ S n) :
    relativeCohomology.evalChain ℤ ℤ z hz
        (relativeCohomology.map ℤ ℤ n (ContinuousMap.id X) (mapsTo_empty _ _) w) =
      relativeCohomology.evalChain ℤ ℤ c hc w := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨b, u, hu, hb⟩ := h
  rw [relativeCohomology.map_mk, relativeCohomology.evalChain_mk,
    relativeCohomology.evalChain_mk]
  change Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ n (ContinuousMap.id X) φ.1) z = _
  rw [singularCochainMap_id, LinearMap.id_apply, ← sub_eq_zero, ← map_sub,
    show z - c = (z - c - u) + u by abel, map_add,
    linearCombination_eq_zero_of_mem_relativeCochains φ.2.1 hu, add_zero, ← hb,
    ← linearCombination_singularCoboundary_eq (R := ℤ) n φ.1 b]
  have h0 : singularCoboundary ℤ X ℤ n φ.1 = 0 := φ.2.2
  rw [h0]
  exact linearCombination_zero_cochain b

end AlgebraicTopology

namespace Bundle

/-- The plane of the coordinates `(re, im)` as `ℂ`. -/
def planeToComplex : C(ℝ × ℝ, ℂ) :=
  ⟨Complex.equivRealProdCLM.symm, Complex.equivRealProdCLM.symm.continuous⟩

/-- The inclusion of the finite points of the Riemann sphere. -/
def sphereFinite : C(ℂ, OnePoint ℂ) :=
  ⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩

/-- The square around the point `0` of the Riemann sphere, run counterclockwise. -/
def sphereSquare : singularChain (OnePoint ℂ) 2 :=
  squareChain (sphereFinite.comp planeToComplex)

/-- The finite points other than `0` are points of the sphere other than `0`. -/
theorem mapsTo_sphereFinite :
    MapsTo sphereFinite ({0}ᶜ : Set ℂ) ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
  fun _ hx h => hx (OnePoint.coe_injective h)

/-- A point of the plane with a non-zero coordinate is not the origin of `ℂ`. -/
theorem planeToComplex_ne_zero {p : ℝ × ℝ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) : planeToComplex p ≠ 0 :=
  fun h0 => by
    have h1 : p = Complex.equivRealProdCLM 0 :=
      (congrArg Complex.equivRealProdCLM h0 ▸ (Complex.equivRealProdCLM.apply_symm_apply p).symm)
    rw [map_zero] at h1
    simp [h1] at h

/-- The boundary of the square in `ℂ` misses the origin. -/
theorem singularChainBoundary_squareChain_planeToComplex_mem :
    singularChainBoundary ℂ (1 + 1) (squareChain planeToComplex) ∈
      singularChainsIn ℂ ({0}ᶜ : Set ℂ) (1 + 1 - 1) := by
  have h := singularChainBoundary_squareChain_mem planeToComplex (S := ({0}ᶜ : Set ℂ))
    (T := ({0}ᶜ : Set ℂ)) (fun p hp => planeToComplex_ne_zero (Or.inl hp))
    fun p hp => planeToComplex_ne_zero (Or.inr hp)
  rwa [sup_idem] at h

/-- The boundary of the square around `0` misses `0`. -/
theorem singularChainBoundary_sphereSquare_mem :
    singularChainBoundary (OnePoint ℂ) 2 sphereSquare ∈
      singularChainsIn (OnePoint ℂ) ({((0 : ℂ) : OnePoint ℂ)}ᶜ) (2 - 1) := by
  have h := singularChainBoundary_squareChain_mem (sphereFinite.comp planeToComplex)
    (S := ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)))
    (T := ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)))
    (fun p hp => mapsTo_sphereFinite (planeToComplex_ne_zero (Or.inl hp)))
    fun p hp => mapsTo_sphereFinite (planeToComplex_ne_zero (Or.inr hp))
  rwa [sup_idem] at h

/-- **There are cycles that cover `0` once, counterclockwise**: the square around `0` closed up
by a chain in the complement of `0`. -/
theorem exists_cycle_homologousRel_sphereSquare :
    ∃ z : singularChain (OnePoint ℂ) 2, singularChainBoundary (OnePoint ℂ) 2 z = 0 ∧
      HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z := by
  set S : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  obtain ⟨v, hv⟩ := singularChainBoundary_sphereSquare_mem
  change singularChainPush 1 ((ContinuousMap.id _).restrict S) v = _ at hv
  have hinj : Function.Injective ((ContinuousMap.id (OnePoint ℂ)).restrict S) :=
    fun y y' h => Subtype.ext h
  have hcyc : singularChainBoundary ↥S 1 v = 0 := by
    have h := congrArg (singularChainBoundary (OnePoint ℂ) 1) hv
    rw [singularChainBoundary_singularChainBoundary 0, singularChainBoundary_singularChainPush] at h
    exact Finsupp.mapDomain_injective (singularSimplexMap_injective 0 hinj)
      (h.trans Finsupp.mapDomain_zero.symm)
  have hg : Continuous fun x : ↥S => sphereInvCoord x.1 :=
    continuousOn_sphereInvCoord.comp_continuous continuous_subtype_val fun x => x.2
  let H : (ContinuousMap.id ↥S).Homotopy
      (ContinuousMap.const ↥S ⟨sphereSecondPoint 0, (sphereSecondPoint_mem 0).1⟩) :=
    { toFun := fun q => ⟨sphereSecondPoint ((1 - ((q.1 : ℝ) : ℂ)) * sphereInvCoord q.2.1),
        (sphereSecondPoint_mem _).1⟩
      continuous_toFun := (continuous_sphereSecondPoint.comp
        ((continuous_const.sub (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_fst))).mul (hg.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        change sphereSecondPoint ((1 - ((0 : ℝ) : ℂ)) * sphereInvCoord x.1) = x.1
        rw [Complex.ofReal_zero, sub_zero, one_mul]
        exact sphereSecondPoint_invCoord x.2)
      map_one_left := fun x => Subtype.ext (by
        change sphereSecondPoint ((1 - ((1 : ℝ) : ℂ)) * sphereInvCoord x.1) = sphereSecondPoint 0
        rw [Complex.ofReal_one, sub_self, zero_mul]) }
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_contractible_one H hcyc
  refine ⟨sphereSquare - singularChainPush 2 ((ContinuousMap.id _).restrict S) w, ?_,
    0, -singularChainPush 2 ((ContinuousMap.id _).restrict S) w, Submodule.neg_mem _ ⟨w, rfl⟩,
    by rw [map_zero]; abel⟩
  rw [map_sub, singularChainBoundary_singularChainPush, hw]
  exact sub_eq_zero.2 hv.symm

/-- The values of the section: `conj x / (1 + |x|²)` at a finite point, and `1` in the second
chart at infinity. -/
def sphereSectionFun (x : OnePoint ℂ) : TotalSpace ℂ sphereLine.Fiber :=
  OnePoint.elim x (sphereLineChartOne (0, 1))
    fun z => sphereLineChartZero (z, (starRingEnd ℂ) z / ((1 + Complex.normSq z : ℝ) : ℂ))

/-- Near infinity, in the coordinate `y = 1/x`, the section is `1 / (1 + |y|²)`. -/
theorem sphereSectionFun_sphereSecondPoint (y : ℂ) :
    sphereSectionFun (sphereSecondPoint y) =
      sphereLineChartOne (y, 1 / ((1 + Complex.normSq y : ℝ) : ℂ)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h : sphereSecondPoint 0 = ∞ := if_pos rfl
    rw [h, map_zero, add_zero, Complex.ofReal_one, div_one]
    rfl
  · have h : sphereSecondPoint y = ((y⁻¹ : ℂ) : OnePoint ℂ) := if_neg hy
    rw [h, sphereLineChartOne_apply hy]
    change sphereLineChartZero _ = _
    rw [sphereLineChartZero_apply]
    refine congrArg (TotalSpace.mk ((y⁻¹ : ℂ) : OnePoint ℂ)) ?_
    have h0 : (starRingEnd ℂ) y ≠ 0 := (map_ne_zero _).2 hy
    have hq : ∀ w : ℂ, ((1 + Complex.normSq w : ℝ) : ℂ) = 1 + (starRingEnd ℂ) w * w := fun w => by
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.normSq_eq_conj_mul_self]
    have h1 : ∀ w : ℂ, (1 : ℂ) + (starRingEnd ℂ) w * w ≠ 0 := fun w => by
      rw [← hq]
      exact Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos
        (Complex.normSq_nonneg w)).ne'
    rw [hq, hq, map_inv₀]
    have h2 := h1 y⁻¹
    rw [map_inv₀] at h2
    have h3 := h1 y
    field_simp
    linear_combination mul_inv_cancel₀ h3

/-- The section is continuous. -/
theorem continuous_sphereSectionFun : Continuous sphereSectionFun := by
  have hq : ∀ z : ℂ, ((1 + Complex.normSq z : ℝ) : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'
  have hc : Continuous fun z : ℂ => ((1 + Complex.normSq z : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add Complex.continuous_normSq)
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    have h : sphereSecondPoint 0 = (∞ : OnePoint ℂ) := if_pos rfl
    rw [← h]
    refine isOpenEmbedding_sphereSecondPoint.continuousAt_iff.1 ?_
    have e : sphereSectionFun ∘ sphereSecondPoint =
        fun y => sphereLineChartOne (y, 1 / ((1 + Complex.normSq y : ℝ) : ℂ)) :=
      funext sphereSectionFun_sphereSecondPoint
    rw [e]
    exact (sphereLineChartOne.continuous.comp
      (continuous_id.prodMk (continuous_const.div hc hq))).continuousAt
  | coe z =>
    exact isOpenEmbedding_coe.continuousAt_iff.1
      (sphereLineChartZero.continuous.comp
        (continuous_id.prodMk (Complex.continuous_conj.div hc hq))).continuousAt

/-- The section of the tautological bundle with one zero. -/
def sphereSection : C(OnePoint ℂ, TotalSpace ℂ sphereLine.Fiber) :=
  ⟨sphereSectionFun, continuous_sphereSectionFun⟩

/-- It is a section. -/
theorem sphereSection_proj (b : OnePoint ℂ) : (sphereSection b).proj = b := by
  induction b using OnePoint.rec with
  | infty =>
    change (sphereLineChartOne (0, 1)).proj = _
    rw [sphereLineChartOne_apply_zero]
  | coe z =>
    change (sphereLineChartZero (z, _)).proj = _
    rw [sphereLineChartZero_apply]

/-- It vanishes only at `0`. -/
theorem mapsTo_sphereSection :
    MapsTo sphereSection ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))
      (deletedSpace ℂ sphereLine.Fiber) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    change sphereLineChartOne (0, 1) ∈ _
    rw [sphereLineChartOne_apply_zero]
    exact (one_ne_zero : (1 : ℂ) ≠ 0)
  | coe z =>
    change sphereLineChartZero (z, _) ∈ _
    rw [sphereLineChartZero_apply]
    refine (div_ne_zero ((map_ne_zero _).2 fun h => hx (h ▸ rfl)) ?_ :
      (starRingEnd ℂ) z / ((1 + Complex.normSq z : ℝ) : ℂ) ≠ 0)
    exact Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne'

end Bundle
