/-
The step cochain of the punctured line, and the cohomology of the line relative to a half-line.
-/
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.RelativeCohomology.UnitClass

/-!
# The line, the punctured line and the half-lines

The punctured line `ℝ ∖ 0` is the union of the two open half-lines.  This file has the facts on
the cohomology of the line and of its subsets that enter the generator of `H^1(ℝ, ℝ ∖ 0)`.

* `AlgebraicTopology.negativeHalfLine`, `AlgebraicTopology.positiveHalfLineInclusion`: the
  negative half-line as a subset of the punctured line, and the inclusion of the positive
  half-line.
* `AlgebraicTopology.relativeCohomology.bijective_map_positiveHalfLineInclusion`: excision of the
  negative half-line.
* `AlgebraicTopology.relativeCohomology.bijective_connecting_line`: the connecting homomorphism
  `H^0(ℝ ∖ 0, (-∞, 0)) → H^1(ℝ, ℝ ∖ 0)` is bijective.
* `AlgebraicTopology.relativeCohomology.connecting_symm_unitClass_eq_stepClass`: the class that
  corresponds to the unit of `H^0((0, ∞))` under these two isomorphisms is the step class of the
  line.
* `AlgebraicTopology.relativeCohomology.bijective_map_apply_zero`: the coordinate of `ℝ^1`
  identifies the pairs `(ℝ^1, ℝ^1 ∖ 0)` and `(ℝ, ℝ ∖ 0)`.
* `AlgebraicTopology.planeToEuclidean`: the plane read as `ℝ^2`.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

/-- The negative half-line `(-∞, 0)`, as a subset of the punctured line `ℝ ∖ 0`. -/
def negativeHalfLine : Set ↥({0}ᶜ : Set ℝ) :=
  Subtype.val ⁻¹' Set.Iio 0

/-- The inclusion of the positive half-line `(0, ∞)` into the punctured line `ℝ ∖ 0`. -/
def positiveHalfLineInclusion : C(↥(Set.Ioi (0 : ℝ)), ↥({0}ᶜ : Set ℝ)) :=
  ⟨fun x => ⟨x.1, ne_of_gt x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- No point of the positive half-line lies in the negative half-line. -/
theorem positiveHalfLineInclusion_preimage :
    positiveHalfLineInclusion ⁻¹' negativeHalfLine = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx =>
    lt_asymm (show (0 : ℝ) < x.1 from x.2) (show x.1 < 0 from hx)

/-- The inclusion of the positive half-line into the punctured line is an embedding. -/
theorem isEmbedding_positiveHalfLineInclusion :
    Topology.IsEmbedding positiveHalfLineInclusion :=
  Topology.IsEmbedding.of_comp positiveHalfLineInclusion.continuous continuous_subtype_val
    Topology.IsEmbedding.subtypeVal

/-- The two open half-lines cover the punctured line. -/
theorem interior_range_positiveHalfLineInclusion_union :
    interior (Set.range positiveHalfLineInclusion) ∪ interior negativeHalfLine = Set.univ := by
  have h1 : Set.range positiveHalfLineInclusion = Subtype.val ⁻¹' Set.Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, rfl⟩
  rw [h1, (isOpen_Ioi.preimage continuous_subtype_val).interior_eq, negativeHalfLine,
    (isOpen_Iio.preimage continuous_subtype_val).interior_eq]
  exact Set.eq_univ_of_forall fun x => (lt_or_gt_of_ne x.2).elim Or.inr Or.inl

variable (R : Type w) [CommRing R]

/-- **Excision of the negative half-line.**  The restriction
`H^n(ℝ ∖ 0, (-∞, 0)) → H^n((0, ∞))` is bijective. -/
theorem relativeCohomology.bijective_map_positiveHalfLineInclusion (n : ℕ) :
    Function.Bijective (relativeCohomology.map R R n positiveHalfLineInclusion
      (Set.mapsTo_preimage positiveHalfLineInclusion negativeHalfLine)) :=
  relativeCohomology.bijective_map_excision R R positiveHalfLineInclusion
    isEmbedding_positiveHalfLineInclusion
    negativeHalfLine interior_range_positiveHalfLineInclusion_union n _

/-- The cohomology of the line relative to the negative half-line vanishes: the line deforms
into the half-line. -/
theorem relativeCohomology.subsingleton_line_Iio (k : ℕ) :
    Subsingleton (relativeCohomology R ℝ R (Set.Iio (0 : ℝ)) k) := by
  refine relativeCohomology.subsingleton_of_homotopy (R := R) (A := R) k
    ⟨fun p : unitInterval × ℝ => p.2 - (p.1 : ℝ) * (1 + |p.2|), by fun_prop⟩
    (fun x => by simp) (fun t x hx => ?_) (fun x => ?_)
  · have h1 : (0 : ℝ) ≤ t := t.2.1
    have h2 := abs_nonneg x
    have h3 : x < 0 := hx
    change x - (t : ℝ) * (1 + |x|) < 0
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 + |x|)]
  · have h := le_abs_self x
    change x - ((1 : unitInterval) : ℝ) * (1 + |x|) < 0
    rw [Set.Icc.coe_one, one_mul]
    linarith

/-- On the punctured line, the cochain with value `1` at the positive numbers and `0` at the
negative ones is a cocycle relative to the negative half-line. -/
theorem stepCochain_val_mem_relativeCocycles :
    stepCochain R (Subtype.val : ↥({0}ᶜ : Set ℝ) → ℝ) ∈
      relativeCocycles R ↥({0}ᶜ : Set ℝ) R negativeHalfLine 0 := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have ha : (a : ℝ) < 0 := by
      have h := hσ default
      rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h
      exact h
    rw [stepCochain_vertexAt, if_neg (not_lt.2 ha.le)]
  · refine mem_singularCocycles_iff.1
      ((mem_singularCocycles_zero_iff (R := R)).2 fun x y hxy => ?_)
    obtain ⟨γ⟩ := hxy
    rw [stepCochain_vertexAt, stepCochain_vertexAt,
      if_congr (pos_iff_pos_of_path continuous_subtype_val γ fun t => (γ t).2) rfl rfl]

/-- The simplex at a point of a subspace, pushed into the space by the inclusion, is the simplex
at the point. -/
theorem map_restrict_vertexAt {X : Type u} [TopologicalSpace X] (S : Set X) (a : S) :
    (TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋0⦌)
        (SingularSimplex.vertexAt a) = SingularSimplex.vertexAt (a : X) := by
  refine SingularSimplex.ext_toMap fun z => ?_
  rw [toMap_map_restrict, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap,
    SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

/-- The extension by zero, from the punctured line to the line, of the cochain with value `1` at
the positive numbers and `0` at the negative ones is the step cochain of the line. -/
theorem singularCochainExtend_stepCochain_val :
    singularCochainExtend R R 0 ((ContinuousMap.id ℝ).restrict ({0}ᶜ : Set ℝ))
        (stepCochain R (Subtype.val : ↥({0}ᶜ : Set ℝ) → ℝ)) = stepCochain R id := by
  funext σ
  obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
  rw [stepCochain_vertexAt]
  by_cases ha : a = 0
  · rw [singularCochainExtend_apply_of_not_exists, if_neg (by rw [ha]; exact lt_irrefl _)]
    rintro ⟨τ, hτ⟩
    have h := congrArg (fun s => SingularSimplex.toMap s default) hτ
    simp only [toMap_map_restrict, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h
    exact (SingularSimplex.toMap τ default).2 (h.trans ha)
  · rw [← map_restrict_vertexAt ({0}ᶜ : Set ℝ) ⟨a, ha⟩,
      singularCochainExtend_apply_map 0 _ (restrict_id_injective _), stepCochain_vertexAt]
    rfl

namespace relativeCohomology

/-- The restriction to the positive half-line of the class of the cochain with value `1` at the
positive numbers and `0` at the negative ones is the unit class. -/
theorem map_positiveHalfLineInclusion_mk_stepCochain :
    map R R 0 positiveHalfLineInclusion
        (Set.mapsTo_preimage positiveHalfLineInclusion negativeHalfLine)
        (Submodule.Quotient.mk ⟨_, stepCochain_val_mem_relativeCocycles R⟩) =
      unitClass R positiveHalfLineInclusion_preimage := by
  rw [map_mk, unitClass]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R R 0 positiveHalfLineInclusion (stepCochain R Subtype.val) =
    functionCochain R fun _ => 1
  rw [singularCochainMap_stepCochain]
  exact congrArg (functionCochain R) (funext fun x => if_pos x.2)

/-- The connecting homomorphism `H^0(ℝ ∖ 0, (-∞, 0)) → H^1(ℝ, ℝ ∖ 0)` of the triple
`(ℝ, ℝ ∖ 0, (-∞, 0))` is bijective. -/
theorem bijective_connecting_line :
    Function.Bijective (connecting R R ({0}ᶜ : Set ℝ) negativeHalfLine 0) :=
  bijective_connecting_of_subsingleton (R := R) (A := R) (S := ({0}ᶜ : Set ℝ))
    (T := Set.Iio (0 : ℝ)) (fun _ hx => ne_of_lt hx) (subsingleton_line_Iio R) 0

/-- The class of `H^1(ℝ, ℝ ∖ 0)` that corresponds to the unit of `H^0((0, ∞))` under excision of
the negative half-line and the connecting homomorphism of the triple `(ℝ, ℝ ∖ 0, (-∞, 0))` is
the step class of the line: the class of the coboundary of the `0`-cochain with value `1` at the
positive numbers and `0` at the others. -/
theorem connecting_symm_unitClass_eq_stepClass :
    connecting R R ({0}ᶜ : Set ℝ) negativeHalfLine 0
        ((LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).symm
          (unitClass R positiveHalfLineInclusion_preimage)) =
      stepClass R continuous_id id_ne_zero_of_mem_compl_zero := by
  have hu : (LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).symm
      (unitClass R positiveHalfLineInclusion_preimage) =
      Submodule.Quotient.mk ⟨_, stepCochain_val_mem_relativeCocycles R⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (map_positiveHalfLineInclusion_mk_stepCochain R).symm
  rw [hu, connecting_mk, stepClass]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCoboundary R ℝ R 0
      (singularCochainExtend R R 0 ((ContinuousMap.id ℝ).restrict ({0}ᶜ : Set ℝ))
        (stepCochain R Subtype.val)) = singularCoboundary R ℝ R 0 (stepCochain R id)
  rw [singularCochainExtend_stepCochain_val]

end relativeCohomology

/-! ### Low dimensions -/

/-- The positive half-line is path-connected. -/
theorem pathConnectedSpace_Ioi_zero : PathConnectedSpace ↥(Set.Ioi (0 : ℝ)) :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, Set.mem_Ioi.2 one_pos⟩)

/-- The coordinate of `ℝ^1` maps the complement of the origin into the complement of the
origin. -/
theorem mapsTo_apply_zero_compl :
    Set.MapsTo (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ))
      ({0}ᶜ : Set (Fin 1 → ℝ)) ({0}ᶜ : Set ℝ) := fun x hx h0 =>
  hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)

/-- The coordinate of `ℝ^1` has no zero in the complement of the origin. -/
theorem apply_zero_ne_zero_of_mem_compl :
    ∀ x ∈ ({0}ᶜ : Set (Fin 1 → ℝ)), (fun x : Fin 1 → ℝ => x 0) x ≠ 0 := fun _ hx =>
  mapsTo_apply_zero_compl hx

/-- A point of `ℝ^1` with a coordinate other than zero lies in the complement of the origin. -/
theorem mem_compl_zero_of_apply_zero_ne_zero {x : Fin 1 → ℝ} (h : x 0 ≠ 0) :
    x ∈ ({0}ᶜ : Set (Fin 1 → ℝ)) := fun h0 => h (congrFun h0 0)

/-- The coordinate of `ℝ^1` and the constant functions are inverse homeomorphisms of pairs, so
the pull-back along the coordinate is bijective. -/
theorem relativeCohomology.bijective_map_apply_zero (n : ℕ) :
    Function.Bijective (relativeCohomology.map R R n
      (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ))
      mapsTo_apply_zero_compl) :=
  relativeCohomology.bijective_map_of_inverse R R n _
    (⟨fun t _ => t, continuous_pi fun _ => continuous_id⟩ : C(ℝ, Fin 1 → ℝ))
    mapsTo_apply_zero_compl (fun t ht h0 => ht (congrFun h0 0))
    (ContinuousMap.ext fun x => funext fun i => by rw [Subsingleton.elim i 0]; rfl)
    (ContinuousMap.ext fun _ => rfl)

/-- The plane, read as `ℝ^2`: the point `(x, y)` goes to the function with the values `x` and
`y`. -/
def planeToEuclidean : C(ℝ × ℝ, Fin (1 + 1) → ℝ) :=
  ⟨fun p => ![p.1, p.2], continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst, continuous_snd⟩)⟩

/-- The boundary of the square with vertices `(±1, ±1)`, read in `ℝ^2`, lies in the complement
of the origin. -/
theorem singularChainBoundary_squareChain_planeToEuclidean_mem :
    singularChainBoundary (Fin (1 + 1) → ℝ) (1 + 1) (squareChain planeToEuclidean) ∈
      singularChainsIn (Fin (1 + 1) → ℝ) ({0}ᶜ : Set (Fin (1 + 1) → ℝ)) (1 + 1 - 1) := by
  have h := singularChainBoundary_squareChain_mem planeToEuclidean
    (S := ({0}ᶜ : Set (Fin (1 + 1) → ℝ))) (T := ({0}ᶜ : Set (Fin (1 + 1) → ℝ)))
    (fun p hp h0 => hp (congrFun h0 0)) (fun p hp h0 => hp (congrFun h0 1))
  rwa [sup_idem] at h

end AlgebraicTopology
