/-
The step class of a function as a free generator.
-/
import Canon.Lemmas.RelativeCohomology.LineGenerator

/-!
# The step class of a function as a free generator

Let `f` be a continuous real function on a space `X`.  The set `f ≠ 0` is the union of the open
sets `f < 0` and `f > 0`.  If the cohomology of `X` relative to the set `f < 0` vanishes, as it
does when `X` deforms into this set, and the set `f > 0` is path-connected, then `H^1(X, f ≠ 0)`
is free on the step class of `f`.  The argument is the one of the line: excision of the set
`f < 0` and the connecting homomorphism of the triple `(X, f ≠ 0, f < 0)`.

* `AlgebraicTopology.relativeCohomology.existsUnique_eq_smul_stepClass`: the statement.
* `AlgebraicTopology.relativeCohomology.existsUnique_eq_smul_stepClass_snd`: the case of the
  second projection of a product `B × ℝ` with `B` path-connected.
* `AlgebraicTopology.relativeCohomology.stepClass_eq_zero_of_pos`: the step class of a positive
  function is zero.
* `AlgebraicTopology.relativeCohomology.stepClass_eq_zero_of_eq_empty`: relative to the empty
  set, every step class is zero.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] (f : X → ℝ)

/-- The part of the set `f ≠ 0` on which `f` is negative. -/
def negativePart : Set ↥(f ⁻¹' ({0}ᶜ : Set ℝ)) :=
  Subtype.val ⁻¹' (f ⁻¹' Set.Iio 0)

/-- The inclusion of the set `f > 0` into the set `f ≠ 0`. -/
def positivePartInclusion : C(↥(f ⁻¹' Set.Ioi (0 : ℝ)), ↥(f ⁻¹' ({0}ᶜ : Set ℝ))) :=
  ⟨fun x => ⟨x.1, ne_of_gt x.2⟩, continuous_subtype_val.subtype_mk _⟩

omit [TopologicalSpace X] in
/-- A function has no zero on the set where it is not zero. -/
theorem ne_zero_of_mem_preimage_compl_zero : ∀ x ∈ f ⁻¹' ({0}ᶜ : Set ℝ), f x ≠ 0 :=
  fun _ hx => hx

/-- No point of the set `f > 0` lies in the set `f < 0`. -/
theorem positivePartInclusion_preimage : positivePartInclusion f ⁻¹' negativePart f = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx =>
    lt_asymm (show (0 : ℝ) < f x.1 from x.2) (show f x.1 < 0 from hx)

/-- The inclusion of the set `f > 0` into the set `f ≠ 0` is an embedding. -/
theorem isEmbedding_positivePartInclusion : Topology.IsEmbedding (positivePartInclusion f) :=
  Topology.IsEmbedding.of_comp (positivePartInclusion f).continuous continuous_subtype_val
    Topology.IsEmbedding.subtypeVal

/-- The open sets `f > 0` and `f < 0` cover the set `f ≠ 0`. -/
theorem interior_range_positivePartInclusion_union (hf : Continuous f) :
    interior (Set.range (positivePartInclusion f)) ∪ interior (negativePart f) = Set.univ := by
  have h1 : Set.range (positivePartInclusion f) = Subtype.val ⁻¹' (f ⁻¹' Set.Ioi (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, rfl⟩
  rw [h1, ((isOpen_Ioi.preimage hf).preimage continuous_subtype_val).interior_eq, negativePart,
    ((isOpen_Iio.preimage hf).preimage continuous_subtype_val).interior_eq]
  exact Set.eq_univ_of_forall fun x => (lt_or_gt_of_ne x.2).elim Or.inr Or.inl

variable (R : Type w) [CommRing R]

/-- **Excision of the set `f < 0`.**  The restriction `H^n(f ≠ 0, f < 0) → H^n(f > 0)` is
bijective. -/
theorem relativeCohomology.bijective_map_positivePartInclusion (hf : Continuous f) (n : ℕ) :
    Function.Bijective (relativeCohomology.map R R n (positivePartInclusion f)
      (Set.mapsTo_preimage (positivePartInclusion f) (negativePart f))) :=
  relativeCohomology.bijective_map_excision R R (positivePartInclusion f)
    (isEmbedding_positivePartInclusion f) (negativePart f)
    (interior_range_positivePartInclusion_union f hf) n _

/-- On the set `f ≠ 0`, the cochain with value `1` where `f` is positive and `0` where `f` is
negative is a cocycle relative to the set `f < 0`. -/
theorem stepCochain_comp_val_mem_relativeCocycles (hf : Continuous f) :
    stepCochain R (f ∘ (Subtype.val : ↥(f ⁻¹' ({0}ᶜ : Set ℝ)) → X)) ∈
      relativeCocycles R ↥(f ⁻¹' ({0}ᶜ : Set ℝ)) R (negativePart f) 0 := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have ha : f a.1 < 0 := by
      have h := hσ default
      rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h
      exact h
    rw [stepCochain_vertexAt]
    exact if_neg (not_lt.2 ha.le)
  · refine mem_singularCocycles_iff.1
      ((mem_singularCocycles_zero_iff (R := R)).2 fun x y hxy => ?_)
    obtain ⟨γ⟩ := hxy
    rw [stepCochain_vertexAt, stepCochain_vertexAt,
      if_congr (pos_iff_pos_of_path (hf.comp continuous_subtype_val) γ fun t => (γ t).2) rfl rfl]

/-- The extension by zero, from the set `f ≠ 0` to the space, of the cochain with value `1` where
`f` is positive and `0` where `f` is negative is the step cochain of `f`. -/
theorem singularCochainExtend_stepCochain_comp_val :
    singularCochainExtend R R 0 ((ContinuousMap.id X).restrict (f ⁻¹' ({0}ᶜ : Set ℝ)))
        (stepCochain R (f ∘ (Subtype.val : ↥(f ⁻¹' ({0}ᶜ : Set ℝ)) → X))) =
      stepCochain R f := by
  funext σ
  obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
  rw [stepCochain_vertexAt]
  by_cases ha : f a = 0
  · rw [singularCochainExtend_apply_of_not_exists, if_neg (by rw [ha]; exact lt_irrefl _)]
    rintro ⟨τ, hτ⟩
    have h := congrArg (fun s => SingularSimplex.toMap s default) hτ
    simp only [toMap_map_restrict, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h
    exact (SingularSimplex.toMap τ default).2 ((congrArg f h).trans ha)
  · rw [← map_restrict_vertexAt (f ⁻¹' ({0}ᶜ : Set ℝ)) ⟨a, ha⟩,
      singularCochainExtend_apply_map 0 _ (restrict_id_injective _), stepCochain_vertexAt]
    rfl

namespace relativeCohomology

/-- The restriction to the set `f > 0` of the class of the cochain with value `1` where `f` is
positive and `0` where `f` is negative is the unit class. -/
theorem map_positivePartInclusion_mk_stepCochain (hf : Continuous f) :
    map R R 0 (positivePartInclusion f)
        (Set.mapsTo_preimage (positivePartInclusion f) (negativePart f))
        (Submodule.Quotient.mk ⟨_, stepCochain_comp_val_mem_relativeCocycles f R hf⟩) =
      unitClass R (positivePartInclusion_preimage f) := by
  rw [map_mk, unitClass]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R R 0 (positivePartInclusion f) (stepCochain R (f ∘ Subtype.val)) =
    functionCochain R fun _ => 1
  rw [singularCochainMap_stepCochain]
  exact congrArg (functionCochain R) (funext fun x => if_pos x.2)

/-- If the cohomology of `X` relative to the set `f < 0` vanishes, the connecting homomorphism
`H^0(f ≠ 0, f < 0) → H^1(X, f ≠ 0)` of the triple `(X, f ≠ 0, f < 0)` is bijective. -/
theorem bijective_connecting_negativePart
    (h : ∀ k, Subsingleton (relativeCohomology R X R (f ⁻¹' Set.Iio (0 : ℝ)) k)) :
    Function.Bijective (connecting R R (f ⁻¹' ({0}ᶜ : Set ℝ)) (negativePart f) 0) :=
  bijective_connecting_of_subsingleton (R := R) (A := R) (S := f ⁻¹' ({0}ᶜ : Set ℝ))
    (T := f ⁻¹' Set.Iio (0 : ℝ)) (fun _ hx => ne_of_lt hx) h 0

/-- The class of `H^1(X, f ≠ 0)` that corresponds to the unit of `H^0(f > 0)` under excision of
the set `f < 0` and the connecting homomorphism of the triple `(X, f ≠ 0, f < 0)` is the step
class of `f`. -/
theorem connecting_symm_unitClass_eq_stepClass_of (hf : Continuous f) :
    connecting R R (f ⁻¹' ({0}ᶜ : Set ℝ)) (negativePart f) 0
        ((LinearEquiv.ofBijective _ (bijective_map_positivePartInclusion f R hf 0)).symm
          (unitClass R (positivePartInclusion_preimage f))) =
      stepClass R hf (ne_zero_of_mem_preimage_compl_zero f) := by
  have hu : (LinearEquiv.ofBijective _ (bijective_map_positivePartInclusion f R hf 0)).symm
      (unitClass R (positivePartInclusion_preimage f)) =
      Submodule.Quotient.mk ⟨_, stepCochain_comp_val_mem_relativeCocycles f R hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (map_positivePartInclusion_mk_stepCochain f R hf).symm
  rw [hu, connecting_mk, stepClass]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCoboundary R X R 0
      (singularCochainExtend R R 0 ((ContinuousMap.id X).restrict (f ⁻¹' ({0}ᶜ : Set ℝ)))
        (stepCochain R (f ∘ Subtype.val))) = singularCoboundary R X R 0 (stepCochain R f)
  rw [singularCochainExtend_stepCochain_comp_val]

/-- **The step class as a free generator.**  Let `f` be a continuous real function on `X`.  If
the cohomology of `X` relative to the set `f < 0` vanishes and the set `f > 0` is path-connected,
every class of `H^1(X, f ≠ 0; R)` is a multiple of the step class of `f`, with a unique
multiplier. -/
theorem existsUnique_eq_smul_stepClass (hf : Continuous f)
    (h : ∀ k, Subsingleton (relativeCohomology R X R (f ⁻¹' Set.Iio (0 : ℝ)) k))
    [PathConnectedSpace ↥(f ⁻¹' Set.Ioi (0 : ℝ))]
    (c : relativeCohomology R X R (f ⁻¹' ({0}ᶜ : Set ℝ)) 1) :
    ∃! r : R, c = r • stepClass R hf (ne_zero_of_mem_preimage_compl_zero f) := by
  rw [← connecting_symm_unitClass_eq_stepClass_of f R hf]
  exact existsUnique_eq_smul_map_of_bijective R _ (bijective_connecting_negativePart f R h)
    (existsUnique_eq_smul_map_of_bijective R
      (LinearEquiv.ofBijective _ (bijective_map_positivePartInclusion f R hf 0)).symm.toLinearMap
      (LinearEquiv.ofBijective _ (bijective_map_positivePartInclusion f R hf 0)).symm.bijective
      (existsUnique_eq_smul_unitClass R (positivePartInclusion_preimage f))) c

/-- The step class of a function that is positive everywhere is zero. -/
theorem stepClass_eq_zero_of_pos {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (hS : ∀ x ∈ S, f x ≠ 0) (hpos : ∀ x, 0 < f x) : stepClass R hf hS = 0 := by
  rw [stepClass, mk_eq_zero_iff, mem_relativeCoboundaries_succ_iff]
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero]
  funext σ
  change (0 : R) = singularCoboundary R X R 0 (stepCochain R f) σ
  rw [← SingularSimplex.ofPath_edgePath σ, singularCoboundary_zero_ofPath, stepCochain_vertexAt,
    stepCochain_vertexAt, if_pos (hpos _), if_pos (hpos _), sub_self]

/-- In the cohomology of the space relative to the empty set, every step class is zero: it is the
class of a coboundary. -/
theorem stepClass_eq_zero_of_eq_empty {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (hS : ∀ x ∈ S, f x ≠ 0) (h0 : S = ∅) : stepClass R hf hS = 0 := by
  rw [stepClass, mk_eq_zero_iff, mem_relativeCoboundaries_succ_iff]
  refine ⟨stepCochain R f, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, rfl⟩
  rw [h0] at hσ
  exact (hσ default).elim

end relativeCohomology

/-! ### The second projection of a product with the line -/

section Product

variable (B : Type u) [TopologicalSpace B]

/-- The cohomology of `B × ℝ` relative to the points with a negative second component vanishes:
the product deforms into this set. -/
theorem relativeCohomology.subsingleton_prod_snd_Iio (k : ℕ) :
    Subsingleton (relativeCohomology R (B × ℝ) R
      ((Prod.snd : B × ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ)) k) := by
  refine relativeCohomology.subsingleton_of_homotopy (R := R) (A := R) k
    ⟨fun p : unitInterval × (B × ℝ) => (p.2.1, p.2.2 - (p.1 : ℝ) * (1 + |p.2.2|)), by fun_prop⟩
    (fun x => by simp) (fun t x hx => ?_) (fun x => ?_)
  · have h1 : (0 : ℝ) ≤ t := t.2.1
    have h2 := abs_nonneg x.2
    have h3 : x.2 < 0 := hx
    change x.2 - (t : ℝ) * (1 + |x.2|) < 0
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 + |x.2|)]
  · have h := le_abs_self x.2
    change x.2 - ((1 : unitInterval) : ℝ) * (1 + |x.2|) < 0
    rw [Set.Icc.coe_one, one_mul]
    linarith

/-- The points of `B × ℝ` with a positive second component form a path-connected space, for `B`
path-connected. -/
theorem pathConnectedSpace_prod_snd_Ioi [PathConnectedSpace B] :
    PathConnectedSpace ↥((Prod.snd : B × ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ)) := by
  have h : ((Prod.snd : B × ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ)) = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp
  rw [h]
  exact isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_univ.prod ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, Set.mem_Ioi.2 one_pos⟩))

/-- **The product with the line.**  For a path-connected space `B`, every class of
`H^1(B × ℝ, B × (ℝ ∖ 0); R)` is a multiple of the step class of the second projection, with a
unique multiplier. -/
theorem relativeCohomology.existsUnique_eq_smul_stepClass_snd [PathConnectedSpace B]
    (c : relativeCohomology R (B × ℝ) R ((Prod.snd : B × ℝ → ℝ) ⁻¹' ({0}ᶜ : Set ℝ)) 1) :
    ∃! r : R, c = r • relativeCohomology.stepClass R continuous_snd
      (ne_zero_of_mem_preimage_compl_zero (Prod.snd : B × ℝ → ℝ)) := by
  have := pathConnectedSpace_prod_snd_Ioi B
  exact relativeCohomology.existsUnique_eq_smul_stepClass Prod.snd R continuous_snd
    (relativeCohomology.subsingleton_prod_snd_Iio R B) c

end Product

end AlgebraicTopology
