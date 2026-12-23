/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.DiagonalSlice
import Canon.Lemmas.OblomkovRozansky.SliceTwist

/-!
# Restriction of the forms on a diagonal to `b = 1`

The invariant forms on a diagonal of `𝒳_3` restrict to those of `𝒳_2`: a function is evaluated at
the points with `b = 1`, and a generator of the middle copy goes to that of the copy glued to it.
This is a map of differential algebras commuting with the tori, a left inverse of both pull backs
from `𝒳_2`.  It is the projection to the part fixed by the slice followed by the coefficients
along the outer copies.

## Main definitions

* `OblomkovRozansky.unitPoint`: the point with `b = 1` over a point of `𝒳_2`.
* `OblomkovRozansky.diagonalRestriction`: the restriction.
* `OblomkovRozansky.duplicateTorus`: the torus of `𝒳_2` in that of the diagonal.

## Main results

* `OblomkovRozansky.diagonalRestriction_invariantComap_outer`,
  `OblomkovRozansky.diagonalRestriction_invariantComap_inner`.
* `OblomkovRozansky.diagonalRestriction_invariantCe`,
  `OblomkovRozansky.diagonalRestriction_invariantAction`.
-/

noncomputable section

open Matrix MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- A translate of an invariant function is invariant. -/
theorem translate_mem_leftInvariants (s : ScaledTorus n ℓ) {a : S.Point → ℂ}
    (ha : a ∈ S.leftInvariants) :
    (fun z => a ((torusIncl G n ℓ s)⁻¹ • z)) ∈ S.leftInvariants := by
  refine ⟨regularMaps_complex.1 (mapRep_mem_regularMaps
    (ρ := (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) _ (regularMaps_complex.2 ha.1)),
    fun g z => ?_⟩
  have hcomm : (torusIncl G n ℓ s)⁻¹ * ((g, 1, 1) : EquivGroup G n ℓ) =
      (g, 1, 1) * (torusIncl G n ℓ s)⁻¹ := by
    refine Prod.ext ?_ ?_ <;> simp [torusIncl, strongIncl]
  show a ((torusIncl G n ℓ s)⁻¹ • _) = _
  rw [← SemigroupAction.mul_smul, hcomm, SemigroupAction.mul_smul]
  exact ha.2 g _

/-- The torus translates functions. -/
theorem invariantTorusAction_ofFunction (s : ScaledTorus n ℓ) (a : S.leftInvariants) :
    S.invariantTorusAction s (ScalarForms.ofFunction _ _ a) =
      ScalarForms.ofFunction _ _ ⟨_, translate_mem_leftInvariants s a.2⟩ :=
  ScalarForms.ext <| funext fun T => funext fun z => by
    rw [coeff_invariantTorusAction, formsAction_apply, ScalarForms.coeff_ofFunction,
      ScalarForms.coeff_ofFunction]
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self, monomialWeight]
    · simp [Forms.single_apply_ne h]

/-- The torus scales a generator by its weight. -/
theorem invariantTorusAction_generator (s : ScaledTorus n ℓ) (a : Root n ℓ) :
    S.invariantTorusAction s (ScalarForms.generator _ a) =
      (rootWeight G a ((1 : G), s) : ℂ) • ScalarForms.generator _ a :=
  ScalarForms.ext <| funext fun T => funext fun z => by
    rw [coeff_invariantTorusAction, formsAction_apply, ScalarForms.coeff_generator, map_smul,
      ScalarForms.coeff_generator]
    by_cases h : T = {a}
    · subst h
      simp [Forms.single_apply_self, monomialWeight]
    · simp [Forms.single_apply_ne h]

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ} {o : Fin 2}

theorem predAbove_succAbove_one (o i : Fin 2) : o.predAbove ((1 : Fin 3).succAbove i) = i := by
  revert o i
  decide

theorem predAbove_succAbove_gluedCopy (o i : Fin 2) :
    o.predAbove ((gluedCopy o).succAbove i) = i := by
  revert o i
  decide

theorem predAbove_one (o : Fin 2) : o.predAbove (1 : Fin 3) = o := by
  revert o
  decide

/-- The point of the diagonal with `b = 1` over a point of `𝒳_2`. -/
def unitPoint (o : Fin 2) (w : (configurationSpace n 2).Point) : (diagonalSpace n o).Point :=
  ⟨⟨w.X, fun k => w.g (o.predAbove k), fun k => w.Y (o.predAbove k), fun k => w.Y_strict _⟩,
    show _ ∧ _ from ⟨by
      simpa only [predAbove_succAbove_one, predAbove_one, inv_mul_cancel] using one_mem _, by
      simp only [predAbove_succAbove_one, predAbove_one]⟩⟩

theorem diagonalOuter_unitPoint (w : (configurationSpace n 2).Point) :
    (diagonalOuter n o).toFun (unitPoint o w) = w :=
  ConfigPoint.ext rfl (funext fun i => congrArg (ConfigPoint.g w) (predAbove_succAbove_one o i))
    (funext fun i => congrArg (ConfigPoint.Y w) (predAbove_succAbove_one o i))

theorem diagonalInner_unitPoint (w : (configurationSpace n 2).Point) :
    (diagonalInner n o).toFun (unitPoint o w) = w :=
  ConfigPoint.ext rfl
    (funext fun i => congrArg (ConfigPoint.g w) (predAbove_succAbove_gluedCopy o i))
    (funext fun i => congrArg (ConfigPoint.Y w) (predAbove_succAbove_gluedCopy o i))

theorem diagonalTransitionElement_unitPoint (w : (configurationSpace n 2).Point) :
    diagonalTransitionElement (unitPoint o w) = 1 :=
  Subtype.ext <| by
    show (w.g (o.predAbove (gluedCopy o)))⁻¹ * w.g (o.predAbove 1) = 1
    rw [predAbove_succAbove_one, predAbove_one, inv_mul_cancel]

/-- The torus of `𝒳_2` in that of the diagonal: the middle copy follows the glued one. -/
def duplicateTorus (n : ℕ) (o : Fin 2) : ScaledTorus n 2 →* ScaledTorus n 3 where
  toFun s := (fun k => s.1 (o.predAbove k), s.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem unitPoint_smul (h : EquivGroup (GL (Fin n) ℂ) n 2) (w : (configurationSpace n 2).Point) :
    unitPoint o (h • w) =
      ((h.1, fun k => h.2.1 (o.predAbove k), h.2.2) : EquivGroup (GL (Fin n) ℂ) n 3) •
        unitPoint o w :=
  rfl

theorem unitPoint_torus (s : ScaledTorus n 2) (w : (configurationSpace n 2).Point) :
    unitPoint o ((torusIncl (GL (Fin n) ℂ) n 2 s)⁻¹ • w) =
      (torusIncl (GL (Fin n) ℂ) n 3 (duplicateTorus n o s))⁻¹ • unitPoint o w :=
  rfl

theorem comp_unitPoint_mem_configRing {a : ConfigPoint n 3 → ℂ} (ha : a ∈ configRing n 3) :
    (fun w => a (unitPoint o w).1) ∈ configRing n 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact X_mem_configRing p.1 p.2
    · exact g_mem_configRing (o.predAbove p.1) p.2.1 p.2.2
    · exact detInv_mem_configRing (o.predAbove k)
    · exact Y_mem_configRing (o.predAbove p.1) p.2.1 p.2.2
  | algebraMap r => exact (configRing n 2).algebraMap_mem r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_unitPoint_mem {a : (diagonalSpace n o).Point → ℂ}
    (ha : a ∈ (diagonalSpace n o).leftInvariants) :
    (fun w => a (unitPoint o w)) ∈ (configurationSpace n 2).leftInvariants := by
  refine ⟨?_, fun g w => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := ha.1
    exact comp_unitPoint_mem_configRing hb
  · show a (unitPoint o _) = _
    rw [unitPoint_smul]
    exact ha.2 g _

/-- Functions on the diagonal restrict to `b = 1`. -/
def unitComap (n : ℕ) (o : Fin 2) :
    (diagonalSpace n o).leftInvariants →ₐ[ℂ] (configurationSpace n 2).leftInvariants where
  toFun a := ⟨_, comp_unitPoint_mem a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem coe_unitComap (a : (diagonalSpace n o).leftInvariants)
    (w : (configurationSpace n 2).Point) :
    (unitComap n o a : (configurationSpace n 2).Point → ℂ) w =
      (a : (diagonalSpace n o).Point → ℂ) (unitPoint o w) :=
  rfl

/-! ### The coefficients along the outer copies -/

/-- The coefficients along the outer copies at the points with `b = 1`. -/
def outerCoeff (n : ℕ) (o : Fin 2) :
    (diagonalSpace n o).InvariantForms →ₐ[ℂ] (configurationSpace n 2).InvariantForms :=
  AlgHom.ofLinearMap
    { toFun := fun x => ScalarForms.mk
        (fun U w => x.coeff (U.map (Root.mapCopy (diagonalOuter n o).copies)) (unitPoint o w))
        fun U => regularMaps_complex.2 (comp_unitPoint_mem (regularMaps_complex.1 (x.coeff_mem _)))
      map_add' := fun x y => ScalarForms.ext <| by
        simp only [map_add, ScalarForms.coeff_mk]
        rfl
      map_smul' := fun r x => ScalarForms.ext <| by
        simp only [map_smul, ScalarForms.coeff_mk, RingHom.id_apply]
        rfl }
    (ScalarForms.ext <| funext fun U => funext fun w => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ScalarForms.coeff_mk, ScalarForms.coeff_one]
      by_cases h : U = ∅
      · subst h; simp [Forms.single_apply_self]
      · rw [Forms.single_apply_ne h, Forms.single_apply_ne (by simpa using h)]
        rfl)
    fun x y => ScalarForms.ext <| funext fun U => funext fun w => by
      set e := Root.mapCopy (n := n) (diagonalOuter n o).copies
      have hshuffle : ∀ A B : Finset (Root n 2),
          Forms.shuffle (A.map e) (B.map e) = Forms.shuffle A B :=
        Forms.shuffle_map (Root.mapCopy_strictMono _)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ScalarForms.coeff_mk, ScalarForms.coeff_mul,
        Forms.mul]
      refine (Finset.sum_bij (fun V _ => V.map e) (fun V hV => ?_)
        (fun V _ V' _ h => Finset.map_injective e h) (fun V hV => ?_) fun V hV => ?_).symm
      · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hV))
      · obtain ⟨V', hV', rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hV)
        exact ⟨V', Finset.mem_powerset.2 hV', rfl⟩
      · simp only [← Finset.map_sdiff, hshuffle, Finset.card_map, Forms.id_pow]
        rfl

theorem coeff_outerCoeff (x : (diagonalSpace n o).InvariantForms) (U : Finset (Root n 2))
    (w : (configurationSpace n 2).Point) :
    (outerCoeff n o x).coeff U w =
      x.coeff (U.map (Root.mapCopy (diagonalOuter n o).copies)) (unitPoint o w) :=
  rfl

theorem outerCoeff_invariantComap (x : (configurationSpace n 2).InvariantForms) :
    outerCoeff n o ((diagonalOuter n o).invariantComap x) = x :=
  ScalarForms.ext <| funext fun U => funext fun w => by
    rw [coeff_outerCoeff, BorelSpace.Morphism.coeff_invariantComap, BorelSpace.Morphism.comap,
      Forms.comap_apply_map]
    exact congrArg (x.coeff U) (diagonalOuter_unitPoint w)

theorem outerCoeff_ofFunction (a : (diagonalSpace n o).leftInvariants) :
    outerCoeff n o (ScalarForms.ofFunction _ _ a) = ScalarForms.ofFunction _ _ (unitComap n o a) :=
  ScalarForms.ext <| funext fun U => funext fun w => by
    rw [coeff_outerCoeff, ScalarForms.coeff_ofFunction, ScalarForms.coeff_ofFunction]
    by_cases h : U = ∅
    · subst h; simpa [Forms.single_apply_self] using (coe_unitComap a w).symm
    · rw [Forms.single_apply_ne h, Forms.single_apply_ne (by simpa using h)]
      rfl

/-! ### The projection to the part fixed by the slice -/

/-- The projection of the forms on the diagonal to the part fixed by the slice. -/
def diagonalProjection (n : ℕ) (o : Fin 2) :
    (diagonalSpace n o).InvariantForms →ₐ[ℂ] (diagonalSpace n o).InvariantForms :=
  AlgHom.ofLinearMap
    (isSliceComplex_diagonal (n := n) (o := o)).exists_projection.choose
    (by
      obtain ⟨J, -, -, -, -, -, -, hfix, -⟩ :=
        (isSliceComplex_diagonal (n := n) (o := o)).exists_projection.choose_spec
      exact hfix 1 (one_mem _))
    (by
      obtain ⟨J, -, hπL, -, -, hLJ, hmem, hfix, -⟩ :=
        (isSliceComplex_diagonal (n := n) (o := o)).exists_projection.choose_spec
      exact isSliceComplex_diagonal.proj_mul hπL hLJ hmem hfix)

/-- The projection, with the inverse of the Euler operator on its kernel. -/
theorem exists_eulerInverse :
    ∃ J : Module.End ℂ (diagonalSpace n o).InvariantForms,
      let L := (diagonalSpace n o).invariantCe * diagonalContraction n o +
        diagonalContraction n o * (diagonalSpace n o).invariantCe
      let π := (diagonalProjection n o).toLinearMap
      π * π = π ∧ π * L = 0 ∧ π * J = 0 ∧ J * L = 1 - π ∧ L * J = 1 - π ∧
      (∀ x, π x ∈ Algebra.adjoin ℂ (diagonalFixed n o)) ∧
      (∀ y ∈ Algebra.adjoin ℂ (diagonalFixed n o), π y = y) ∧
      Commute (diagonalSpace n o).invariantCe π ∧ Commute (diagonalContraction n o) π ∧
      ∀ S : Module.End ℂ (diagonalSpace n o).InvariantForms, Commute S L →
        Commute S π ∧ Commute S J :=
  (isSliceComplex_diagonal (n := n) (o := o)).exists_projection.choose_spec

theorem diagonalProjection_of_mem {y : (diagonalSpace n o).InvariantForms}
    (hy : y ∈ Algebra.adjoin ℂ (diagonalFixed n o)) : diagonalProjection n o y = y := by
  obtain ⟨J, -, -, -, -, -, -, hfix, -⟩ := exists_eulerInverse (n := n) (o := o)
  exact hfix y hy

/-- The projection kills an eigenvector of the Euler operator with non-zero eigenvalue. -/
theorem diagonalProjection_eq_zero {x : (diagonalSpace n o).InvariantForms} {r : ℂ} (hr : r ≠ 0)
    (hx : ((diagonalSpace n o).invariantCe * diagonalContraction n o +
      diagonalContraction n o * (diagonalSpace n o).invariantCe) x = r • x) :
    diagonalProjection n o x = 0 := by
  obtain ⟨J, -, hπL, -⟩ := exists_eulerInverse (n := n) (o := o)
  have h : diagonalProjection n o (((diagonalSpace n o).invariantCe * diagonalContraction n o +
      diagonalContraction n o * (diagonalSpace n o).invariantCe) x) = 0 :=
    LinearMap.congr_fun hπL x
  rw [hx, map_smul] at h
  exact (smul_eq_zero.1 h).resolve_left hr

/-- The Euler weight of an entry above the diagonal is non-zero. -/
theorem eulerWeight_ne_zero {i j : Fin n} (h : i < j) :
    ((n - (i : ℕ) : ℕ) : ℂ) - ((n - (j : ℕ) : ℕ) : ℂ) ≠ 0 := by
  have := Fin.lt_def.1 h
  rw [sub_ne_zero]
  exact_mod_cast (show n - (i : ℕ) ≠ n - (j : ℕ) by omega)

/-! ### The restriction -/

/-- Restriction of the forms on the diagonal to `b = 1`. -/
def diagonalRestriction (n : ℕ) (o : Fin 2) :
    (diagonalSpace n o).InvariantForms →ₐ[ℂ] (configurationSpace n 2).InvariantForms :=
  (outerCoeff n o).comp (diagonalProjection n o)

theorem diagonalRestriction_apply (x : (diagonalSpace n o).InvariantForms) :
    diagonalRestriction n o x = outerCoeff n o (diagonalProjection n o x) :=
  rfl

theorem diagonalRestriction_invariantComap_outer (x : (configurationSpace n 2).InvariantForms) :
    diagonalRestriction n o ((diagonalOuter n o).invariantComap x) = x := by
  rw [diagonalRestriction_apply, diagonalProjection_of_mem (Algebra.subset_adjoin (Or.inl ⟨x,
      rfl⟩)),
    outerCoeff_invariantComap]

theorem diagonalRestriction_transitionForm :
    (diagonalTransitionForm n o).map (diagonalRestriction n o) = 1 := by
  ext i j : 1
  rw [Matrix.map_apply, diagonalRestriction_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [diagonalProjection_eq_zero (eulerWeight_ne_zero h)
      (isSliceComplex_diagonal.euler_entry i j).1, map_zero, Matrix.one_apply_ne h.ne]
  · rw [diagonalProjection_of_mem (y := diagonalTransitionForm n o i i)
        (Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))),
      diagonalTransitionForm_apply, outerCoeff_ofFunction, Matrix.one_apply_eq,
      show unitComap n o (diagonalTransition n o i i) = 1 from Subtype.ext <| funext fun w => by
        show (diagonalTransitionElement (unitPoint o w) : GL (Fin n) ℂ).val i i = _
        simp [diagonalTransitionElement_unitPoint], map_one]
  · rw [diagonalTransitionForm_triangular i j h, map_zero, map_zero, Matrix.one_apply_ne h.ne']

theorem diagonalRestriction_transitionInvForm :
    (diagonalTransitionInvForm n o).map (diagonalRestriction n o) = 1 := by
  have h : (diagonalTransitionInvForm n o * diagonalTransitionForm n o).map
      (diagonalRestriction n o) = 1 := by
    rw [isSliceComplex_diagonal.γ_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  rwa [Matrix.map_mul, diagonalRestriction_transitionForm, Matrix.mul_one] at h

theorem diagonalRestriction_connectionForm :
    (connectionForm n o).map (diagonalRestriction n o) = 0 := by
  ext i j : 1
  rw [Matrix.map_apply, diagonalRestriction_apply, Matrix.zero_apply]
  rcases lt_or_ge i j with h | h
  · rw [diagonalProjection_eq_zero (eulerWeight_ne_zero h)
      (isSliceComplex_diagonal.euler_entry i j).2, map_zero]
  · rw [isSliceComplex_diagonal.θ_triangular i j h, map_zero, map_zero]

/-- A function restricts to its values at `b = 1`. -/
theorem diagonalRestriction_ofFunction (a : (diagonalSpace n o).leftInvariants) :
    diagonalRestriction n o (ScalarForms.ofFunction _ _ a) =
      ScalarForms.ofFunction _ _ (unitComap n o a) := by
  let f := (diagonalRestriction n o).comp
    (ScalarForms.ofFunction (Root n 3) (diagonalSpace n o).leftInvariants)
  let g := (ScalarForms.ofFunction (Root n 2) (configurationSpace n 2).leftInvariants).comp
    (unitComap n o)
  have hle : Algebra.adjoin ℂ (diagonalGenerators n o) ≤
      (AlgHom.equalizer f g).map (diagonalSpace n o).leftInvariants.val := Algebra.adjoin_le (by
    rintro _ (⟨b, hb, rfl⟩ | ⟨p, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨_, (diagonalOuter n o).comp_mem_leftInvariants hb⟩, ?_, rfl⟩
      show diagonalRestriction n o (ScalarForms.ofFunction _ _ _) = _
      rw [← BorelSpace.Morphism.invariantComap_ofFunction (diagonalOuter n o) ⟨b, hb⟩,
        diagonalRestriction_invariantComap_outer]
      refine congrArg _ (Subtype.ext (funext fun w => ?_))
      show b w = b ((diagonalOuter n o).toFun (unitPoint o w))
      rw [diagonalOuter_unitPoint]
    · refine ⟨diagonalTransition n o p.1 p.2, ?_, rfl⟩
      refine (congrFun₂ (diagonalRestriction_transitionForm (n := n) (o := o)) p.1 p.2).trans ?_
      have h : unitComap n o (diagonalTransition n o p.1 p.2) =
          (1 : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants) p.1 p.2 :=
        Subtype.ext <| funext fun w => by
          show (diagonalTransitionElement (unitPoint o w) : GL (Fin n) ℂ).val p.1 p.2 = _
          by_cases hp : p.1 = p.2 <;>
            simp [diagonalTransitionElement_unitPoint, hp, Matrix.one_apply]
      show _ = ScalarForms.ofFunction _ _ (unitComap n o _)
      rw [h]
      by_cases hp : p.1 = p.2 <;> simp [hp, Matrix.one_apply]
    · refine ⟨diagonalTransitionInv n o i i, ?_, rfl⟩
      refine (congrFun₂ (diagonalRestriction_transitionInvForm (n := n) (o := o)) i i).trans ?_
      have h : unitComap n o (diagonalTransitionInv n o i i) = 1 :=
        Subtype.ext <| funext fun w => by
          show ((diagonalTransitionElement (unitPoint o w) : GL (Fin n) ℂ)⁻¹).val i i = _
          simp [diagonalTransitionElement_unitPoint]
      show _ = ScalarForms.ofFunction _ _ (unitComap n o _)
      rw [h, map_one, Matrix.one_apply_eq])
  obtain ⟨b, hb, e⟩ := hle (leftInvariants_le_adjoin a.2)
  rw [← Subtype.ext e]
  exact hb

/-- A generator restricts to that of the glued copy. -/
theorem diagonalRestriction_generator (a : Root n 3) :
    diagonalRestriction n o (ScalarForms.generator _ a) =
      ScalarForms.generator _ (a.moveTo (o.predAbove a.copy)) := by
  obtain ⟨k, i, j, h⟩ := a
  have houter : ∀ (i' : Fin 2) (p q : Fin n) (hpq : p < q),
      diagonalRestriction n o (ScalarForms.generator _
          (⟨(1 : Fin 3).succAbove i', p, q, hpq⟩ : Root n 3)) =
        ScalarForms.generator _ (⟨i', p, q, hpq⟩ : Root n 2) := fun i' p q hpq => by
    refine Eq.trans (congrArg _ (Eq.symm ?_))
      (diagonalRestriction_invariantComap_outer (ScalarForms.generator _ ⟨i', p, q, hpq⟩))
    exact BorelSpace.Morphism.invariantComap_generator _ _
  cases k using Fin.succAboveCases (1 : Fin 3) with
  | p i' => simpa [predAbove_succAbove_one] using houter i' i j h
  | x =>
    have hΘ : (generatorMatrix n o 1).map (diagonalRestriction n o) =
        (generatorMatrix n o (gluedCopy o)).map (diagonalRestriction n o) := by
      have hη := diagonalRestriction_connectionForm (n := n) (o := o)
      rw [connectionForm, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
        diagonalRestriction_transitionForm, diagonalRestriction_transitionInvForm, Matrix.one_mul,
        Matrix.mul_one, sub_eq_zero] at hη
      exact hη
    have := congrFun₂ hΘ i j
    simp only [Matrix.map_apply, generatorMatrix, dif_pos h, houter] at this
    simpa [predAbove_one] using this

/-- Maps out of the forms on the diagonal that agree on functions and generators agree. -/
theorem algHom_ext_diagonal {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : (diagonalSpace n o).InvariantForms →ₐ[ℂ] A}
    (h1 : ∀ a, f (ScalarForms.ofFunction _ _ a) = g (ScalarForms.ofFunction _ _ a))
    (h2 : ∀ a, f (ScalarForms.generator _ a) = g (ScalarForms.generator _ a)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top ScalarForms.adjoin_eq_top <| by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 a
    · exact h2 a

theorem diagonalRestriction_invariantComap_inner (x : (configurationSpace n 2).InvariantForms) :
    diagonalRestriction n o ((diagonalInner n o).invariantComap x) = x := by
  have h : (diagonalRestriction n o).comp (diagonalInner n o).invariantComap =
      AlgHom.id ℂ _ :=
    AlgHom.ext_of_adjoin_eq_top (ScalarForms.adjoin_eq_top (I := Root n 2)
      (R := (configurationSpace n 2).leftInvariants)) <| by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · rw [AlgHom.comp_apply, BorelSpace.Morphism.invariantComap_ofFunction,
          diagonalRestriction_ofFunction]
        refine congrArg _ (Subtype.ext (funext fun w => ?_))
        rw [coe_unitComap]
        show (a : (configurationSpace n 2).Point → ℂ) ((diagonalInner n o).toFun _) = _
        rw [diagonalInner_unitPoint]
      · rw [AlgHom.comp_apply, BorelSpace.Morphism.invariantComap_generator,
          diagonalRestriction_generator]
        obtain ⟨k, i, j, h⟩ := a
        refine congrArg (ScalarForms.generator _) (Root.ext ?_ rfl rfl)
        exact predAbove_succAbove_gluedCopy o k
  exact AlgHom.congr_fun h x

/-- The restriction commutes with the parity. -/
theorem diagonalRestriction_parity (x : (diagonalSpace n o).InvariantForms) :
    diagonalRestriction n o (ScalarForms.parity x) =
      ScalarForms.parity (diagonalRestriction n o x) := by
  have h : (diagonalRestriction n o).comp ScalarForms.parity =
      ScalarForms.parity.comp (diagonalRestriction n o) :=
    algHom_ext_diagonal (fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, ScalarForms.parity_ofFunction,
          diagonalRestriction_ofFunction, ScalarForms.parity_ofFunction]) fun a => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ScalarForms.parity_generator, map_neg,
        diagonalRestriction_generator, ScalarForms.parity_generator]
  exact AlgHom.congr_fun h x

/-- The restriction commutes with the differentials. -/
theorem diagonalRestriction_invariantCe (x : (diagonalSpace n o).InvariantForms) :
    diagonalRestriction n o ((diagonalSpace n o).invariantCe x) =
      (configurationSpace n 2).invariantCe (diagonalRestriction n o x) := by
  set d := (diagonalSpace n o).invariantCe
  set d₂ := (configurationSpace n 2).invariantCe (G := GL (Fin n) ℂ)
  set ρ := diagonalRestriction n o
  have hs := isSliceComplex_diagonal (n := n) (o := o)
  have hd1 : d₂ 1 = 0 := twistedDerivation_one BorelSpace.invariantCe_mul
  have hone : (1 : Matrix (Fin n) (Fin n) (configurationSpace n 2).InvariantForms).map d₂ = 0 := by
    ext i j : 1
    by_cases h : i = j <;> simp [h, hd1]
  have hβ : ((diagonalTransitionForm n o).map d).map ρ =
      ((diagonalTransitionForm n o).map ρ).map d₂ := by
    rw [hs.d_β, Matrix.map_mul, diagonalRestriction_connectionForm, Matrix.mul_zero,
      diagonalRestriction_transitionForm, hone]
  have hγ : ((diagonalTransitionInvForm n o).map d).map ρ =
      ((diagonalTransitionInvForm n o).map ρ).map d₂ := by
    rw [diagonalRestriction_transitionInvForm, hone]
    have h1 : ((diagonalTransitionInvForm n o * diagonalTransitionForm n o).map d).map ρ = 0 := by
      rw [hs.γ_mul]
      ext i j : 1
      by_cases h : i = j <;> simp [h, d, twistedDerivation_one hs.d_mul]
    rwa [map_mul_matrix hs.d_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      diagonalRestriction_transitionForm, Matrix.mul_one, hs.σ_γ,
      diagonalRestriction_transitionInvForm, Matrix.one_mul, hs.d_β, Matrix.map_mul,
      diagonalRestriction_connectionForm, Matrix.mul_zero, add_zero] at h1
  have hη : ((connectionForm n o).map d).map ρ = ((connectionForm n o).map ρ).map d₂ := by
    rw [hs.d_θ, diagonalRestriction_connectionForm]
    ext i j : 1
    simp [Matrix.mul_apply, show ∀ p q, ρ (connectionForm n o p q) = 0 from
      fun p q => congrFun₂ diagonalRestriction_connectionForm p q]
  have hx : x ∈ Algebra.adjoin ℂ _ := (adjoin_diagonal_eq_top (n := n) (o := o)).ge Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [← BorelSpace.Morphism.invariantComap_invariantCe,
        diagonalRestriction_invariantComap_outer, diagonalRestriction_invariantComap_outer]
    · exact congrFun₂ hβ i i
    · exact congrFun₂ hγ i i
    · exact congrFun₂ hβ p.1 p.2
    · exact congrFun₂ hη p.1 p.2
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [show d 1 = 0 from twistedDerivation_one hs.d_mul, hd1, map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | mul a b _ _ ha hb =>
    rw [show d (a * b) = _ from hs.d_mul a b, map_add, map_mul, map_mul, map_mul, ha, hb,
      diagonalRestriction_parity]
    exact (BorelSpace.invariantCe_mul _ _).symm

/-- The restriction commutes with the tori. -/
theorem diagonalRestriction_invariantAction (p : ScaledTorus n 2 × ℤˣ)
    (x : (diagonalSpace n o).InvariantForms) :
    diagonalRestriction n o
        ((diagonalSpace n o).invariantAction ((duplicateTorus n o).prodMap (MonoidHom.id ℤˣ) p) x) =
      (configurationSpace n 2).invariantAction p (diagonalRestriction n o x) := by
  obtain ⟨s, u⟩ := p
  have key : ∀ y, diagonalRestriction n o
      ((diagonalSpace n o).invariantTorusAction (duplicateTorus n o s) y) =
        (configurationSpace n 2).invariantTorusAction s (diagonalRestriction n o y) := by
    let A := AlgHom.ofLinearMap ((diagonalSpace n o).invariantTorusAction (duplicateTorus n o s))
      (BorelSpace.invariantTorusAction_one _) (BorelSpace.invariantTorusAction_mul _)
    let B := AlgHom.ofLinearMap ((configurationSpace n 2).invariantTorusAction s)
      (BorelSpace.invariantTorusAction_one _) (BorelSpace.invariantTorusAction_mul _)
    have h : (diagonalRestriction n o).comp A = B.comp (diagonalRestriction n o) :=
      algHom_ext_diagonal (fun a => by
        show diagonalRestriction n o ((diagonalSpace n o).invariantTorusAction _ _) =
          (configurationSpace n 2).invariantTorusAction s (diagonalRestriction n o _)
        rw [BorelSpace.invariantTorusAction_ofFunction, diagonalRestriction_ofFunction,
          diagonalRestriction_ofFunction, BorelSpace.invariantTorusAction_ofFunction]
        exact congrArg _ (Subtype.ext <| funext fun w =>
          congrArg (a : (diagonalSpace n o).Point → ℂ) (unitPoint_torus s w).symm))
        fun a => by
        show diagonalRestriction n o ((diagonalSpace n o).invariantTorusAction _ _) =
          (configurationSpace n 2).invariantTorusAction s (diagonalRestriction n o _)
        rw [BorelSpace.invariantTorusAction_generator, map_smul, diagonalRestriction_generator,
          BorelSpace.invariantTorusAction_generator]
        rfl
    exact AlgHom.congr_fun h
  show diagonalRestriction n o ((diagonalSpace n o).invariantAction (duplicateTorus n o s, u) x) = _
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [BorelSpace.invariantAction_one_right, key]
  · simp only [BorelSpace.invariantAction_neg_one, key]
    exact congrArg _ (diagonalRestriction_parity x)

end OblomkovRozansky
