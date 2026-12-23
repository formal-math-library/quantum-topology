/-
The Euler characteristic of complex algebraic sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AtInfinity
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NoetherStep

/-!
# Topological and compactly supported Euler characteristics of complex algebraic sets

For a complex affine algebraic set the Euler characteristic equals the one with compact supports:
by the conical structure at infinity it is enough that the sets at large height of one proper
function have vanishing Euler characteristic.  After Noether normalisation the set is finite over
one coordinate fewer with the height of the parameter, and the number of points of a fibre is
constant on differences of complex algebraic sets, whose spheres vanish by induction.

## Main results

* `SkeinStructure.Constructible.eventually_chi_inter_sphereAt_eq_zero`
* `SkeinStructure.Constructible.IsComplexAlgebraic.eulerCharacteristic_eq_chi`
-/

open Set Polynomial AlgebraicTopology Filter

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- The sphere of squared radius `R`. -/
def sphereAt (σ : Type) [Fintype σ] (R : ℝ) : Set (σ → ℝ) :=
  {x | MvPolynomial.eval x (normSquare id) = R}

/-- A sphere is algebraic. -/
theorem isAlgebraic_sphereAt (R : ℝ) : IsAlgebraic (sphereAt σ R) :=
  ⟨normSquare id - MvPolynomial.C R, Set.ext fun x => by simp [sphereAt, sub_eq_zero]⟩

/-- The sublevel sets of the square of the norm on a closed set are compact. -/
theorem isCompact_sublevel_normSquare {A : Set (σ → ℝ)} (hA : IsClosed A) (R : ℝ) :
    IsCompact {x ∈ A | MvPolynomial.eval x (normSquare id) ≤ R} := by
  refine (Metric.isCompact_iff_isClosed_bounded).2
    ⟨hA.inter (isClosed_le (MvPolynomial.continuous_eval _) continuous_const),
      isBounded_iff_forall_norm_le.2 ⟨|R| + 1, fun x hx => ?_⟩⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h2 : ∑ j, x j ^ 2 ≤ R := by simpa [eval_normSquare] using hx.2
  have h1 : x i ^ 2 ≤ R :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans h2
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x i), abs_nonneg (x i), le_abs_self R, sq_nonneg (|x i| - 1)]

/-- If a complex algebraic set has the Euler characteristic with compact supports, its spheres
of large radius have Euler characteristic zero. -/
theorem eventually_chi_inter_sphereAt_eq_zero {A : Set (σ → ℝ)} (hA : IsAlgebraic A)
    (h : eulerCharacteristic A = chi A) : ∀ᶠ R in atTop, chi (A ∩ sphereAt σ R) = 0 := by
  obtain ⟨T, hT⟩ := exists_eulerCharacteristic_eq_chi_add_chi_level hA (normSquare id)
    (isCompact_sublevel_normSquare hA.isClosed)
  filter_upwards [eventually_gt_atTop T] with R hR
  have := (hT R hR).2
  rw [sphereAt]
  omega

/-- A regular change of linear coordinates preserves both Euler characteristics of an algebraic
set. -/
theorem eulerCharacteristic_eq_chi_of_linearEquiv {τ : Type} [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] (e : (σ → ℝ) ≃ₗ[ℝ] τ → ℝ) {A : Set (τ → ℝ)} (hA : IsAlgebraic A)
    (h : (∃ N, IsHomologyFinite ↥(e ⁻¹' A) N) ∧ eulerCharacteristic ↥(e ⁻¹' A) = chi (e ⁻¹' A)) :
    (∃ N, IsHomologyFinite A N) ∧ eulerCharacteristic A = chi A := by
  let c := e.toContinuousLinearEquiv.toHomeomorph
  let f : ↥(e ⁻¹' A) ≃ₜ A :=
    { toFun := fun x => ⟨e x, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      continuous_toFun := (c.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (f := fun y : A => e.symm y.1) (c.symm.continuous.comp continuous_subtype_val) fun y => by
          simp }
  have hpre : IsConstructible (e ⁻¹' A) := by
    simpa using (isRegularOn_linearMap e.toLinearMap univ).isConstructible_preimage
      isConstructible_univ hA.isConstructible
  obtain ⟨⟨N, hN⟩, hχ⟩ := h
  refine ⟨⟨N, hN.of_homeomorph f⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph f, hχ]
  exact chi_eq_of_bijOn hpre hA.isConstructible e e.symm
    (isRegularOn_linearMap e.toLinearMap _) (isRegularOn_linearMap e.symm.toLinearMap _)
    ⟨fun x _ => e.symm_apply_apply x, fun y _ => e.apply_symm_apply y⟩ (fun x hx => hx)
    fun y hy => by simpa using hy

/-- The family of roots over one coordinate fewer has the Euler characteristic with compact
supports, when complex algebraic sets in those coordinates have. -/
theorem eulerCharacteristic_rootFamily_eq_chi {n : ℕ} {P : (MvPolynomial (Fin n) ℂ)[X]}
    (hP : P.Monic) (G : Finset (MvPolynomial (Fin n) ℂ)[X])
    (ih : ∀ U : Finset (MvPolynomial (Fin n) ℂ), ∀ᶠ R in atTop,
      chi ({x : Fin n × Bool → ℝ | ∀ t ∈ U, MvPolynomial.eval (complexCoord x) t = 0} ∩
        sphereAt (Fin n × Bool) R) = 0) :
    (∃ N, IsHomologyFinite
        ↥(rootFamily (P.map realFormHom) (G.image fun g => g.map realFormHom) univ) N) ∧
      eulerCharacteristic
          ↥(rootFamily (P.map realFormHom) (G.image fun g => g.map realFormHom) univ) =
        chi (rootFamily (P.map realFormHom) (G.image fun g => g.map realFormHom) univ) := by
  classical
  set P' := P.map (realFormHom : MvPolynomial (Fin n) ℂ →+* _)
  set G' := G.image fun g => g.map (realFormHom : MvPolynomial (Fin n) ℂ →+* _)
  have hP' : P'.Monic := hP.map _
  obtain ⟨T₀, hT₀⟩ := exists_eulerCharacteristic_eq_chi_add_chi_level
    (isAlgebraic_rootFamily P' G' isAlgebraic_univ) (normSquare Sum.inl)
    (isCompact_rootFamily_sublevel hP' G')
  refine ⟨(hT₀ (T₀ + 1) (lt_add_one T₀)).1, ?_⟩
  obtain ⟨T, hT⟩ := exists_polynomials_ncard_commonRoots hP G
  set v : (Fin n × Bool → ℝ) → Fin n → ℂ := complexCoord
  have hzero : ∀ U : Finset (MvPolynomial (Fin n) ℂ),
      IsAlgebraic {x | ∀ t ∈ U, MvPolynomial.eval (v x) t = 0} :=
    fun U => IsComplexAlgebraic.isAlgebraic ⟨U, rfl⟩
  have hone : ∀ t : MvPolynomial (Fin n) ℂ,
      IsAlgebraic {x | MvPolynomial.eval (v x) t = 0} := fun t => by
    simpa using hzero {t}
  have hclass : ∀ U ∈ T.powerset, ∀ᶠ R in atTop,
      chi (sphereAt (Fin n × Bool) R ∩ patternSet v T U) = 0 := fun U hU => by
    rw [Finset.mem_powerset] at hU
    filter_upwards [ih U, ih (insert (∏ t ∈ T \ U, t) U)] with R h₁ h₂
    rw [patternSet_eq_diff v hU, ← inter_sdiff_assoc, inter_comm, ← sdiff_self_inter,
      chi_diff ((hzero U).inter (isAlgebraic_sphereAt R)).isConstructible
        (((hzero U).inter (isAlgebraic_sphereAt R)).inter (hone _)).isConstructible
        inter_subset_left, h₁, zero_sub, neg_eq_zero]
    convert h₂ using 2
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_insert, v]
    tauto
  obtain ⟨R, hR, hU⟩ :=
    ((eventually_gt_atTop T₀).and ((eventually_all_finset _).2 hclass)).exists
  rw [(hT₀ R hR).2, add_eq_left]
  have hlevel : rootFamily P' G' univ ∩ {z | MvPolynomial.eval z (normSquare Sum.inl) = R} =
      rootFamily P' G' (sphereAt (Fin n × Bool) R) := by
    ext z
    simp only [rootFamily, sphereAt, mem_univ, true_and, mem_inter_iff, mem_ofPred_eq,
      eval_normSquare, id, Function.comp_apply]
    exact and_comm
  have hpieces : ∀ U ⊆ T, IsConstructible (sphereAt (Fin n × Bool) R ∩ patternSet v T U) :=
    fun U hU => by
      rw [patternSet_eq_diff v hU]
      exact (isAlgebraic_sphereAt R).isConstructible.inter
        ((hzero U).isConstructible.diff (hone _).isConstructible)
  have hset : ∀ U, rootFamily P' G' (sphereAt (Fin n × Bool) R) ∩
      patternSet (fun z => v (z ∘ Sum.inl)) T U =
        rootFamily P' G' (sphereAt (Fin n × Bool) R ∩ patternSet v T U) := fun U => by
    ext z
    simp only [rootFamily, mem_inter_iff, mem_ofPred_eq, patternSet]
    tauto
  rw [hlevel, chi_eq_sum_patternSet (fun z => v (z ∘ Sum.inl)) T fun U hU => by
    rw [hset]
    exact isConstructible_rootFamily P' G' (hpieces U hU)]
  refine Finset.sum_eq_zero fun U hU' => ?_
  rw [hset]
  have hc := hpieces U (Finset.mem_powerset.1 hU')
  rcases (sphereAt (Fin n × Bool) R ∩ patternSet v T U).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, show rootFamily P' G' ∅ = ∅ by ext z; simp [rootFamily], chi_empty]
  · rw [chi_rootFamily hP' hc (k := (commonRoots (P.map (MvPolynomial.eval (v x₀)))
        (G.image fun g => g.map (MvPolynomial.eval (v x₀)))).ncard) fun x hx => ?_,
      hU U hU', mul_zero]
    rw [atPoint_map_realFormHom, Finset.image_image,
      show (fun q => atPoint q x) ∘ (fun g => g.map realFormHom) =
        fun g : (MvPolynomial (Fin n) ℂ)[X] => g.map (MvPolynomial.eval (v x)) from
        funext fun g => atPoint_map_realFormHom g x]
    exact hT _ _ (eval_eq_zero_iff_of_mem_patternSet hx.2 hx₀.2)

/-- The whole of `ℂ ^ n` has Euler characteristic one in both senses. -/
theorem eulerCharacteristic_univ_eq_chi (n : ℕ) :
    (∃ N, IsHomologyFinite ↥(univ : Set (Fin n × Bool → ℝ)) N) ∧
      eulerCharacteristic ↥(univ : Set (Fin n × Bool → ℝ)) =
        chi (univ : Set (Fin n × Bool → ℝ)) := by
  have : ContractibleSpace ↥(univ : Set (Fin n × Bool → ℝ)) :=
    (Homeomorph.Set.univ _).contractibleSpace
  refine ⟨⟨1, isHomologyFinite_of_contractibleSpace⟩, ?_⟩
  rw [PlaneCurve.eulerCharacteristic_eq_one, chi_univ, Fintype.card_prod, Fintype.card_bool,
    mul_comm, pow_mul, neg_one_sq, one_pow]

/-- **Complex affine algebraic sets.** Their homology is of finite type, and their Euler
characteristic is the one with compact supports. -/
theorem IsComplexAlgebraic.eulerCharacteristic_eq_chi {n : ℕ} {S : Set (Fin n × Bool → ℝ)}
    (hS : IsComplexAlgebraic S) :
    (∃ N, IsHomologyFinite S N) ∧ eulerCharacteristic S = chi S := by
  classical
  induction n with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, by rw [eulerCharacteristic_of_isEmpty, chi_empty]⟩
    · have : S = univ := eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]
      subst this
      exact eulerCharacteristic_univ_eq_chi 0
  | succ n ih =>
    obtain ⟨F, rfl⟩ := hS
    by_cases hF : ∃ q ∈ F, q ≠ 0
    · obtain ⟨e, P, G, hP, he⟩ := exists_linearEquiv_rootFamily hF
      refine eulerCharacteristic_eq_chi_of_linearEquiv e
        (IsComplexAlgebraic.isAlgebraic ⟨F, rfl⟩) ?_
      rw [he]
      exact eulerCharacteristic_rootFamily_eq_chi hP G fun U =>
        eventually_chi_inter_sphereAt_eq_zero (IsComplexAlgebraic.isAlgebraic ⟨U, rfl⟩)
          (ih ⟨U, rfl⟩).2
    · push Not at hF
      have : {x : Fin (n + 1) × Bool → ℝ |
          ∀ q ∈ F, MvPolynomial.eval (complexCoord x) q = 0} = univ :=
        eq_univ_of_forall fun x q hq => by rw [hF q hq, map_zero]
      rw [this]
      exact eulerCharacteristic_univ_eq_chi (n + 1)

end SkeinStructure.Constructible

end
