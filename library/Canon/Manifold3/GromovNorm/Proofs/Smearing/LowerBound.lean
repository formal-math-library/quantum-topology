/-
Smearing gives cycles of norm at most the volume over `v₃`.
-/
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.Volume
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Degree
import Canon.Manifold3.GromovNorm.Proofs.Straighten.RealChain
import Canon.Bridge.Proofs.Hyperbolic.Structures

/-!
# The smeared cycle

On a complete hyperbolic manifold `X = H³/Γ` the smeared simplices project to a real chain that
is a cycle away from the ends, has at some point of the core the class of the orientation, and
has norm at most the volume of `X` divided by the volume of the simplex that was smeared.

Route: Thurston's smearing, with the chain cut off outside the compact core.

## Main results

* `Manifold3.GromovThurston.exists_smeared_cycle_of_domain`: the cycle.
-/

noncomputable section

open MeasureTheory Set Function AlgebraicTopology SingularSubdivision TopManifold
open CategoryTheory Simplicial Opposite
open scoped MatrixGroups

universe u

namespace Manifold3.GromovThurston

open Canon.UpperHalfSpace3 (hyperbolicMeasure lorentzPoint straightVolume toIsometryEquiv)
open Hyperbolic.UpperHalfSpace (toOther)
open Manifold3.Straighten (projMap straightSimplex)

variable {X : Type u} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)

/-- The projection of the straight simplex on points of the second model. -/
def baseSimplex {n : ℕ} (v : Fin (n + 1) → Canon.UpperHalfSpace3) : C(Splx n, X) :=
  (projMap S).comp (straightSimplex fun l => toOther.symm (v l))

/-- The faces of the projection of a straight simplex. -/
theorem baseSimplex_comp_face {n : ℕ} (v : Fin (n + 2) → Canon.UpperHalfSpace3)
    (i : Fin (n + 2)) : (baseSimplex S v).comp (face n i) = baseSimplex S (v ∘ i.succAbove) :=
  ContinuousMap.ext fun t =>
    congrArg S.proj (Straighten.straightPoint_map i.succAbove _ t)

/-- The group does not change the projection of a straight simplex. -/
theorem baseSimplex_smul {γ : Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3}
    (hγ : γ ∈ Hyperbolic.otherGroup S.Γ) {n : ℕ} (v : Fin (n + 1) → Canon.UpperHalfSpace3) :
    baseSimplex S (fun l => γ (v l)) = baseSimplex S v := by
  obtain ⟨f, hf, rfl⟩ := Subgroup.mem_map.1 hγ
  refine ContinuousMap.ext fun t => S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2
    ⟨⟨f, hf⟩, ?_⟩
  have h : (fun l => toOther.symm (Hyperbolic.isometryGroupEquiv.toMonoidHom f (v l))) =
      fun l => f (toOther.symm (v l)) := funext fun l => by
    refine toOther.injective ?_
    rw [IsometryEquiv.apply_symm_apply, ← Hyperbolic.isometryGroupEquiv_apply,
      IsometryEquiv.apply_symm_apply]
    rfl
  show f (Straighten.straightPoint (fun l => toOther.symm (v l)) t) = _
  rw [← Straighten.straightPoint_isometryEquiv, ← h]
  rfl

/-- A chain whose boundary has coefficient zero on the simplices not inside `B` is a cycle modulo
`B`. -/
theorem isCycleModulo_of_chainCoefficient {n : ℕ} {B : Set X}
    (c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1))
    (hc : ∀ τ : C(Splx n, X), ¬range τ ⊆ B →
      chainCoefficient n (((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom c) τ = 0) :
    IsCycleModulo ℝ univ B (subset_univ _) (n + 1) c := by
  refine (isCycle_succ_iff ℝ n _).2 ?_
  have hcomm := congrArg (fun f => f.hom c)
    ((toRelativeChainComplex ℝ (univ : Set X) B (subset_univ _)).comm (n + 1) n)
  refine hcomm.trans ?_
  show ((toRelativeChainComplex ℝ (univ : Set X) B (subset_univ _)).f n).hom
    (((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom c) = 0
  set d := ((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom c
  rw [← finsum_chainCoefficient_smul n d,
    finsum_eq_sum_of_support_subset _ (s := (finite_chainCoefficient_ne_zero n d).toFinset)
      fun σ hσ => (finite_chainCoefficient_ne_zero n d).mem_toFinset.2
        fun h => hσ (by simp only [h, zero_smul]), map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hB : range σ ⊆ B := by
    by_contra h
    exact (finite_chainCoefficient_ne_zero n d).mem_toFinset.1 hσ (hc σ h)
  rw [map_smul, ← inclusionChainMap_ofSimplex ℝ univ B (subset_univ _) n σ
    fun t => hB (mem_range_self t), toRelativeChainComplex_inclusionChainMap_apply, smul_zero]

/-- The coefficients of the boundary of a finite combination of simplices. -/
theorem chainCoefficient_d_sum {ι : Type*} {n : ℕ} [DecidableEq C(Splx n, X)] (T : Finset ι)
    (a : ι → ℝ) (f : ι → C(Splx (n + 1), X)) (τ : C(Splx n, X)) :
    chainCoefficient n (((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom
      (∑ v ∈ T, a v • singularChainComplexB.ofSimplex ℝ (n + 1)
        (corestrict (f v) (univ : Set X) fun _ => mem_univ _))) τ =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        ∑ v ∈ T with (f v).comp (stdFace i) = τ, a v := by
  classical
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm, chainCoefficient, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, map_smul, singularChainComplexB.d_ofSimplex, Finsupp.smul_apply, map_sum,
    Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, singularChainLinearEquivFinsupp_ofSimplex, Finsupp.smul_apply, zsmul_eq_mul]
  show a v * (((-1 : ℤ) ^ (i : ℕ) : ℤ) *
    Finsupp.single (simplexToUniv n ((f v).comp (stdFace i))) (1 : ℝ) (simplexToUniv n τ)) = _
  rw [Finsupp.single_apply, (bijective_simplexToUniv n).1.eq_iff]
  split_ifs <;> push_cast <;> ring

/-- A finite combination of simplices has norm at most the total of its coefficients. -/
theorem relativeChainNorm_sum_le {ι : Type*} {k : ℕ} {B : Set X} (T : Finset ι) (a : ι → ℝ)
    (f : ι → C(Splx k, X)) :
    relativeChainNorm univ B k (∑ v ∈ T, a v • singularChainComplexB.ofSimplex ℝ k
      (corestrict (f v) (univ : Set X) fun _ => mem_univ _)) ≤ ∑ v ∈ T, |a v| := by
  refine (Finset.le_sum_of_subadditive _ (by simp [relativeChainNorm]) relativeChainNorm_add_le
    _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [relativeChainNorm_smul]
  exact mul_le_of_le_one_right (abs_nonneg _) (relativeChainNorm_ofSimplex_le _)

/-- At a point on no face, the class of a finite combination of simplices is the combination of
their classes. -/
theorem ofChain_sum_ofSimplex {ι : Type*} {k : ℕ} {p : X} (T : Finset ι) (a : ι → ℝ)
    (f : ι → C(Splx (k + 1), X)) (hf : ∀ v ∈ T, ∀ i t, f v (face k i t) ≠ p) :
    relativeHomology.ofChain ℝ univ ({p}ᶜ : Set X) (subset_univ _) (k + 1)
        (∑ v ∈ T, a v • singularChainComplexB.ofSimplex ℝ (k + 1)
          (corestrict (f v) (univ : Set X) fun _ => mem_univ _)) =
      ∑ v ∈ T, a v • relativeHomology.ofSimplex ℝ univ ({p}ᶜ : Set X) (subset_univ _) (k + 1)
        (f v) := by
  have hcyc := fun v (hv : v ∈ T) => isCycle_toRelativeChainComplex_ofSimplex ℝ univ ({p}ᶜ : Set X)
    (subset_univ _) k (f v) (fun _ => mem_univ _) fun i t => hf v hv i t
  simp only [relativeHomology.ofChain, map_sum, map_smul]
  rw [cycleClass_sum ℝ (k + 1) T _ fun v hv => (hcyc v hv).smul ℝ (k + 1) _]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [cycleClass_smul ℝ (k + 1) _ _ (hcyc v hv),
    relativeHomology.ofSimplex_of_mem ℝ univ _ _ (k + 1) (f v) fun _ => mem_univ _]
  rfl

/-- A finite combination of projected straight simplices whose coefficients cancel on every face
not inside `B` is a cycle modulo `B`. -/
theorem isCycleModulo_sum_baseSimplex [DecidableEq C(Splx 2, X)] {B : Set X}
    (T : Finset (Fin 4 → Canon.UpperHalfSpace3)) (a : (Fin 4 → Canon.UpperHalfSpace3) → ℝ)
    (ha : ∀ τ : C(Splx 2, X), ¬range τ ⊆ B → ∀ i : Fin 4,
      ∑ v ∈ T with baseSimplex S (v ∘ i.succAbove) = τ, a v = 0) :
    IsCycleModulo ℝ univ B (subset_univ _) 3 (∑ v ∈ T, a v • singularChainComplexB.ofSimplex ℝ 3
      (corestrict (baseSimplex S v) (univ : Set X) fun _ => mem_univ _)) := by
  refine isCycleModulo_of_chainCoefficient _ fun τ hτ => ?_
  rw [chainCoefficient_d_sum]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  refine (Finset.sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl).trans (ha τ hτ i)
  rw [← baseSimplex_comp_face S v i]
  rfl

/-- A property of almost every point of the first model holds at almost every point of the
second. -/
theorem ae_toOther_symm {P : Hyperbolic.UpperHalfSpace → Prop} (h : ∀ᵐ q, P q) :
    ∀ᵐ y ∂hyperbolicMeasure, P (toOther.symm y) := by
  rw [ae_iff] at h ⊢
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null h
  refine measure_mono_null (t := toOther '' N)
    (fun y hy => ⟨toOther.symm y, hN hy, toOther.apply_symm_apply y⟩) ?_
  rw [Hyperbolic.UpperHalfSpace.hyperbolicMeasure_image_toOther hNm, hN0]

/-- The count of the translates of a point is the count of the translates of the simplex. -/
theorem coverCount_toOther (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving)
    (v : Fin 4 → Canon.UpperHalfSpace3) (q : Hyperbolic.UpperHalfSpace) :
    coverCount (Hyperbolic.otherGroup S.Γ) v (toOther q) = ∑ᶠ γ : S.Γ,
      (Canon.coneSign (fun l => lorentzPoint (toOther (γ.1 (toOther.symm (v l)))))
        (lorentzPoint (toOther q)) : ℝ) := by
  refine finsum_eq_of_bijective (fun δ => (Hyperbolic.otherGroupEquiv S.Γ).symm δ⁻¹)
    ((Hyperbolic.otherGroupEquiv S.Γ).symm.bijective.comp (Equiv.inv _).bijective) fun δ => ?_
  obtain ⟨γ, rfl⟩ := (Hyperbolic.otherGroupEquiv S.Γ).surjective δ
  obtain ⟨a, ha⟩ := hΓ (γ⁻¹).2
  have hp : ∀ p, a • toOther p = toOther ((γ⁻¹).1 p) := fun p => by
    rw [← Hyperbolic.isometryGroupEquiv_apply, ← ha, Hyperbolic.isometryGroupEquiv_moebius]
    rfl
  simp only [← map_inv, MulEquiv.symm_apply_apply]
  congr 1
  rw [← Canon.coneSign_map (Canon.UpperHalfSpace3.det_congrMatrix_pos a),
    ← Canon.UpperHalfSpace3.lorentzPoint_smul]
  simp only [← Canon.UpperHalfSpace3.lorentzPoint_smul]
  congr 2
  · funext l
    rw [← hp, IsometryEquiv.apply_symm_apply]
  · have h1 : (Hyperbolic.otherGroupEquiv S.Γ γ).1 (toOther q) = toOther (γ.1 q) :=
      Hyperbolic.otherGroupEquiv_smul γ q
    rw [h1, hp]
    exact congrArg toOther (IsometryEquiv.inv_apply_self γ.1 q)

/-- The faces of the projections of finitely many straight simplices miss almost every point. -/
theorem ae_forall_baseSimplex_face_ne (T : Finset (Fin 4 → Canon.UpperHalfSpace3)) :
    ∀ᵐ q, ∀ v ∈ T, ∀ (i : Fin 4) t, baseSimplex S v (face 2 i t) ≠ S.proj q := by
  rw [T.eventually_all]
  intro v _
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_proj_notMem_image S
    (volume_straightSimplex_face_eq_zero (fun l => toOther.symm (v l)) i)] with q hq t ht
  exact hq ⟨_, ⟨face 2 i t, stdFace_apply_self i t, rfl⟩, ht⟩

/-- The class of a projected straight simplex at a point, with real coefficients, is the signed
number of the translates through a point over it times the local class. -/
theorem ofSimplex_baseSimplex_eq (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) {e : ℤ}
    {v : Fin 4 → Canon.UpperHalfSpace3} {q : Hyperbolic.UpperHalfSpace}
    {κ : relativeHomology ℤ univ ({S.proj q}ᶜ : Set X) (subset_univ _) 3}
    (h : relativeClass ({S.proj q}ᶜ : Set X) (Finsupp.single (baseSimplex S v) (1 : ℤ)) =
      (e * ∑ᶠ γ : S.Γ, Canon.coneSign
        (fun l => lorentzPoint (toOther (γ.1 (toOther.symm (v l)))))
        (lorentzPoint (toOther q))) • κ) :
    relativeHomology.ofSimplex ℝ univ ({S.proj q}ᶜ : Set X) (subset_univ _) 3 (baseSimplex S v) =
      ((e : ℝ) * coverCount (Hyperbolic.otherGroup S.Γ) v (toOther q)) •
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ ({S.proj q}ᶜ : Set X)
          (subset_univ _) 3 κ := by
  have h' := congrArg (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ
    ({S.proj q}ᶜ : Set X) (subset_univ _) 3) h
  rw [relativeClass_single, relativeHomology.changeCoeff_ofSimplex _ _
    (RingHom.injective_int _), map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at h'
  rw [h', coverCount_toOther S hΓ v q, Int.cast_mul]
  congr 2
  exact (Int.castAddHom ℝ).map_finsum_of_injective Int.cast_injective _

open Classical in
/-- **The smeared cycle.** Let `C` be a compact set of hyperbolic space over a compact set `K` of
`X`, let `B ⊆ C` be open and disjoint from its translates, and let the class of a projected
straight simplex at almost every point be, up to one sign, the number of its translates through
the point.  Then there is a cycle modulo the complement of `K`, with the class of the orientation
at a point under `B` and of norm at most the covolume over the volume of a smeared simplex. -/
theorem exists_smeared_cycle_of_domain (μ : ROrientation ℤ 3 X)
    (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving)
    (hloc : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ v : Fin 4 → Hyperbolic.UpperHalfSpace, ∀ᵐ q,
      relativeClass ({S.proj q}ᶜ : Set X)
          (Finsupp.single ((projMap S).comp (straightSimplex v)) (1 : ℤ)) =
        (e * ∑ᶠ γ : S.Γ, Canon.coneSign (fun l => lorentzPoint (toOther (γ.1 (v l))))
          (lorentzPoint (toOther q))) • (μ.toFun (S.proj q)).val)
    {D : Set Canon.UpperHalfSpace3} (hD : IsSmearDomain (Hyperbolic.otherGroup S.Γ) D)
    {K : Set X} {C B : Set Canon.UpperHalfSpace3} (hC : IsCompact C) (hB : IsOpen B)
    (hBne : B.Nonempty) (hBC : B ⊆ C)
    (hdisj : ∀ γ : Hyperbolic.otherGroup S.Γ, ∀ y ∈ B, γ • y ∈ B → γ = 1)
    (hKC : ∀ p, S.proj p ∈ K → ∃ γ ∈ Hyperbolic.otherGroup S.Γ, γ (toOther p) ∈ C)
    {x : Fin 4 → Canon.UpperHalfSpace3} (hx : 0 < straightVolume fun l => lorentzPoint (x l)) :
    ∃ (c : (singularChainComplexB ℝ (univ : Set X)).X 3),
      IsCycleModulo ℝ univ Kᶜ (subset_univ _) 3 c ∧
      relativeChainNorm univ Kᶜ 3 c ≤
        hyperbolicMeasure.real D / straightVolume (fun l => lorentzPoint (x l)) ∧
      ∃ y ∈ B, relativeHomology.ofChain ℝ univ ({S.proj (toOther.symm y)}ᶜ : Set X)
          (subset_univ _) 3 c =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ ({S.proj (toOther.symm y)}ᶜ : Set X)
          (subset_univ _) 3 (μ.toFun (S.proj (toOther.symm y))).val := by
  obtain ⟨e, he, hloc⟩ := hloc
  obtain ⟨T, w, hnorm, hcancel, hdeg⟩ :=
    exists_degree_one_tuples S.isUniformizingGroup hD hC hB.measurableSet hBC hdisj hx
  have he2 : (e : ℝ) * e = 1 := by rcases he with rfl | rfl <;> simp
  have habs : |(e : ℝ)| = 1 := by rcases he with rfl | rfl <;> simp
  refine ⟨_, isCycleModulo_sum_baseSimplex S T (fun v => (e : ℝ) * w v) fun τ hτ i => ?_,
    (relativeChainNorm_sum_le T _ _).trans (by simpa [abs_mul, habs] using hnorm), ?_⟩
  · -- the faces cancel
    rw [← Finset.mul_sum, hcancel (fun a : Fin 3 → Canon.UpperHalfSpace3 => baseSimplex S a)
      (fun γ hγ a => baseSimplex_smul S hγ a) τ (fun a ha => by
        obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_subset.1 hτ
        subst ha
        obtain ⟨γ, hγ, hγC⟩ := hKC _ (not_not.1 ht)
        exact ⟨t, γ, hγ, hγC⟩) i, mul_zero]
  -- a generic point under `B`
  have hgen := ae_toOther_symm ((ae_forall_baseSimplex_face_ne S T).and
    (T.eventually_all.2 fun v _ => hloc fun l => toOther.symm (v l)))
  have hpos : hyperbolicMeasure.restrict B B ≠ 0 := by
    rw [Measure.restrict_apply_self]
    exact (Canon.UpperHalfSpace3.hyperbolicMeasure_pos_of_isOpen hB hBne).ne'
  obtain ⟨y, hyB, hy, hface, hcls⟩ :=
    ((frequently_ae_mem_iff.2 hpos).and_eventually (hdeg.and (ae_restrict_of_ae hgen))).exists
  refine ⟨y, hyB, ?_⟩
  rw [ofChain_sum_ofSimplex T _ _ hface, Finset.sum_congr rfl fun v hv => by
    rw [ofSimplex_baseSimplex_eq S hΓ (hcls v hv), smul_smul], ← Finset.sum_smul]
  convert one_smul ℝ _
  rw [← hy]
  exact Finset.sum_congr rfl fun v _ => by
    rw [IsometryEquiv.apply_symm_apply]
    linear_combination (w v * coverCount (Hyperbolic.otherGroup S.Γ) v y) * he2

end Manifold3.GromovThurston
