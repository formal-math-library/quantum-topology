import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.JacobianVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphereAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.StraightCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ParabolicCusp

/-!
# The straight volume of a cycle of a uniformizing group

A bar cycle of a group and an orientation preserving action of the group on hyperbolic space give
the sum of the signed straight volumes at the translates of one form of the cone, which does not
depend on the form. For a uniformizing group with compact quotient it is the number of times the
cycle covers, the same for every action, times the integral of the Jacobian of any equivariant map.

## Main definitions

* `Canon.UpperHalfSpace3.cycleVolume`

## Main results

* `Canon.UpperHalfSpace3.cycleVolume_eq`
* `Canon.UpperHalfSpace3.exists_cycleDegree`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

variable {H : Type*} [Group H] {σ : H →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {z : (Fin 4 → H) →₀ ℤ}

/-- Tested on real functions invariant under left translation, the chain has no boundary. -/
def IsBarCycle (z : (Fin 4 → H) →₀ ℤ) : Prop :=
  ∀ f : (Fin 3 → H) → ℝ, (∀ g s, f (fun i => g * s i) = f s) →
    (z.sum fun s k => (k : ℝ) * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (s ∘ i.succAbove)) = 0

/-- The sum of the signed straight volumes of a chain at the translates of a form. -/
def cycleVolume (σ : H →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (z : (Fin 4 → H) →₀ ℤ)
    (P : Fin 4 → ℝ) : ℝ :=
  z.sum fun s k => (k : ℝ) * straightVolume fun i => formAction (σ (s i)) P

/-- An orientation preserving action keeps the forms of the cone. -/
theorem isConeForm_formAction (hσ : ∀ h, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ h) (h : H)
    {P : Fin 4 → ℝ} (hP : IsConeForm P) : IsConeForm (formAction (σ h) P) := by
  obtain ⟨g, hg⟩ := hσ h
  rw [← hg, formAction_toIsometryEquiv]
  exact hP.congr g

/-- The triangle prism between two translates of forms. -/
def prismVolume (a b c a' b' c' : Fin 4 → ℝ) : ℝ :=
  straightVolume ![a, a', b', c'] - straightVolume ![a, b, b', c'] + straightVolume ![a, b, c, c']

/-- Over a cycle the sum of the signed volumes does not depend on the form. -/
theorem cycleVolume_eq (hσ : ∀ h, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ h) (hz : IsBarCycle z)
    {P Q : Fin 4 → ℝ} (hP : IsConeForm P) (hQ : IsConeForm Q) :
    cycleVolume σ z P = cycleVolume σ z Q := by
  have hcoc : ∀ a b c d e, IsConeForm a → IsConeForm b → IsConeForm c → IsConeForm d →
      IsConeForm e → straightVolume ![b, c, d, e] - straightVolume ![a, c, d, e] +
        straightVolume ![a, b, d, e] - straightVolume ![a, b, c, e] +
        straightVolume ![a, b, c, d] = 0 := fun a b c d e ha hb hc hd he => by
    have h := sum_straightVolume_succAbove (w := ![a, b, c, d, e])
      fun l => by fin_cases l <;> assumption
    have w0 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (0 : Fin 5).succAbove = ![b, c, d, e] := by
      funext k; fin_cases k <;> rfl
    have w1 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (1 : Fin 5).succAbove = ![a, c, d, e] := by
      funext k; fin_cases k <;> rfl
    have w2 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (2 : Fin 5).succAbove = ![a, b, d, e] := by
      funext k; fin_cases k <;> rfl
    have w3 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (3 : Fin 5).succAbove = ![a, b, c, e] := by
      funext k; fin_cases k <;> rfl
    have w4 : (![a, b, c, d, e] : Fin 5 → Fin 4 → ℝ) ∘ (4 : Fin 5).succAbove = ![a, b, c, d] := by
      funext k; fin_cases k <;> rfl
    simp only [Fin.sum_univ_five, w0, w1, w2, w3, w4] at h
    norm_num at h
    linarith
  set p : H → Fin 4 → ℝ := fun h => formAction (σ h) P with hp
  set q : H → Fin 4 → ℝ := fun h => formAction (σ h) Q with hq
  have hpc : ∀ h, IsConeForm (p h) := fun h => isConeForm_formAction hσ h hP
  have hqc : ∀ h, IsConeForm (q h) := fun h => isConeForm_formAction hσ h hQ
  set η : (Fin 3 → H) → ℝ := fun t =>
    prismVolume (p (t 0)) (p (t 1)) (p (t 2)) (q (t 0)) (q (t 1)) (q (t 2)) with hη
  have hinv : ∀ g t, η (fun i => g * t i) = η t := fun g t => by
    obtain ⟨b, hb⟩ := hσ g
    have e : ∀ (R : Fin 4 → ℝ) h, formAction (σ (g * h)) R =
        congrMatrix b *ᵥ formAction (σ h) R := fun R h => by
      rw [map_mul, map_mul, ← formAction_toIsometryEquiv, hb]
      rfl
    have e' : ∀ a c d f : Fin 4 → ℝ, straightVolume ![congrMatrix b *ᵥ a, congrMatrix b *ᵥ c,
        congrMatrix b *ᵥ d, congrMatrix b *ᵥ f] = straightVolume ![a, c, d, f] := fun a c d f => by
      rw [← straightVolume_congr b ![a, c, d, f]]
      congr 1
      funext k
      fin_cases k <;> rfl
    simp only [hη, hp, hq, prismVolume, e, e']
  have key : ∀ s : Fin 4 → H,
      straightVolume (fun i => q (s i)) - straightVolume (fun i => p (s i)) =
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * η (s ∘ i.succAbove) := fun s => by
    have h0 := hcoc _ _ _ _ _ (hpc (s 0)) (hqc (s 0)) (hqc (s 1)) (hqc (s 2)) (hqc (s 3))
    have h1 := hcoc _ _ _ _ _ (hpc (s 0)) (hpc (s 1)) (hqc (s 1)) (hqc (s 2)) (hqc (s 3))
    have h2 := hcoc _ _ _ _ _ (hpc (s 0)) (hpc (s 1)) (hpc (s 2)) (hqc (s 2)) (hqc (s 3))
    have h3 := hcoc _ _ _ _ _ (hpc (s 0)) (hpc (s 1)) (hpc (s 2)) (hpc (s 3)) (hqc (s 3))
    have eq : (fun i => q (s i)) = ![q (s 0), q (s 1), q (s 2), q (s 3)] := by
      funext i; fin_cases i <;> rfl
    have ep : (fun i => p (s i)) = ![p (s 0), p (s 1), p (s 2), p (s 3)] := by
      funext i; fin_cases i <;> rfl
    rw [eq, ep]
    simp [Fin.sum_univ_four, hη, prismVolume, Fin.succAbove]
    linarith
  have h := hz η hinv
  simp only [← key, Finsupp.sum, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  simp only [cycleVolume, Finsupp.sum]
  exact h.symm

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- The vertices of a simplex of the group at `(0, 1)`. -/
def orbitVertices (s : Fin 4 → Γ) : Fin 4 → Fin 4 → ℝ := fun i => lorentzPoint ((s i).1 default)

/-- The count of a cycle at a point, over all translates. -/
def cycleCount (z : (Fin 4 → Γ) →₀ ℤ) (p : UpperHalfSpace3) : ℤ :=
  ∑ s ∈ z.support, z s * ∑ᶠ γ : Γ, coneSign (orbitVertices s) (lorentzPoint (γ⁻¹.1 p))

/-- Only finitely many translates of a simplex of the group meet a compact set. -/
theorem finite_spanCone_meet (hΓ : IsUniformizingGroup Γ X) (s : Fin 4 → Γ)
    {K : Set UpperHalfSpace3} (hK : IsCompact K) : {γ : Γ | ∃ q : UpperHalfSpace3,
      lorentzPoint q ∈ spanCone (orbitVertices s) ∧ γ • q ∈ K}.Finite := by
  have := hΓ.properlyDiscontinuous
  set V := convexHull ℝ (range (orbitVertices s)) with hV
  have hVt : V ⊆ timelike := convexHull_min
    (range_subset_iff.2 fun l => lorentzPoint_timelike _) convex_timelike
  have hC : IsCompact (rayPoint '' V) :=
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (continuousOn_rayPoint.mono hVt)
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hC hK).subset
    fun γ hγ => ?_
  obtain ⟨q, ⟨t, ht, htq⟩, hqK⟩ := hγ
  refine ⟨γ • q, ⟨q, ?_, rfl⟩, hqK⟩
  have hS : 0 < ∑ l, t l := (Finset.sum_nonneg fun l _ => ht l).lt_of_ne' fun h0 => by
    have h1 := (lorentzPoint_mem q).1.2.2.2
    rw [← htq, Finset.sum_congr rfl fun l hl => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun l _ => ht l).1 h0 l hl]] at h1
    simp at h1
  refine ⟨∑ l, (t l / ∑ m, t m) • orbitVertices s l, (convex_convexHull ℝ _).sum_mem
    (fun l _ => div_nonneg (ht l) hS.le) (by rw [← Finset.sum_div, div_self hS.ne'])
    fun l _ => subset_convexHull ℝ _ (mem_range_self l), ?_⟩
  rw [show ∑ l, (t l / ∑ m, t m) • orbitVertices s l = (∑ m, t m)⁻¹ • lorentzPoint q by
    simp [← htq, Finset.smul_sum, smul_smul, div_eq_inv_mul]]
  exact rayPoint_smul_lorentzPoint (inv_pos.2 hS) q

/-- A cycle of a uniformizing group covers almost every point the same number of times. -/
theorem exists_cycleCount_eq (hΓ : IsUniformizingGroup Γ X) (horient : ∀ γ : Γ,
    ∃ g : SL(2, ℂ), toIsometryEquiv g = γ.1) {z : (Fin 4 → Γ) →₀ ℤ} (hz : IsBarCycle z) :
    ∃ n : ℤ, ∀ᵐ p ∂hyperbolicMeasure, cycleCount z p = n := by
  classical
  have := hΓ.countable
  have := hΓ.properlyDiscontinuous
  let D : HyperbolicDevelopingPair Γ :=
    { developingMap := id
      holonomy := Γ.subtype
      isUniformizingGroup := ⟨hΓ.properlyDiscontinuous, hΓ.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
      isLocalHomeomorph := (Homeomorph.refl UpperHalfSpace3).isLocalHomeomorph
      map_smul := fun _ _ => rfl }
  let A : Γ →* Matrix (Fin 4) (Fin 4) ℝ :=
    { toFun := fun γ => LinearMap.toMatrix' (formAction γ.1 : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
      map_one' := by
        rw [OneMemClass.coe_one, map_one]
        exact LinearMap.toMatrix'_id
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, map_mul]
        exact LinearMap.toMatrix'_mul _ _ }
  have hA : ∀ γ x, A γ *ᵥ x = formAction γ.1 x := fun γ x => LinearMap.toMatrix'_mulVec _ _
  -- the slot of a triple of the group
  let S : (Fin 3 → Γ) → (Fin 3 → Fin 4 → ℝ) × Set UpperHalfSpace3 := fun u =>
    let w := fun l => normalizeForm (lorentzPoint ((u l).1 default))
    (w, coneRegion (spanCone w))
  have hslot : ∀ (s : Fin 4 → Γ) (γ : Γ) (i : Fin 4),
      ((translateForms (A γ) (orbitVertices s) ∘ i.succAbove, {p | γ⁻¹ • p ∈
        (Set.univ : Set UpperHalfSpace3) ∧ D.developingMap p ∈ coneRegion (spanCone
          (translateForms (A γ) (orbitVertices s) ∘ i.succAbove))}) :
          (Fin 3 → Fin 4 → ℝ) × Set UpperHalfSpace3) =
        S fun l => γ * s (i.succAbove l) := fun s γ i => by
    have e : translateForms (A γ) (orbitVertices s) ∘ i.succAbove =
        fun l => normalizeForm (lorentzPoint ((γ * s (i.succAbove l)).1 default)) := by
      funext l
      simp only [Function.comp_apply, translateForms, orbitVertices, hA, formAction_lorentzPoint,
        Subgroup.coe_mul, IsometryEquiv.mul_apply]
    refine Prod.ext e ?_
    simp only [e, mem_univ, true_and, D, id_eq, S]
    rfl
  let C : StraightCover D z.support :=
    { coeff := fun s => z s
      vert := fun s => orbitVertices s.1
      sheet := fun _ => univ
      action := A
      action_spec := fun γ => by
        obtain ⟨g, hg⟩ := horient γ
        refine ⟨g, hg.symm, Matrix.ext_of_mulVec_single fun k => ?_⟩
        rw [hA, ← hg, formAction_toIsometryEquiv]
      isConeForm := fun s l => (lorentzPoint_mem _).1
      isOpen_sheet := fun _ => isOpen_univ
      injOn_sheet := fun _ => Function.injective_id.injOn
      cone_subset := fun _ q _ => ⟨q, mem_univ q, rfl⟩
      finite_meet := fun s K hK => (finite_spanCone_meet hΓ s.1 hK).subset
        fun γ ⟨q, _, hq, hqK⟩ => ⟨q, hq, hqK⟩
      cancel := fun Φ hfin => by
        simp only [hslot] at hfin ⊢
        set T := hfin.toFinset.image fun x : z.support × Γ × Fin 4 => x.2.1 with hT
        have hΦT : ∀ (x : z.support) (γ : Γ) (i : Fin 4),
            Φ (S fun l => γ * x.1 (i.succAbove l)) ≠ 0 → γ ∈ T := fun x γ i hx =>
          Finset.mem_image.2 ⟨(x, γ, i), hfin.mem_toFinset.2 hx, rfl⟩
        have h := hz (fun t => ((∑ᶠ γ : Γ, Φ (S fun l => γ * t l) : ℤ) : ℝ)) fun g t => by
          rw [← finsum_comp_equiv (Equiv.mulRight g) (f := fun γ : Γ => Φ (S fun l => γ * t l))]
          simp [mul_assoc]
        rw [finsum_eq_finsetSum_of_support_subset _
          (s := Finset.univ ×ˢ T ×ˢ Finset.univ) fun x hx => by
            simpa using hΦT x.1 x.2.1 x.2.2 (right_ne_zero_of_mul hx)]
        rw [Finsupp.sum, ← Finset.sum_attach] at h
        have hs : ∀ (x : z.support) (i : Fin 4),
            (∑ᶠ γ : Γ, Φ (S fun l => γ * (x.1 ∘ i.succAbove) l)) =
              ∑ γ ∈ T, Φ (S fun l => γ * x.1 (i.succAbove l)) := fun x i =>
          finsum_eq_finsetSum_of_support_subset _ fun γ hγ => hΦT x γ i hγ
        simp only [hs] at h
        rw [Finset.sum_product, ← @Int.cast_inj ℝ, Int.cast_zero, ← h]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring }
  obtain ⟨n, hn⟩ := C.exists_degree_eq
  refine ⟨n, C.ae_isGeneric.mono fun p hp => ?_⟩
  rw [← hn p hp, cycleCount, StraightCover.degree, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun s _ => congrArg _ (finsum_congr fun γ => ?_)
  rw [StraightCover.term, if_pos (mem_univ _), StraightCover.coneSign_forms]
  rfl

/-- An integral over space as an integral of the sum over the translates. -/
theorem integral_eq_setIntegral_tsum [Countable Γ] {f : UpperHalfSpace3 → ℝ}
    (hi : Integrable f hyperbolicMeasure) {D : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain Γ D hyperbolicMeasure) :
    ∫ p, f p ∂hyperbolicMeasure = ∫ p in D, ∑' γ : Γ, f (γ⁻¹ • p) ∂hyperbolicMeasure := by
  have hm : ∀ γ : Γ, AEStronglyMeasurable (fun p => f (γ⁻¹ • p))
      (hyperbolicMeasure.restrict D) := fun γ =>
    (hi.1.comp_measurePreserving
      (MeasureTheory.measurePreserving_smul (γ⁻¹ : Γ) hyperbolicMeasure)).restrict
  have hlen : ∑' γ : Γ, ∫⁻ p in D, ‖f (γ⁻¹ • p)‖ₑ ∂hyperbolicMeasure ≠ ⊤ :=
    (hD.lintegral_eq_tsum' (fun p => ‖f p‖ₑ)) ▸ hi.2.ne
  rw [hD.integral_eq_tsum' f hi, integral_tsum hm hlen]

/-- The integral over space of the count times an invariant function is the count times the
integral over a fundamental domain. -/
theorem integral_sum_coneSign_mul (hΓ : IsUniformizingGroup Γ X) {z : (Fin 4 → Γ) →₀ ℤ} {n : ℤ}
    (hn : ∀ᵐ p ∂hyperbolicMeasure, cycleCount z p = n) {J : UpperHalfSpace3 → ℝ}
    (hJ : ∀ (γ : Γ) p, J (γ • p) = J p) (hi : Integrable (fun p => (∑ s ∈ z.support,
      (z s : ℝ) * coneSign (orbitVertices s) (lorentzPoint p)) * J p) hyperbolicMeasure)
    {D : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure) :
    ∫ p, (∑ s ∈ z.support, (z s : ℝ) * coneSign (orbitVertices s) (lorentzPoint p)) * J p
      ∂hyperbolicMeasure = n * ∫ p in D, J p ∂hyperbolicMeasure := by
  have := hΓ.countable
  rw [integral_eq_setIntegral_tsum hi hD, ← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae (hn.mono fun p hp => ?_))
  simp only [hJ, tsum_mul_right]
  rw [← hp, cycleCount]
  congr 1
  have hfin : ∀ s, (Function.support fun γ : Γ =>
      coneSign (orbitVertices s) (lorentzPoint (γ⁻¹.1 p))).Finite := fun s =>
    (finite_spanCone_meet hΓ s (isCompact_singleton (x := p))).subset fun γ hγ =>
      ⟨γ⁻¹ • p, mem_spanCone_of_coneSign hγ, smul_inv_smul γ p⟩
  have hs : ∀ s ∈ z.support, Summable fun γ : Γ =>
      (z s : ℝ) * coneSign (orbitVertices s) (lorentzPoint (γ⁻¹ • p)) := fun s _ =>
    summable_of_hasFiniteSupport ((hfin s).subset fun γ hγ (h :
        coneSign (orbitVertices s) (lorentzPoint (γ⁻¹.1 p)) = 0) => hγ (by
      show (z s : ℝ) * coneSign (orbitVertices s) (lorentzPoint (γ⁻¹.1 p)) = 0
      rw [h, Int.cast_zero, mul_zero]))
  rw [Summable.tsum_finsetSum hs, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tsum_mul_left, Int.cast_mul, finsum_eq_finsetSum_of_support_subset _
    (s := (hfin s).toFinset) (by simp), Int.cast_sum, tsum_eq_sum fun γ hγ => ?_]
  · rfl
  · exact Int.cast_eq_zero.2 (Function.notMem_support.1 fun h => hγ ((hfin s).mem_toFinset.2 h))

/-- The count of a cycle of a cocompact group gives the straight volume at every action: the
integral of the Jacobian of an equivariant map, times the count. -/
theorem exists_cycleDegree [CompactSpace X] (hΓ : IsUniformizingGroup Γ X) (horient : ∀ γ : Γ,
    ∃ g : SL(2, ℂ), toIsometryEquiv g = γ.1) {z : (Fin 4 → Γ) →₀ ℤ} (hz : IsBarCycle z)
    {D : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure) :
    ∃ n : ℤ, ∀ (σ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)),
      (∀ γ, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ γ) → ∀ F : UpperHalfSpace3 → UpperHalfSpace3,
      (∀ (γ : Γ) x, F (γ.1 x) = σ γ (F x)) → ContDiffOn ℝ 1 (coneLift F) timelike →
      (∀ x, |liftJacobian F x| ≤ 1) → ∀ {P : Fin 4 → ℝ}, IsConeForm P →
        cycleVolume σ z P = n * ∫ p in D, liftJacobian F p ∂hyperbolicMeasure := by
  have := hΓ.countable
  obtain ⟨n, hn⟩ := exists_cycleCount_eq hΓ horient hz
  refine ⟨n, fun σ hσ F heq hF hJ P hP => ?_⟩
  choose g hg using horient
  choose g' hg' using hσ
  have hFg : ∀ (γ : Γ) p, F (g γ • p) = g' γ • F p := fun γ p => by
    rw [← toIsometryEquiv_apply, ← toIsometryEquiv_apply, hg, hg', heq]
  have hsum : cycleVolume σ z P =
      ∑ s ∈ z.support, (z s : ℝ) * jacobianVolume F (orbitVertices s) := by
    rw [cycleVolume_eq (fun γ => ⟨g' γ, hg' γ⟩) hz hP (lorentzPoint_mem (F default)).1,
      ← sum_straightVolume_coneLift hF hJ hFg (y := orbitVertices)
        (fun s _ i => lorentzPoint_timelike _) (fun η hη => ?_)]
    · refine Finset.sum_congr rfl fun s _ => congrArg _
        (congrArg straightVolume (funext fun i => ?_))
      have h := coneLift_smul_lorentzPoint F one_pos ((s i).1 default)
      rw [one_smul, one_smul] at h
      rw [orbitVertices, h, heq, formAction_lorentzPoint]
    · refine Eq.trans ?_ (hz (fun t => η fun l => lorentzPoint ((t l).1 default)) fun γ t => ?_)
      · rfl
      · rw [← hη γ (fun l => lorentzPoint ((t l).1 default)) fun l => lorentzPoint_timelike _]
        congr 1
        funext l
        simp only [Function.comp_apply, congrCLM_apply, ← lorentzPoint_smul,
          ← toIsometryEquiv_apply, hg, Subgroup.coe_mul, IsometryEquiv.mul_apply]
  have hJi : ∀ (γ : Γ) p, liftJacobian F (γ • p) = liftJacobian F p := fun γ p => by
    show liftJacobian F (γ.1 p) = _
    rw [← hg γ, toIsometryEquiv_apply, liftJacobian_smul_eq hF (hFg γ)]
  have hterm : ∀ s : Fin 4 → Γ, Integrable (fun p => (z s : ℝ) *
      ((coneSign (orbitVertices s) (lorentzPoint p) : ℝ) * liftJacobian F p)) hyperbolicMeasure :=
    fun s => (integrable_coneSign_mul hF hJ fun l => (lorentzPoint_mem _).1).const_mul _
  have e : (fun p => (∑ s ∈ z.support, (z s : ℝ) * coneSign (orbitVertices s) (lorentzPoint p)) *
      liftJacobian F p) = fun p => ∑ s ∈ z.support, (z s : ℝ) *
        ((coneSign (orbitVertices s) (lorentzPoint p) : ℝ) * liftJacobian F p) := by
    simp only [Finset.sum_mul, mul_assoc]
  rw [hsum, ← integral_sum_coneSign_mul hΓ hn hJi
    (e ▸ integrable_finsetSum _ fun s _ => hterm s) hD, e, integral_finsetSum _ fun s _ => hterm s]
  simp only [jacobianVolume, integral_const_mul]

end Canon.UpperHalfSpace3

end
