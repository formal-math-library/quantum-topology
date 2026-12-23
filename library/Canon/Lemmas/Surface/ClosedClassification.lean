/-
The closed surfaces without a homomorphism of the fundamental group onto the integers.
-/
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.Surface.BoundaryGluing.Presentation
import Canon.Lemmas.Surface.OddCut.Glued
import Canon.Lemmas.Surface.ReducedExhaustion
import Canon.Lemmas.Topology.SphereCone
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# Closed surfaces with finite first homology

A closed connected surface whose fundamental group has no non-trivial homomorphism to the
integers is the sphere or the projective plane, orientable or not: it is the image of a compact
oriented surface with glued boundary circles (`Surface.exists_glued_domain`), and by the
presentation of its group a handle, a tube or two folded circles would give a homomorphism, so
that there is nothing glued, or a single disc with antipodal boundary points identified.

## Main results

* `Surface.exists_hom_gluingWord_ne_one`: the homomorphisms of the presented groups.
* `Surface.exists_antipodal_quotient_of_folded_disc`: a disc with a folded circle is a
  projective plane.
* `Surface.sphere_or_projectivePlane_or_exists_hom`: the trichotomy.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology

noncomputable section

namespace Surface

/-! ### Homomorphisms to the integers -/

/-- Values of the generators in a commutative group, the two circles of each tube inverse to one
another, give a homomorphism of the presented group when the squares of the folded circles and
the free circles have product one. -/
theorem exists_hom_gluingWord_of_values {A : Type*} [CommGroup A] {g a b d : ℕ}
    (sg : Fin b → Bool) (hv : Fin g ⊕ Fin g → A) (fv : Fin a → A) (tv : Fin b → A)
    (ev : Fin d → A) (h : (∏ i, fv i) ^ 2 * ∏ i, ev i = 1) :
    ∃ χ : PresentedGroup {gluingWord (gluingBlocks g a sg d)} →* A,
      ∀ x, χ (PresentedGroup.of x) = Sum.elim hv (Sum.elim fv
        (Sum.elim (fun p => if p.2 then (tv p.1)⁻¹ else tv p.1) ev)) x := by
  set f := Sum.elim hv (Sum.elim fv
    (Sum.elim (fun p : Fin b × Bool => if p.2 then (tv p.1)⁻¹ else tv p.1) ev))
  have hblock : FreeGroup.lift f (gluingWord (gluingBlocks g a sg d)) = 1 := by
    have hh : ∀ j : Fin g, FreeGroup.lift f
        (GluingBlock.handle (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j))).word = 1 := fun j => by
      simp only [GluingBlock.word, map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_right_comm _ _ (f _)⁻¹, mul_inv_cancel, one_mul, inv_mul_cancel]
    have hf : ∀ i : Fin a, FreeGroup.lift f (GluingBlock.fold (Sum.inr (Sum.inl i))).word =
        fv i ^ 2 := fun i => by
      simp [GluingBlock.word, f, sq]
    have ht : ∀ i : Fin b, FreeGroup.lift f
        (if sg i then GluingBlock.tubeMinus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true))))
        else GluingBlock.tubePlus (Sum.inr (Sum.inr (Sum.inl (i, false))))
          (Sum.inr (Sum.inr (Sum.inl (i, true))))).word = 1 := fun i => by
      rcases sg i <;> simp [GluingBlock.word, f]
    have he : ∀ i : Fin d, FreeGroup.lift f
        (GluingBlock.free (Sum.inr (Sum.inr (Sum.inr i)))).word = ev i := fun i => by
      simp [GluingBlock.word, f]
    simp only [gluingWord, gluingBlocks, map_list_prod, List.map_map, List.map_reverse,
      List.prod_reverse, List.map_append, List.prod_append, ← Fin.prod_univ_def,
      Function.comp_def, hh, hf, ht, he, Finset.prod_const_one, Finset.prod_pow, one_mul,
      mul_one, h]
  refine ⟨PresentedGroup.toGroup (f := f) fun r hr => ?_, fun x => ?_⟩
  · rw [mem_singleton_iff.1 hr]
    exact hblock
  · exact PresentedGroup.toGroup.of _

/-- A surface with glued boundary circles other than a sphere, a disc and a disc with one folded
circle has a non-trivial homomorphism of its group to the integers. -/
theorem exists_hom_gluingWord_ne_one {g a b d : ℕ} (sg : Fin b → Bool)
    (hne : ¬(g = 0 ∧ b = 0 ∧ a + d ≤ 1)) :
    ∃ χ : PresentedGroup {gluingWord (gluingBlocks g a sg d)} →* Multiplicative ℤ, χ ≠ 1 := by
  set u : Multiplicative ℤ := Multiplicative.ofAdd 1 with hu
  have hu1 : u ≠ 1 := by simp [hu]
  have key : ∀ (hv : Fin g ⊕ Fin g → Multiplicative ℤ) (fv : Fin a → Multiplicative ℤ)
      (tv : Fin b → Multiplicative ℤ) (ev : Fin d → Multiplicative ℤ),
      (∏ i, fv i) ^ 2 * ∏ i, ev i = 1 →
      (∃ j, hv j ≠ 1) ∨ (∃ i, tv i ≠ 1) ∨ (∃ i, fv i ≠ 1) ∨ (∃ i, ev i ≠ 1) →
      ∃ χ : PresentedGroup {gluingWord (gluingBlocks g a sg d)} →* Multiplicative ℤ, χ ≠ 1 := by
    intro hv fv tv ev h hx
    obtain ⟨χ, hχ⟩ := exists_hom_gluingWord_of_values sg hv fv tv ev h
    refine ⟨χ, fun h1 => ?_⟩
    subst h1
    rcases hx with ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hj (by simpa using (hχ (Sum.inl j)).symm)
    · exact hi (by simpa using (hχ (Sum.inr (Sum.inr (Sum.inl (i, false))))).symm)
    · exact hi (by simpa using (hχ (Sum.inr (Sum.inl i))).symm)
    · exact hi (by simpa using (hχ (Sum.inr (Sum.inr (Sum.inr i)))).symm)
  rcases Nat.eq_zero_or_pos g with hg | hg
  swap
  · exact key (fun _ => u) 1 1 1 (by simp) (Or.inl ⟨Sum.inl ⟨0, hg⟩, hu1⟩)
  rcases Nat.eq_zero_or_pos b with hb | hb
  swap
  · exact key 1 1 (fun _ => u) 1 (by simp) (Or.inr (Or.inl ⟨⟨0, hb⟩, hu1⟩))
  rcases Nat.lt_or_ge 1 a with ha | ha
  · refine key 1 (Pi.mulSingle (⟨0, by omega⟩ : Fin a) u * Pi.mulSingle ⟨1, ha⟩ u⁻¹) 1 1
      (by simp [Finset.prod_mul_distrib]) (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, ?_⟩)))
    simp [Fin.ext_iff, hu1]
  rcases Nat.lt_or_ge 1 d with hd | hd
  · refine key 1 1 1 (Pi.mulSingle (⟨0, by omega⟩ : Fin d) u * Pi.mulSingle ⟨1, hd⟩ u⁻¹)
      (by simp [Finset.prod_mul_distrib]) (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, ?_⟩)))
    simp [Fin.ext_iff, hu1]
  refine key 1 (Pi.mulSingle (⟨0, by omega⟩ : Fin a) u) 1
    (Pi.mulSingle (⟨0, by omega⟩ : Fin d) (u ^ 2)⁻¹) (by simp)
    (Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, by simp [hu1]⟩)))

/-! ### The disc with a folded circle -/

/-- A map of the closed disc which identifies exactly the antipodal points of the boundary makes
its image a projective plane: the sphere maps onto it with the antipodal pairs as fibres. -/
theorem exists_antipodal_quotient {X : Type*} [TopologicalSpace X] [T2Space X]
    {G : closedBall (0 : ℂ) 1 → X} (hG : Continuous G) (hs : Surjective G)
    (heq : ∀ x y, G x = G y ↔ x = y ∨ (‖(x : ℂ)‖ = 1 ∧ (y : ℂ) = -x)) :
    ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  have hsq : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 = 1 := fun v => by
    have h := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simpa using h
  set π : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : ℂ) 1 := fun v =>
    ⟨⟨v.1 0, v.1 1⟩, by
      rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
      nlinarith [hsq v, sq_nonneg (v.1 2)]⟩
  have hπn : ∀ v, ‖(π v : ℂ)‖ = 1 → v.1 2 = 0 := fun v h => by
    have h2 : (v.1 0) ^ 2 + (v.1 1) ^ 2 = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at h
      exact h
    have := hsq v
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have hπneg : ∀ v, (π (-v) : ℂ) = -(π v : ℂ) := fun v => by
    apply Complex.ext <;> simp [π]
  have hco : ∀ i, Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => v.1 i :=
    fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hπ : Continuous π :=
    (Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))).subtype_mk _
  set Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun v =>
    if 0 ≤ v.1 2 then G (π v) else G (π (-v))
  have hedge : ∀ v, v.1 2 = 0 → G (π v) = G (π (-v)) := fun v h => by
    refine (heq _ _).2 (Or.inr ⟨?_, hπneg v⟩)
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simpa [h] using hsq v
  have hQc : Continuous Q := by
    refine continuous_if (fun v hv => hedge v ?_) (hG.comp hπ).continuousOn
      (hG.comp (hπ.comp continuous_neg)).continuousOn
    exact (frontier_le_subset_eq continuous_const (hco 2) hv).symm
  have hQneg : ∀ v, Q (-v) = Q v := fun v => by
    have h : (-v).1 2 = -(v.1 2) := rfl
    rcases lt_trichotomy (v.1 2) 0 with h0 | h0 | h0
    · rw [show Q v = G (π (-v)) from if_neg (not_le.2 h0),
        show Q (-v) = G (π (-v)) from if_pos (by rw [h]; linarith)]
    · rw [show Q v = G (π v) from if_pos h0.ge,
        show Q (-v) = G (π (-v)) from if_pos (by rw [h, h0, neg_zero]), hedge v h0]
    · rw [show Q v = G (π v) from if_pos h0.le,
        show Q (-v) = G (π (- -v)) from if_neg (by rw [h]; linarith), neg_neg]
  have hup : ∀ v w, 0 ≤ v.1 2 → 0 ≤ w.1 2 → (Q v = Q w ↔ v = w ∨ v = -w) := by
    intro v w hv hw
    constructor
    · intro h
      rw [show Q v = G (π v) from if_pos hv, show Q w = G (π w) from if_pos hw, heq] at h
      rcases h with h | ⟨h1, h2⟩
      · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
        have h0 : v.1 0 = w.1 0 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) h
        have h1 : v.1 1 = w.1 1 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im) h
        have h2 : v.1 2 = w.1 2 := by
          rw [← Real.sqrt_sq hv, ← Real.sqrt_sq hw]
          congr 1
          have := hsq v
          have := hsq w
          rw [h0, h1] at *
          linarith
        fin_cases i <;> assumption
      · have hv2 := hπn v h1
        have hw2 := hπn w (by rw [h2, norm_neg, h1])
        refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
        have h0 : w.1 0 = -(v.1 0) := congrArg Complex.re h2
        have h1' : w.1 1 = -(v.1 1) := congrArg Complex.im h2
        fin_cases i <;> simp [h0, h1', hv2, hw2]
    · rintro (rfl | rfl)
      · rfl
      · exact hQneg w
  refine ⟨Q, Topology.IsQuotientMap.of_surjective_continuous (fun x => ?_) hQc, fun v w => ?_⟩
  · obtain ⟨z, rfl⟩ := hs x
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 z.2
      rwa [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one] at this
    refine ⟨⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im,
      √(1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2))], ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2))]
    · rw [show Q _ = G (π _) from if_pos (Real.sqrt_nonneg _)]
      congr 1
  · rcases le_total 0 (v.1 2) with hv | hv <;> rcases le_total 0 (w.1 2) with hw | hw
    · exact hup v w hv hw
    · rw [← hQneg w, hup v (-w) hv (neg_nonneg.2 hw), neg_neg, or_comm]
    · rw [← hQneg v, hup (-v) w (neg_nonneg.2 hv) hw, neg_inj, neg_eq_iff_eq_neg, or_comm]
    · rw [← hQneg v, ← hQneg w, hup _ _ (neg_nonneg.2 hv) (neg_nonneg.2 hw), neg_inj, neg_inj]

/-- An injective continuous map of the unit circle into itself is a homeomorphism. -/
theorem exists_homeomorph_of_injective_sphere {k : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1}
    (hk : Continuous k) (hi : Injective k) :
    ∃ K : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1, ∀ z, K z = k z := by
  let c : Circle → Circle := fun z =>
    ⟨(k ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩ : ℂ), (k _).2⟩
  have hc : Continuous c :=
    (continuous_subtype_val.comp (hk.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hci : Injective c := fun z w h => by
    have h' : k ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩ =
        k ⟨w, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)⟩ :=
      Subtype.ext (congrArg Subtype.val h :)
    exact Subtype.ext (congrArg Subtype.val (hi h') :)
  have hs : Surjective k := fun y => by
    obtain ⟨z, hz⟩ := Circle.surjective_of_continuous_of_injective hc hci ⟨y, y.2⟩
    exact ⟨_, Subtype.ext (congrArg (Subtype.val : Circle → ℂ) hz)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hi, hs⟩) hk,
    fun _ => rfl⟩

/-- A surface of type `(0, 1, 0)` with its boundary circle folded is a projective plane. -/
theorem exists_antipodal_quotient_of_folded_disc {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] {γfold : Fin 1 → Circle → P}
    {γtube : Fin 0 → Bool → Circle → P} {γfree : Fin 0 → Circle → P} {q : P → X}
    (hP : IsOfType P 0 1 0) (h : IsCircleGluing γfold γtube γfree q) (hq : Surjective q) :
    ∃ Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
      IsQuotientMap Q ∧ ∀ v w, Q v = Q w ↔ v = w ∨ v = -w := by
  obtain ⟨e⟩ := hP.nonempty_homeomorph_closedBall
  let f : P ≃ₜ closedBall (0 : ℂ) 1 := e.trans Manifold3.complexClosedBallHomeomorph.symm
  have hb : ∀ p, ¬ IsPlanarAt p → ‖(f p : ℂ)‖ = 1 := fun p hp => by
    have h1 : ¬ ‖(e p : EuclideanSpace ℝ (Fin 2))‖ < 1 := fun hlt =>
      hp ((isPlanarAt_homeomorph_iff e).1 ((TopManifold.isPlanarAt_closedBall_iff _).2 hlt))
    have h2 : ‖(f p : ℂ)‖ = ‖(e p : EuclideanSpace ℝ (Fin 2))‖ :=
      Complex.orthonormalBasisOneI.repr.symm.norm_map _
    linarith [mem_closedBall_zero_iff.1 (f p).2, not_lt.1 h1]
  have hγ : ∀ z, ‖(f (γfold 0 z) : ℂ)‖ = 1 := fun z =>
    hb _ (h.not_isPlanarAt (Sum.inl 0) z)
  let k : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z =>
    ⟨f (γfold 0 ⟨z, z.2⟩), mem_sphere_zero_iff_norm.2 (hγ _)⟩
  have hk : Continuous k :=
    (continuous_subtype_val.comp (f.continuous.comp ((h.continuous_circle (Sum.inl 0)).comp
      (continuous_subtype_val.subtype_mk _)))).subtype_mk _
  have hki : Injective k := fun z w hzw => by
    have h' : f (γfold 0 ⟨z, z.2⟩) = f (γfold 0 ⟨w, w.2⟩) :=
      Subtype.ext (congrArg Subtype.val hzw :)
    exact Subtype.ext (congrArg Subtype.val (h.injective_circle (Sum.inl 0) (f.injective h')) :)
  obtain ⟨K, hK⟩ := exists_homeomorph_of_injective_sphere hk hki
  let ψ : closedBall (0 : ℂ) 1 ≃ₜ P := (Homeomorph.SphereCone.coneHomeomorph K).trans f.symm
  have hψ : ∀ (z : Circle) (hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1),
      ψ ⟨z, hz⟩ = γfold 0 z := fun z hz => by
    refine f.injective ?_
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    refine Subtype.ext ?_
    rw [Homeomorph.SphereCone.coneHomeomorph_apply]
    exact (Homeomorph.SphereCone.cone_of_norm_eq_one K (Circle.norm_coe z)).trans
      (congrArg Subtype.val (hK _))
  refine exists_antipodal_quotient (h.continuous.comp ψ.continuous) (hq.comp ψ.surjective)
    fun x y => ?_
  simp only [Function.comp_apply, h.eq_iff, Fin.exists_fin_one, IsEmpty.exists_iff, or_false,
    ψ.injective.eq_iff]
  have hz : ∀ w : Circle, (w : ℂ) ∈ closedBall (0 : ℂ) 1 := fun w =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe w).le
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z, hx, hy⟩
    rw [← hψ _ (hz z)] at hx
    rw [← hψ _ (hz (-z))] at hy
    rw [ψ.injective hx, ψ.injective hy]
    exact ⟨Circle.norm_coe z, Circle.coe_neg z⟩
  · rintro ⟨hx, hy⟩
    let z : Circle := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    refine ⟨z, (hψ z (hz z)).symm ▸ rfl, ?_⟩
    rw [← hψ (-z) (hz (-z))]
    exact congrArg ψ (Subtype.ext (by rw [hy, Circle.coe_neg]))

/-! ### The trichotomy -/

/-- A closed connected smooth surface is a sphere, a projective plane, or its fundamental group
maps non-trivially to the integers. -/
theorem sphere_or_projectivePlane_or_exists_hom {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    (∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∨
    ∀ x : S, ∃ χ : FundamentalGroup S x →* Multiplicative ℤ, χ ≠ 1 := by
  obtain ⟨M, _, _, _, _, _, _, j, hj, hjr, hconn⟩ :=
    Manifold.exists_interior_model_unoriented (J := 𝓡 2) (F := S) (finrank_euclideanSpace_fin)
  rw [ModelWithCorners.interior_eq_univ] at hjr
  have : ConnectedSpace M := hconn inferInstance
  let J : M ≃ₜ S := hj.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hjr)
  have : CompactSpace M := J.symm.compactSpace
  obtain ⟨P, _, _, _, g, a, b, d, γfold, γtube, γfree, q₀, hP, hq₀, hK, -⟩ :=
    exists_glued_domain (isCompact_univ (X := M))
  set q := J ∘ q₀
  have hq : IsCircleGluing γfold γtube γfree q :=
    { hq₀ with
      continuous := J.continuous.comp hq₀.continuous
      eq_iff := fun x y => J.injective.eq_iff.trans (hq₀.eq_iff x y) }
  have hqs : Surjective q := J.surjective.comp fun x => hK (mem_univ x)
  by_cases hc : g = 0 ∧ b = 0 ∧ a + d ≤ 1
  swap
  · refine Or.inr (Or.inr fun x => ?_)
    obtain ⟨sg, ⟨e⟩⟩ := hq.exists_mulEquiv_presentedGroup hP hqs x
    obtain ⟨χ, hχ⟩ := exists_hom_gluingWord_ne_one (g := g) (a := a) (d := d) sg hc
    exact ⟨χ.comp e.toMonoidHom, fun h => hχ (MonoidHom.ext fun y => by
      simpa using DFunLike.congr_fun h (e.symm y))⟩
  obtain ⟨rfl, rfl, had⟩ := hc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  swap
  · obtain ⟨rfl, rfl⟩ : a = 1 ∧ d = 0 := by omega
    exact Or.inr (Or.inl (exists_antipodal_quotient_of_folded_disc hP hq hqs))
  have hinj : Injective q := fun x y h => by
    rcases (hq.eq_iff x y).1 h with h | ⟨i, -⟩ | ⟨i, -⟩
    · exact h
    · exact i.elim0
    · exact i.elim0
  let e : P ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective q ⟨hinj, hqs⟩) hq.continuous
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨e'⟩ := hP.nonempty_homeomorph_sphere
    exact Or.inl ⟨e.symm.trans e'⟩
  exact absurd ((isPlanarAt_homeomorph_iff e).1 (isPlanarAt_of_isInteriorPoint (𝓡 2)
    finrank_euclideanSpace_fin BoundarylessManifold.isInteriorPoint))
    (hq.not_isPlanarAt (Sum.inr (Sum.inr ⟨0, hd⟩)) 1)

end Surface
