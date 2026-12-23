/-
The type of a closed surface is unique and determines the surface.
-/
import Canon.Lemmas.FundamentalGroup.SegValue
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.CrosscapPolygon
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeGenus

/-!
# The types of closed surfaces

A space is a closed surface of at most one of the two kinds, orientable of genus `g`
(`Surface.IsOfType S g 0 0`) and non-orientable of genus `g`
(`Surface.IsNonorientableOfGenus S g`), and two spaces of one type are homeomorphic.  The number
of crosscaps is one more than the rank of the classes of maps to the circle.  The product of the
loops of the letters is, in the abelianised fundamental group, an element whose square is the
class of the boundary of the polygon, so it is killed by two; a map of the polygon to the
projective plane shows that it is not trivial, and an orientable surface has no such element.

## Main statements

* `Surface.IsNonorientableOfGenus.genus_unique`
* `Surface.IsNonorientableOfGenus.nonempty_homeomorph`
* `Surface.IsNonorientableOfGenus.of_homeomorph`
* `Surface.IsNonorientableOfGenus.exists_abelianization_sq_eq_one`: the element of order two.
* `Surface.IsNonorientableOfGenus.not_isOfType`
* `Surface.closedType_unique`, `Surface.nonempty_homeomorph_of_closedType`,
  `Surface.closedType_of_homeomorph`: the same in the form `(ε, g)`.
-/

open Real Set Metric Topology FundamentalGroup

noncomputable section

namespace Surface

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {g g' : ℕ}

/-- The number of crosscaps is well defined. -/
theorem IsNonorientableOfGenus.genus_unique (h : IsNonorientableOfGenus S g)
    (h' : IsNonorientableOfGenus S g') : g = g' := by
  rw [← h.finrank_H1, ← h'.finrank_H1]

/-- Non-orientable closed surfaces of one genus are homeomorphic. -/
theorem IsNonorientableOfGenus.nonempty_homeomorph (h : IsNonorientableOfGenus S g)
    (h' : IsNonorientableOfGenus S' g) : Nonempty (S ≃ₜ S') := by
  obtain ⟨-, f, hq, hf⟩ := h
  obtain ⟨-, f', hq', hf'⟩ := h'
  obtain ⟨k, hk⟩ := CrosscapPolygon.exists_lift hf hq ⟨f', hq'.continuous⟩ fun j s hs =>
    CrosscapPolygon.rim_side hf' j hs
  obtain ⟨k', hk'⟩ := CrosscapPolygon.exists_lift hf' hq' ⟨f, hq.continuous⟩ fun j s hs =>
    CrosscapPolygon.rim_side hf j hs
  refine ⟨⟨⟨k, k', fun x => ?_, fun y => ?_⟩, k.continuous, k'.continuous⟩⟩
  · obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hk]
    exact hk' z
  · obtain ⟨z, rfl⟩ := hq'.surjective y
    rw [hk']
    exact hk z

/-- The type of a non-orientable closed surface is topological. -/
theorem IsNonorientableOfGenus.of_homeomorph (h : IsNonorientableOfGenus S g) (e : S ≃ₜ S') :
    IsNonorientableOfGenus S' g := by
  obtain ⟨hg, f, hq, hf⟩ := h
  refine ⟨hg, e ∘ f, e.isQuotientMap.comp hq, fun z w => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff]
  exact hf z w

namespace CrosscapPolygon

/-- There is a map of the disc to the unit sphere of `ℂ × ℝ` which turns half around on each of
the two sides of the first letter and stays at `(1, 0)` on the other sides. -/
theorem exists_halfTurn (hg : 0 < g) :
    ∃ v : C(closedBall (0 : ℂ) 1, sphere (0 : ℂ × ℝ) 1), ∀ t ∈ Icc (0 : ℝ) (2 * g),
      (v (edgePoint g t) : ℂ × ℝ) = ((Circle.exp (π * min (max t 0) 2) : ℂ), (0 : ℝ)) := by
  have h2 : (2 : ℝ) ≤ 2 * g := by
    have : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
    linarith
  obtain ⟨u, hu, hrim⟩ := exists_extension_rim hg
    (fun t => (Circle.exp (π * min (max t 0) 2) : ℂ)) (by fun_prop) (by
      rw [max_eq_left le_rfl, min_eq_left zero_le_two, max_eq_left (zero_le_two.trans h2),
        min_eq_right h2, mul_zero, Circle.exp_zero, mul_comm π 2, Circle.exp_two_pi])
  have hne : ∀ z : closedBall (0 : ℂ) 1, (u z, 1 - ‖(z : ℂ)‖) ≠ (0 : ℂ × ℝ) := fun z h => by
    obtain ⟨t, -, ht⟩ := hrim z (sub_eq_zero.1 (congrArg Prod.snd h)).symm
    exact Circle.coe_ne_zero _ (ht ▸ congrArg Prod.fst h)
  refine ⟨⟨fun z => ⟨‖(u z, 1 - ‖(z : ℂ)‖)‖⁻¹ • (u z, 1 - ‖(z : ℂ)‖), ?_⟩, ?_⟩, fun t ht => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne z))]
  · exact Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) fun z =>
      norm_ne_zero_iff.2 (hne z)).smul (by fun_prop)) _
  · show ‖(u (edgePoint g t), _)‖⁻¹ • (u (edgePoint g t), _) = _
    rw [show 1 - ‖(edgePoint g t : ℂ)‖ = 0 from sub_eq_zero.2 (Circle.norm_coe _).symm,
      hu t ht, Prod.norm_def, Circle.norm_coe, norm_zero, max_eq_left zero_le_one, inv_one, one_smul]

end CrosscapPolygon

open CrosscapPolygon in
/-- The abelianised fundamental group of a closed non-orientable surface has an element of order
two: the product of the loops of the letters. -/
theorem IsNonorientableOfGenus.exists_abelianization_sq_eq_one (hS : IsNonorientableOfGenus S g) :
    ∃ (x₀ : S) (a : Abelianization (FundamentalGroup S x₀)), a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨hg, f, hq, hfib⟩ := hS
  have hdisc : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall 0 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have hS : PathConnectedSpace S := hq.surjective.pathConnectedSpace hq.continuous
  set F : ℝ → S := fun t => f (edgePoint g t) with hFdef
  have hFc : Continuous F := hq.continuous.comp (continuous_edgePoint g)
  set x₀ : S := F 0
  set φ : FundamentalGroup S x₀ →* Abelianization (FundamentalGroup S x₀) := Abelianization.of
  set η : ∀ y : S, Path x₀ y := fun y => PathConnectedSpace.somePath x₀ y
  -- the loops of the letters
  have hv0 : ∀ j : Fin g, F (2 * (j : ℕ)) = x₀ := fun j => by
    have := rim_natCast hfib (m := 2 * (j : ℕ)) (by omega)
    push_cast at this
    exact this
  have hv1 : ∀ j : Fin g, F (2 * (j : ℕ) + 1) = x₀ := fun j => by
    have := rim_natCast hfib (m := 2 * (j : ℕ) + 1) (by omega)
    push_cast at this
    exact this
  let γ : Fin g → Path x₀ x₀ := fun j =>
    (segPath F (2 * (j : ℕ)) (2 * (j : ℕ) + 1) hFc.continuousOn).cast (hv0 j).symm (hv1 j).symm
  let c : Fin g → FundamentalGroup S x₀ := fun j => fromPath (Path.Homotopic.Quotient.mk (γ j))
  have hseg : ∀ j : Fin g,
      segValue φ η F (2 * (j : ℕ)) (2 * (j : ℕ) + 1) = φ (c j) := fun j => by
    rw [segValue_eq hFc.continuousOn, ← pathValue_loop φ η (γ j)]
    exact pathValue_congr_fun φ η _ _ fun t => rfl
  -- both sides of a letter have one value
  have hpair : ∀ j : Fin g, segValue φ η F (2 * (j : ℕ)) (2 * (j : ℕ) + 2) = φ (c j) ^ 2 := by
    intro j
    have h1 : segValue φ η F (2 * (j : ℕ) + 1) (2 * (j : ℕ) + 2) = φ (c j) := by
      have h := segValue_comp (φ := φ) (η := η) (a := 2 * (j : ℕ)) (b := 2 * (j : ℕ) + 1)
        (s := univ) ordConnected_univ hFc.continuousOn (θ := fun t => t + 1) (by fun_prop)
        (mapsTo_univ _ _)
      rw [show (2 : ℝ) * (j : ℕ) + 2 = 2 * (j : ℕ) + 1 + 1 by ring, ← h, ← hseg j]
      refine segValue_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have hs := rim_side hfib j (s := t - 2 * (j : ℕ))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show (2 : ℝ) * (j : ℕ) + (t - 2 * (j : ℕ)) = t by ring,
        show (2 : ℝ) * (j : ℕ) + 1 + (t - 2 * (j : ℕ)) = t + 1 by ring] at hs
      exact hs.symm
    rw [← segValue_mul_segValue (φ := φ) (η := η) ordConnected_univ hFc.continuousOn
      (mem_univ _) (mem_univ (2 * ((j : ℕ) : ℝ) + 1)) (mem_univ _), hseg, h1, sq]
  -- the boundary of the polygon dies in the disc
  have htot : segValue φ η F 0 (2 * g) = 1 := by
    let r : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _⟩
    have hr : Continuous r := Continuous.subtype_mk
      ((Continuous.inv₀ (by fun_prop) fun z => (by positivity : max 1 ‖z‖ ≠ 0)).smul
        continuous_id) _
    have hF : ∀ t, F t = f (r (Circle.exp (π * t / g))) := fun t =>
      congrArg f (Subtype.ext (by
        show _ = (max 1 ‖(Circle.exp (π * t / g) : ℂ)‖)⁻¹ • (Circle.exp (π * t / g) : ℂ)
        rw [Circle.norm_coe, max_self, inv_one, one_smul]
        rfl))
    rw [← segValue_self (φ := φ) (η := η) F 0,
      segValue_congr (G := (f ∘ r) ∘ fun t => (Circle.exp (π * t / g) : ℂ)) fun t _ => hF t,
      segValue_congr (b := (0 : ℝ)) (G := (f ∘ r) ∘ fun t => (Circle.exp (π * t / g) : ℂ))
        fun t _ => hF t,
      segValue_comp_eq_pathValue_map convex_univ (hq.continuous.comp hr).continuousOn
        (by fun_prop) (mapsTo_univ _ _) (Path.refl ⟨(Circle.exp 0 : ℂ), mem_univ _⟩)
        (by simp) (by
          have : π * (2 * g) / g = 2 * π := by field_simp
          simp [this, Circle.exp_two_pi]),
      segValue_comp_eq_pathValue_map convex_univ (hq.continuous.comp hr).continuousOn
        (by fun_prop) (mapsTo_univ _ _) (Path.refl ⟨(Circle.exp 0 : ℂ), mem_univ _⟩)
        (by simp) (by simp)]
  have hsq : (∏ j, φ (c j)) ^ 2 = 1 := by
    rw [← htot, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (hpair j).symm]
    have hind : ∀ m : ℕ, m ≤ g → segValue φ η F 0 (2 * m) =
        ∏ i ∈ Finset.range m, segValue φ η F (2 * i) (2 * i + 2) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih (by omega), segValue_mul_segValue ordConnected_univ
          hFc.continuousOn (mem_univ _) (mem_univ _) (mem_univ _)]
        push_cast
        ring_nf
    rw [hind g le_rfl,
      Fin.prod_univ_eq_prod_range (fun i : ℕ => segValue φ η F (2 * i) (2 * i + 2)) g]
  -- the map to the projective plane
  obtain ⟨v, hv⟩ := exists_halfTurn hg
  let st : Setoid (sphere (0 : ℂ × ℝ) 1) :=
    ⟨fun x y => y = x ∨ y = -x, fun x => Or.inl rfl,
      fun {x y} hxy => hxy.imp Eq.symm fun h => by rw [h, neg_neg],
      fun {x y z} hxy hyz => by
        rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;> simp⟩
  have hqP : IsQuotientMap (Quotient.mk st) := isQuotientMap_quotient_mk'
  have hcov := isQuotientCoveringMap_of_antipodal hqP fun x y => Quotient.eq (r := st)
  obtain ⟨k, hk⟩ := exists_lift hfib hq ⟨fun z => Quotient.mk st (v z),
    hqP.continuous.comp v.continuous⟩ fun j s hs => by
      have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      refine Quotient.sound ?_
      by_cases h0 : (j : ℕ) = 0
      · right
        refine Subtype.ext ?_
        rw [coe_neg_sphere, hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, h0, Nat.cast_zero, mul_zero, zero_add,
          zero_add, max_eq_left (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s),
          min_eq_left (by linarith [hs.2] : 1 + s ≤ 2), max_eq_left hs.1,
          min_eq_left (by linarith [hs.2] : s ≤ 2), mul_add, mul_one, Circle.exp_add]
        simp [Complex.exp_pi_mul_I]
      · left
        refine Subtype.ext ?_
        have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        rw [hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          max_eq_left (by linarith [hs.1]), min_eq_right (by linarith [hs.1]),
          max_eq_left (by linarith [hs.1]), min_eq_right (by linarith [hs.1])]
  let e₀ : Quotient.mk st ⁻¹' {k x₀} := ⟨v (edgePoint g 0), (hk _).symm⟩
  let χ : FundamentalGroup S x₀ →* (sphere (0 : ℝ) 1)ᵐᵒᵖ :=
    (hcov.fundamentalGroupToMulOpposite e₀).comp (FundamentalGroup.map k x₀)
  -- its lift along a letter
  have hlift : ∀ j : Fin g, χ (c j) = 1 ↔
      (v (edgePoint g (2 * (j : ℕ) + 1)) : ℂ × ℝ) = v (edgePoint g 0) := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hstart : v (edgePoint g (2 * (j : ℕ))) = v (edgePoint g 0) := by
      refine Subtype.ext ?_
      rw [hv _ ⟨by linarith, by linarith⟩, hv 0 ⟨le_rfl, by positivity⟩]
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast h0
        rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left le_rfl,
          min_eq_left zero_le_two, mul_zero, Circle.exp_zero, mul_comm π 2, Circle.exp_two_pi]
    let e₁ : Quotient.mk st ⁻¹' {k x₀} :=
      ⟨v (edgePoint g (2 * (j : ℕ) + 1)), by
        show Quotient.mk st (v _) = k x₀
        rw [← hv1 j]
        exact (hk _).symm⟩
    have hvc : ContinuousOn (fun t => v (edgePoint g t))
        (uIcc (2 * (j : ℕ) : ℝ) (2 * (j : ℕ) + 1)) :=
      (v.continuous.comp (continuous_edgePoint g)).continuousOn
    have hmono : hcov.isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk ((γ j).map k.continuous)) e₀ = e₁ := by
      refine hcov.isCoveringMap.monodromy_eq_of_map_eq
        (Path.Homotopic.Quotient.mk ((segPath (fun t => v (edgePoint g t)) _ _ hvc).cast
          hstart.symm rfl)) ?_
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      exact (hk _).symm
    show hcov.fundamentalGroupToMulOpposite e₀ _ = 1 ↔ _
    rw [hcov.fundamentalGroupToMulOpposite_eq_one_iff]
    constructor
    · intro h1
      exact congrArg (fun e : Quotient.mk st ⁻¹' {k x₀} => ((e : sphere (0 : ℂ × ℝ) 1) : ℂ × ℝ))
        (hmono.symm.trans h1)
    · intro h1
      exact hmono.trans (Subtype.ext (Subtype.ext h1))
  refine ⟨x₀, ∏ j, φ (c j), fun hone => ?_, hsq⟩
  have hχ : Abelianization.lift χ (∏ j, φ (c j)) = ∏ j, χ (c j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => Abelianization.lift_apply_of χ (c j)
  rw [hone, map_one, Finset.prod_eq_single (⟨0, hg⟩ : Fin g) ?_
    fun h0 => absurd (Finset.mem_univ _) h0] at hχ
  · have h1 := (hlift ⟨0, hg⟩).1 hχ.symm
    have : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
    rw [hv _ ⟨by simp, by simp; linarith⟩, hv 0 ⟨le_rfl, by positivity⟩] at h1
    have h2 := congrArg Prod.fst h1
    norm_num [Complex.exp_pi_mul_I] at h2
  · intro j _ hj
    refine (hlift j).2 ?_
    have h1 : (1 : ℝ) ≤ (j : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hj (Fin.ext h)
    have hj' : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    rw [hv _ ⟨by linarith, by linarith⟩, hv 0 ⟨le_rfl, by linarith⟩, max_eq_left (by linarith),
      min_eq_right (by linarith), max_eq_left le_rfl, min_eq_left zero_le_two, mul_zero,
      Circle.exp_zero, mul_comm π 2, Circle.exp_two_pi]

/-- A closed surface is not both orientable and non-orientable. -/
theorem IsNonorientableOfGenus.not_isOfType (hN : IsNonorientableOfGenus S g) (h : ℕ) :
    ¬ IsOfType S h 0 0 := by
  intro hO
  obtain ⟨x₀, a, ha, hsq⟩ := hN.exists_abelianization_sq_eq_one
  obtain ⟨e⟩ := hO.nonempty_addEquiv_abelianization_of_closed x₀
  refine ha (Additive.ofMul.injective (e.injective ?_))
  have h2 : 2 • e (Additive.ofMul a) = 0 := by
    rw [← map_nsmul, ← ofMul_pow, hsq, ofMul_one, map_zero]
  rw [ofMul_one, map_zero]
  funext i
  simpa using congrFun h2 i

/-- The type `(ε, g)` of a closed surface, `ε = true` for orientable, is unique. -/
theorem closedType_unique {b b' : Bool}
    (h : if b then IsOfType S g 0 0 else IsNonorientableOfGenus S g)
    (h' : if b' then IsOfType S g' 0 0 else IsNonorientableOfGenus S g') : b = b' ∧ g = g' := by
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false] at h h'
  · exact ⟨rfl, h.genus_unique h'⟩
  · exact absurd h' (h.not_isOfType g')
  · exact absurd h (h'.not_isOfType g)
  · exact ⟨rfl, h.genus_unique h'⟩

/-- Two closed surfaces of one type are homeomorphic. -/
theorem nonempty_homeomorph_of_closedType {b : Bool}
    (h : if b then IsOfType S g 0 0 else IsNonorientableOfGenus S g)
    (h' : if b then IsOfType S' g 0 0 else IsNonorientableOfGenus S' g) :
    Nonempty (S ≃ₜ S') := by
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at h h'
  · exact h.nonempty_homeomorph h'
  · exact nonempty_homeomorph_of_isOfType h h'

/-- The type of a closed surface is topological. -/
theorem closedType_of_homeomorph {b : Bool}
    (h : if b then IsOfType S g 0 0 else IsNonorientableOfGenus S g) (e : S ≃ₜ S') :
    if b then IsOfType S' g 0 0 else IsNonorientableOfGenus S' g := by
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at h ⊢
  · exact h.of_homeomorph e
  · exact h.of_homeomorph e

end Surface
