/-
The value of a product of a cocycle of a factor and a point class on a positive simplex.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Value
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.PointClass
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Staircase

/-!
# The orientation of a product of two balls

In the ball of `ℂ^(a+b)` let `T` be a cocycle of degree `2 a` vanishing off the last axis and `τ`
a point cocycle of the last coordinates.  The product, corrected to vanish off the centre, takes
on every positive simplex the product of the values of the two on positive simplices of the
factors: the complex orientation of a product is the product of the orientations.

Route: on the cross product of two simplices the restriction of `T` to the first axis may replace
`T`, and the cap product of list cocycles gives the product; the only simplex of the shuffle
product through the centre is the staircase, a positive simplex; positive simplices are
homologous relative to the complement of the centre.

## Main definitions

* `StableMappingClass.Moduli.ballFst`, `StableMappingClass.Moduli.ballSnd`,
  `StableMappingClass.Moduli.ballSlice`: the coordinates and the first axis.

## Main results

* `StableMappingClass.Moduli.value_eq_of_isPositiveSimplexAtZero`: equal values on positive
  simplices.
* `StableMappingClass.Moduli.value_cup_eq_mul`: the product.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open ModuliIntersectionData StableMappingClass.Moduli.VertexList

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- The centre of the unit ball. -/
abbrev ballZero (d : ℕ) : Metric.ball (0 : Fin d → ℂ) 1 :=
  ⟨0, Metric.mem_ball_self one_pos⟩

/-- **A cocycle supported at the centre has the same value on all positive simplices.** -/
theorem value_eq_of_isPositiveSimplexAtZero {d : ℕ}
    {T : singularCochain (Metric.ball (0 : Fin d → ℂ) 1) ℂ (2 * d)}
    (hT : IsRelCocycleOn {ballZero d} univ T) {p p' : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p) (hp' : IsPositiveSimplexAtZero p')
    {s s' : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋2 * d⦌}
    (hs : IsAffineSimplex id p s) (hs' : IsAffineSimplex id p' s') : T s = T s' := by
  have hid : IsOpenEmbedding (id : Metric.ball (0 : Fin d → ℂ) 1 → _) := IsOpenEmbedding.id
  obtain ⟨σ, hσ, hσo⟩ := exists_ballSimplex hid hp
  obtain ⟨σ', hσ', hσo'⟩ := exists_ballSimplex hid hp'
  have key : ∀ {p s} (σ : C(stdSimplex ℝ (Fin (2 * d + 1)), Metric.ball (0 : Fin d → ℂ) 1)),
      (∀ t, (σ t : Fin d → ℂ) = SingularSimplex.affine p t) → IsAffineSimplex id p s →
      T s = Finsupp.linearCombination ℤ T (Finsupp.single (SingularSimplex.ofMap σ) 1) :=
    fun {p s} σ hσ hs => by
    rw [Finsupp.linearCombination_single, one_smul]
    refine congrArg T (SingularSimplex.ext_toMap fun t => ?_)
    rw [SingularSimplex.toMap_ofMap]
    exact toMap_eq_of_isAffineSimplex hs σ hσ t
  rw [key σ hσ hs, key σ' hσ' hs']
  exact HomologousRel.linearCombination_eq (R := ℂ) (hT.1.mono (compl_eq_univ_sdiff _).le)
    (isVanishingOn_univ_iff.1 hT.2)
    ((ballChart id hid).isOrientation_orientation.homologousRel hσo hσo')

section Product

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m n r : ℕ}

/-- The cross product of two simplices. -/
theorem crossChain_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (ρ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    crossChain r (Finsupp.single σ 1) (Finsupp.single ρ 1) =
      readList r σ ρ (shuffle (List.finRange (m + 1)) (List.finRange (n + 1))) := by
  simp [crossChain]

/-- The values of a cocycle supported at a point on a simplex whose faces avoid it form a list
cocycle. -/
theorem isListCocycle_listTotal_single {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌} {x₀ : X}
    (hσ : ∀ w : stdSimplex ℝ (Fin (m + 1)), (∃ i, w i = 0) → SingularSimplex.toMap σ w ≠ x₀)
    {t : singularCochain X ℂ m} (ht : IsRelCocycleOn {x₀} univ t) :
    IsListCocycle ℂ m m (listTotal m (Finsupp.single σ 1) t) where
  coboundary_eq_zero := listCoboundary_listTotal _
    (mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 ht.2))
  face_eq_zero l := Finset.sum_eq_zero fun i _ => by
    by_cases hl : l.length = m + 1
    · rw [listTotal, Finsupp.linearCombination_single, one_smul, listValue,
        dif_pos (by simpa using hl), ht.1 _ fun w => ?_, mul_zero]
      rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
      refine ⟨mem_univ _, fun h => hσ _ ⟨i, ?_⟩ h⟩
      simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, listVertices,
        Fin.succAbove_ne]
    · simp [listTotal, listValue, hl]

variable {x₀ : X} {y₀ c : Y} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌}
  {ρ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌}
  (hσ : ∀ w : stdSimplex ℝ (Fin (m + 1)), (∃ i, w i = 0) → SingularSimplex.toMap σ w ≠ x₀)
  (hρ : ∀ w : stdSimplex ℝ (Fin (n + 1)), (∃ i, w i = 0) → SingularSimplex.toMap ρ w ≠ y₀)

include hσ hρ in
/-- A coboundary of a cochain vanishing off both axes has value zero on the cross product. -/
theorem value_coboundary_crossChain {k : ℕ} (hk : m + n = k + 1) {β : singularCochain (X × Y) ℂ k}
    (h₁ : IsVanishingOn β (Prod.fst ⁻¹' {x₀})ᶜ) (h₂ : IsVanishingOn β (Prod.snd ⁻¹' {y₀})ᶜ) :
    Finsupp.linearCombination ℤ (singularCoboundary ℂ (X × Y) ℂ k β)
      (crossChain (k + 1) (Finsupp.single σ 1) (Finsupp.single ρ 1)) = 0 := by
  rw [crossChain_single, linearCombination_singularCoboundary_eq (R := ℂ)]
  exact eq_zero_on_readList_boundary hk σ ρ h₁ h₂ (fun w hw _ => hσ w hw) fun w hw _ => hρ w hw

variable (K : C(unitInterval × Y, Y)) (hK0 : ∀ y, K (0, y) = y) (hK1 : ∀ y, K (1, y) = c)

include hσ hρ hK0 hK1 in
/-- **The value on a cross product.**  A cocycle supported on the second axis times a point
cocycle of the second factor has on the cross product the product of the values. -/
theorem value_cup_crossChain (hr : m + n = r)
    {T : singularCochain (X × Y) ℂ m} (hT : IsRelCocycleOn (Prod.fst ⁻¹' {x₀}) univ T)
    {τ : singularCochain Y ℂ n} (hτ : IsRelCocycleOn {y₀} univ τ) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) m n r T
        (singularCochainMap ℂ ℂ n (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) τ))
      (crossChain r (Finsupp.single σ 1) (Finsupp.single ρ 1)) =
      singularCochainMap ℂ ℂ m ((ContinuousMap.id X).prodMk (ContinuousMap.const X c)) T σ *
        τ ρ := by
  set j : C(X, X × Y) := (ContinuousMap.id X).prodMk (ContinuousMap.const X c)
  set fst : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  set snd : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  set t := singularCochainMap ℂ ℂ m j T
  have ht : IsRelCocycleOn {x₀} univ t := by
    refine ⟨(IsVanishingOn.singularCochainMap ℂ j hT.1).mono fun x hx =>
      ⟨mem_univ _, fun h => hx.2 h⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary]
    exact (IsVanishingOn.singularCochainMap ℂ j hT.2).mono fun x _ => mem_univ _
  -- `T` and the pull-back of its restriction have the same values
  have hkill : KillsRelCycles (Prod.fst ⁻¹' {x₀}) univ (T - singularCochainMap ℂ ℂ m fst t) := by
    intro z _ hz
    let H : C(unitInterval × (X × Y), X × Y) := ⟨fun p => (p.2.1, K (p.1, p.2.2)), by fun_prop⟩
    have h := hT.value_eq_of_homotopy H (A := (Prod.fst ⁻¹' {x₀})ᶜ) (fun _ => mem_univ _)
      (fun x hx _ h => hx h) (singularChainsIn_mono (fun x hx => hx.2) _ hz)
    have e0 : homotopySlice H 0 = ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Prod.ext rfl (hK0 p.2)
    have e1 : homotopySlice H 1 = j.comp fst :=
      ContinuousMap.ext fun p => Prod.ext rfl (hK1 p.2)
    rw [e0, e1, singularChainPush_comp,
      ← linearCombination_singularCochainMap_eq (R := ℂ) _ (ContinuousMap.id _),
      singularCochainMap_id, LinearMap.id_apply] at h
    rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
      linearCombination_singularCochainMap_eq, h, sub_self]
  have hτ' : singularCoboundary ℂ (X × Y) ℂ n (singularCochainMap ℂ ℂ n snd τ) = 0 := by
    rw [← singularCochainMap_singularCoboundary, isVanishingOn_univ_iff.1 hτ.2, map_zero]
  rcases m with - | p
  · -- in degree zero the two cochains agree
    have hTe : T = singularCochainMap ℂ ℂ 0 fst t := funext fun s => by
      have h := hkill (Finsupp.single s 1) (single_mem_singularChainsIn_of_forall_mem s
        (fun _ => mem_univ _) 1) (Submodule.zero_mem _)
      rwa [Finsupp.linearCombination_single, one_smul, Pi.sub_apply, sub_eq_zero] at h
    subst r
    rw [hTe, linearCombination_cross_crossChain rfl rfl,
      linearCombination_cap_shuffle le_rfl (isListCocycle_listTotal_single hσ ht)
        (isListCocycle_listTotal_single hρ hτ), if_pos rfl, listTotal_finRange, listTotal_finRange,
      Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  obtain ⟨β, hβS, hβ⟩ := hkill.exists_primitive
  have hTe : T = singularCochainMap ℂ ℂ (p + 1) fst t + singularCoboundary ℂ (X × Y) ℂ p β := by
    have := isVanishingOn_univ_iff.1 hβ
    rwa [sub_eq_zero, sub_eq_iff_eq_add'] at this
  subst r
  rw [hTe, map_add, LinearMap.add_apply, linearCombination_add_cochain,
    linearCombination_cross_crossChain rfl rfl,
    linearCombination_cap_shuffle le_rfl (isListCocycle_listTotal_single hσ ht)
      (isListCocycle_listTotal_single hρ hτ), if_pos rfl, listTotal_finRange, listTotal_finRange,
    Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
    add_eq_left]
  have hd : singularCoboundary ℂ (X × Y) ℂ (p + n)
      (cochainCupAux (LinearMap.mul ℂ ℂ) p n (p + n) β (singularCochainMap ℂ ℂ n snd τ)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) (p + 1) n (p + n + 1) (singularCoboundary ℂ (X × Y) ℂ p β)
        (singularCochainMap ℂ ℂ n snd τ) := by
    rw [singularCoboundary_cochainCupAux, hτ', map_zero, smul_zero, add_zero]
  rw [show p + 1 + n = p + n + 1 by omega, ← hd]
  refine value_coboundary_crossChain hσ hρ (by omega) (fun τ' hτ'' => ?_) fun τ' hτ'' => ?_
  · rw [cochainCupAux_apply, hβS _ fun w => ?_, map_zero, LinearMap.zero_apply]
    rw [SingularSimplex.map_eq_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact ⟨mem_univ _, hτ'' _⟩
  · rw [cochainCupAux_apply, singularCochainMap_apply, hτ.1 _ fun w => ?_, map_zero]
    exact ⟨mem_univ _, hτ'' _⟩

end Product

variable (a b : ℕ)

/-- The first coordinates on the ball. -/
def ballFst : C(Metric.ball (0 : Fin (a + b) → ℂ) 1, Metric.ball (0 : Fin a → ℂ) 1) :=
  ⟨fun v => ⟨(splitCoord a b v.1).1, mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun i =>
    (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 v.2) (Fin.castAdd b i))⟩,
    ((splitCoord a b).continuous.comp continuous_subtype_val).fst.subtype_mk _⟩

/-- The last coordinates on the ball. -/
def ballSnd : C(Metric.ball (0 : Fin (a + b) → ℂ) 1, Metric.ball (0 : Fin b → ℂ) 1) :=
  ⟨fun v => ⟨(splitCoord a b v.1).2, mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun i =>
    (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 v.2) (Fin.natAdd a i))⟩,
    ((splitCoord a b).continuous.comp continuous_subtype_val).snd.subtype_mk _⟩

/-- The product of the balls in the ball. -/
def ballPair : C(Metric.ball (0 : Fin a → ℂ) 1 × Metric.ball (0 : Fin b → ℂ) 1,
    Metric.ball (0 : Fin (a + b) → ℂ) 1) :=
  ⟨fun v => ⟨(splitCoord a b).symm (v.1.1, v.2.1), splitCoord_symm_mem_ball v.1.2 v.2.2⟩,
    ((splitCoord a b).symm.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The first axis of the ball. -/
def ballSlice : C(Metric.ball (0 : Fin a → ℂ) 1, Metric.ball (0 : Fin (a + b) → ℂ) 1) :=
  (ballPair a b).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (ballZero b)))

variable {a b}

/-- The first coordinates of a pair. -/
theorem ballFst_ballPair (v : Metric.ball (0 : Fin a → ℂ) 1 × Metric.ball (0 : Fin b → ℂ) 1) :
    ballFst a b (ballPair a b v) = v.1 :=
  Subtype.ext (congrArg Prod.fst ((splitCoord a b).apply_symm_apply (v.1.1, v.2.1)))

/-- The last coordinates of a pair. -/
theorem ballSnd_ballPair (v : Metric.ball (0 : Fin a → ℂ) 1 × Metric.ball (0 : Fin b → ℂ) 1) :
    ballSnd a b (ballPair a b v) = v.2 :=
  Subtype.ext (congrArg Prod.snd ((splitCoord a b).apply_symm_apply (v.1.1, v.2.1)))

/-- The faces of a positive simplex avoid the centre. -/
theorem toMap_ne_ballZero {d : ℕ} {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋2 * d⦌}
    (hs : IsAffineSimplex id p s) (w : stdSimplex ℝ (Fin (2 * d + 1))) (hw : ∃ i, w i = 0) :
    SingularSimplex.toMap s w ≠ ballZero d := fun h => by
  obtain ⟨A, hA, hA1, hA0⟩ := hp.2.1
  have hb : ∑ j, (w.1 j : ℂ) • p j ∈ Metric.ball (0 : Fin d → ℂ) 1 := sum_complex_mem_ball hp.1 w
  have h0 : ∑ j, (w.1 j : ℂ) • p j = 0 :=
    congrArg Subtype.val ((hs w hb).symm.trans h)
  have hwA : w = ⟨A, fun i => (hA i).le, hA1⟩ := eq_of_affine_eq hp
    (by rw [affine_eq_sum_complex, affine_eq_sum_complex, h0]; exact hA0.symm)
  obtain ⟨i, hi⟩ := hw
  rw [hwA] at hi
  exact (hA i).ne' hi

/-- Weights which put the centre on the staircase of a product. -/
theorem exists_staircase_weights (a b : ℕ) :
    ∃ (A : stdSimplex ℝ (Fin (2 * a + 1))) (B : stdSimplex ℝ (Fin (2 * b + 1))),
      (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧ 1 < A (Fin.last _) + B 0 := by
  obtain ⟨A, hA⟩ : ∃ A : stdSimplex ℝ (Fin (2 * a + 1)), ∀ i, 0 < A i := by
    obtain ⟨_, -, ⟨w, hw, hw1, -⟩, -⟩ := exists_isPositiveSimplexAtZero a
    exact ⟨⟨w, fun i => (hw i).le, hw1⟩, hw⟩
  obtain ⟨B, hB, hAB⟩ : ∃ B : stdSimplex ℝ (Fin (2 * b + 1)), (∀ j, 0 < B j) ∧
      1 < A (Fin.last _) + B 0 := by
    obtain ⟨_, -, ⟨w, hw, hw1, -⟩, -⟩ := exists_isPositiveSimplexAtZero b
    have h1 : A (Fin.last _) ≤ 1 := stdSimplex.le_one A _
    have h2 := hA (Fin.last _)
    have hpos : ∀ j, 0 < (A (Fin.last _) / 2) * w j +
        if j = 0 then 1 - A (Fin.last _) / 2 else 0 := fun j => by
      have := mul_pos (half_pos h2) (hw j)
      split_ifs <;> linarith
    refine ⟨⟨fun j => (A (Fin.last _) / 2) * w j + if j = 0 then 1 - A (Fin.last _) / 2 else 0,
      fun j => (hpos j).le, ?_⟩, hpos, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
    · change 1 < A (Fin.last _) + ((A (Fin.last _) / 2) * w 0 +
        if (0 : Fin (2 * b + 1)) = 0 then 1 - A (Fin.last _) / 2 else 0)
      rw [if_pos rfl]
      linarith [mul_pos (half_pos h2) (hw 0)]
  exact ⟨A, B, hA, hB, hAB⟩

/-- The product corrected by a coboundary is a cocycle. -/
theorem coboundary_cup_sub_eq_zero {k : ℕ} (hk : k + 1 = 2 * (a + b))
    {T : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ (2 * a)}
    (hT : singularCoboundary ℂ _ ℂ (2 * a) T = 0)
    {τ : singularCochain (Metric.ball (0 : Fin b → ℂ) 1) ℂ (2 * b)}
    (hτ : singularCoboundary ℂ _ ℂ (2 * b) τ = 0)
    (ζ : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ k) :
    singularCoboundary ℂ _ ℂ (k + 1) (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
      (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ) - singularCoboundary ℂ _ ℂ k ζ) = 0 := by
  have h : ∀ r, 2 * a + 2 * b = r → singularCoboundary ℂ _ ℂ r
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) r T
        (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ)) = 0 := by
    rintro r rfl
    exact mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles _
      (mem_singularCocycles_iff.2 hT)
      (mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, hτ, map_zero])))
  rw [map_sub, h _ (by omega), singularCoboundary_singularCoboundary, sub_zero]

/-- **The product on the cross product of two simplices**, in the ball. -/
theorem value_ballPair_crossChain {k : ℕ} (hk : k + 1 = 2 * (a + b))
    {T : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ (2 * a)}
    (hT : IsRelCocycleOn (ballFst a b ⁻¹' {ballZero a}) univ T)
    {τ : singularCochain (Metric.ball (0 : Fin b → ℂ) 1) ℂ (2 * b)}
    (hτ : IsRelCocycleOn {ballZero b} univ τ)
    {ζ : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ k}
    (hζ₁ : IsVanishingOn ζ (ballFst a b ⁻¹' {ballZero a})ᶜ)
    (hζ₂ : IsVanishingOn ζ (ballSnd a b ⁻¹' {ballZero b})ᶜ)
    {p : Fin (2 * a + 1) → (Fin a → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {σ : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin a → ℂ) 1))) _⦋2 * a⦌}
    (hσ : IsAffineSimplex id p σ) {q : Fin (2 * b + 1) → (Fin b → ℂ)}
    (hq : IsPositiveSimplexAtZero q)
    {ρ : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin b → ℂ) 1))) _⦋2 * b⦌}
    (hρ : IsAffineSimplex id q ρ) :
    Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (k + 1) (ballPair a b)
      (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
        (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ) - singularCoboundary ℂ _ ℂ k ζ))
      (crossChain (k + 1) (Finsupp.single σ 1) (Finsupp.single ρ 1)) =
      singularCochainMap ℂ ℂ (2 * a) (ballSlice a b) T σ * τ ρ := by
  set g := ballPair a b
  have hgsnd : (ballSnd a b).comp g =
      (⟨Prod.snd, continuous_snd⟩ : C(Metric.ball (0 : Fin a → ℂ) 1 × _, _)) :=
    ContinuousMap.ext ballSnd_ballPair
  let K : C(unitInterval × Metric.ball (0 : Fin b → ℂ) 1, Metric.ball (0 : Fin b → ℂ) 1) :=
    ⟨fun v => ⟨(1 - (v.1 : ℝ)) • v.2.1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 v.1.2.2)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self 1 v.1.2.1)) (mem_ball_zero_iff.1 v.2.2)⟩, by fun_prop⟩
  have hTg : IsRelCocycleOn (Prod.fst ⁻¹' {ballZero a}) univ
      (singularCochainMap ℂ ℂ (2 * a) g T) := by
    refine ⟨(IsVanishingOn.singularCochainMap ℂ g hT.1).mono fun v hv => ⟨mem_univ _, fun h =>
      hv.2 ((ballFst_ballPair v).symm.trans h)⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary]
    exact (IsVanishingOn.singularCochainMap ℂ g hT.2).mono fun x _ => mem_univ _
  rw [map_sub, linearCombination_sub_cochain, singularCochainMap_cochainCupAux,
    ← LinearMap.comp_apply (singularCochainMap ℂ ℂ (2 * b) g), ← singularCochainMap_comp, hgsnd,
    singularCochainMap_singularCoboundary,
    value_coboundary_crossChain (x₀ := ballZero a) (y₀ := ballZero b)
      (toMap_ne_ballZero hp hσ) (toMap_ne_ballZero hq hρ) (by omega)
      ((IsVanishingOn.singularCochainMap ℂ g hζ₁).mono fun v hv h =>
        hv ((ballFst_ballPair v).symm.trans h))
      ((IsVanishingOn.singularCochainMap ℂ g hζ₂).mono fun v hv h =>
        hv ((ballSnd_ballPair v).symm.trans h)), sub_zero,
    value_cup_crossChain (c := ballZero b) (toMap_ne_ballZero hp hσ) (toMap_ne_ballZero hq hρ)
      K (fun v => Subtype.ext (by simp [K])) (fun v => Subtype.ext (by simp [K]))
      (by omega) hTg hτ, ← LinearMap.comp_apply, ← singularCochainMap_comp]
  rfl

/-- A simplex of the grid of two affine simplices, in the ball. -/
theorem ballPair_pairSimplex {N : ℕ} {p : Fin (2 * a + 1) → (Fin a → ℂ)}
    (hp : ∀ i, p i ∈ Metric.ball (0 : Fin a → ℂ) 1)
    {σ : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin a → ℂ) 1))) _⦋2 * a⦌}
    (hσ : IsAffineSimplex id p σ) {q : Fin (2 * b + 1) → (Fin b → ℂ)}
    (hq : ∀ i, q i ∈ Metric.ball (0 : Fin b → ℂ) 1)
    {ρ : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin b → ℂ) 1))) _⦋2 * b⦌}
    (hρ : IsAffineSimplex id q ρ) (v : Fin (N + 1) → Fin (2 * a + 1) × Fin (2 * b + 1))
    (t : stdSimplex ℝ (Fin (N + 1))) :
    ballPair a b (SingularSimplex.toMap (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ v) σ)
        (SingularSimplex.reindex (Prod.snd ∘ v) ρ)) t) =
      ⟨(splitCoord a b).symm (SingularSimplex.affine (p ∘ Prod.fst ∘ v) t,
        SingularSimplex.affine (q ∘ Prod.snd ∘ v) t),
        splitCoord_symm_mem_ball (affine_mem_ball hp _ t) (affine_mem_ball hq _ t)⟩ := by
  rw [toMap_pairSimplex_reindex]
  refine Subtype.ext (congrArg (splitCoord a b).symm (Prod.ext ?_ ?_))
  · refine (congrArg Subtype.val (toMap_eq_of_isAffineSimplex hσ
      (fun w => ⟨_, affine_mem_ball hp id w⟩) (fun w => rfl) _)).trans ?_
    exact SingularSimplex.affine_map _ _ _
  · refine (congrArg Subtype.val (toMap_eq_of_isAffineSimplex hρ
      (fun w => ⟨_, affine_mem_ball hq id w⟩) (fun w => rfl) _)).trans ?_
    exact SingularSimplex.affine_map _ _ _

/-- **Only the staircase passes the centre**: a grid simplex without the corner misses it. -/
theorem affine_grid_ne_zero {k : ℕ} {p : Fin (2 * a + 1) → (Fin a → ℂ)}
    (hp : IsPositiveSimplexAtZero p) {q : Fin (2 * b + 1) → (Fin b → ℂ)}
    (hq : IsPositiveSimplexAtZero q) {A : stdSimplex ℝ (Fin (2 * a + 1))}
    {B : stdSimplex ℝ (Fin (2 * b + 1))} (hpA : ∑ i, (A i : ℂ) • p i = 0)
    (hqB : ∑ j, (B j : ℂ) • q j = 0) (hAB : 1 < A (Fin.last _) + B 0)
    {l : List (Fin (2 * a + 1) × Fin (2 * b + 1))} (hll : l.length = k + 1)
    (hl : (Fin.last (2 * a), 0) ∉ l) (t : stdSimplex ℝ (Fin (k + 1))) :
    (splitCoord a b).symm (SingularSimplex.affine (p ∘ Prod.fst ∘ listVertices l hll) t,
      SingularSimplex.affine (q ∘ Prod.snd ∘ listVertices l hll) t) ≠ 0 := fun h => by
  obtain ⟨hfst, hsnd⟩ := Prod.mk.inj ((splitCoord a b).symm.injective
    (h.trans ((splitCoord a b).symm.map_zero).symm) :
      (SingularSimplex.affine (p ∘ Prod.fst ∘ listVertices l hll) t,
        SingularSimplex.affine (q ∘ Prod.snd ∘ listVertices l hll) t) = 0)
  rw [← SingularSimplex.affine_map] at hfst hsnd
  have hA' : stdSimplex.map (Prod.fst ∘ listVertices l hll) t = A :=
    eq_of_affine_eq hp (hfst.trans (by rw [affine_eq_sum_complex]; exact hpA.symm))
  have hB' : stdSimplex.map (Prod.snd ∘ listVertices l hll) t = B :=
    eq_of_affine_eq hq (hsnd.trans (by rw [affine_eq_sum_complex]; exact hqB.symm))
  -- the weight at the first vertex is at most the weight off the last one
  have hle : B 0 ≤ ∑ i, (if (listVertices l hll i).1 ≠ Fin.last _ then t i else 0) := by
    rw [← hB', stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h0 : (Prod.snd ∘ listVertices l hll) i = 0
    · rw [if_pos h0, if_pos]
      intro he
      refine hl ?_
      rw [show ((Fin.last (2 * a), 0) : Fin (2 * a + 1) × Fin (2 * b + 1)) =
        listVertices l hll i from Prod.ext he.symm h0.symm]
      exact List.getElem_mem _
    · rw [if_neg h0]
      split_ifs
      exacts [t.2.1 i, le_rfl]
  have hsum : ∑ i, (if (listVertices l hll i).1 ≠ Fin.last _ then t i else 0) =
      1 - A (Fin.last _) := by
    rw [eq_sub_iff_add_eq, ← hA', stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_filter, ← Finset.sum_add_distrib, ← stdSimplex.sum_eq_one t]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : (listVertices l hll i).1 = Fin.last _ <;>
      simp [h]
  linarith

/-- Equal values on positive simplices, in the degree of the simplices. -/
theorem value_eq_of_isPositiveSimplexAtZero_cast {d N : ℕ} (e : N = 2 * d)
    {χ : singularCochain (Metric.ball (0 : Fin d → ℂ) 1) ℂ N}
    (hχ : IsRelCocycleOn {ballZero d} univ χ) {P P' : Fin (2 * d + 1) → Fin d → ℂ}
    (hP : IsPositiveSimplexAtZero P) (hP' : IsPositiveSimplexAtZero P')
    {s s' : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋N⦌}
    (hs : ∀ t, (SingularSimplex.toMap s t : Fin d → ℂ) =
      SingularSimplex.affine (P ∘ Fin.cast (by omega)) t)
    (hs' : ∀ t, (SingularSimplex.toMap s' t : Fin d → ℂ) =
      SingularSimplex.affine (P' ∘ Fin.cast (by omega)) t) : χ s = χ s' := by
  subst e
  exact value_eq_of_isPositiveSimplexAtZero hχ hP hP'
    (fun t h => Subtype.ext ((hs t).trans (affine_eq_sum_complex P t)))
    fun t h => Subtype.ext ((hs' t).trans (affine_eq_sum_complex P' t))

/-- **The orientation of the product.**  The product of a cocycle of the first coordinates and a
point cocycle of the last, corrected to vanish off the centre, takes on a positive simplex the
product of the values. -/
theorem value_cup_eq_mul {k : ℕ} (hk : k + 1 = 2 * (a + b))
    {T : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ (2 * a)}
    (hT : IsRelCocycleOn (ballFst a b ⁻¹' {ballZero a}) univ T)
    {τ : singularCochain (Metric.ball (0 : Fin b → ℂ) 1) ℂ (2 * b)}
    (hτ : IsRelCocycleOn {ballZero b} univ τ)
    {ζ : singularCochain (Metric.ball (0 : Fin (a + b) → ℂ) 1) ℂ k}
    (hζ₁ : IsVanishingOn ζ (ballFst a b ⁻¹' {ballZero a})ᶜ)
    (hζ₂ : IsVanishingOn ζ (ballSnd a b ⁻¹' {ballZero b})ᶜ)
    (hu : IsVanishingOn (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
      (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ) - singularCoboundary ℂ _ ℂ k ζ)
      {ballZero (a + b)}ᶜ)
    {p : Fin (2 * a + 1) → (Fin a → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {sa : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin a → ℂ) 1))) _⦋2 * a⦌}
    (hsa : IsAffineSimplex id p sa) {q : Fin (2 * b + 1) → (Fin b → ℂ)}
    (hq : IsPositiveSimplexAtZero q)
    {sb : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin b → ℂ) 1))) _⦋2 * b⦌}
    (hsb : IsAffineSimplex id q sb) {pn : Fin (2 * (a + b) + 1) → (Fin (a + b) → ℂ)}
    (hpn : IsPositiveSimplexAtZero pn)
    {sn : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin (a + b) → ℂ) 1))) _⦋k + 1⦌}
    (hsn : ∀ t, (SingularSimplex.toMap sn t : Fin (a + b) → ℂ) =
      SingularSimplex.affine (pn ∘ Fin.cast (by omega)) t) :
    (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
      (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ) - singularCoboundary ℂ _ ℂ k ζ) sn =
      singularCochainMap ℂ ℂ (2 * a) (ballSlice a b) T sa * τ sb := by
  classical
  -- weights which put the centre on the staircase
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_staircase_weights a b
  obtain ⟨p₀, hp₀, hpA⟩ := exists_isPositiveSimplexAtZero_weights A hA
  obtain ⟨q₀, hq₀, hqB⟩ := exists_isPositiveSimplexAtZero_weights B hB
  obtain ⟨σ, hσ⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin a → ℂ) 1)) hp₀
  obtain ⟨ρ, hρ⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin b → ℂ) 1)) hq₀
  -- the values on the factors do not depend on the simplices
  have ht : IsRelCocycleOn {ballZero a} univ
      (singularCochainMap ℂ ℂ (2 * a) (ballSlice a b) T) := by
    refine ⟨(IsVanishingOn.singularCochainMap ℂ _ hT.1).mono fun x hx =>
      ⟨mem_univ _, fun h => hx.2 ((ballFst_ballPair (x, ballZero b)).symm.trans h)⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary]
    exact (IsVanishingOn.singularCochainMap ℂ _ hT.2).mono fun x _ => mem_univ _
  rw [value_eq_of_isPositiveSimplexAtZero ht hp hp₀ hsa hσ,
    value_eq_of_isPositiveSimplexAtZero hτ hq hq₀ hsb hρ]
  -- on the product of the balls
  set g := ballPair a b
  set χ := cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
    (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ) - singularCoboundary ℂ _ ℂ k ζ
  have hχ : singularCoboundary ℂ _ ℂ (k + 1) χ = 0 := coboundary_cup_sub_eq_zero hk
    (isVanishingOn_univ_iff.1 hT.2) (isVanishingOn_univ_iff.1 hτ.2) ζ
  have hcross : Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (k + 1) g χ)
      (crossChain (k + 1) (Finsupp.single σ 1) (Finsupp.single ρ 1)) =
      singularCochainMap ℂ ℂ (2 * a) (ballSlice a b) T σ * τ ρ :=
    value_ballPair_crossChain hk hT hτ hζ₁ hζ₂ hp₀ hσ hq₀ hρ
  -- only the staircase passes the centre
  rw [← hcross, crossChain_single]
  obtain ⟨R, hR, hRmem⟩ := shuffle_eq_staircase_add ((List.finRange (2 * a)).map Fin.castSucc)
    (Fin.last (2 * a)) (by simp [Fin.castSucc_ne_last]) (b := (0 : Fin (2 * b + 1)))
    (b' := (List.finRange (2 * b)).map Fin.succ) (by simp [Fin.succ_ne_zero])
  rw [← List.finRange_succ_last, ← List.finRange_succ] at hR
  set l₀ := ((List.finRange (2 * a)).map Fin.castSucc).map (·, (0 : Fin (2 * b + 1))) ++
    (List.finRange (2 * b + 1)).map (Fin.last (2 * a), ·) with hl₀
  have hlen : l₀.length = k + 1 + 1 := by simp [l₀]; omega
  rw [hR, map_add, map_add, readList_single _ _ _ _ hlen, Finsupp.linearCombination_single,
    one_smul]
  -- a simplex of the grid
  have hgrid := fun (v : Fin (k + 1 + 1) → Fin (2 * a + 1) × Fin (2 * b + 1)) =>
    ballPair_pairSimplex hp₀.1 hσ hq₀.1 hρ v
  -- the others avoid the centre
  have hrest : Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (k + 1) g χ)
      (readList (k + 1) σ ρ R) = 0 := by
    rw [← Finsupp.sum_single R, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    by_cases hll : l.length = k + 1 + 1
    · rw [readList_single _ _ _ _ hll, Finsupp.linearCombination_single, singularCochainMap_apply,
        hu _ fun t => ?_, smul_zero]
      intro h
      have h' := (hgrid (listVertices l hll) t).symm.trans h
      exact affine_grid_ne_zero hp₀ hq₀ hpA hqB hAB hll (hRmem l hl) t (congrArg Subtype.val h')
    · simp [readList, hll]
  rw [hrest, add_zero]
  -- the staircase is positive
  have hP := isPositiveSimplexAtZero_productVertex (by omega) hp₀ hq₀ hA hB hpA hqB hAB
  have hrel : IsRelCocycleOn {ballZero (a + b)} univ χ :=
    ⟨hu.mono (compl_eq_univ_sdiff _).ge, isVanishingOn_univ_iff.2 hχ⟩
  have hv : ∀ i, listVertices l₀ hlen i =
      productVertex (n := 2 * b) (m := 2 * a) (N := 2 * (a + b)) (by omega)
        (Fin.cast (by omega) i) := fun i => by
    simp only [listVertices, l₀, List.getElem_append]
    split_ifs with hi
    · simp only [List.length_map, List.length_finRange] at hi
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [productVertex] <;> omega
    · simp only [List.length_map, List.length_finRange] at hi
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [productVertex]
      omega
  -- compare in the degree of the simplices
  refine value_eq_of_isPositiveSimplexAtZero_cast hk hrel hpn hP hsn fun t => ?_
  refine (congrArg Subtype.val (hgrid (listVertices l₀ hlen) t)).trans ?_
  change (splitCoord a b).symm _ = _
  simp only [SingularSimplex.affine_apply]
  refine (splitCoord a b).injective ?_
  simp [hv, map_sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← Complex.coe_smul]

end StableMappingClass.Moduli
