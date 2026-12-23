/-
The value of a push forward of the unit class on a disc which crosses the section.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Grid
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# The value on a crossing disc

Let `s` be a section of `q`, let the class of a cocycle `T` vanishing off the range of `s` have
push-forward `μ` along `q`, as tested on a class `ω` of a point, and let a map `φ` of the ball of
`ℂ^(e+1)` lie over a map `ψ` of the ball of `ℂ^e`, meeting the range exactly where the first
coordinate vanishes.  If `φ` and `ψ` count their centres with weights `1/a` and `1/a'`, the value
of `T` on a small positive triangle of the first coordinate is `μ a/a'`.  The push forward of
the unit class along `s` has `μ = 1`.

Route: the product of `T` with the pull-back of a class `ω` of the point `ψ 0` is supported at
`φ 0` and has the integral of `ω`.  On the staircase of a triangle and a simplex, a positive
simplex, it takes the product of the two values.

## Main results

* `StableMappingClass.Moduli.value_slice_eq`: parallel discs have equal values;
* `StableMappingClass.Moduli.value_mul_eq_of_countsPoint`, `value_eq_of_countsPoint`: the value.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum
open ModuliIntersectionData StableMappingClass.Moduli.VertexList

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable {e : ℕ}

/-- The points of an affine combination in the unit ball of the line. -/
theorem norm_affine_lt_one {α : Fin 3 → ℂ} (hα : ∀ i, ‖α i‖ < 1) {r : ℕ}
    (f : Fin (r + 1) → Fin 3) (t : stdSimplex ℝ (Fin (r + 1))) :
    ‖SingularSimplex.affine (α ∘ f) t‖ < 1 :=
  mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).sum_mem (fun i _ => t.2.1 i) t.2.2
    fun _ _ => mem_ball_zero_iff.2 (hα _))

/-- The points of an affine combination in the unit ball. -/
theorem affine_mem_ball {n r : ℕ} {p : Fin (n + 1) → (Fin e → ℂ)}
    (hp : ∀ j, p j ∈ Metric.ball (0 : Fin e → ℂ) 1) (f : Fin (r + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (r + 1))) :
    SingularSimplex.affine (p ∘ f) t ∈ Metric.ball (0 : Fin e → ℂ) 1 :=
  (convex_ball (0 : Fin e → ℂ) 1).sum_mem (fun i _ => t.2.1 i) t.2.2 fun _ _ => hp _

/-- The affine simplex with constant vertices is constant. -/
theorem affine_const {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {r : ℕ} (c : E) (t : stdSimplex ℝ (Fin (r + 1))) :
    SingularSimplex.affine (fun _ => c) t = c := by
  rw [SingularSimplex.affine_apply, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]

/-- A positive triangle meets `0` only at its positive coordinates. -/
theorem affine_ne_zero_of_apply_eq_zero {α : Fin 3 → ℂ} (hα : IsPositiveTriangle α)
    (hαb : ∀ i, ‖α i‖ < 1) {w : stdSimplex ℝ (Fin 3)} (hw : ∃ i, w i = 0) :
    SingularSimplex.affine α w ≠ 0 := fun h => by
  obtain ⟨A, hA, hA1, hA0⟩ := hα.1
  have hpos := isPositiveSimplexAtZero_triangle hα hαb
  have hwA : w = ⟨A, fun i => (hA i).le, hA1⟩ :=
    eq_of_affine_eq (d := 1) hpos (funext fun _ => by
      simp only [SingularSimplex.affine_apply, Finset.sum_apply, Pi.smul_apply]
      exact h.trans ((Finset.sum_congr rfl fun _ _ => Complex.real_smul).trans hA0).symm)
  obtain ⟨i, hi⟩ := hw
  rw [hwA] at hi
  exact (hA i).ne' hi

/-- **Parallel discs have equal values.**  A cocycle vanishing off `S` takes the same value on
the discs at two heights, when the map meets `S` at the zeros of the first coordinate only. -/
theorem value_slice_eq {φ : C(Metric.ball (0 : Fin (e + 1) → ℂ) 1, Y)} {S : Set Y}
    {T : singularCocyclesB ℂ Y ℂ 2} (hT : IsVanishingOn T.1 Sᶜ)
    (hS : ∀ b, φ b ∈ S → b.1 0 = 0) {α : Fin 3 → ℂ} (hα : IsPositiveTriangle α)
    (hαb : ∀ i, ‖α i‖ < 1) {p : Fin 2 → (Fin e → ℂ)}
    (hp : ∀ j, p j ∈ Metric.ball (0 : Fin e → ℂ) 1) :
    T.1 (gridSimplex φ hαb hp fun k => (k, 0)) = T.1 (gridSimplex φ hαb hp fun k => (k, 1)) := by
  set g := gridMap φ hαb hp
  set χ := singularCochainMap ℂ ℂ 2 g T.1
  have hA : IsVanishingOn χ (g ⁻¹' Sᶜ) := fun σ hσ => hT _ fun t => hσ t
  have hclosed : singularCoboundary ℂ _ ℂ 2 χ = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 T.2, map_zero]
  have hsplit := linearCombination_readList_boundary (m := 2) (n := 1) (r := 2) rfl
    (stdSingularSimplex 2) (stdSingularSimplex 1) hA fun w hw y hy => by
      refine affine_ne_zero_of_apply_eq_zero hα hαb hw ?_
      rw [toMap_stdSingularSimplex] at hy
      exact hS _ hy
  rw [← linearCombination_singularCoboundary_eq (R := ℂ), hclosed,
    readList_faces_right, map_sum, Fin.sum_univ_two] at hsplit
  have hface : ∀ j : Fin 2, Finsupp.linearCombination ℤ χ (readList 2 (stdSingularSimplex 2)
      ((TopCat.toSSet.obj (TopCat.of (StdSpace 1))).δ j (stdSingularSimplex 1))
      (shuffle (List.finRange 3) (List.finRange 1))) =
      T.1 (gridSimplex φ hαb hp fun k => (k, j.succAbove 0)) := fun j => by
    rw [show List.finRange 3 = [0, 1, 2] from rfl, show List.finRange 1 = [0] from rfl,
      shuffle_singleton_right, readList_single _ _ _ _ rfl, Finsupp.linearCombination_single,
      one_smul, SingularSimplex.δ_eq_reindex, SingularSimplex.reindex_reindex]
    refine Eq.trans ?_ (singularCochainMap_gridMap φ hαb hp T.1 _)
    congr 3 <;> funext k <;> fin_cases k <;> rfl
  simp only [map_zsmul, hface] at hsplit
  simp at hsplit
  linear_combination hsplit

/-- The staircase list read as vertices. -/
theorem listVertices_stair {n : ℕ} {L : List (Fin (n + 1))} (hL : L = List.finRange (n + 1))
    (h : (((0 : Fin 3), (0 : Fin (n + 1))) :: (1, 0) ::
      L.map ((2 : Fin 3), ·)).length = n + 2 + 1) :
    listVertices _ h = stairVertex n := by
  subst hL
  funext ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp [listVertices, stairVertex]

/-- **The value on a crossing disc.** -/
theorem value_mul_eq_of_countsPoint [T2Space Y] [T1Space X] {s : C(X, Y)} {q : C(Y, X)}
    (hqs : q.comp s = ContinuousMap.id X) {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {T : singularCocyclesB ℂ Y ℂ 2} {μ : ℂ}
    (hT : IsVanishingOn T.1 (range s)ᶜ)
    {φ : C(Metric.ball (0 : Fin (e + 1) → ℂ) 1, Y)} {ψ : C(Metric.ball (0 : Fin e → ℂ) 1, X)}
    (hq : ∀ b, q (φ b) = ψ ⟨Fin.tail b.1, tail_mem_ball b⟩)
    (hS : ∀ b, φ b ∈ range s ↔ b.1 0 = 0)
    (hψ : ∀ b, ψ b = ψ ⟨0, Metric.mem_ball_self one_pos⟩ → b.1 = 0)
    {a a' : ℕ} (ha : CountsPoint φ a J) (ha' : CountsPoint ψ a' I)
    (ω : singularCocyclesB ℂ X ℂ (2 * e))
    (hω : IsVanishingOn ω.1 {ψ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ)
    (hI : I (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk ω)) ≠ 0)
    (hD : J (ComplexCohomology.of 2 (Submodule.Quotient.mk T) * ComplexCohomology.pullback q
        (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk ω))) =
      μ * I (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk ω)))
    {α : Fin 3 → ℂ} (hα : IsPositiveTriangle α) (hαb : ∀ i, ‖α i‖ < 1)
    {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (hσ : ∀ (t : stdSimplex ℝ (Fin 3)) (h : (Fin.cons (SingularSimplex.affine α t) 0 :
      Fin (e + 1) → ℂ) ∈ Metric.ball 0 1), SingularSimplex.toMap σ t = φ ⟨_, h⟩) :
    T.1 σ * a' = μ * a := by
  classical
  obtain ⟨A, hA, hA1, hA0⟩ := hα.1
  let A' : stdSimplex ℝ (Fin 3) := ⟨A, fun i => (hA i).le, hA1⟩
  -- a simplex of the base with first weight above the first two of the triangle
  obtain ⟨B, hB, hAB⟩ : ∃ B : stdSimplex ℝ (Fin (2 * e + 1)), (∀ j, 0 < B j) ∧
      A 0 + A 1 < B 0 := by
    obtain ⟨-, -, ⟨w, hw, hw1, -⟩, -⟩ := exists_isPositiveSimplexAtZero e
    have h3 : A 0 + A 1 + A 2 = 1 := by rw [← Fin.sum_univ_three]; exact hA1
    have h2 := hA 2
    have h01 := add_pos (hA 0) (hA 1)
    have hpos : ∀ j, 0 < (A 2 / 2) * w j + if j = 0 then 1 - A 2 / 2 else 0 := fun j => by
      have := mul_pos (half_pos h2) (hw j)
      split_ifs <;> linarith
    refine ⟨⟨fun j => (A 2 / 2) * w j + if j = 0 then 1 - A 2 / 2 else 0, fun j => (hpos j).le,
      ?_⟩, hpos, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
    · change A 0 + A 1 < (A 2 / 2) * w 0 + if (0 : Fin (2 * e + 1)) = 0 then 1 - A 2 / 2 else 0
      rw [if_pos rfl]
      linarith [mul_pos (half_pos h2) (hw 0)]
  obtain ⟨p, hp, hp0⟩ := exists_isPositiveSimplexAtZero_weights B hB
  have hαpos := isPositiveSimplexAtZero_triangle hα hαb
  set x₀ := ψ ⟨0, Metric.mem_ball_self one_pos⟩
  set y₀ := φ ⟨0, Metric.mem_ball_self one_pos⟩
  -- the only common point of the range and the fibre
  have hfibre : ∀ y, y ∈ range s → q y = x₀ → y = y₀ := by
    have hy₀ : y₀ ∈ range s := (hS _).2 rfl
    have hqy₀ : q y₀ = x₀ := (hq _).trans (congrArg ψ (Subtype.ext rfl))
    have hsq : ∀ y, y ∈ range s → s (q y) = y := by
      rintro _ ⟨x, rfl⟩
      exact congrArg s (DFunLike.congr_fun hqs x)
    exact fun y hy hqy => by rw [← hsq y hy, hqy, ← hqy₀, hsq y₀ hy₀]
  -- the product cocycle
  set ω' := singularCocycleMap ℂ ℂ (2 * e) q ω
  obtain ⟨⟨u, hcyc⟩, hu : u = _, hmul⟩ :=
    exists_of_mul_of_mk (show 2 + 2 * e = 2 * e + 1 + 1 by omega) T ω'
  have hJ : J (ComplexCohomology.of (2 * e + 1 + 1) (Submodule.Quotient.mk ⟨u, hcyc⟩)) =
      μ * I (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk ω)) := by
    rw [← hmul, ← hD]
    congr 2
    exact ((singularCohomologyRingMap_of ℂ q (2 * e) _).trans (congrArg _
      (singularCohomologyB.map_mk ℂ ℂ (2 * e) q ω))).symm
  have huA : IsVanishingOn u (range s)ᶜ := fun τ hτ => by
    rw [hu, cochainCupAux_apply, SingularSimplex.map_eq_reindex, hT _ fun t => ?_, map_zero,
      LinearMap.zero_apply]
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact hτ _
  have huB : IsVanishingOn u (q ⁻¹' {x₀}ᶜ) := fun τ hτ => by
    rw [hu, cochainCupAux_apply, coe_singularCocycleMap, singularCochainMap_apply,
      hω _ fun t => ?_, map_zero]
    exact hτ _
  have hrange : IsClosed (range s) := by
    have : range s = {y | s (q y) = y} := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ congrArg s (DFunLike.congr_fun hqs x), fun h => ⟨q y, h⟩⟩
    rw [this]
    exact isClosed_eq (s.continuous.comp q.continuous) continuous_id
  obtain ⟨ζ, hζA, hζB, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
    hrange.isOpen_compl (isClosed_singleton.isOpen_compl.preimage q.continuous) u huA huB
    (fun τ _ => congrFun (mem_singularCocycles_iff.1 hcyc) τ)
  set u' := u - singularCoboundary ℂ Y ℂ (2 * e + 1) ζ
  have hu'0 : IsVanishingOn u' {y₀}ᶜ := hζ.mono fun y hy => by
    by_cases h : y ∈ range s
    · exact Or.inr fun hqy => hy (hfibre y h hqy)
    · exact Or.inl h
  have hu'cyc : u' ∈ singularCocyclesB ℂ Y ℂ (2 * e + 1 + 1) :=
    Submodule.sub_mem _ hcyc (mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℂ Y ℂ _ ζ))
  have hclass : (Submodule.Quotient.mk ⟨u', hu'cyc⟩ : singularCohomologyB ℂ Y ℂ (2 * e + 1 + 1)) =
      Submodule.Quotient.mk ⟨u, hcyc⟩ := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      sub_sub_cancel_left]
    exact Submodule.neg_mem _ ⟨ζ, rfl⟩
  -- the staircase simplex counts the centre
  have hpb := hp.1
  set g := gridMap φ hαb hpb
  have hmap : ∀ {r : ℕ} (v : Fin (r + 1) → Fin 3 × Fin (2 * e + 1)) (t : stdSimplex ℝ (Fin (r + 1)))
      (h : (Fin.cons (SingularSimplex.affine (α ∘ Prod.fst ∘ v) t)
        (SingularSimplex.affine (p ∘ Prod.snd ∘ v) t) : Fin (e + 1) → ℂ) ∈ Metric.ball 0 1),
      SingularSimplex.toMap (gridSimplex φ hαb hpb v) t = φ ⟨_, h⟩ := fun v t h =>
    toMap_gridSimplex φ hαb hpb v t rfl
  have hin : ∀ {r : ℕ} (v : Fin (r + 1) → Fin 3 × Fin (2 * e + 1))
      (t : stdSimplex ℝ (Fin (r + 1))), (Fin.cons (SingularSimplex.affine (α ∘ Prod.fst ∘ v) t)
        (SingularSimplex.affine (p ∘ Prod.snd ∘ v) t) : Fin (e + 1) → ℂ) ∈ Metric.ball 0 1 :=
    fun v t => cons_mem_ball (norm_affine_lt_one hαb _ t) (affine_mem_ball hpb _ t)
  have hP : IsPositiveSimplexAtZero (stairPoint α p) :=
    isPositiveSimplexAtZero_stair (A := A') hαpos hp hA hB hA0 hp0 hAB
  set main := gridSimplex φ hαb hpb (stairVertex (2 * e))
  have haff : IsAffineSimplex φ (stairPoint α p) main := fun w h => by
    refine (hmap _ w (hin _ w)).trans (congrArg φ (Subtype.ext (funext fun i => ?_)))
    refine Fin.cases ?_ (fun i => ?_) i <;>
      (simp [SingularSimplex.affine_apply, stairPoint, Finset.sum_apply, Complex.real_smul]; rfl)
  have hmain' : J (ComplexCohomology.of (2 * e + 1 + 1) (Submodule.Quotient.mk ⟨u', hu'cyc⟩)) * a =
      u' main := ha _ hP main haff ⟨u', hu'cyc⟩ (mem_relativeCochains_iff_forall.2 hu'0)
  rw [hclass, hJ] at hmain'
  obtain ⟨r, hr⟩ := exists_isAffineSimplex ψ.continuous hp
  have hbase := ha' p hp r hr ω (mem_relativeCochains_iff_forall.2 hω)
  -- the two cocycles agree on the staircase
  have hzeroA : ∀ w : stdSimplex ℝ (Fin 3), (∃ i, w i = 0) → ∀ y,
      (SingularSimplex.toMap (stdSingularSimplex 2) w, y) ∈ g ⁻¹' (range s)ᶜ := fun w hw y hy => by
    rw [toMap_stdSingularSimplex] at hy
    exact affine_ne_zero_of_apply_eq_zero hα hαb hw ((hS _).1 hy)
  have hBeq : ∀ w : stdSimplex ℝ (Fin (2 * e + 1)), SingularSimplex.affine p w = 0 → w = B :=
    fun w hw => eq_of_affine_eq hp (hw.trans (by
      rw [affine_eq_sum_complex]; exact hp0.symm))
  have hbase0 : ∀ b : Metric.ball (0 : Fin (e + 1) → ℂ) 1, q (φ b) = x₀ → Fin.tail b.1 = 0 :=
    fun b hb => hψ _ ((hq b).symm.trans hb)
  have hzeroB : ∀ w : stdSimplex ℝ (Fin (2 * e + 1)), (∃ j, w j = 0) → ∀ x,
      (x, SingularSimplex.toMap (stdSingularSimplex (2 * e)) w) ∈ g ⁻¹' (q ⁻¹' {x₀}ᶜ) := by
    rintro w ⟨j, hj⟩ x hx
    rw [toMap_stdSingularSimplex] at hx
    have h0 := hbase0 _ hx
    rw [hBeq w ((Fin.tail_cons _ _).symm.trans h0)] at hj
    exact (hB j).ne' hj
  set R' := shuffle (List.finRange 3) (List.finRange (2 * e + 1))
  have hkey : u' main = u main := by
    have hz := eq_zero_on_readList_boundary (m := 2) (n := 2 * e) (r := 2 * e + 1) (by omega)
      (stdSingularSimplex 2) (stdSingularSimplex (2 * e))
      (χ := singularCochainMap ℂ ℂ (2 * e + 1) g ζ) (fun τ hτ => hζA _ fun t => hτ t)
      (fun τ hτ => hζB _ fun t => hτ t) hzeroA hzeroB
    rw [← linearCombination_singularCoboundary_eq (R := ℂ),
      ← singularCochainMap_singularCoboundary] at hz
    obtain ⟨R, hR, hRmem⟩ := shuffle_eq_stair_add (a₀ := (0 : Fin 3)) (a₁ := 1) (a₂ := 2)
      (by decide) (by decide) (b := (0 : Fin (2 * e + 1)))
      (b' := (List.finRange (2 * e)).map Fin.succ) (by simp [Fin.succ_ne_zero])
    -- off the staircase both vanish
    have hother : ∀ w : singularCochain Y ℂ (2 * e + 1 + 1),
        (∀ v : Fin (2 * e + 1 + 1 + 1) → Fin 3 × Fin (2 * e + 1), (∀ k, (v k).2 = 0 → (v k).1 ≠ 2) →
          (∀ k, 2 ≤ k.val → (v k).2 ≠ 0) → w (gridSimplex φ hαb hpb v) = 0) →
        Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (2 * e + 1 + 1) g w)
          (readList (2 * e + 1 + 1) (stdSingularSimplex 2) (stdSingularSimplex (2 * e)) R) = 0 := by
      intro w hw
      rw [← Finsupp.sum_single R, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun l hl => ?_
      by_cases h : l.length = 2 * e + 1 + 1 + 1
      · rw [readList_single _ _ _ _ h, Finsupp.linearCombination_single,
          singularCochainMap_gridMap,
          hw (listVertices l h) (fun k hk => (hRmem l hl).1 _ (List.getElem_mem _) hk)
            (fun k hk => ?_), smul_zero]
        exact (hRmem l hl).2 _ (List.mem_drop_iff_getElem.2
          ⟨k.val - 2, by omega, by simp [listVertices, Nat.add_sub_cancel' hk]⟩)
      · simp [readList, h]
    have hu_other : ∀ v : Fin (2 * e + 1 + 1 + 1) → Fin 3 × Fin (2 * e + 1),
        (∀ k, 2 ≤ k.val → (v k).2 ≠ 0) → u (gridSimplex φ hαb hpb v) = 0 := fun v hv => by
      rw [hu, cochainCupAux_apply, coe_singularCocycleMap, singularCochainMap_apply,
        hω _ fun t hx => ?_, map_zero]
      rw [SingularSimplex.map_eq_reindex, reindex_gridSimplex] at hx
      have h0 := hbase0 ⟨_, hin _ t⟩ ((congrArg q (hmap _ t (hin _ t))).symm.trans hx)
      rw [Fin.tail_cons] at h0
      set f := Prod.snd ∘ v ∘ (backFace (2 * e) (2 * e + 1 + 1)).toOrderHom
      have hf : stdSimplex.map f t = B := hBeq _ (by rw [SingularSimplex.affine_map]; exact h0)
      refine (hB 0).ne' ?_
      rw [← hf, AlgebraicTopology.stdSimplex_map_apply, Finset.filter_eq_empty_iff.2 fun k _ => ?_,
        Finset.sum_empty]
      exact hv _ (by rw [backFace_val]; omega)
    have hu'_other : ∀ v : Fin (2 * e + 1 + 1 + 1) → Fin 3 × Fin (2 * e + 1),
        (∀ k, (v k).2 = 0 → (v k).1 ≠ 2) → u' (gridSimplex φ hαb hpb v) = 0 := fun v hv => by
      refine hu'0 _ fun t ht => ?_
      rw [hmap v t (hin v t)] at ht
      have hb : SingularSimplex.affine (α ∘ Prod.fst ∘ v) t = 0 :=
        (hS ⟨_, hin v t⟩).1 (ht ▸ (hS _).2 rfl)
      have hc := hbase0 ⟨_, hin v t⟩ (by rw [ht]; exact (hq _).trans (congrArg ψ (Subtype.ext rfl)))
      rw [Fin.tail_cons] at hc
      have h2 : stdSimplex.map (Prod.snd ∘ v) t = B :=
        hBeq _ (by rw [SingularSimplex.affine_map]; exact hc)
      have h1 : stdSimplex.map (Prod.fst ∘ v) t = A' := by
        refine eq_of_affine_eq (d := 1) hαpos (funext fun _ => ?_)
        simp only [SingularSimplex.affine_apply, Finset.sum_apply, Pi.smul_apply]
        refine Eq.trans ((SingularSimplex.affine_map α _ t).trans hb) ?_
        exact ((Finset.sum_congr rfl fun _ _ => Complex.real_smul).trans hA0).symm
      have := map_add_map_le_one v hv t
      rw [h1, h2] at this
      have h3 : A 0 + A 1 + A 2 = 1 := by rw [← Fin.sum_univ_three]; exact hA1
      change A 2 + _ ≤ 1 at this
      linarith
    have hsum : ∀ w : singularCochain Y ℂ (2 * e + 1 + 1),
        Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (2 * e + 1 + 1) g w)
          (readList (2 * e + 1 + 1) (stdSingularSimplex 2) (stdSingularSimplex (2 * e)) R') =
        w main + Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ (2 * e + 1 + 1) g w)
          (readList (2 * e + 1 + 1) (stdSingularSimplex 2) (stdSingularSimplex (2 * e)) R) := by
      intro w
      have h : R' = shuffle [(0 : Fin 3), 1, 2]
          ((0 : Fin (2 * e + 1)) :: (List.finRange (2 * e)).map Fin.succ) := by
        rw [← List.finRange_succ]; rfl
      rw [h, hR, map_add, map_add, readList_single _ _ _ _ (by simp),
        Finsupp.linearCombination_single, one_smul, singularCochainMap_gridMap]
      rw [listVertices_stair List.finRange_succ.symm]
    have h1 := hsum u'
    rw [show singularCochainMap ℂ ℂ (2 * e + 1 + 1) g u' =
        singularCochainMap ℂ ℂ (2 * e + 1 + 1) g u -
          singularCochainMap ℂ ℂ (2 * e + 1 + 1) g (singularCoboundary ℂ Y ℂ (2 * e + 1) ζ) from
        map_sub _ _ _, linearCombination_sub_cochain, hsum u, hother u fun v _ => hu_other v] at h1
    rw [← map_sub, hother u' fun v h _ => hu'_other v h] at h1
    linear_combination -h1 - hz
  -- the staircase value is the product
  have hmainval : u main = T.1 σ * ω.1 r := by
    rw [hu, cochainCupAux_apply, coe_singularCocycleMap, singularCochainMap_apply,
      LinearMap.mul_apply']
    congr 1
    · rw [SingularSimplex.map_eq_reindex, reindex_gridSimplex]
      let c : Fin 2 → (Fin e → ℂ) := ![p 0, 0]
      have hc : ∀ j, c j ∈ Metric.ball (0 : Fin e → ℂ) 1 := fun j => by
        fin_cases j
        exacts [hpb 0, Metric.mem_ball_self one_pos]
      have hslice := value_slice_eq hT (fun b => (hS b).1) hα hαb hc
      convert hslice using 2 <;> refine SingularSimplex.ext_toMap fun t => ?_
      · refine (hmap _ t (hin _ t)).trans (toMap_gridSimplex φ hαb hc _ t ?_).symm
        refine congrArg₂ (fun (x : ℂ) (y : Fin e → ℂ) => (Fin.cons x y : Fin (e + 1) → ℂ)) ?_ ?_
        · congr 2
          funext k
          exact congrArg α (Fin.ext (by simp [stairVertex, frontFace_val]; omega))
        · congr 2
          funext k
          refine congrArg p (Fin.ext ?_)
          simp [stairVertex, frontFace_val]
          omega
      · refine (hσ t (cons_mem_ball (norm_affine_lt_one hαb id t)
          (Metric.mem_ball_self one_pos))).trans (toMap_gridSimplex φ hαb hc _ t ?_).symm
        refine congrArg₂ (fun (x : ℂ) (y : Fin e → ℂ) => (Fin.cons x y : Fin (e + 1) → ℂ)) rfl ?_
        exact (affine_const 0 t).symm
    · refine congrArg ω.1 (SingularSimplex.ext_toMap fun t => ?_)
      rw [SingularSimplex.map_eq_reindex, reindex_gridSimplex]
      refine (congrArg q (hmap _ t (hin _ t))).trans (((hq _).trans ?_).trans
        (hr t (sum_complex_mem_ball hpb t)).symm)
      refine congrArg ψ (Subtype.ext ?_)
      dsimp only
      rw [Fin.tail_cons]
      rw [← affine_eq_sum_complex]
      congr 2
      funext k
      refine congrArg p (Fin.ext ?_)
      simp [stairVertex, backFace_val]
      omega
  rw [hkey, hmainval, ← hbase] at hmain'
  exact mul_right_cancel₀ hI (by linear_combination -hmain')

/-- **The value of the push forward of the unit class.** -/
theorem value_eq_of_countsPoint [T2Space Y] [T1Space X] {s : C(X, Y)} {q : C(Y, X)}
    (hqs : q.comp s = ContinuousMap.id X) {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {T : singularCocyclesB ℂ Y ℂ 2}
    (hD : IsPushforward s I J 1 (ComplexCohomology.of 2 (Submodule.Quotient.mk T)))
    (hT : IsVanishingOn T.1 (range s)ᶜ)
    {φ : C(Metric.ball (0 : Fin (e + 1) → ℂ) 1, Y)} {ψ : C(Metric.ball (0 : Fin e → ℂ) 1, X)}
    (hq : ∀ b, q (φ b) = ψ ⟨Fin.tail b.1, tail_mem_ball b⟩)
    (hS : ∀ b, φ b ∈ range s ↔ b.1 0 = 0)
    (hψ : ∀ b, ψ b = ψ ⟨0, Metric.mem_ball_self one_pos⟩ → b.1 = 0)
    {a a' : ℕ} (ha : CountsPoint φ a J) (ha' : CountsPoint ψ a' I)
    (ω : singularCocyclesB ℂ X ℂ (2 * e))
    (hω : IsVanishingOn ω.1 {ψ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ)
    (hI : I (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk ω)) ≠ 0)
    {α : Fin 3 → ℂ} (hα : IsPositiveTriangle α) (hαb : ∀ i, ‖α i‖ < 1)
    {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (hσ : ∀ (t : stdSimplex ℝ (Fin 3)) (h : (Fin.cons (SingularSimplex.affine α t) 0 :
      Fin (e + 1) → ℂ) ∈ Metric.ball 0 1), SingularSimplex.toMap σ t = φ ⟨_, h⟩) :
    T.1 σ * a' = a := by
  refine (value_mul_eq_of_countsPoint (μ := 1) hqs hT hq hS hψ ha ha' ω hω hI ?_ hα hαb hσ).trans
    (one_mul _)
  rw [hD, one_mul, singularCohomologyRingMap_map, hqs, singularCohomologyRingMap_id, one_mul]
  rfl

end StableMappingClass.Moduli
