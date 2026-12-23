/-
Discs crossing a section.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Value
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Uniqueness

/-!
# Crossing discs

A continuous map of the unit disc meeting a set only at the centre carries a small positive
triangle to a relative cycle of the set.  Two such discs joined by a continuous family of the
same kind have equal values on a cocycle vanishing off the set, and where a push forward of the
unit class counts points the value on a disc crossing the section is the ratio of the weights.

## Main definitions

* `IsDisc f α σ`: the simplex is the triangle `α` carried by `f`.

## Main results

* `exists_isDisc`, `IsDisc.mem_singularChainsIn`: the relative cycle.
* `IsDisc.value_eq_of_family`: the value along a family.
* `IsDisc.value_eq_one`: the value `1` at a crossing with equal weights.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum
open ModuliIntersectionData

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular simplex `σ` is the triangle with vertices `α` carried by `f`. -/
def IsDisc (f : ℂ → Y) (α : Fin 3 → ℂ) (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌) : Prop :=
  ∀ t, SingularSimplex.toMap σ t = f (SingularSimplex.affine α t)

variable {f g : ℂ → Y} {α : Fin 3 → ℂ} {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}

/-- The points of a triangle in the unit disc. -/
theorem norm_affine_triangle_lt_one (hα : ∀ i, ‖α i‖ < 1) (t : stdSimplex ℝ (Fin 3)) :
    ‖SingularSimplex.affine α t‖ < 1 :=
  norm_affine_lt_one hα id t

/-- **A continuous map of the disc carries a triangle to a simplex.** -/
theorem exists_isDisc (hα : ∀ i, ‖α i‖ < 1) (hf : ContinuousOn f (Metric.ball 0 1)) :
    ∃ σ, IsDisc f α σ :=
  ⟨SingularSimplex.ofMap ⟨fun t => f (SingularSimplex.affine α t), hf.comp_continuous
    (SingularSimplex.affine α).continuous fun t =>
      mem_ball_zero_iff.2 (norm_affine_triangle_lt_one hα t)⟩,
    fun t => by rw [SingularSimplex.toMap_ofMap]; rfl⟩

/-- Carrying the disc on by a map. -/
theorem IsDisc.push (hσ : IsDisc f α σ) {Z : Type u} [TopologicalSpace Z] (p : C(Y, Z)) :
    ∃ σ', singularChainPush 2 p (Finsupp.single σ 1) = Finsupp.single σ' 1 ∧
      IsDisc (fun z => p (f z)) α σ' :=
  ⟨_, singularChainPush_single _ _ _ _, fun t => congrArg p (hσ t)⟩

/-- **The relative cycle of a crossing disc.** -/
theorem IsDisc.mem_singularChainsIn (hσ : IsDisc f α σ) (hαp : IsPositiveTriangle α)
    (hα : ∀ i, ‖α i‖ < 1) {O S : Set Y} (hO : ∀ z : ℂ, ‖z‖ < 1 → f z ∈ O)
    (hS : ∀ z : ℂ, ‖z‖ < 1 → f z ∈ S → z = 0) :
    Finsupp.single σ 1 ∈ singularChainsIn Y O 2 ∧
      singularChainBoundary Y 2 (Finsupp.single σ 1) ∈ singularChainsIn Y (O \ S) 1 := by
  have hz : Finsupp.single σ (1 : ℤ) ∈ singularChainsIn Y O 2 :=
    single_mem_singularChainsIn_of_forall_mem _
      (fun t => hσ t ▸ hO _ (norm_affine_triangle_lt_one hα t)) _
  have hb : singularChainBoundary Y (1 + 1) (Finsupp.single σ 1) ∈ singularChainsIn Y Sᶜ 1 := by
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t hmem => ?_) _)
    rw [SingularSimplex.δ_eq_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap] at hmem
    change SingularSimplex.toMap σ _ ∈ S at hmem
    rw [hσ] at hmem
    exact IsPositiveTriangle.affine_face_ne_zero hαp i t
      (hS _ (norm_affine_triangle_lt_one hα _) hmem)
  refine ⟨hz, ?_⟩
  rw [Set.sdiff_eq]
  exact mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn (n := 1 + 1) hz) hb

/-- **The value along a family of crossing discs.** -/
theorem IsDisc.value_eq_of_family {σ' : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (hσ : IsDisc f α σ) (hσ' : IsDisc g α σ') (hαp : IsPositiveTriangle α)
    (hα : ∀ i, ‖α i‖ < 1) {S : Set Y} {T : singularCochain Y ℂ 2} (hT : IsRelCocycleOn S univ T)
    {F : unitInterval → ℂ → Y}
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Metric.ball 0 1))
    (hS : ∀ s, ∀ z : ℂ, ‖z‖ < 1 → F s z ∈ S → z = 0)
    (h0 : ∀ z : ℂ, ‖z‖ < 1 → F 0 z = f z) (h1 : ∀ z : ℂ, ‖z‖ < 1 → F 1 z = g z) :
    T σ = T σ' := by
  let P : C(Metric.ball (0 : Fin 2 → ℂ) 1, Y) :=
    ⟨fun b => F (projIcc 0 1 zero_le_one (2 * (b.1 1).re)) (b.1 0),
      hF.comp_continuous (f := fun b : Metric.ball (0 : Fin 2 → ℂ) 1 =>
        (projIcc (0 : ℝ) 1 zero_le_one (2 * (b.1 1).re), b.1 0))
        ((continuous_projIcc.comp (continuous_const.mul (Complex.continuous_re.comp
          ((continuous_apply 1).comp continuous_subtype_val)))).prodMk
            ((continuous_apply 0).comp continuous_subtype_val)) fun b =>
          ⟨mem_univ _, mem_ball_zero_iff.2
            (lt_of_le_of_lt (norm_le_pi_norm b.1 0) (mem_ball_zero_iff.1 b.2))⟩⟩
  let p : Fin 2 → (Fin 1 → ℂ) := ![fun _ => 0, fun _ => 1 / 2]
  have hp : ∀ j, p j ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := fun j => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    fin_cases j <;> norm_num [p]
  have hcocycle : (T : singularCochain Y ℂ 2) ∈ singularCocyclesB ℂ Y ℂ 2 :=
    mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 hT.2)
  have hval := value_slice_eq (φ := P) (S := S) (T := ⟨T, hcocycle⟩)
    (hT.1.mono fun y hy => ⟨mem_univ _, hy⟩) (fun b hb => hS _ _
      (lt_of_le_of_lt (norm_le_pi_norm b.1 0) (mem_ball_zero_iff.1 b.2)) hb) hαp hα hp
  have hgrid : ∀ (j : Fin 2) (t : stdSimplex ℝ (Fin 3)),
      SingularSimplex.toMap (gridSimplex P hα hp fun k : Fin 3 => (k, j)) t =
        F (projIcc 0 1 zero_le_one (2 * (p j 0).re)) (SingularSimplex.affine α t) := fun j t => by
    rw [toMap_gridSimplex P hα hp _ t
      (b := ⟨Fin.cons (SingularSimplex.affine α t) (p j),
        cons_mem_ball (norm_affine_triangle_lt_one hα t) (hp j)⟩)]
    · rfl
    · exact congrArg₂ (fun (x : ℂ) (y : Fin 1 → ℂ) => (Fin.cons x y : Fin 2 → ℂ)) rfl
        (affine_const (p j) t).symm
  rw [show σ = gridSimplex P hα hp fun k : Fin 3 => (k, 0) from
    SingularSimplex.ext_toMap fun t => by
      rw [hσ, hgrid, show projIcc (0 : ℝ) 1 zero_le_one (2 * (p 0 0).re) = (0 : unitInterval) from
        Subtype.ext (by norm_num [p, coe_projIcc]), h0 _ (norm_affine_triangle_lt_one hα t)],
    show σ' = gridSimplex P hα hp fun k : Fin 3 => (k, 1) from SingularSimplex.ext_toMap fun t => by
      rw [hσ', hgrid, show projIcc (0 : ℝ) 1 zero_le_one (2 * (p 1 0).re) = (1 : unitInterval) from
        Subtype.ext (by norm_num [p, coe_projIcc]), h1 _ (norm_affine_triangle_lt_one hα t)]]
  exact hval

/-- **The value `1` at a crossing with equal weights**, at the centre of an open embedding. -/
theorem IsDisc.value_eq_one {e : ℕ} [T2Space X] [CompactSpace X] [T2Space Y]
    {weight : X → ℕ} {chart : X → OrbifoldChart e X} (h : IsOrbifoldAtlas weight chart)
    (he : e ≠ 0) {s : C(X, Y)} {q : C(Y, X)} (hqs : q.comp s = ContinuousMap.id X)
    {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {T : singularCocyclesB ℂ Y ℂ 2}
    (hD : IsPushforward s h.integral J 1 (ComplexCohomology.of 2 (Submodule.Quotient.mk T)))
    (hT : IsRelCocycleOn (range s) univ T.1)
    {φ : Metric.ball (0 : Fin (e + 1) → ℂ) 1 → Y} (hφc : Continuous φ)
    {ψ : Metric.ball (0 : Fin e → ℂ) 1 → X} (hψe : IsOpenEmbedding ψ)
    (hq : ∀ b, q (φ b) = ψ ⟨Fin.tail b.1, tail_mem_ball b⟩)
    (hS : ∀ b, φ b ∈ range s ↔ b.1 0 = 0) {a : ℕ} (ha0 : a ≠ 0) (ha : CountsPoint φ a J)
    (ha' : CountsPoint ψ a h.integral) (hσ : IsDisc f α σ) (hαp : IsPositiveTriangle α)
    (hα : ∀ i, ‖α i‖ < 1)
    (hf : ∀ b : Metric.ball (0 : Fin (e + 1) → ℂ) 1, Fin.tail b.1 = 0 → φ b = f (b.1 0)) :
    T.1 σ = 1 := by
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero e
  obtain ⟨r, hr⟩ := exists_isAffineSimplex (φ := ψ) hψe.continuous hp
  obtain ⟨ω, hω, hω1⟩ := h.exists_pointCocycle he hψe hp hr
  have hI := ha' p hp r hr ω hω
  rw [hω1] at hI
  have ha0' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha0
  have hval := value_eq_of_countsPoint (φ := ⟨φ, hφc⟩) (ψ := ⟨ψ, hψe.continuous⟩) hqs hD
    (hT.1.mono fun y hy => ⟨mem_univ _, hy⟩) hq hS
    (fun b hb => congrArg Subtype.val (hψe.injective hb)) ha ha' ω
    (mem_relativeCochains_iff_isVanishingOn.1 hω)
    (fun h0 => by rw [h0, zero_mul] at hI; exact zero_ne_one hI) hαp hα
    (σ := σ) fun t ht => by
      rw [hσ]
      refine (hf ⟨_, ht⟩ (Fin.tail_cons _ _)).symm.trans ?_
      rfl
  exact mul_right_cancel₀ ha0' (hval.trans (one_mul _).symm)

end StableMappingClass.Moduli
