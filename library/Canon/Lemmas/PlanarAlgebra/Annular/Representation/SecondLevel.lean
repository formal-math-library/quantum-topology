/-
The lowest weight module one step above its generator.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# The lowest weight module one step above the generator

The lowest weight module of `(k, ω)` at `[k + 1]` is spanned by the `2k + 2` reflected caps.  At
loop value three the action of the caps separates their classes as soon as the generator is not
zero, so the dimension is `2k + 2`.

## Main results

* `AnnularTL.Invariant.finrank_diagramQuotient_succ`.
-/

namespace AnnularTL.Invariant

variable {k : ℕ+} {ω : ℂ}

/-- The class of the reflected cap at a position. -/
noncomputable def capClass (k : ℕ+) (ω : ℂ) (i : Fin (2 * (k : ℕ) + 2)) :
    (rotation k ω).LowestWeightModule (.marked (k + 1)) :=
  (rotation k ω).classOf
    ⟨(ShadedDiagram.cap k i).1.adjoint, (ShadedDiagram.cap k i).2.adjoint⟩

/-- A diagram at the lowest weight is a multiple of the generator of modulus at most one, of
modulus one if all its curves cross and zero if not. -/
theorem exists_classOf_eq_smul_radial (hω : ω ^ (k : ℕ) = 1)
    (G : ShadedDiagram (.marked k) (.marked k)) :
    ∃ c : ℂ, (rotation k ω).classOf G = c • (rotation k ω).classOf (radial (rotation k ω)) ∧
      (G.1.throughCount = 2 * (k : ℕ) → ‖c‖ = 1) ∧
      (G.1.throughCount ≠ 2 * (k : ℕ) → c = 0) ∧ ‖c‖ ≤ 1 := by
  by_cases h : G.1.throughCount = 2 * (k : ℕ)
  · obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation G h
    obtain ⟨c, hc⟩ := id hj
    have hn : ‖ω ^ j‖ = 1 := by
      rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hω k.pos.ne', one_pow]
    refine ⟨ω ^ j, ?_, fun _ => hn, fun h' => absurd h h', hn.le⟩
    rw [classOf_eq_of_looselyEquivalent (inv := rotation k ω) (D' := ⟨_, G.2.twist c⟩) ⟨c, rfl⟩]
    exact classOf_rotation k ω j ⟨_, G.2.twist c⟩ hc
  · have hle : G.1.throughCount ≤ 2 * (k : ℕ) := G.1.throughCount_le
    exact ⟨0, (classOf_eq_zero_of_throughCount G (lt_of_le_of_ne hle h)).trans
        (zero_smul ℂ _).symm,
      fun h' => absurd h' h, fun _ => rfl, by simp⟩

/-- The classes of the reflected caps span. -/
theorem span_capClass_eq_top (hω : ω ^ (k : ℕ) = 1) :
    Submodule.span ℂ (Set.range (capClass k ω)) = ⊤ := by
  have hgen : ∀ D : ShadedDiagram (.marked k) (.marked (k + 1)),
      (rotation k ω).classOf D ∈ Submodule.span ℂ (Set.range (capClass k ω)) := by
    intro D
    set Da : ShadedDiagram (.marked (k + 1)) (.marked k) := ⟨D.1.adjoint, D.2.adjoint⟩
    have hne : Da.1.throughCount ≠ 2 * (k : ℕ) + 2 := by
      have h : Da.1.throughCount ≤ 2 * (k : ℕ) := Diagram.throughCount_le Da.1
      omega
    obtain ⟨u₀, hu₀⟩ := Diagram.exists_arc_eq_shift_one_of_throughCount_ne
      (n := 2 * (k : ℕ) + 2) Da.1 hne
    let u : Point (2 * (k : ℕ) + 2) := ((0 : ℤ), u₀.2)
    have hu : Da.1.arc (Sum.inl u) = Sum.inl (u.shift 1) := by
      have h := (Da.1.arc_translate (-u₀.1) (Sum.inl u₀)).trans
        (congrArg (Boundary.translate (-u₀.1)) hu₀)
      rw [show u = u₀.translate (-u₀.1) by simp [u, Point.translate]]
      refine h.trans ?_
      exact congrArg Sum.inl (Point.shift_translate 1 (-u₀.1) u₀).symm
    obtain ⟨E, hE, hcomp, hcirc⟩ := Diagram.exists_eq_comp_capAt (p := 2 * (k : ℕ)) k.pos Da.1
      Da.2 hu
    have hpos : u.pos = ((u₀.2 : ℕ) : ℤ) := by simp [u, Point.pos]
    rw [hpos] at hcomp hcirc
    set C := ShadedDiagram.cap k (u₀.2 : ℕ)
    let Ca : ShadedDiagram (.marked k) (.marked (k + 1)) := ⟨C.1.adjoint, C.2.adjoint⟩
    let Ea : ShadedDiagram (.marked k) (.marked k) := ⟨E.adjoint, Diagram.IsShaded.adjoint hE⟩
    have hD : D = ⟨Ca.1.comp Ea.1, Ca.2.comp Ea.2⟩ := Subtype.ext (by
      have h := congrArg Diagram.adjoint hcomp
      rw [Diagram.adjoint_comp] at h
      exact (h.trans (Diagram.adjoint_adjoint D.1)).symm)
    obtain ⟨c, hc, -⟩ := exists_classOf_eq_smul_radial hω Ea
    have hact : ∀ F : ShadedDiagram (.marked k) (.marked k),
        (rotation k ω).act 1 Ca ((rotation k ω).classOf F) =
          (rotation k ω).classOf ⟨Ca.1.comp F.1, Ca.2.comp F.2⟩ := fun F =>
      (act_classOf (rotation k ω) 1 Ca F).trans
        ((congrArg (· • _) (one_pow _)).trans (one_smul ℂ _))
    have h1 : (rotation k ω).classOf D =
        c • (rotation k ω).act 1 Ca ((rotation k ω).classOf (radial (rotation k ω))) :=
      (congrArg (rotation k ω).classOf hD).trans ((hact Ea).symm.trans
        ((congrArg ((rotation k ω).act 1 Ca) hc).trans (map_smul _ _ _)))
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₀.2, ?_⟩)
    exact ((hact (radial (rotation k ω))).trans
      (congrArg (rotation k ω).classOf (Subtype.ext (Diagram.comp_id _)))).symm
  rw [eq_top_iff]
  rintro v -
  induction v using Submodule.Quotient.induction_on with
  | _ m =>
    induction m using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact add_mem hf hg
    | single D a =>
      rw [← mul_one a, ← Finsupp.smul_single', Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (hgen D)

/-- The classes of the reflected caps are independent if the generator is not zero. -/
theorem linearIndependent_capClass (hω : ω ^ (k : ℕ) = 1)
    (hgen : (rotation k ω).classOf (radial (rotation k ω)) ≠ 0) :
    LinearIndependent ℂ (capClass k ω) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let G : Fin (2 * (k : ℕ) + 2) → Fin (2 * (k : ℕ) + 2) →
      ShadedDiagram (.marked k) (.marked k) := fun i j =>
    ⟨(ShadedDiagram.cap k i).1.comp (ShadedDiagram.cap k j).1.adjoint,
      (ShadedDiagram.cap k i).2.comp (ShadedDiagram.cap k j).2.adjoint⟩
  choose c hc hc1 hc0 hcle using fun i j => exists_classOf_eq_smul_radial hω (G i j)
  let d : Fin (2 * (k : ℕ) + 2) → Fin (2 * (k : ℕ) + 2) → ℂ := fun i j =>
    (3 : ℂ) ^ (ShadedDiagram.cap k i).1.circles (ShadedDiagram.cap k j).1.adjoint * c i j
  refine congrFun (eq_zero_of_cyclic_dominant (δ := 3) (by norm_num) d (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij hji hij' => ?_) g fun i => ?_)
  · have hcirc : 1 ≤ (ShadedDiagram.cap k i).1.circles (ShadedDiagram.cap k i).1.adjoint :=
      Diagram.circles_capAt_self (n := 2 * (k : ℕ)) i
    rw [norm_mul, hc1 i i (ShadedDiagram.throughCount_cap_comp_self k i), mul_one, norm_pow,
      show ‖(3 : ℂ)‖ = 3 by norm_num]
    calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcirc
  · simp only [d, ShadedDiagram.circles_cap_comp_of_ne k hij, pow_zero, one_mul]
    exact hcle i j
  · simp only [d, hc0 i j (ShadedDiagram.throughCount_cap_comp_ne k hij hji hij'), mul_zero]
  · have h := congrArg ((rotation k ω).act 3 (ShadedDiagram.cap k i)) hg
    rw [map_sum, map_zero] at h
    have hterm : ∀ j, (rotation k ω).act 3 (ShadedDiagram.cap k i) (g j • capClass k ω j) =
        (g j * d i j) • (rotation k ω).classOf (radial (rotation k ω)) := by
      intro j
      rw [map_smul]
      refine (congrArg (g j • ·) (act_classOf (rotation k ω) 3 (ShadedDiagram.cap k i) _)).trans ?_
      refine (congrArg (g j • ·) (congrArg (_ • ·) (hc i j))).trans ?_
      exact (congrArg (g j • ·) (smul_smul _ _ _)).trans (smul_smul _ _ _)
    have h' : (∑ j, g j * d i j) • (rotation k ω).classOf (radial (rotation k ω)) = 0 :=
      Finset.sum_smul.trans ((Finset.sum_congr rfl fun j _ => (hterm j).symm).trans h)
    exact (smul_eq_zero.1 h').resolve_right hgen

/-- **The lowest weight module one step up.** For `ω ^ k = 1`, if the generator of the lowest
weight module of `(k, ω)` is not zero, the space at `[k + 1]` has dimension `2k + 2`. -/
theorem finrank_diagramQuotient_succ (hω : ω ^ (k : ℕ) = 1)
    (hgen : (rotation k ω).classOf (radial (rotation k ω)) ≠ 0) :
    Module.finrank ℂ ((rotation k ω).LowestWeightModule (.marked (k + 1))) = 2 * (k : ℕ) + 2 := by
  rw [Module.finrank_eq_card_basis (Module.Basis.mk (linearIndependent_capClass hω hgen)
    (span_capClass_eq_top hω).ge), Fintype.card_fin]

end AnnularTL.Invariant
