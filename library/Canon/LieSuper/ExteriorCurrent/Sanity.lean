/-
Tests for exterior current algebras and representations on super vector spaces.
-/
import Canon.LieSuper.ExteriorCurrent
import Canon.LieSuper.ClosedWeightSystem
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for exterior current algebras

The defining relations of `sl₂(∧)` of Grigsby–Licata–Wehrli hold in `sl₂(ℂ) × sl₂(ℂ)`; the
bracket is that of `g ⊗ R[ω]/(ω²)`; the odd part is an ideal, so the algebra is not simple.  The
adjoint action is a representation and twice it is not.  For a free module with a homogeneous
basis the notion of representation is the one by matrices.
-/

namespace LieSuperalgebraB

namespace ExteriorCurrentSanity

/-- The Lie algebra `sl₂(ℂ)`. -/
abbrev Sl : Type := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

/-- The element `e` of `sl₂(ℂ)`. -/
def slE : Sl := ⟨!![0, 1; 0, 0], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The element `f` of `sl₂(ℂ)`. -/
def slF : Sl := ⟨!![0, 0; 1, 0], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The element `h` of `sl₂(ℂ)`. -/
def slH : Sl := ⟨!![1, 0; 0, -1], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The brackets `[e, f] = h`, `[h, e] = 2e`, `[h, f] = -2f` of `sl₂(ℂ)`. -/
theorem lie_sl : ⁅slE, slF⁆ = slH ∧ ⁅slH, slE⁆ = (2 : ℂ) • slE ∧
    ⁅slH, slF⁆ = (-2 : ℂ) • slF := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [slE, slF, slH, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;> norm_num

/-- Value. The defining relations of `sl₂(∧)`, with `v₂`, `v₀`, `v₋₂` the elements `e`, `h`, `f`
of the odd copy. -/
theorem relations :
    let G := exteriorCurrent ℂ Sl
    let e : Sl × Sl := (slE, 0)
    let f : Sl × Sl := (slF, 0)
    let h : Sl × Sl := (slH, 0)
    let v2 : Sl × Sl := (0, slE)
    let v0 : Sl × Sl := (0, slH)
    let vm : Sl × Sl := (0, slF)
    G.bracket e f = h ∧ G.bracket h e = (2 : ℂ) • e ∧ G.bracket h f = (-2 : ℂ) • f ∧
      G.bracket e v2 = 0 ∧ G.bracket e v0 = (-2 : ℂ) • v2 ∧ G.bracket e vm = v0 ∧
      G.bracket f v2 = -v0 ∧ G.bracket f v0 = (2 : ℂ) • vm ∧ G.bracket f vm = 0 ∧
      G.bracket h v2 = (2 : ℂ) • v2 ∧ G.bracket h v0 = 0 ∧ G.bracket h vm = (-2 : ℂ) • vm ∧
      G.bracket v2 vm = 0 ∧ G.bracket v0 v0 = 0 ∧ e ∈ G.part 0 ∧ v2 ∈ G.part 1 := by
  obtain ⟨h1, h2, h3⟩ := lie_sl
  have h1' : ⁅slF, slE⁆ = -slH := by rw [← lie_skew, h1]
  have h2' : ⁅slE, slH⁆ = (-2 : ℂ) • slE := by rw [← lie_skew, h2, neg_smul]
  have h3' : ⁅slF, slH⁆ = (2 : ℂ) • slF := by rw [← lie_skew, h3, neg_smul, neg_neg]
  simp [exteriorCurrent, currentBracket, currentPart, h1, h2, h3, h1', h2', h3']

variable (R : Type) [CommRing R] (g : Type) [LieRing g] [LieAlgebra R g]

/-- The element `a ⊗ ω^p` for `p ≤ 1`. -/
def pure (p : ℕ) (a : g) : g × g := if p = 0 then (a, 0) else (0, a)

/-- Property. The bracket is that of `g ⊗ R[ω]/(ω²)`: `[a ⊗ ω^p, b ⊗ ω^q] = [a, b] ⊗ ω^(p + q)`,
and zero for `p + q = 2`. -/
theorem bracket_pure (a b : g) :
    ∀ p ≤ 1, ∀ q ≤ 1, (exteriorCurrent R g).bracket (pure g p a) (pure g q b) =
      if p + q ≤ 1 then pure g (p + q) ⁅a, b⁆ else 0 := by
  intro p hp q hq
  interval_cases p <;> interval_cases q <;> simp [pure, exteriorCurrent, currentBracket]

/-- Property. The even part is `g ⊗ 1` and the odd part is `g ⊗ ω`. -/
theorem mem_part (x : g × g) :
    (x ∈ (exteriorCurrent R g).part 0 ↔ x.2 = 0) ∧
      (x ∈ (exteriorCurrent R g).part 1 ↔ x.1 = 0) := by
  simp [exteriorCurrent, currentPart]

/-- Property. The odd part is an ideal. -/
theorem isIdeal_part_one : (exteriorCurrent R g).IsIdeal ((exteriorCurrent R g).part 1) := by
  refine ⟨fun x hx => Submodule.mem_sup_right ⟨hx, hx⟩, fun x y hy => ?_⟩
  rw [(mem_part R g _).2] at hy ⊢
  simp [exteriorCurrent, currentBracket, hy]

/-- A real example: `sl₂(∧)` is not abelian, and it is not simple. -/
theorem not_abelian_not_isSimple :
    (exteriorCurrent ℂ Sl).bracket (slE, 0) (slF, 0) ≠ 0 ∧
      ¬ (exteriorCurrent ℂ Sl).IsSimple := by
  have hne : slH ≠ 0 := fun h => by
    have := congrArg (fun a : Sl => a.1 0 0) h
    simp [slH] at this
  refine ⟨?_, ?_⟩
  · simp [exteriorCurrent, currentBracket, lie_sl.1, hne]
  · rintro ⟨-, h⟩
    rcases h _ (isIdeal_part_one ℂ Sl) with h1 | h1
    · have : ((0, slH) : Sl × Sl) ∈ (exteriorCurrent ℂ Sl).part 1 := (mem_part ℂ Sl _).2.2 rfl
      rw [h1, Submodule.mem_bot] at this
      exact hne (congrArg Prod.snd this)
    · have : ((slH, 0) : Sl × Sl) ∈ (exteriorCurrent ℂ Sl).part 1 := h1 ▸ Submodule.mem_top
      exact hne ((mem_part ℂ Sl _).2.1 this)

/-! ### Representations -/

/-- Property. The adjoint action is a representation. -/
theorem isModuleRepresentation_adjoint :
    (exteriorCurrent R g).IsModuleRepresentation (exteriorCurrent R g).part
      (exteriorCurrent R g).bracket := by
  refine ⟨(exteriorCurrent R g).isCompl, fun i a x hx v hv => ?_, fun i j x y hx hy => ?_⟩
  · rw [add_comm]
    exact (exteriorCurrent R g).bracket_mem i a x v hx hv
  · refine LinearMap.ext fun v => ?_
    rcases exists_of_mem_currentPart R g hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases exists_of_mem_currentPart R g hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [exteriorCurrent, currentBracket, lie_lie]

/-- Property. A representation moves the parts by the degree of the acting element. -/
theorem isModuleRepresentation_mem {R : Type} [CommRing R] {g : Type} [LieRing g] [LieAlgebra R g]
    {V : Type} [AddCommGroup V] [Module R V] (P : ZMod 2 → Submodule R V)
    (ρ : (g × g) →ₗ[R] Module.End R V) (h : (exteriorCurrent R g).IsModuleRepresentation P ρ)
    (i a : ZMod 2) (x : g × g) (hx : x ∈ (exteriorCurrent R g).part i) (v : V) (hv : v ∈ P a) :
    ρ x v ∈ P (a + i) :=
  h.2.1 i a x hx v hv

/-- Property. In a representation two odd elements supercommute with a plus sign. -/
theorem isModuleRepresentation_odd {R : Type} [CommRing R] {g : Type} [LieRing g] [LieAlgebra R g]
    {V : Type} [AddCommGroup V] [Module R V] (P : ZMod 2 → Submodule R V)
    (ρ : (g × g) →ₗ[R] Module.End R V) (h : (exteriorCurrent R g).IsModuleRepresentation P ρ)
    (a b : g) : ρ (0, a) * ρ (0, b) + ρ (0, b) * ρ (0, a) = 0 := by
  have e : (-1 : R) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) = -1 := by
    rw [show (1 : ZMod 2).val = 1 from rfl, one_mul, pow_one]
  have := h.2.2 1 1 (0, a) (0, b) ((mem_part R g _).2.2 rfl) ((mem_part R g _).2.2 rfl)
  rw [e, neg_smul, one_smul, sub_neg_eq_add] at this
  rw [← this]
  simp [exteriorCurrent, currentBracket, Prod.mk_zero_zero]

/-- Twice the adjoint action of `sl₂(∧)` is not a representation. -/
theorem not_isModuleRepresentation_two_adjoint :
    ¬ (exteriorCurrent ℂ Sl).IsModuleRepresentation (exteriorCurrent ℂ Sl).part
      ((2 : ℂ) • (exteriorCurrent ℂ Sl).bracket) := by
  rintro ⟨-, -, h⟩
  have h0 : ∀ a : Sl, ((a, 0) : Sl × Sl) ∈ (exteriorCurrent ℂ Sl).part 0 := fun a =>
    (mem_part ℂ Sl _).1.2 rfl
  have := LinearMap.congr_fun (h 0 0 (slE, 0) (slF, 0) (h0 _) (h0 _)) (slE, 0)
  obtain ⟨h1, h2, -⟩ := lie_sl
  have h1' : ⁅slF, slE⁆ = -slH := by rw [← lie_skew, h1]
  have h2' : ⁅slE, slH⁆ = (-2 : ℂ) • slE := by rw [← lie_skew, h2, neg_smul]
  simp [exteriorCurrent, currentBracket, h1, h2, h1', h2', smul_smul] at this
  have := congrArg (fun a : Sl => a.1 0 1) this
  norm_num [slE] at this

/-! ### Chain complexes

The abelian Lie algebra `ℤ` with its exterior current algebra acts on the super vector space
`ℤ ⊕ ℤ[1]` with the differential `(x, y) ↦ (0, x)`. -/

section Complexes

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The differential `(x, y) ↦ (0, x)`. -/
def stepMap : Module.End ℤ (ℤ × ℤ) := (LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)

/-- Example. A complex is a representation in which the odd generator acts by the differential. -/
theorem isModuleRepresentation_complex :
    (exteriorCurrent ℤ ℤ).IsModuleRepresentation (exteriorCurrent ℤ ℤ).part
      ((LinearMap.snd ℤ ℤ ℤ).smulRight stepMap) := by
  refine ⟨(exteriorCurrent ℤ ℤ).isCompl, fun i a x hx v hv => ?_,
    fun i j x y hx hy => LinearMap.ext fun v => ?_⟩
  · rcases exists_of_mem_currentPart ℤ ℤ hx with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ <;>
      rcases exists_of_mem_currentPart ℤ ℤ hv with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [stepMap, exteriorCurrent, currentPart, (by decide : (1 : ZMod 2) + 1 = 0)]
  · simp [stepMap, exteriorCurrent, currentBracket, LieRing.of_associative_ring_bracket,
      mul_comm, Prod.mk_zero_zero]

/-- The differential cannot be the operator of an even element: it exchanges the parts. -/
theorem not_isModuleRepresentation_evenStep :
    ¬ (exteriorCurrent ℤ ℤ).IsModuleRepresentation (exteriorCurrent ℤ ℤ).part
      ((LinearMap.fst ℤ ℤ ℤ).smulRight stepMap) := by
  rintro ⟨-, h, -⟩
  have h' := h 0 0 (1, 0) ((mem_part ℤ ℤ _).1.2 rfl) (1, 0) ((mem_part ℤ ℤ _).1.2 rfl)
  rw [add_zero, (mem_part ℤ ℤ _).1] at h'
  simp [stepMap] at h'

/-- The zero map is no representation on a space whose two parts both are everything. -/
theorem not_isModuleRepresentation_top :
    ¬ (exteriorCurrent ℤ ℤ).IsModuleRepresentation (fun _ => (⊤ : Submodule ℤ (ℤ × ℤ))) 0 := by
  rintro ⟨h, -⟩
  simpa using h.inf_eq_bot

/-- The exchange of the two parts is odd with square one, so no odd element with `[v, v] = 0`
acts by it. -/
theorem not_isModuleRepresentation_exchange :
    ¬ (exteriorCurrent ℤ ℤ).IsModuleRepresentation (exteriorCurrent ℤ ℤ).part
      ((LinearMap.snd ℤ ℤ ℤ).smulRight (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) := by
  intro h
  have := LinearMap.congr_fun (isModuleRepresentation_odd _ _ h 1 1) (1, 0)
  simp at this

/-- Two anticommuting odd operators on `∧(ℤ²) = ⟨1, e₁⟩ ⊕ ⟨e₂, e₁₂⟩`: multiplication by `e₁` and
by `e₂`. -/
def wedgeMap : (ℤ × ℤ) →ₗ[ℤ] Module.End ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight
      (((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).prodMap
        ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))) +
    (LinearMap.snd ℤ ℤ ℤ).smulRight
      ((LinearMap.inr ℤ (ℤ × ℤ) (ℤ × ℤ)).comp
        (((LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.fst ℤ (ℤ × ℤ) (ℤ × ℤ))).prod
          (-((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.fst ℤ (ℤ × ℤ) (ℤ × ℤ))))))

/-- The parts of `∧(ℤ²)`: `1`, `e₁₂` even and `e₁`, `e₂` odd. -/
def wedgePart (i : ZMod 2) : Submodule ℤ ((ℤ × ℤ) × (ℤ × ℤ)) :=
  if i = 0 then LinearMap.ker (((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.fst ℤ _ _)).prod
    ((LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ))))
  else LinearMap.ker (((LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.fst ℤ _ _)).prod
    ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ))))

/-- Example. On the endomorphisms of a super space odd operators have non-zero products that
supercommute: `e₁ e₂ = - e₂ e₁ ≠ 0`. -/
theorem isModuleRepresentation_wedge :
    (exteriorCurrent ℤ (ℤ × ℤ)).IsModuleRepresentation wedgePart
        (wedgeMap.comp (LinearMap.snd ℤ (ℤ × ℤ) (ℤ × ℤ))) ∧
      wedgeMap (1, 0) * wedgeMap (0, 1) ≠ 0 := by
  refine ⟨⟨IsCompl.of_eq ?_ ?_, fun i a x hx v hv => ?_,
    fun i j x y hx hy => LinearMap.ext fun v => ?_⟩, fun h => ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    simp [wedgePart] at hv ⊢
    omega
  · rw [Submodule.eq_top_iff']
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact Submodule.mem_sup.2 ⟨((a, 0), (0, d)), by simp [wedgePart], ((0, b), (c, 0)),
      by simp [wedgePart], by simp⟩
  · rcases exists_of_mem_currentPart ℤ (ℤ × ℤ) hx with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ <;>
      rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) a with rfl | rfl <;>
      simp [wedgePart, wedgeMap, (by decide : (1 : ZMod 2) + 1 = 0)] at hv ⊢ <;>
      simp [hv]
  · rcases exists_of_mem_currentPart ℤ (ℤ × ℤ) hx with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ <;>
      rcases exists_of_mem_currentPart ℤ (ℤ × ℤ) hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [wedgeMap, exteriorCurrent, currentBracket, LieRing.of_associative_ring_bracket,
        mul_comm, Prod.ext_iff, show (1 : ZMod 2).val = 1 from rfl] <;> ring
  · have := LinearMap.congr_fun h ((1, 0), (0, 0))
    simp [wedgeMap] at this

end Complexes

variable {L : Type} [AddCommGroup L] [Module R L]

/-- Property. On a free module with a homogeneous basis the notion agrees with representations by
matrices. -/
theorem isModuleRepresentation_iff_isRepresentation {κ : Type} [Fintype κ] [DecidableEq κ]
    (G : LieSuperalgebraB R L) (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R) :
    G.IsModuleRepresentation
        (fun a => Submodule.span R (Pi.basisFun R κ '' {b | ε b = a}))
        ((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) ↔
      G.IsRepresentation ε ρ := by
  have hmem : ∀ (a : ZMod 2) (v : κ → R),
      v ∈ Submodule.span R (Pi.basisFun R κ '' {b | ε b = a}) ↔ ∀ b, v b ≠ 0 → ε b = a := by
    intro a v
    rw [(Pi.basisFun R κ).mem_span_image]
    simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
      Set.mem_ofPred_eq]
  have hbr : ∀ (i j : ZMod 2) (x y : L),
      ((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) (G.bracket x y) =
          ((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) x *
              ((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) y -
            (-1 : R) ^ (i.val * j.val) •
              (((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) y *
                ((Matrix.toLin' (R := R) (m := κ) (n := κ)).toLinearMap ∘ₗ ρ) x) ↔
        ρ (G.bracket x y) = ρ x * ρ y - (-1 : R) ^ (i.val * j.val) • (ρ y * ρ x) := by
    intro i j x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, ← map_smul, ← map_sub]
    exact (Matrix.toLin' (R := R) (m := κ) (n := κ)).injective.eq_iff
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun i x hx a b hab => ?_, fun i j x y hx hy => (hbr i j x y).1 (h2 i j x y hx hy)⟩
    by_contra hne
    have hb : Pi.single b (1 : R) ∈ Submodule.span R (Pi.basisFun R κ '' {c | ε c = ε b}) :=
      Submodule.subset_span ⟨b, rfl, Pi.basisFun_apply R _ b⟩
    have := (hmem _ _).1 (h1 i (ε b) x hx _ hb) a (by simpa using hne)
    apply hab
    rw [this]
    exact (by decide : ∀ p q : ZMod 2, p + q + p = q) (ε b) i
  · rintro ⟨h1, h2⟩
    refine ⟨IsCompl.of_eq ?_ ?_, fun i a x hx v hv => ?_, fun i j x y hx hy => (hbr i j x y).2 (h2 i j x y hx hy)⟩
    · rw [Submodule.eq_bot_iff]
      rintro v ⟨h0, h1⟩
      funext b
      by_contra hb
      have := ((hmem 0 v).1 h0 b hb).symm.trans ((hmem 1 v).1 h1 b hb)
      exact absurd this (by decide)
    · rw [Submodule.eq_top_iff']
      intro v
      refine Submodule.mem_sup.2 ⟨fun b => if ε b = 0 then v b else 0, (hmem _ _).2 ?_,
        fun b => if ε b = 0 then 0 else v b, (hmem _ _).2 ?_, ?_⟩
      · intro b hb
        by_contra hne
        exact hb (if_neg hne)
      · intro b hb
        by_cases hb0 : ε b = 0
        · exact absurd (if_pos hb0) hb
        · exact ((by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) (ε b)).resolve_left hb0
      · funext b
        by_cases hb0 : ε b = 0 <;> simp [hb0]
    rw [hmem] at hv ⊢
    intro b hb
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simpa [Matrix.mulVec, dotProduct] using hb :
        (∑ c, ρ x b c * v c) ≠ 0)
    have hvc : ε c = a := hv c fun h => hc (by rw [h, mul_zero])
    by_contra hne
    refine hc ?_
    rw [h1 i x hx b c ?_, zero_mul]
    intro hsum
    apply hne
    rw [← hsum, ← hvc]
    exact (by decide : ∀ p q : ZMod 2, p = q + (p + q)) (ε b) (ε c)

end ExteriorCurrentSanity

end LieSuperalgebraB
