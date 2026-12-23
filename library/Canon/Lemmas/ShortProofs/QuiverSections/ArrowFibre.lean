/-
The semi-invariants of the fibres of the moment map of an arrow between two lines.
-/
import Canon.Lemmas.ShortProofs.QuiverSections.DegreeFractions
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Semi-invariants on the fibres of an arrow

For an arrow `x` between two lines with its reverse `y`, modulo the ideal of a fibre of the moment
map `y x` is a scalar, so the quotient is spanned by the powers of `x` and of `y`, whose weights
are the exponents and their negatives.  Hence a semi-invariant of weight `(1, -1) ^ k` is a
multiple of `x ^ k` modulo the ideal.

## Main results

* `ShortProofs.QuiverSections.exists_eq_smul_pow`: that statement.
-/

noncomputable section

namespace ShortProofs.QuiverSections

open QuantumGroup ReductiveDatum

/-- The coordinate ring of an arrow between two lines. -/
abbrev ArrowRing := FramedCoordinateRing ℂ (parallelArrows 1) (fun _ => 1)

/-- The coordinate of the reverse arrow. -/
abbrev revCoord : ArrowRing :=
  FramedCoordinateRing.gen ℂ (parallelArrows 1) (fun _ => 1) (.inr 0) 0 0

/-- The derivation of the change of basis of the first line. -/
def euler : Module.End ℂ ArrowRing :=
  ((FramedCoordinateRing.action (parallelArrows 1) (fun _ => 1)).atVertex (0 : Fin 2)).act
    (envelopingAlgebra.ι _ ℂ
      (lieAlgebra.h _ ℂ (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))))

/-- It is a derivation. -/
theorem euler_mul (a b : ArrowRing) : euler (a * b) = euler a * b + a * euler b :=
  GlModuleAlgebra.atVertex_act_ι_mul
    (FramedCoordinateRing.action (parallelArrows 1) (fun _ => 1)) (0 : Fin 2) _ a b

/-- It fixes the arrow and changes the sign of its reverse. -/
theorem euler_coord : euler (coord 0) = coord 0 ∧ euler revCoord = (-1 : ℂ) • revCoord := by
  have h := QuiverFrobenius.isNaturalAction_framedAction (Q := parallelArrows 1) (d := fun _ => 1)
  have h₁ := h.act_h (0 : Fin 2) (.inl 0) (0 : Fin 1) (0 : Fin 1)
    (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
  have h₂ := h.act_h (0 : Fin 2) (.inr 0) (0 : Fin 1) (0 : Fin 1)
    (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
  simp [vertexWeight] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem euler_one : euler 1 = 0 := by simpa using euler_mul 1 1

theorem euler_coord_pow (n : ℕ) : euler (coord 0 ^ n) = (n : ℂ) • coord 0 ^ n := by
  induction n with
  | zero => simp [euler_one]
  | succ n ih =>
    rw [pow_succ, euler_mul, ih, euler_coord.1, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]

theorem euler_revCoord_pow (n : ℕ) : euler (revCoord ^ n) = (-(n : ℂ)) • revCoord ^ n := by
  induction n with
  | zero => simp [euler_one]
  | succ n ih =>
    rw [pow_succ, euler_mul, ih, euler_coord.2, smul_mul_assoc, mul_smul_comm, Nat.cast_succ,
      neg_add, add_smul]

/-- The map of the polynomials in the coordinates into the ring. -/
def ofPoly : MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ →ₐ[ℂ] ArrowRing :=
  IsScalarTower.toAlgHom ℂ (MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ)
    (Localization.Away (framedDeterminant ℂ (parallelArrows 1) fun _ => 1))

/-- Every element is a polynomial over a power of the determinant of the factors. -/
theorem exists_ofPoly (z : ArrowRing) : ∃ p n,
    z * ofPoly (framedDeterminant ℂ (parallelArrows 1) fun _ => 1) ^ n = ofPoly p := by
  obtain ⟨⟨p, s, n, rfl⟩, e⟩ := IsLocalization.surj
    (S := Localization.Away (framedDeterminant ℂ (parallelArrows 1) fun _ => 1))
    (Submonoid.powers (framedDeterminant ℂ (parallelArrows 1) fun _ => 1)) z
  exact ⟨p, n, (congrArg (z * ·) (map_pow ofPoly _ n)).symm.trans e⟩

/-- The moment map at the two ends. -/
theorem momentMap_ends :
    FramedCoordinateRing.momentMap ℂ (parallelArrows 1) (fun _ => 1) (0 : Fin 2) 0 0 =
        Ring.inverse (1 + coord 0 * revCoord) ∧
      FramedCoordinateRing.momentMap ℂ (parallelArrows 1) (fun _ => 1) (1 : Fin 2) 0 0 =
        1 + revCoord * coord 0 := by
  constructor <;>
    simp [FramedCoordinateRing.momentMap, momentProduct, arrowMoment, atVertexMatrix, sourceFactor,
      targetFactor, Matrix.mul_apply]

/-- The factor `1 + x y` is a unit. -/
theorem isUnit_factor : IsUnit (1 + coord (0 : Fin 1) * revCoord) := by
  let a := algebraMap (MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ)
    (Localization.Away (framedDeterminant ℂ (parallelArrows 1) fun _ => 1))
  have hd : framedDeterminant ℂ (parallelArrows 1) (fun _ => 1) =
      (1 + MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩) *
        (1 + MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩ *
          MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩) := by
    simp [framedDeterminant, sourceFactor, targetFactor, Matrix.mul_apply]
  have h := (congrArg IsUnit ((congrArg a hd).trans (map_mul a _ _))).mp
    (IsLocalization.Away.algebraMap_isUnit _)
  have h' := isUnit_of_mul_isUnit_left h
  rw [map_add, map_one, map_mul] at h'
  exact h'

/-- The derivation kills both values of the moment map. -/
theorem euler_momentMap (v : Fin 2) :
    euler (FramedCoordinateRing.momentMap ℂ (parallelArrows 1) (fun _ => 1) v 0 0) = 0 := by
  have hxy : euler (coord 0 * revCoord) = 0 := by
    rw [euler_mul, euler_coord.1, euler_coord.2, Algebra.smul_def, map_neg, map_one]; ring
  obtain rfl | rfl : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  · rw [momentMap_ends.1]
    have h := congrArg euler (Ring.inverse_mul_cancel _ isUnit_factor)
    rw [euler_mul, map_add, euler_one, hxy, add_zero, mul_zero, add_zero] at h
    exact isUnit_factor.mul_left_eq_zero.1 h
  · rw [momentMap_ends.2, map_add, euler_one, zero_add, mul_comm, hxy]

/-- The ideal of a fibre is stable. -/
theorem euler_mem_fibreIdeal (g : Fin 2 → ℂ) {z : ArrowRing}
    (hz : z ∈ FramedCoordinateRing.fibreIdeal ℂ (parallelArrows 1) (fun _ => 1) g) :
    euler z ∈ FramedCoordinateRing.fibreIdeal ℂ (parallelArrows 1) (fun _ => 1) g := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, i, j, rfl⟩ := hw
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    simp [euler_momentMap, euler_one]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul r a ha' ha =>
    rw [smul_eq_mul, euler_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha') (Ideal.mul_mem_left _ _ ha)

section Quotient

variable (g : Fin 2 → ℂ)

/-- The ideal of the fibre over `g`. -/
abbrev arrowFibre : Ideal ArrowRing :=
  FramedCoordinateRing.fibreIdeal ℂ (parallelArrows 1) (fun _ => 1) g

/-- The span of the powers of the arrow and of its reverse modulo the ideal of a fibre. -/
def powerSpan : Submodule ℂ (ArrowRing ⧸ arrowFibre g) :=
  Submodule.span ℂ (Set.range (fun n : ℕ => Ideal.Quotient.mk (arrowFibre g) (coord 0 ^ n)) ∪
    Set.range fun n : ℕ => Ideal.Quotient.mk (arrowFibre g) (revCoord ^ n))

/-- Modulo the ideal the product of the two coordinates is a scalar. -/
theorem mk_revCoord_mul_coord :
    Ideal.Quotient.mk (arrowFibre g) revCoord * Ideal.Quotient.mk (arrowFibre g) (coord 0) =
      algebraMap ℂ _ (g 1 - 1) := by
  rw [← map_mul, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨(1 : Fin 2), (0 : Fin 1), (0 : Fin 1), ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, momentMap_ends.2,
    Algebra.smul_def, mul_one, map_sub, map_one]
  ring

/-- The classes of polynomials in the coordinates lie in the span. -/
theorem mk_poly_mem_powerSpan (p : MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ) :
    Ideal.Quotient.mk (arrowFibre g) (ofPoly p) ∈ powerSpan g := by
  have hx : ∀ a, a ∈ powerSpan g →
      a * Ideal.Quotient.mk (arrowFibre g) (coord 0) ∈ powerSpan g := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Submodule.subset_span (Or.inl ⟨n + 1, by simp only [← map_mul, pow_succ]⟩)
      · cases n with
        | zero => exact Submodule.subset_span (Or.inl ⟨1, by simp⟩)
        | succ n =>
          dsimp only
          rw [pow_succ, map_mul, mul_assoc, mk_revCoord_mul_coord, ← Algebra.commutes,
            ← Algebra.smul_def]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨n, rfl⟩))
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  have hy : ∀ a, a ∈ powerSpan g →
      a * Ideal.Quotient.mk (arrowFibre g) revCoord ∈ powerSpan g := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · cases n with
        | zero => exact Submodule.subset_span (Or.inr ⟨1, by simp⟩)
        | succ n =>
          dsimp only
          rw [pow_succ, map_mul, mul_assoc, mul_comm (Ideal.Quotient.mk (arrowFibre g) (coord 0)),
            mk_revCoord_mul_coord, ← Algebra.commutes, ← Algebra.smul_def]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨n, rfl⟩))
      · exact Submodule.subset_span (Or.inr ⟨n + 1, by simp only [← map_mul, pow_succ]⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Ideal.Quotient.mk_algebraMap,
      Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl ⟨0, by simp⟩))
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p e hp =>
    rw [map_mul, map_mul]
    obtain ⟨t | t, i, j⟩ := e
    · obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      exact hx _ hp
    · obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      exact hy _ hp

/-- The powers span the quotient. -/
theorem powerSpan_eq_top : powerSpan g = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨p, n, e⟩ := exists_ofPoly z
  let x₀ : MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ :=
    MvPolynomial.X ⟨.inl 0, ((0 : Fin 1), (0 : Fin 1))⟩
  let y₀ : MvPolynomial ((parallelArrows 1).Entry fun _ => 1) ℂ :=
    MvPolynomial.X ⟨.inr 0, ((0 : Fin 1), (0 : Fin 1))⟩
  have hdet : framedDeterminant ℂ (parallelArrows 1) (fun _ => 1) =
      (1 + x₀ * y₀) * (1 + y₀ * x₀) := by
    simp [framedDeterminant, sourceFactor, targetFactor, Matrix.mul_apply, x₀, y₀]
  have hd : Ideal.Quotient.mk (arrowFibre g)
      (ofPoly (framedDeterminant ℂ (parallelArrows 1) fun _ => 1)) =
      algebraMap ℂ _ (g 1 * g 1) := by
    have h₁ : (1 : ArrowRing ⧸ arrowFibre g) +
        Ideal.Quotient.mk (arrowFibre g) revCoord * Ideal.Quotient.mk (arrowFibre g) (coord 0) =
        algebraMap ℂ _ (g 1) := by
      rw [mk_revCoord_mul_coord, map_sub, map_one]; ring
    rw [hdet, map_mul (algebraMap ℂ (ArrowRing ⧸ arrowFibre g)), ← h₁]
    simp only [map_mul, map_add, map_one]
    rw [mul_comm (Ideal.Quotient.mk (arrowFibre g) (ofPoly x₀))]
    rfl
  have e' := congrArg (Ideal.Quotient.mk (arrowFibre g)) e
  rw [map_mul, map_pow, hd, ← map_pow] at e'
  by_cases hs : g 1 = 0
  · have h1 : (1 : ArrowRing ⧸ arrowFibre g) = 0 := by
      have hu : IsUnit (ofPoly (framedDeterminant ℂ (parallelArrows 1) fun _ => 1)) :=
        IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (framedDeterminant ℂ (parallelArrows 1) fun _ => 1)) _
      have hu' := hu.map (Ideal.Quotient.mk (arrowFibre g))
      rw [hd, hs, mul_zero, map_zero] at hu'
      exact (isUnit_zero_iff.1 hu').symm
    rw [← mul_one (Ideal.Quotient.mk (arrowFibre g) z), h1, mul_zero]
    exact zero_mem _
  · have hne : (g 1 * g 1) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero hs hs)
    have hz : Ideal.Quotient.mk (arrowFibre g) z =
        ((g 1 * g 1) ^ n)⁻¹ • Ideal.Quotient.mk (arrowFibre g) (ofPoly p) := by
      rw [← e', Algebra.smul_def, mul_left_comm, ← map_mul, inv_mul_cancel₀ hne, map_one,
        mul_one]
    rw [hz]
    exact Submodule.smul_mem _ _ (mk_poly_mem_powerSpan g p)

/-- The derivation on the quotient. -/
def eulerBar : Module.End ℂ (ArrowRing ⧸ arrowFibre g) where
  toFun := Quotient.map' euler fun a b h =>
    Quotient.exact' <| (Ideal.Quotient.eq).2 <| by
      have h' := euler_mem_fibreIdeal g
        ((Ideal.Quotient.eq).1 (Quotient.sound' h :
          Ideal.Quotient.mk (arrowFibre g) a = Ideal.Quotient.mk (arrowFibre g) b))
      rwa [map_sub] at h'
  map_add' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congrArg (Ideal.Quotient.mk (arrowFibre g)) (map_add euler a b)
  map_smul' c a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (Ideal.Quotient.mk (arrowFibre g)) (map_smul euler c a)

theorem eulerBar_mk (z : ArrowRing) :
    eulerBar g (Ideal.Quotient.mk (arrowFibre g) z) = Ideal.Quotient.mk (arrowFibre g) (euler z) :=
  rfl

/-- **A semi-invariant of weight `(1, -1) ^ k` on a fibre of an arrow is a multiple of `x ^ k`.** -/
theorem exists_eq_smul_pow {k : ℕ} {z : ArrowRing}
    (hz : z ∈ (FramedCoordinateRing.action (parallelArrows 1) (fun _ => 1)).semiInvariants
      (arrowFibre g)
      (![1, -1] : Fin 2 → ℤ) k) :
    ∃ c : ℂ, z - c • coord 0 ^ k ∈ (arrowFibre g) := by
  have hk : Ideal.Quotient.mk (arrowFibre g) z ∈ (eulerBar g).eigenspace (k : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, eulerBar_mk, ← sub_eq_zero]
    have h := (hz (0 : Fin 2)).1 (Pi.evalAddMonoidHom (fun _ => ℤ) (0 : Fin 1))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub] at h
    refine Eq.trans ?_ h
    simp [euler, Algebra.smul_def]
  have hP : powerSpan g ≤ Submodule.span ℂ {Ideal.Quotient.mk (arrowFibre g) (coord 0 ^ k)} ⊔
      ⨆ (μ) (_ : μ ≠ (k : ℂ)), (eulerBar g).eigenspace μ := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · by_cases hn : n = k
      · subst hn; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (n : ℂ)
        (Submodule.mem_iSup_of_mem (by exact_mod_cast hn) ?_))
      rw [Module.End.mem_eigenspace_iff, eulerBar_mk, euler_coord_pow]
      rfl
    · by_cases hn : n = 0 ∧ k = 0
      · obtain ⟨rfl, rfl⟩ := hn
        exact Submodule.mem_sup_left (by simp)
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (-(n : ℂ))
        (Submodule.mem_iSup_of_mem (fun h => hn ?_) ?_))
      · have h' : ((n + k : ℕ) : ℂ) = 0 := by push_cast; rw [← h]; ring
        have : n + k = 0 := by exact_mod_cast h'
        omega
      rw [Module.End.mem_eigenspace_iff, eulerBar_mk, euler_revCoord_pow]
      rfl
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (hP (powerSpan_eq_top g ▸ Submodule.mem_top :
      Ideal.Quotient.mk (arrowFibre g) z ∈ powerSpan g))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hbk : b ∈ (eulerBar g).eigenspace (k : ℂ) := by
    have e : b = Ideal.Quotient.mk (arrowFibre g) z -
        c • Ideal.Quotient.mk (arrowFibre g) (coord 0 ^ k) := by
      rw [← hab]; abel
    rw [e]
    refine Submodule.sub_mem _ hk (Submodule.smul_mem _ c ?_)
    rw [Module.End.mem_eigenspace_iff, eulerBar_mk, euler_coord_pow]
    rfl
  have hb0 : b = 0 :=
    Submodule.disjoint_def.1 ((eulerBar g).eigenspaces_iSupIndep (k : ℂ)) b hbk hb
  refine ⟨c, Ideal.Quotient.eq.1 ?_⟩
  rw [← hab, hb0, add_zero]
  rfl

end Quotient

end ShortProofs.QuiverSections

end
