import Canon.Skein.SolidTorus.Smooth
import Canon.Skein.Torus.Basic
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.SolidTorusOrientation
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Two functionals for skeins of the solid torus

Lemmas about the topological skein module `Kauffman.skeinModule M o R A` of an oriented
3-manifold, and about that of the solid torus `S¹ × ℝ²` (which has the orientation
`SolidTorus.orientation`).

* `mk_cable_zero`, `mk_cable_one`: no parallel copy of a link is the empty link and one parallel
  copy is the link, up to isotopy.
* `exists_augmentation`: when `A + A⁻¹ = 1` there is a linear functional on the skein module with
  value `1` on every framed link.
* `exists_emptyCoeff`: when `A² + A⁻² = 0` there is a linear functional with value `1` on the
  empty link and `0` on every link with a component.
* `augmentation_apply`, `emptyCoeff_apply`: on a polynomial in the core of the solid torus the two
  functionals are the value at `1` and the constant coefficient.
* `sixthRoot`, `eighthRoot`: the units `e^{iπ/3}` and `e^{iπ/4}` of `ℂ`, at which `A + A⁻¹ = 1`
  and `A² + A⁻² = 0`.
-/

noncomputable section

open Set LaurentPolynomial Kauffman
open scoped Polynomial Manifold ContDiff

namespace SolidTorusFunctionals

section EmptyRibbon

variable {M : Type*} [TopologicalSpace M]

/-- Links joined by a chain of isotopies have empty ribbons together: an isotopy carries the ribbon
onto the ribbon by a map, so it keeps the ribbon empty or nonempty. -/
theorem ribbon_eq_empty_iff_of_eqvGen {L L' : FramedLink M}
    (h : Relation.EqvGen FramedLink.Isotopic L L') : L.ribbon = ∅ ↔ L'.ribbon = ∅ := by
  induction h with
  | rel L L' h =>
    obtain ⟨φ, -, hφ⟩ := h
    rw [← hφ, image_eq_empty]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A link with a nonempty ribbon is not in the isotopy class of the empty link. -/
theorem mk_ne_mk_empty {L : FramedLink M} (hL : L.ribbon.Nonempty) :
    (Quot.mk _ L : FramedLinkClass M) ≠ Quot.mk _ (FramedLink.empty M) := by
  intro h
  have he : (FramedLink.empty M).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim
  exact hL.ne_empty ((ribbon_eq_empty_iff_of_eqvGen (Quot.eqvGen_exact h)).2 he)

/-- If a chart `β` pulls the ribbon of `L` back to `S` and `p ∈ S`, the ribbon of `L` is
nonempty. -/
theorem ribbon_nonempty_of_preimage {β : C(SkeinCube, M)} {L : FramedLink M}
    {S : Set SkeinCube} (h : β ⁻¹' L.ribbon = S) {p : SkeinCube} (hp : p ∈ S) :
    L.ribbon.Nonempty :=
  ⟨β p, show p ∈ β ⁻¹' L.ribbon by rw [h]; exact hp⟩

end EmptyRibbon

/-- The point `(x, y, z)` of the cube `[-1,1]³`, for coordinates in `[-1,1]`. -/
def cubePoint (x y z : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : SkeinCube :=
  ⟨(x, y, z), ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩⟩

/-- The crossing picture is nonempty: it holds the top of the overstrand, `(0, 0, ½)`. -/
theorem cubePoint_mem_crossingRibbon :
    cubePoint 0 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) ∈ Kauffman.crossingRibbon :=
  Or.inl ⟨by norm_num [cubePoint], by norm_num [cubePoint]⟩

/-- The A-smoothing picture is nonempty: it holds `(½, ½, 0)`. -/
theorem cubePoint_mem_aSmoothingRibbon :
    cubePoint (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) ∈
      Kauffman.aSmoothingRibbon := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num [cubePoint, abs_of_pos]

/-- The B-smoothing picture is nonempty: it holds `(0, ½, 0)`. -/
theorem cubePoint_mem_bSmoothingRibbon :
    cubePoint 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) ∈
      Kauffman.bSmoothingRibbon :=
  ⟨rfl, Or.inl (by norm_num [cubePoint])⟩

/-- The unknot picture is nonempty: it holds `(½, 0, 0)`. -/
theorem cubePoint_mem_unknotRibbon :
    cubePoint (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num) ∈ Kauffman.unknotRibbon :=
  ⟨rfl, by norm_num [cubePoint], by norm_num [cubePoint]⟩

section Links

variable {M : Type*} [TopologicalSpace M]

/-- Links with the same ribbon are isotopic, through the identity. -/
theorem isotopic_of_ribbon_eq {L L' : FramedLink M} (h : L.ribbon = L'.ribbon) :
    L.Isotopic L' :=
  ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, by
    rw [ContinuousMap.coe_id, image_id, h]⟩

/-- Taking no parallel copy of any component of a link gives the empty link, up to isotopy. -/
theorem mk_cable_zero (L : FramedLink M) :
    (Quot.mk _ (L.cable fun _ => 0) : FramedLinkClass M) = Quot.mk _ (FramedLink.empty M) := by
  have h₁ : (L.cable fun _ => 0).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.2.elim0
  have h₂ : (FramedLink.empty M).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim
  exact Quot.sound (isotopic_of_ribbon_eq (h₁.trans h₂.symm))

/-- One parallel copy of every component of a link is the link itself, up to isotopy. -/
theorem mk_cable_one (L : FramedLink M) :
    (Quot.mk _ (L.cable fun _ => 1) : FramedLinkClass M) = Quot.mk _ L := by
  refine Quot.sound (isotopic_of_ribbon_eq ?_)
  have hcopy (x : Circle × unitInterval × unitInterval) :
      FramedLink.parallelCopy 1 0 x = x := by
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    simp [FramedLink.parallelCopy]
    norm_num
  ext x
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨k, θ, s, congrArg (L.toFun k) (hcopy _).symm⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨⟨k, 0⟩, θ, s, congrArg (L.toFun k) (hcopy _)⟩

/-- A link with a component has a point on its ribbon. -/
theorem ribbon_nonempty (L : FramedLink M) [Nonempty L.ι] : L.ribbon.Nonempty :=
  ⟨_, Classical.arbitrary L.ι, 1, 0, rfl⟩

end Links

section Functionals

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- When `A + A⁻¹ = 1`, so that `A` is a primitive sixth root of unity, giving every framed link
the value `1` respects both Kauffman relations, as `1 = A + A⁻¹` and `1 + (A² + A⁻²) = 0`: there
is a linear functional on `K_A(M)` which is `1` on the class of every framed link. -/
theorem exists_augmentation (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : skeinModule M o R A →ₗ[R] R, ∀ L : FramedLink M,
      ε (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) = 1 := by
  let f : (FramedLinkClass M →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun _ => (1 : R)
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hle : Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
      skeinRelations M o) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx with ⟨β, -, L, L₀, L₁, -, -, -, -, -, -, rfl⟩ | ⟨β, -, L, L', -, -, rfl⟩
    · simp only [f, Finsupp.mapRange_sub', Finsupp.mapRange_single, map_sub,
        Finsupp.linearCombination_single, map_one, eval₂_T, zpow_one, zpow_neg_one, smul_eq_mul,
        mul_one]
      linear_combination -hA
    · simp only [f, Finsupp.mapRange_add', Finsupp.mapRange_single, map_add,
        Finsupp.linearCombination_single, map_one, eval₂_T, smul_eq_mul, mul_one]
      have h2 : ((A ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 2 := by
        rw [zpow_ofNat, Units.val_pow_eq_pow_val]
      have h2' : ((A ^ (-2 : ℤ) : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
        rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
      rw [h2, h2']
      linear_combination ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hab
  exact ⟨Submodule.liftQ _ f hle, fun L => by
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, smul_eq_mul, mul_one]⟩

/-- When `A² + A⁻² = 0`, so that `A` is a primitive eighth root of unity and a trivial loop is
worth `0`, the coefficient of the empty link respects both Kauffman relations: there is a linear
functional on `K_A(M)` which is `1` on the empty link and `0` on every link with a component. -/
theorem exists_emptyCoeff
    (hA : ((A ^ (2 : ℤ) : Rˣ) : R) + ((A ^ (-2 : ℤ) : Rˣ) : R) = 0) :
    ∃ f : skeinModule M o R A →ₗ[R] R,
      f (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty M)) 1)) = 1 ∧
      ∀ L : FramedLink M, L.ribbon.Nonempty →
        f (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) = 0 := by
  let g : (FramedLinkClass M →₀ R) →ₗ[R] R :=
    Finsupp.lapply (Quot.mk _ (FramedLink.empty M) : FramedLinkClass M)
  have hle : Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
      skeinRelations M o) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.mapRange_apply]
    rcases hx with ⟨β, -, L, L₀, L₁, -, -, h, h₀, h₁, -, rfl⟩ | ⟨β, -, L, L', -, h', rfl⟩
    · have n := mk_ne_mk_empty
        (ribbon_nonempty_of_preimage h cubePoint_mem_crossingRibbon)
      have n₀ := mk_ne_mk_empty
        (ribbon_nonempty_of_preimage h₀ cubePoint_mem_aSmoothingRibbon)
      have n₁ := mk_ne_mk_empty
        (ribbon_nonempty_of_preimage h₁ cubePoint_mem_bSmoothingRibbon)
      rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_of_ne' n,
        Finsupp.single_eq_of_ne' n₀, Finsupp.single_eq_of_ne' n₁, sub_zero, sub_zero, map_zero]
    · have n' : (Quot.mk _ L' : FramedLinkClass M) ≠ Quot.mk _ (FramedLink.empty M) :=
        mk_ne_mk_empty
          ⟨β (cubePoint (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)), by
            rw [h']; exact Or.inr ⟨_, cubePoint_mem_unknotRibbon, rfl⟩⟩
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' n', zero_add]
      rcases eq_or_ne (Quot.mk _ L : FramedLinkClass M) (Quot.mk _ (FramedLink.empty M))
        with hL | hL
      · rw [hL, Finsupp.single_eq_same, map_add, eval₂_T, eval₂_T, hA]
      · rw [Finsupp.single_eq_of_ne' hL, map_zero]
  refine ⟨Submodule.liftQ _ g hle, ?_, fun L hL => ?_⟩
  · rw [Submodule.liftQ_apply, Finsupp.lapply_apply, Finsupp.single_eq_same]
  · rw [Submodule.liftQ_apply, Finsupp.lapply_apply,
      Finsupp.single_eq_of_ne' (mk_ne_mk_empty hL)]

end Functionals

section Polynomials

variable (o : ManifoldOrientation SolidTorus.model SolidTorus) (R : Type*) [CommRing R] (A : Rˣ)

/-- `n` parallel copies of the core of the solid torus have a point on their ribbon when
`n ≠ 0`. -/
theorem ribbon_cable_core_nonempty (n : ℕ) :
    (SolidTorus.core.cable fun _ => n + 1).ribbon.Nonempty :=
  haveI : Nonempty (SolidTorus.core.cable fun _ => n + 1).ι := ⟨⟨(), 0⟩⟩
  ribbon_nonempty _

variable {o R A}

/-- A functional with value `1` on every framed link sends a polynomial in the core of the solid
torus to its value at `1`.  The polynomial is read through any linear map `P` sending `Xⁿ` to `n`
parallel copies of the core. -/
theorem augmentation_apply {P : R[X] →ₗ[R] skeinModule SolidTorus o R A}
    (hP : ∀ n : ℕ, P (Polynomial.monomial n 1) =
      Submodule.Quotient.mk (.single (Quot.mk _ (SolidTorus.core.cable fun _ => n)) 1))
    {ε : skeinModule SolidTorus o R A →ₗ[R] R}
    (hε : ∀ L : FramedLink SolidTorus,
      ε (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) = 1) (p : R[X]) :
    ε (P p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n r =>
    rw [← mul_one r, ← smul_eq_mul, ← Polynomial.smul_monomial, map_smul, map_smul, hP, hε,
      Polynomial.eval_smul, Polynomial.eval_monomial, one_pow, mul_one]

/-- A functional with value `1` on the empty link and `0` on every link with a component sends a
polynomial in the core of the solid torus to its constant coefficient. -/
theorem emptyCoeff_apply {P : R[X] →ₗ[R] skeinModule SolidTorus o R A}
    (hP : ∀ n : ℕ, P (Polynomial.monomial n 1) =
      Submodule.Quotient.mk (.single (Quot.mk _ (SolidTorus.core.cable fun _ => n)) 1))
    {f : skeinModule SolidTorus o R A →ₗ[R] R}
    (h₀ : f (Submodule.Quotient.mk
      (Finsupp.single (Quot.mk _ (FramedLink.empty SolidTorus)) 1)) = 1)
    (h₁ : ∀ L : FramedLink SolidTorus, L.ribbon.Nonempty →
      f (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) = 0) (p : R[X]) :
    f (P p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
  | monomial n r =>
    rw [← mul_one r, ← smul_eq_mul, ← Polynomial.smul_monomial, map_smul, map_smul, hP,
      Polynomial.coeff_smul, Polynomial.coeff_monomial]
    rcases n with _ | n
    · rw [mk_cable_zero, h₀, if_pos rfl]
    · rw [h₁ _ (ribbon_cable_core_nonempty n), if_neg (Nat.succ_ne_zero n)]

end Polynomials

section SixthRoot

/-- The primitive sixth root of unity `e^{iπ/3} = (1 + i√3)/2`, as a unit of `ℂ`, with inverse
`(1 - i√3)/2`. -/
def sixthRoot : ℂˣ where
  val := ⟨1 / 2, √3 / 2⟩
  inv := ⟨1 / 2, -(√3 / 2)⟩
  val_inv := by
    have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.one_im]
      ring
  inv_val := by
    have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.one_im]
      ring

/-- `A + A⁻¹ = 1` at `A = e^{iπ/3}`. -/
theorem sixthRoot_add_inv : (sixthRoot : ℂ) + ((sixthRoot⁻¹ : ℂˣ) : ℂ) = 1 := by
  apply Complex.ext
  · show (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  · show (√3 / 2 : ℝ) + -(√3 / 2) = 0
    ring

end SixthRoot

section EighthRoot

/-- The primitive eighth root of unity `e^{iπ/4}`, as a unit of `ℂ`. -/
def eighthRoot : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi / 4 * Complex.I)) (Complex.exp_ne_zero _)

/-- `A² + A⁻² = 0` at `A = e^{iπ/4}`: the sum is `e^{iπ/2} + e^{-iπ/2} = 2 cos (π/2) = 0`. -/
theorem eighthRoot_loop_eq_zero :
    ((eighthRoot ^ (2 : ℤ) : ℂˣ) : ℂ) + ((eighthRoot ^ (-2 : ℤ) : ℂˣ) : ℂ) = 0 := by
  have hc := Complex.cos_pi_div_two
  rw [Complex.cos, div_eq_zero_iff, or_iff_left two_ne_zero] at hc
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, eighthRoot, Units.val_mk0,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← hc]
  congr 2 <;> push_cast <;> ring

end EighthRoot

end SolidTorusFunctionals

end
