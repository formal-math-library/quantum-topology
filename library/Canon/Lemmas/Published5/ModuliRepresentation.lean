import Canon.Lemmas.Published5.EntireOrbit
import Canon.Lemmas.Published5.SchwartzAction.Functions
import Canon.Published5.ModuliRepresentation

/-!
# Operators of the ∗-representations of the quantum moduli space

The vectors with an entire orbit lie in the Schwartz spaces, and the operators are determined by
their values there. So a monomial on which the generators of a triangulation have a real value acts
by a scalar.

## Main results

* `Published5.ModuliRepresentation.entireVectors_le`: the Schwartz spaces contain the vectors with
  an entire orbit.
* `Published5.ModuliRepresentation.apply_eq_of_mem`: two ∗-representations agree where both are
  defined.
* `Published5.ModuliRepresentation.apply_monomial`: monomials that act by scalars.
-/

noncomputable section

open FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
  Published5.SchwartzAction
open scoped TensorProduct LaurentPolynomial

namespace Published5

/-- An operator of a ∗-representation is determined by that of the conjugate element on a dense
set. -/
theorem IsStarRepresentation.eq_of_forall_mem {A H : Type*} [Ring A] [StarRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {D : Submodule ℂ H}
    {ρ : A →+* Module.End ℂ D} (hρ : IsStarRepresentation D ρ) {X : Set H} (hX : Dense X)
    (hXD : X ⊆ D) {a : A} {f g : Module.End ℂ D}
    (hfg : ∀ x y : D, inner ℂ (f x : H) (y : H) = inner ℂ (x : H) (g y : H))
    (h : ∀ x : D, (x : H) ∈ X → (ρ (star a) x : H) = g x) : ρ a = f :=
  LinearMap.ext fun z => Subtype.ext (hX.eq_of_inner_left (𝕜 := ℂ) fun x hx => by
    rw [hρ.inner_apply a z ⟨x, hXD hx⟩, h _ hx, hfg z ⟨x, hXD hx⟩])

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The value of a multiple of a monomial. -/
theorem laurentValue_smul_e {T : IdealTriangulation G p cusp ι} {H : Type*} [AddCommGroup H]
    [Module ℂ H] (b s : ℝ) (r : ℤ[T;T⁻¹]) (k : {i : ι // T.IsInnerEdge i} → ℤ)
    (F : (ι → ℂ) → H) :
    laurentValue b s (r • e formalParameter T.edgeFormInner k :
      T.InnerChekhovFock ℤ[T;T⁻¹] formalParameter) F =
      phaseHom b r • F fun i => Complex.I * s * (Function.extend Subtype.val k 0 i : ℤ) := by
  unfold laurentValue
  rw [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one]
  rfl

namespace ModuliRepresentation

variable [DecidableEq ι] {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}
  (R : ModuliRepresentation hW)

/-- The Schwartz spaces contain the vectors with an entire orbit. -/
theorem entireVectors_le (T : NondegenerateTriangulation G p cusp ι) :
    (entireVectors (W T) : Set (V T)) ⊆ R.schwartzSpace T := fun x ⟨F, hF⟩ =>
  (R.apply_entire T 1 1 (map_one _) x F hF).choose

/-- Two ∗-representations agree where both are defined. -/
theorem apply_eq_of_mem (R R' : ModuliRepresentation hW) {T : NondegenerateTriangulation G p cusp ι}
    {x : V T} (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T)
    (a : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι) :
    (R.action T a ⟨x, hx⟩ : V T) = R'.action T a ⟨x, hx'⟩ := by
  have key (b) (hb : ∀ (y : V T) (hy : y ∈ entireVectors (W T)),
      (R.action T (star b) ⟨y, R.entireVectors_le T hy⟩ : V T) =
        R'.action T (star b) ⟨y, R'.entireVectors_le T hy⟩) {x : V T}
      (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T) :
      (R.action T b ⟨x, hx⟩ : V T) = R'.action T b ⟨x, hx'⟩ :=
    (hW T).dense_entireVectors.eq_of_inner_left ℂ fun y hy => by
      have h1 := (R.isStarRepresentation T).inner_apply b ⟨x, hx⟩ ⟨y, R.entireVectors_le T hy⟩
      have h2 := (R'.isStarRepresentation T).inner_apply b ⟨x, hx'⟩ ⟨y, R'.entireVectors_le T hy⟩
      rw [h1, h2, hb y hy]
  have hA (A : QuantumFunctions G p cusp ι) :
      (∀ {x : V T} (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T),
        (R.action T (A ⊗ₜ 1) ⟨x, hx⟩ : V T) = R'.action T (A ⊗ₜ 1) ⟨x, hx'⟩) ∧
      ∀ {x : V T} (hx : x ∈ R.schwartzSpace T) (hx' : x ∈ R'.schwartzSpace T),
        (R.action T (1 ⊗ₜ A) ⟨x, hx⟩ : V T) = R'.action T (1 ⊗ₜ A) ⟨x, hx'⟩ := by
    obtain ⟨a, ha⟩ := (star A).exists_toFractionField_eq T
    constructor <;>
    · refine key _ ?_
      rintro y ⟨F, hF⟩
      obtain ⟨_, e1, e2⟩ := R.apply_entire T (star A) a ha y F hF
      obtain ⟨_, e1', e2'⟩ := R'.apply_entire T (star A) a ha y F hF
      simp only [TensorProduct.star_tmul, star_one]
      first | exact e1.trans e1'.symm | exact e2.trans e2'.symm
  induction a with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.coe_add, Submodule.coe_add, ha, hb]
  | tmul A B =>
    have hAB : A ⊗ₜ[ℤ] B = (A ⊗ₜ 1) * (1 ⊗ₜ B) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h1 := (hA B).2 hx hx'
    have h2 : (R.action T (1 ⊗ₜ B) ⟨x, hx⟩ : V T) ∈ R'.schwartzSpace T := h1 ▸ Subtype.prop _
    rw [hAB, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact ((hA A).1 (Subtype.prop _) h2).trans
      (congrArg (fun y => (R'.action T (A ⊗ₜ 1) y : V T)) (Subtype.ext h1))

/-- A function that is a multiple of a monomial on which the generators have a real value acts by a
scalar. -/
theorem apply_monomial (T : NondegenerateTriangulation G p cusp ι) {A : QuantumFunctions G p cusp ι}
    {r : ℤ[T;T⁻¹]} {k : {i : ι // T.1.IsInnerEdge i} → ℤ} {θ : ℝ}
    (hA : toFractionField formalParameter T.1.edgeFormInner
      (r • e formalParameter T.1.edgeFormInner k) = A.1.1 T.1)
    (hk : ∀ t : ℝ, W T (t • fun i => ((Function.extend Subtype.val k 0 i : ℤ) : ℝ)) =
      Complex.exp ((t * θ : ℝ) * Complex.I) • 1) :
    R.action T (A ⊗ₜ 1) = (phaseHom ħ r * Complex.exp (-θ)) • 1 ∧
      R.action T (1 ⊗ₜ A) = (phaseHom (ħ⁻¹ : ℝ) r * Complex.exp (-((ħ⁻¹ : ℝ) * θ))) • 1 := by
  have hF {x : V T} {F : (ι → ℂ) → V T} (hF : IsEntireOrbit (W T) x F) (s : ℝ) :
      F (fun i => Complex.I * s * (Function.extend Subtype.val k 0 i : ℤ)) =
        Complex.exp (-(s * θ)) • x := by
    refine (apply_smul_of_isEntireOrbit hF hk (Complex.I * s)).trans ?_
    congr 2
    linear_combination (s * θ : ℂ) * Complex.I_mul_I
  have hstar : toFractionField formalParameter T.1.edgeFormInner
      (LaurentPolynomial.invert r • e formalParameter T.1.edgeFormInner k) = (star A).1.1 T.1 := by
    rw [← QuantumFunctions.toFractionField_chart, QuantumFunctions.chart_star,
      QuantumFunctions.chart_eq hA]
    simp only [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.mapRange_single, Module.Basis.repr_symm_single]
  have hinner (c : ℂ) (x y : R.schwartzSpace T) :
      inner ℂ ((c • (1 : Module.End ℂ (R.schwartzSpace T))) x : V T) (y : V T) =
      inner ℂ (x : V T) (((starRingEnd ℂ) c • (1 : Module.End ℂ (R.schwartzSpace T))) y : V T) := by
    simp [inner_smul_left, inner_smul_right]
  have hexp (s : ℝ) : (starRingEnd ℂ) (Complex.exp (-(s * θ))) = Complex.exp (-(s * θ)) := by
    rw [← Complex.exp_conj]
    simp
  constructor
  · refine (R.isStarRepresentation T).eq_of_forall_mem (hW T).dense_entireVectors
      (R.entireVectors_le T) (hinner _) ?_
    rintro x ⟨F, hx⟩
    obtain ⟨_, h1, -⟩ := R.apply_entire T (star A) _ hstar x F hx
    rw [laurentValue_smul_e, hF hx, phaseHom_invert, smul_smul] at h1
    rw [TensorProduct.star_tmul, star_one, map_mul]
    have h2 := hexp 1
    rw [Complex.ofReal_one, one_mul] at h1 h2
    rw [h2]
    exact h1
  · refine (R.isStarRepresentation T).eq_of_forall_mem (hW T).dense_entireVectors
      (R.entireVectors_le T) (hinner _) ?_
    rintro x ⟨F, hx⟩
    obtain ⟨_, -, h1⟩ := R.apply_entire T (star A) _ hstar x F hx
    rw [laurentValue_smul_e, hF hx, phaseHom_invert, smul_smul] at h1
    rw [TensorProduct.star_tmul, star_one, map_mul]
    rw [hexp ħ⁻¹]
    exact h1

end ModuliRepresentation

end Published5

end
