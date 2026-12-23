/-
The space over the field of fractions is a rational form of the complex space.
-/
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The space over `K` is a form of `V_p`

Let `p` be an odd prime and `A` a primitive `2p`-th root of unity.  All values of `θ_p` lie in the
field `K` of fractions of `O_p`.  So a `K`-linear map of the coefficients commutes with the pairing
with every test manifold and keeps the combinations with turnbacks, and vectors of the space over
`K` that are independent over `K` are independent over `ℂ`: the complex space is that over `K`
with the scalars extended.

## Main results

* `WRT.IsExtendedValue.mem_coefficientField`: the values lie in `K`.
* `WRT.PointStateSpace.linearIndependent_of_rationalForm`.
* `WRT.PointStateSpace.exists_basis_rationalForm`: a basis of `V_p` which spans the form over `K`.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ}

/-- At an odd prime `p` and a primitive `2p`-th root of unity the values of `θ_p` lie in `K`. -/
theorem IsExtendedValue.mem_coefficientField [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E E' : ExtendedSurface} {M : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A M L z) : z ∈ coefficientField p A := by
  have hAO := coe_mem_integralRing hp2 hA
  have hI : p % 4 = 1 → Complex.I ∈ integralRing p A := I_mem_integralRing
  have hO : ∀ x ∈ integralRing p A, x ∈ coefficientField p A := fun x hx =>
    Subfield.subset_closure hx
  obtain ⟨κ, hκ⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA hAO hI
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA hAO hI
  have hη : eta p A ∈ coefficientField p A := by
    have hne : ((1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2)) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2
      ((hA.pow (by have := hp.out.pos; omega) rfl).ne_one hp.out.one_lt).symm)
    rw [eq_div_iff hne |>.2 hu.symm]
    exact div_mem (hO _ (u : integralRing p A).2)
      (pow_mem (sub_mem (one_mem _) (pow_mem (hO _ hAO) 2)) _)
  obtain ⟨-, -, n, U, v, -, -, -, hval, rfl⟩ := hz
  refine mul_mem (zpow_mem (hκ ▸ hO _ (κ : integralRing p A).2) _) (prod_mem fun i _ => ?_)
  obtain ⟨oU, Λ, -, -, D, o, f, c, -, hv⟩ := hval i
  obtain ⟨x, hx, hxv⟩ := KirbyColour.exists_pairDiagramValue_eq_eta_mul hA hp2 hAO hI o f c
  rw [hv, hxv]
  exact mul_mem hη (hO _ hx)

namespace PointStateSpace

variable [hp : Fact p.Prime] {S : ExtendedSurface} {P : BandedPoints S}

/-- A `K`-linear map of the coefficients acts on the space, vector by vector. -/
theorem exists_coefficientwise (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (f : ℂ →ₗ[coefficientField p A] ℂ) :
    ∃ g : PointStateSpace p A P →+ PointStateSpace p A P,
      ∀ (c : ℂ) (F : PointFilling P), g (c • mk p A F) = f c • mk p A F := by
  set N := pointKernel p A P ⊔ turnbackSpan P
  let m : (PointFilling P →₀ ℂ) →+ (PointFilling P →₀ ℂ) :=
    Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
  have hker : ∀ a ∈ pointKernel p A P, m a ∈ pointKernel p A P := by
    intro a ha
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
    intro E' W K z
    have hzK : ∀ F, z.1 F ∈ coefficientField p A := fun F => by
      rcases z.2 F with ⟨X, LX, j₁, j₂, -, -, hv⟩ | ⟨-, h0⟩
      · exact hv.mem_coefficientField hp2 hA
      · rw [h0]; exact zero_mem _
    have key : ∀ b : PointFilling P →₀ ℂ, Finsupp.linearCombination ℂ z.1 (m b) =
        f (Finsupp.linearCombination ℂ z.1 b) := fun b => by
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b c hb hc => simp only [map_add, hb, hc]
      | single F c =>
        rw [show m (Finsupp.single F c) = Finsupp.single F (f c) from
            Finsupp.mapRange_single (hf := f.map_zero),
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul,
          smul_eq_mul]
        have := f.map_smul (⟨z.1 F, hzK F⟩ : coefficientField p A) c
        rw [show ((⟨z.1 F, hzK F⟩ : coefficientField p A) • c : ℂ) = z.1 F * c from rfl,
          show ((⟨z.1 F, hzK F⟩ : coefficientField p A) • f c : ℂ) = z.1 F * f c from rfl] at this
        rw [mul_comm c, this, mul_comm]
    rw [key, ha E' W K z, map_zero]
  have hturn : ∀ a ∈ turnbackSpan P, m a ∈ turnbackSpan P := fun a ha => by
    rw [turnbackSpan, Finsupp.mem_supported] at ha ⊢
    exact (Finset.coe_subset.2 (Finsupp.support_mapRange (hf := f.map_zero))).trans ha
  have hle : N.toAddSubgroup ≤ N.toAddSubgroup.comap m := fun a ha => by
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    show m (b + c) ∈ N
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hker b hb)) (Submodule.mem_sup_right (hturn c hc))
  refine ⟨QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup m hle, fun c F => ?_⟩
  have h1 : ∀ d : ℂ, d • mk p A F = (Submodule.Quotient.mk (Finsupp.single F d) :
      (PointFilling P →₀ ℂ) ⧸ N) := fun d => by
    rw [show Finsupp.single F d = d • Finsupp.single F (1 : ℂ) by simp,
      Submodule.Quotient.mk_smul]
    rfl
  rw [h1, h1]
  show QuotientAddGroup.map _ _ m hle (QuotientAddGroup.mk (Finsupp.single F c)) = _
  rw [QuotientAddGroup.map_mk]
  exact congrArg Submodule.Quotient.mk (Finsupp.mapRange_single (hf := f.map_zero))

/-- Vectors of the space over `K` which are linearly independent over `K` are linearly
independent over `ℂ`. -/
theorem linearIndependent_of_rationalForm (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {ι : Type*} {v : ι → PointStateSpace p A P} (hv : ∀ i, v i ∈ rationalForm p A P)
    (h : LinearIndependent (coefficientField p A) v) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (coefficientField p A) hne
  let f : ℂ →ₗ[coefficientField p A] ℂ :=
    (Algebra.linearMap (coefficientField p A) ℂ).comp φ
  obtain ⟨g, hg⟩ := exists_coefficientwise (P := P) hp2 hA f
  have hgv : ∀ x ∈ rationalForm p A P, ∀ a : ℂ, g (a • x) = f a • x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨F, rfl⟩ := hx; exact fun a => hg a F
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [smul_add, map_add, hx, hy, smul_add]
    | smul r x _ hx =>
      intro a
      rw [show r • x = (r : ℂ) • x from rfl, smul_smul, smul_smul, hx, mul_comm a,
        show (r : ℂ) * a = r • a from rfl, f.map_smul, mul_comm (f a)]
      rfl
  have h0 : ∑ j ∈ s, φ (c j) • v j = 0 := by
    have h' := congrArg g hc
    rw [map_sum, map_zero, Finset.sum_congr rfl fun j _ => hgv _ (hv j) (c j)] at h'
    exact h'
  exact hφ (h s (fun j => φ (c j)) h0 i hi)

/-- Some basis of `V_p` spans the space over `K` over `K`: the complex space is that space with
its scalars extended. -/
theorem exists_basis_rationalForm (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (ι : Type 1) (b : Module.Basis ι ℂ (PointStateSpace p A P)),
      Submodule.span (coefficientField p A) (range b) = rationalForm p A P := by
  let b₀ := Module.Basis.ofVectorSpace (coefficientField p A) (rationalForm p A P)
  let v : _ → PointStateSpace p A P := fun i => (b₀ i : PointStateSpace p A P)
  have hv : LinearIndependent ℂ v := linearIndependent_of_rationalForm hp2 hA
    (fun i => (b₀ i).2)
    (b₀.linearIndependent.map' (rationalForm p A P).subtype (Submodule.ker_subtype _))
  have hspan : Submodule.span (coefficientField p A) (range v) = rationalForm p A P := by
    rw [show range v = (rationalForm p A P).subtype '' range b₀ from range_comp _ _,
      ← Submodule.map_span, b₀.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨_, Module.Basis.mk hv ?_, by rw [Module.Basis.coe_mk]; exact hspan⟩
  rw [← span_range_mk (p := p) (A := A) (P := P), Submodule.span_le]
  rintro _ ⟨F, rfl⟩
  have hF : mk p A F ∈ Submodule.span (coefficientField p A) (range v) :=
    hspan.symm ▸ Submodule.subset_span ⟨F, rfl⟩
  exact Submodule.span_le_restrictScalars (coefficientField p A) ℂ (range v) hF

end PointStateSpace

end WRT

end
