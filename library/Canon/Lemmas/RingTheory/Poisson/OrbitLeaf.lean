/-
A symplectic leaf is an orbit of complete Hamiltonian flows.
-/
import Canon.Lemmas.Analysis.FlowOrbit
import Canon.RingTheory.Poisson.SymplecticLeaf
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Topology.Connected.Basic

/-!
# Symplectic leaves as orbits of complete Hamiltonian flows

Let `P` be a Poisson bracket on a `ℂ`-algebra `A` with finitely many generators, and let `S` be a
set of elements, stable under scalars, whose Hamiltonian flows exist for all times.  If at every point the
Hamiltonian vectors of the elements obtained from `S` by brackets and linear combinations are all
Hamiltonian vectors, then the symplectic leaf of a point is its orbit under the flows of `S`
(`PoissonAlgebra.symplecticLeaf_eq_flowOrbit`).  No preservation of the bracket and no
differentiability of the flows in the point is assumed.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace PoissonAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- `γ` is a Hamiltonian curve of `h` for all times. -/
def IsFlowCurve (P : PoissonAlgebra ℂ A) (h : A) (γ : ℝ → A →ₐ[ℂ] ℂ) : Prop :=
  ∀ (g : A) (s : ℝ), HasDerivAt (fun r => γ r g) (γ s (P.bracket h g)) s

/-- One step along a Hamiltonian curve of an element of `S`. -/
def FlowStep (P : PoissonAlgebra ℂ A) (S : Set A) (x y : A →ₐ[ℂ] ℂ) : Prop :=
  ∃ h ∈ S, ∃ γ : ℝ → A →ₐ[ℂ] ℂ, IsFlowCurve P h γ ∧ γ 0 = x ∧ ∃ t, γ t = y

/-- The orbit of a point under the Hamiltonian flows of the elements of `S`. -/
def flowOrbit (P : PoissonAlgebra ℂ A) (S : Set A) (χ : A →ₐ[ℂ] ℂ) : Set (A →ₐ[ℂ] ℂ) :=
  {χ' | Relation.EqvGen (FlowStep P S) χ χ'}

/-- The orbit lies in the symplectic leaf. -/
theorem flowOrbit_subset_symplecticLeaf (P : PoissonAlgebra ℂ A) (S : Set A) (χ : A →ₐ[ℂ] ℂ) :
    flowOrbit P S χ ⊆ P.symplecticLeaf χ := by
  intro χ' h
  refine h.mono ?_
  rintro x y ⟨g, -, γ, hγ, h0, t, ht⟩
  exact ⟨g, γ, t, h0, ht, fun f s _ => (hγ f s).hasDerivWithinAt⟩

/-- A polynomial function is smooth in the real sense. -/
theorem contDiff_eval_real {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun x : ι → ℂ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

variable {ι : Type*} [Fintype ι] (a : ι → A)

omit [Fintype ι] in
/-- The value at a point of a polynomial in the generators. -/
theorem eval_apply_eq (χ : A →ₐ[ℂ] ℂ) (p : MvPolynomial ι ℂ) :
    MvPolynomial.eval (fun i => χ (a i)) p = χ (MvPolynomial.aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The derivative at a point of a polynomial in the generators along the vector of a derivation
at the point is the value of the derivation. -/
theorem fderiv_eval_apply (χ : A →ₐ[ℂ] ℂ) (D : A →ₗ[ℂ] ℂ)
    (hD : ∀ f g, D (f * g) = D f * χ g + χ f * D g) (p : MvPolynomial ι ℂ) :
    fderiv ℝ (fun x : ι → ℂ => MvPolynomial.eval x p) (fun i => χ (a i)) (fun i => D (a i)) =
      D (MvPolynomial.aeval a p) := by
  have hone : D 1 = 0 := by simpa using hD 1 1
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [Algebra.algebraMap_eq_smul_one, hone]
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add ((contDiff_eval_real p).differentiable (by simp)).differentiableAt
      ((contDiff_eval_real q).differentiable (by simp)).differentiableAt]
    simp [hp, hq]
  | mul_X p i hp =>
    have h1 := ((contDiff_eval_real p).differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := fun i => χ (a i))
    have h2 := h1.mul ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt
      (x := fun i => χ (a i)))
    have e : (fun x : ι → ℂ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := by funext x; simp
    have h3 : HasFDerivAt (fun x : ι → ℂ => MvPolynomial.eval x p * x i) _
        (fun i => χ (a i)) := h2
    rw [e, h3.fderiv]
    simp [hp, hD, eval_apply_eq]
    ring

variable {a}

omit [Fintype ι] in
/-- Two points with the same values on generators are equal. -/
theorem eq_of_forall_apply_eq (ha : Algebra.adjoin ℂ (range a) = ⊤) {χ ψ : A →ₐ[ℂ] ℂ}
    (h : ∀ i, χ (a i) = ψ (a i)) : χ = ψ :=
  AlgHom.ext_of_adjoin_eq_top ha (by rintro _ ⟨i, rfl⟩; exact h i)

/-- The value at a point of the bracket with a fixed element is a derivation at the point. -/
theorem apply_bracket_mul (P : PoissonAlgebra ℂ A) (χ : A →ₐ[ℂ] ℂ) (h f g : A) :
    χ (P.bracket h (f * g)) = χ (P.bracket h f) * χ g + χ f * χ (P.bracket h g) := by
  rw [P.leibniz, map_add, map_mul, map_mul]

variable (P : PoissonAlgebra ℂ A) (a)

/-- The Hamiltonian field of `h` in the coordinates `a`, from a linear choice `σ` of polynomials
in the coordinates. -/
def coordinateField (σ : A →ₗ[ℂ] MvPolynomial ι ℂ) (h : A) (x : ι → ℂ) : ι → ℂ :=
  fun i => MvPolynomial.eval x (σ (P.bracket h (a i)))

/-- The Hamiltonian field is smooth. -/
theorem contDiff_coordinateField (σ : A →ₗ[ℂ] MvPolynomial ι ℂ) (h : A) :
    ContDiff ℝ ∞ (coordinateField a P σ h) :=
  contDiff_pi.2 fun _ => contDiff_eval_real _

variable {σ : A →ₗ[ℂ] MvPolynomial ι ℂ} (hσ : ∀ g, MvPolynomial.aeval a (σ g) = g)
include hσ

omit [Fintype ι] in
/-- The Hamiltonian field at a point. -/
theorem coordinateField_apply (h : A) (χ : A →ₐ[ℂ] ℂ) :
    coordinateField a P σ h (fun i => χ (a i)) = fun i => χ (P.bracket h (a i)) := by
  funext i
  rw [coordinateField, eval_apply_eq, hσ]

/-- The Lie bracket of Hamiltonian fields at a point is the field of the bracket. -/
theorem lieBracket_coordinateField (f g : A) (χ : A →ₐ[ℂ] ℂ) :
    VectorField.lieBracket ℝ (coordinateField a P σ f) (coordinateField a P σ g)
        (fun i => χ (a i)) =
      coordinateField a P σ (P.bracket f g) (fun i => χ (a i)) := by
  have key : ∀ u w : A, ∀ i, fderiv ℝ (coordinateField a P σ w) (fun i => χ (a i))
      (coordinateField a P σ u (fun i => χ (a i))) i = χ (P.bracket u (P.bracket w (a i))) := by
    intro u w i
    rw [coordinateField_apply a P hσ u χ]
    have e : fderiv ℝ (coordinateField a P σ w) (fun i => χ (a i)) =
        ContinuousLinearMap.pi fun i => fderiv ℝ
          (fun x : ι → ℂ => MvPolynomial.eval x (σ (P.bracket w (a i)))) (fun i => χ (a i)) :=
      fderiv_pi fun i => ((contDiff_eval_real _).differentiable (by simp)).differentiableAt
    rw [e, ContinuousLinearMap.pi_apply]
    have h := fderiv_eval_apply a χ (χ.toLinearMap ∘ₗ P.bracket u)
      (apply_bracket_mul P χ u) (σ (P.bracket w (a i)))
    rwa [hσ] at h
  funext i
  rw [VectorField.lieBracket, Pi.sub_apply, key f g i, key g f i,
    congrFun (coordinateField_apply a P hσ _ χ) i, ← map_sub, P.jacobi f g (a i),
    add_sub_cancel_right]

omit [Fintype ι] hσ in
/-- A Hamiltonian curve is a solution of the coordinate field. -/
theorem hasDerivWithinAt_coordinates {h : A} {γ : ℝ → A →ₐ[ℂ] ℂ} {s : ℝ} {J : Set ℝ}
    (hσ : ∀ g, MvPolynomial.aeval a (σ g) = g)
    (hγ : ∀ g, HasDerivWithinAt (fun r => γ r g) (γ s (P.bracket h g)) J s) :
    HasDerivWithinAt (fun r i => γ r (a i)) (coordinateField a P σ h fun i => γ s (a i)) J s := by
  rw [coordinateField_apply a P hσ]
  exact hasDerivWithinAt_pi.2 fun i => hγ (a i)

omit hσ

variable {a} (ha : Algebra.adjoin ℂ (range a) = ⊤)
include ha

omit [Fintype ι] in
/-- There is a linear choice of polynomials in the generators. -/
theorem exists_section : ∃ σ : A →ₗ[ℂ] MvPolynomial ι ℂ, ∀ g, MvPolynomial.aeval a (σ g) = g := by
  have hsurj : LinearMap.range (MvPolynomial.aeval a : MvPolynomial ι ℂ →ₐ[ℂ] A).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun g => ?_
    have hg : g ∈ (MvPolynomial.aeval a : MvPolynomial ι ℂ →ₐ[ℂ] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, ha]
      trivial
    exact hg
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  exact ⟨σ, fun g => LinearMap.congr_fun hσ g⟩

/-- Hamiltonian curves of one element through one point are equal. -/
theorem isFlowCurve_unique {h : A} {γ δ : ℝ → A →ₐ[ℂ] ℂ} (hγ : IsFlowCurve P h γ)
    (hδ : IsFlowCurve P h δ) {c : ℝ} (hc : γ c = δ c) : γ = δ := by
  obtain ⟨σ, hσ⟩ := exists_section ha
  have hd : ∀ {ε : ℝ → A →ₐ[ℂ] ℂ}, IsFlowCurve P h ε → ∀ s,
      HasDerivAt (fun r i => ε r (a i)) (coordinateField a P σ h fun i => ε s (a i)) s :=
    fun hε s => hasDerivWithinAt_univ.1
      (hasDerivWithinAt_coordinates a P hσ fun g => (hε g s).hasDerivWithinAt)
  have he := FlowOrbit.eq_of_hasDerivAt ((contDiff_coordinateField a P σ h).of_le (by simp))
    (hd hγ) (hd hδ) (c := c) (by simp only [hc])
  funext s
  exact eq_of_forall_apply_eq ha fun i => congrFun (congrFun he s) i

/-- **A symplectic leaf is an orbit of complete flows.**`hflow`: the elements of `S` have complete flows; `hspan`:
at every point every Hamiltonian vector is that of an element of each submodule containing `S`
and closed under the bracket. -/
theorem symplecticLeaf_eq_flowOrbit {S : Set A} (hS : ∀ c : ℂ, ∀ h ∈ S, c • h ∈ S)
    (hflow : ∀ h ∈ S, ∀ χ : A →ₐ[ℂ] ℂ, ∃ γ : ℝ → A →ₐ[ℂ] ℂ, IsFlowCurve P h γ ∧ γ 0 = χ)
    (hspan : ∀ (χ : A →ₐ[ℂ] ℂ) (h : A) (T : Submodule ℂ A), S ⊆ T →
      (∀ f ∈ T, ∀ g ∈ T, P.bracket f g ∈ T) →
      ∃ g ∈ T, ∀ b, χ (P.bracket h b) = χ (P.bracket g b))
    (χ : A →ₐ[ℂ] ℂ) : P.symplecticLeaf χ = flowOrbit P S χ := by
  refine Subset.antisymm ?_ (flowOrbit_subset_symplecticLeaf P S χ)
  obtain ⟨σ, hσ⟩ := exists_section ha
  let e : (A →ₐ[ℂ] ℂ) → ι → ℂ := fun ψ i => ψ (a i)
  have einj : Function.Injective e := fun x y hxy => eq_of_forall_apply_eq ha (congrFun hxy)
  let F := coordinateField a P σ
  have hder : ∀ {h : A} {γ : ℝ → A →ₐ[ℂ] ℂ}, IsFlowCurve P h γ → ∀ s,
      HasDerivAt (fun r => e (γ r)) (F h (e (γ s))) s := fun hγ s =>
    hasDerivWithinAt_univ.1
      (hasDerivWithinAt_coordinates a P hσ fun g => (hγ g s).hasDerivWithinAt)
  intro χ' hχ'
  induction hχ' with
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans x y z ih₁ ih₂
  | rel x y hxy =>
    obtain ⟨h, γ, t, rfl, rfl, hγ⟩ := hxy
    refine isPreconnected_uIcc.induction₂ (fun r s => Relation.EqvGen (FlowStep P S) (γ r) (γ s))
      (fun c hc => ?_) (fun x y z _ _ _ => Relation.EqvGen.trans _ _ _)
      (fun x y _ _ => Relation.EqvGen.symm _ _) left_mem_uIcc right_mem_uIcc
    -- near `γ c` the curve stays in the orbit of `γ c`
    let O : Set (ι → ℂ) := e '' flowOrbit P S (γ c)
    have hcurve : ∀ g ∈ S, ∀ p ∈ O, ∃ δ : ℝ → ι → ℂ,
        FlowOrbit.IsCurve O (F g) δ ∧ δ 0 = p := by
      rintro g hg _ ⟨x, hx, rfl⟩
      obtain ⟨δ, hδ, hδ0⟩ := hflow g hg x
      exact ⟨fun r => e (δ r), fun r => ⟨hder hδ r, δ r,
        Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ ⟨g, hg, δ, hδ, hδ0, r, rfl⟩),
        rfl⟩, by simp only [hδ0]⟩
    have hmap : ∀ {x y}, Relation.EqvGen (FlowStep P S) x y → x ∈ flowOrbit P S (γ c) →
        Relation.EqvGen (FlowOrbit.Step O (F '' S)) (e x) (e y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        intro hx
        obtain ⟨g, hg, δ, hδ, rfl, r, rfl⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨F g, ⟨g, hg, rfl⟩, fun r => e (δ r),
          fun r => ⟨hder hδ r, δ r, Relation.EqvGen.trans _ _ _ hx
            (Relation.EqvGen.rel _ _ ⟨g, hg, δ, hδ, rfl, r, rfl⟩), rfl⟩, rfl, r, rfl⟩
      | refl x => exact fun _ => Relation.EqvGen.refl _
      | symm x y hxy ih =>
        exact fun hy => Relation.EqvGen.symm _ _
          (ih (Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy)))
      | trans x y z hxy _ ih₁ ih₂ =>
        exact fun hx => Relation.EqvGen.trans _ _ _ (ih₁ hx)
          (ih₂ (Relation.EqvGen.trans _ _ _ hx hxy))
    have hconn : ∀ p ∈ O, ∀ p' ∈ O, Relation.EqvGen (FlowOrbit.Step O (F '' S)) p p' := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hmap (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hx) hy) hx
    obtain ⟨k, htan, hpieces⟩ := FlowOrbit.exists_maximal (O := O) (S := F '' S)
      (fun G ⟨g, _, hG⟩ => hG ▸ contDiff_coordinateField a P σ g)
      (fun G ⟨g, hg, hG⟩ => hG ▸ hcurve g hg) hconn
    -- the elements with tangent fields
    let T : Submodule ℂ A :=
      { carrier := {g | ∀ z : ℂ, FlowOrbit.IsTangent O k (F (z • g))}
        zero_mem' := fun z Φ V hΦ s hs => ⟨0, by
          funext i
          simp [F, coordinateField]⟩
        add_mem' := fun {f g} hf hg z Φ V hΦ s hs => by
          obtain ⟨u, hu⟩ := hf z Φ V hΦ s hs
          obtain ⟨v, hv⟩ := hg z Φ V hΦ s hs
          refine ⟨u + v, ?_⟩
          rw [map_add, hu, hv, smul_add]
          funext i
          simp [F, coordinateField, map_add]
        smul_mem' := fun w g hg z => by
          rw [smul_smul]
          exact hg _ }
    have hST : S ⊆ T := fun g hg z => htan _ ⟨z • g, hS z g hg, rfl⟩
    have hT : ∀ f ∈ T, ∀ g ∈ T, P.bracket f g ∈ T := by
      intro f hf g hg z Φ V hΦ s hs
      have h1 := (hf 1).lieBracket (contDiff_coordinateField a P σ ((1 : ℂ) • f))
        (contDiff_coordinateField a P σ (z • g)) (hg z) Φ V hΦ s hs
      obtain ⟨p, -, hp⟩ := hΦ.mapsTo hs
      rw [← hp, lieBracket_coordinateField a P hσ, one_smul, map_smul] at h1
      rwa [← hp]
    have hXt : FlowOrbit.IsTangent O k (F h) := by
      intro Φ V hΦ s hs
      obtain ⟨p, -, hp⟩ := hΦ.mapsTo hs
      obtain ⟨g, hg, hb⟩ := hspan p h T hST hT
      have h1 := hg 1 Φ V hΦ s hs
      rw [one_smul] at h1
      rw [← hp] at h1 ⊢
      convert h1 using 1
      simp only [F, e, coordinateField_apply a P hσ]
      exact funext fun i => hb (a i)
    obtain ⟨Φ, V, s, hΦ, hs, hΦs⟩ :=
      hpieces (e (γ c)) ⟨γ c, Relation.EqvGen.refl _, rfl⟩
    filter_upwards [FlowOrbit.eventually_mem (contDiff_coordinateField a P σ h) hXt hΦ hs
      (a := min 0 t) (b := max 0 t) hc
      (γ := fun r => e (γ r)) (fun r hr => hasDerivWithinAt_coordinates a P hσ fun g => hγ g r hr)
      hΦs.symm] with r ⟨y, hy, hyr⟩
    exact einj hyr ▸ hy

end PoissonAlgebra

end
