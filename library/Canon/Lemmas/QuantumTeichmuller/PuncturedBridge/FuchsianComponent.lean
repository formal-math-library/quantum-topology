/-
The Fuchsian component among the injective, type-preserving homomorphisms of a surface group.
-/
import Canon.Lemmas.FareySet.Pleating.IntegralHolonomy
import Canon.Lemmas.Hyperbolic.FreeGroupFuchsianComponent
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.CuspProduct
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.ShearLogarithm
import Canon.Lemmas.QuantumTeichmuller.Shadow.ShearFlip
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The Fuchsian component among the type-preserving homomorphisms

Let `r` be an injective homomorphism of the deck group of a punctured surface to `PSL(2, ℂ)` that
sends the elements fixing a cusp to parabolic ones, and let `z` be an injective equivariant map of
the cusps to `ℂ ∪ {∞}`.  If the product of its shear-bend parameters is `1`, then `r` is joined to a
Fuchsian homomorphism through homomorphisms of the same kind.

The parameters are `exp (u e)` for logarithms `u` whose sums round the punctures vanish.  For every
complex number `t` the parameters `exp (t * u e)` have a holonomy with parabolic values at the
cusps.  It is the given homomorphism for `t = 1`, up to conjugation, and takes values in `PSL(2, ℤ)`
for `t = 0`.  Each element of the group other than `1` is in the kernel for countably many `t`
only, and the complement of a countable set in the plane is connected.

## Main results

* `FareySet.Developing.countable_holonomy_eq_one`: the kernels along the family.
* `FareySet.IdealTriangulation.exists_typePreserving_fuchsian`: the Fuchsian component.
-/

open Hyperbolic Matrix
open FareySet.Developing
open scoped MatrixGroups

/-- An entire function that does not vanish at one point has countably many zeros. -/
theorem AnalyticOnNhd.countable_preimage_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) {t : ℂ}
    (ht : f t ≠ 0) : (f ⁻¹' {0}).Countable := by
  have h := hf.preimage_zero_mem_codiscrete ht
  have : DiscreteTopology ↑(f ⁻¹' {0}) := by
    have := isDiscrete_of_codiscreteWithin (U := Set.univ) (s := f ⁻¹' {0}) h
    rw [Set.inter_univ] at this
    exact isDiscrete_iff_discreteTopology.1 this
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

namespace FareySet

namespace Developing

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  (B : BaseFace T)

/-- Along a line of logarithms of the parameters the matrix of an element is an entire function. -/
theorem analyticOnNhd_holonomyMatrix (u : ι → ℂ) (g : G) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun t => holonomyMatrix B (fun e => Complex.exp (t * u e)) g i j)
      Set.univ := by
  have h : (fun t => holonomyMatrix B (fun e => Complex.exp (t * u e)) g i j) = fun t =>
      MvPolynomial.aeval (fun e => Complex.exp (t * u e))
        (holonomyMatrix B (fun e => (MvPolynomial.X e : MvPolynomial ι ℂ)) g i j) := by
    funext t
    have := map_holonomyMatrix B (MvPolynomial.aeval (R := ℂ)
      (fun e => Complex.exp (t * u e))).toRingHom MvPolynomial.X g
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at this
    rw [← this]
    rfl
  rw [h]
  refine AnalyticOnNhd.aeval_mvPolynomial (fun e => ?_) _
  exact fun t _ => (analyticAt_id.mul analyticAt_const).cexp

/-- Along a line of logarithms of the parameters an element other than `1` is in the kernel of the
holonomy at countably many points only. -/
theorem countable_holonomy_eq_one (u : ι → ℂ) {g : G} (hg : g ≠ 1) :
    {t : ℂ | holonomy B (fun e => Complex.exp_ne_zero (t * u e)) g = 1}.Countable := by
  have hd : ∀ t, (holonomyMatrix B (fun e => Complex.exp (t * u e)) g).det ≠ 0 := fun t =>
    det_holonomyMatrix_ne_zero B (fun e => Complex.exp_ne_zero _) g
  have h0 : ¬ Hyperbolic.matrixClass (holonomyMatrix B (fun e => Complex.exp (0 * u e)) g) = 1 := by
    simp only [zero_mul, Complex.exp_zero]
    exact fun h => hg ((injective_iff_map_eq_one _).1 (injective_holonomy_one B) g h)
  have ha := analyticOnNhd_holonomyMatrix B u g
  rw [Hyperbolic.matrixClass_eq_one_iff (hd 0)] at h0
  have hiff : ∀ t, holonomy B (fun e => Complex.exp_ne_zero (t * u e)) g = 1 ↔ _ := fun t =>
    Hyperbolic.matrixClass_eq_one_iff (hd t)
  by_cases h1 : holonomyMatrix B (fun e => Complex.exp (0 * u e)) g 0 1 = 0
  · by_cases h2 : holonomyMatrix B (fun e => Complex.exp (0 * u e)) g 1 0 = 0
    · refine (((ha 0 0).sub (ha 1 1)).countable_preimage_zero (t := 0) fun h3 =>
        h0 ⟨h1, h2, sub_eq_zero.1 h3⟩).mono fun t ht => ?_
      exact sub_eq_zero.2 ((hiff t).1 ht).2.2
    · exact ((ha 1 0).countable_preimage_zero h2).mono fun t ht => ((hiff t).1 ht).2.1
  · exact ((ha 0 1).countable_preimage_zero h1).mono fun t ht => ((hiff t).1 ht).1

end Developing

namespace IdealTriangulation

open Function

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The squared trace depends only on the class in `PSL(2, ℂ)`. -/
theorem trace_sq_eq_of_mk_eq {A A' : SL(2, ℂ)}
    (h : (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = A') : A'.1.trace ^ 2 = A.1.trace ^ 2 := by
  rcases (Pleated.coe_eq_coe_iff A A').1 h with rfl | rfl
  · rfl
  · rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_sq]

/-- A value of squared trace `4` of an injective homomorphism at an element other than `1` is
parabolic. -/
theorem isParabolic_of_trace_sq {s : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hs : Injective s) {a : G} (ha : a ≠ 1) {M : SL(2, ℂ)}
    (hM : (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s a) (ht : M.1.trace ^ 2 = 4) :
    (SpecialLinearGroup.toGL M).IsParabolic := by
  refine ⟨fun ⟨t, ht⟩ => ha (hs ?_), ?_⟩
  · rw [map_one, ← hM, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨t, ?_, ht⟩
    have hdet := M.2
    rw [show M.1 = Matrix.scalar (Fin 2) t from ht.symm] at hdet
    simpa [Matrix.det_diagonal] using hdet
  · show M.1.discr = 0
    rw [Matrix.discr_fin_two, M.2, ht]
    norm_num

/-- **The Fuchsian component among the type-preserving homomorphisms.**  An injective homomorphism
`r` of the deck group that sends the elements fixing a cusp to parabolic ones, with an injective
equivariant cusp map of total parameter product `1`, lies in the connected component of a discrete
real homomorphism, in the space of the injective homomorphisms with parabolic values at the
cusps. -/
theorem exists_typePreserving_fuchsian [Countable G] (T : IdealTriangulation G p cusp ι)
    {g₀ p₀ : ℕ} (hS : Surface.IsOfType S g₀ 0 p₀)
    {r : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hr : Injective r)
    (hpar : ∀ (c : C) (g : G), g • c = c → ∀ A : SL(2, ℂ),
      QuotientGroup.mk A = r g → (A 0 0 + A 1 1) ^ 2 = 4)
    {z : C → OnePoint ℂ} (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (hinj : Injective z)
    {x : ι → ℂ} (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
    (hprod : ∏ e, x e = 1) :
    ∃ r₁ : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ, Injective r₁ ∧
      (∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
        (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ a →
          (SpecialLinearGroup.toGL M).IsParabolic) ∧
      DiscreteTopology r₁.range ∧
      (∀ g : G, ∃ M : SL(2, ℝ), (SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
        ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ g) ∧
      (⇑r : G → ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
        {f | ∃ s : G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ, Injective s ∧
          (∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
            (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s a →
              (SpecialLinearGroup.toGL M).IsParabolic) ∧ ⇑s = f} ⇑r₁ := by
  classical
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, hsur, hiff⟩ := h.exists_vertexMap
  have : Finite (Quot (Surface.CornerGlued T₀.side)) :=
    Finite.of_surjective (Quot.mk _) Quot.exists_rep
  have := Fintype.ofFinite (Quot (Surface.CornerGlued T₀.side))
  obtain ⟨B⟩ := nonempty_baseFace T
  -- the parameters do not vanish
  have hne : ∀ a b : C, T.IsEdge s(a, b) → idealBracket (z a) (z b) ≠ 0 := fun a b hab e =>
    hab.ne (hinj (idealBracket_eq_zero_iff.1 e))
  have hx0 : ∀ e, x e ≠ 0 := fun e => by
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hsq⟩ := (h.isInnerEdge e).exists_isLiftedSquare hs
      obtain ⟨-, -, e12, e23, e34, e41, -⟩ := id hsq
      have h32 := hne _ _ (T.isEdge_comm.1 e23)
      have h14 := hne _ _ (T.isEdge_comm.1 e41)
      have h12 := hne _ _ e12
      have h34 := hne _ _ e34
      rw [hx e _ _ _ _ hsq hs, shearBendRatio]
      simp [h32, h14, h12, h34]
  -- the numbers of ends
  obtain ⟨K, hK⟩ : ∃ K : Quot (Surface.CornerGlued T₀.side) → ι → ℤ, ∀ (w) (a b : C) (e : ι),
      T.label s(a, b) = some e →
        K w e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0) := by
    choose s hs using T.exists_label_eq
    have hab : ∀ e, ∃ a b, s e = s(a, b) := fun e => by
      induction s e using Sym2.ind with
      | _ a b => exact ⟨a, b, rfl⟩
    choose α β hαβ using hab
    have hinv : ∀ (g : G) c, vtx (g • c) = vtx c := fun g c => ((hiff c (g • c)).2 ⟨g, rfl⟩).symm
    refine ⟨fun w e => (if vtx (α e) = w then 1 else 0) + (if vtx (β e) = w then 1 else 0),
      fun w a b e he => ?_⟩
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.exists_smul_eq_mk (hαβ e ▸ hs e) he
    · simp only [hinv]
    · simp only [hinv]
      exact add_comm _ _
  obtain ⟨u, hu, hu0⟩ := T.exists_balanced_log hsur hK hx0 hprod fun w => by
    convert h.prod_squareRatio_zpow_eq_one hvtx hz hinj hpar hx hx0 w (K := K w)
      fun a b e he => by convert hK w a b e he
  obtain ⟨φ, hφ⟩ := h.exists_isCuspPotential_exp hvtx (fun w a b e he => by convert hK w a b e he)
    hu0
  -- the given homomorphism is conjugate to the end of the family
  have hdev : IsDeveloping T x fun c => homogeneousCoord (z c) := by
    refine ⟨hne, fun v₁ v₂ v₃ v₄ e hq he => ?_⟩
    change x e * idealBracket (z v₁) (z v₂) * idealBracket (z v₃) (z v₄) +
      idealBracket (z v₁) (z v₄) * idealBracket (z v₃) (z v₂) = 0
    have h12 := hne _ _ hq.2.2.1
    have h34 := hne _ _ hq.2.2.2.2.1
    rw [hx e _ _ _ _ hq he, shearBendRatio]
    field_simp
    ring
  obtain ⟨P, hP⟩ := exists_conj_holonomy_eq B hx0 (r := r) hdev fun g => by
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r g)
    refine ⟨A, hA, fun c => ?_⟩
    obtain ⟨l, -, e1, e2⟩ := exists_homogeneousCoord_smul A (z c)
    have hgc : z (g • c) = SpecialLinearGroup.toGL A • z c := by
      rw [hz, ← hA]
      rfl
    exact ⟨l, by rw [hgc]; exact Prod.ext e1 e2⟩
  obtain ⟨a, ha⟩ := fourShears_surjective P
  let Q : ℂ → SL(2, ℂ) := fun t => fourShears fun i => t * a i
  let R : ℂ → (G →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun t =>
    (MulAut.conj (Q t : ProjectiveSpecialLinearGroup (Fin 2) ℂ)).toMonoidHom.comp
      (holonomy B fun e => Complex.exp_ne_zero (t * u e))
  have hR : ∀ t g, R t g = Q t * holonomy B (fun e => Complex.exp_ne_zero (t * u e)) g *
      (Q t : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹ := fun t g => rfl
  have hR0 : R 0 = holonomy B fun _ => one_ne_zero := MonoidHom.ext fun g => by
    have hQ : Q 0 = 1 := Subtype.ext (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Q, coe_fourShears])
    rw [hR, hQ, QuotientGroup.mk_one, one_mul, inv_one, mul_one, holonomy_apply, holonomy_apply]
    simp only [zero_mul, Complex.exp_zero]
  have hR1 : R 1 = r := MonoidHom.ext fun g => by
    have hQ : Q 1 = P := by simp only [Q, one_mul, ← ha]
    rw [hR, hQ, hP, holonomy_apply, holonomy_apply]
    simp only [one_mul, hu]
  -- good parameters
  have hpar' : ∀ t, Injective (R t) → ∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
      (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = R t a →
        (SpecialLinearGroup.toGL M).IsParabolic := by
    intro t ht c a hca ha M hM
    refine isParabolic_of_trace_sq ht ha hM ?_
    have hx' : ∀ e, Complex.exp (t * u e) ≠ 0 := fun e => Complex.exp_ne_zero _
    obtain ⟨N, k, -, hN, hN'⟩ := exists_mk_eq_matrixClass (det_holonomyMatrix_ne_zero B hx' a)
    have h1 := (hφ t).trace_sq_eq hx' B hca
    have h2 : ((Q t * N * (Q t)⁻¹ : SL(2, ℂ)) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M := by
      rw [hM, hR, holonomy_apply, hN']
      rfl
    have hd := N.2
    rw [hN, det_smul, Fintype.card_fin] at hd
    rw [trace_sq_eq_of_mk_eq h2, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul, hN,
      Matrix.trace_smul, smul_eq_mul, mul_pow, h1]
    linear_combination 4 * hd
  let bad : Set ℂ := ⋃ g ∈ {g : G | g ≠ 1}, {t | R t g = 1}
  have hcount : bad.Countable := (Set.to_countable _).biUnion fun g hg =>
    (countable_holonomy_eq_one B u hg).mono fun t ht => by
      have h1 : R t g = 1 := ht
      rw [hR, mul_inv_eq_one, mul_eq_left] at h1
      exact h1
  have hgood : ∀ t ∈ badᶜ, Injective (R t) := fun t ht =>
    (injective_iff_map_eq_one _).2 fun g hg => by
      by_contra h1
      exact ht (Set.mem_biUnion h1 hg)
  have hend : ∀ t, Injective (R t) → t ∈ badᶜ := fun t ht hmem => by
    obtain ⟨g, hg, hgt⟩ := Set.mem_iUnion₂.1 hmem
    exact hg (ht (hgt.trans (map_one _).symm))
  have hcont : Continuous fun t => (⇑(R t) : G → ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    refine continuous_pi fun g => ?_
    simp only [hR]
    have hQ : Continuous fun t => (Q t : ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
      refine continuous_quot_mk.comp (continuous_induced_rng.2 (continuous_matrix fun i j => ?_))
      simp only [Q]
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    refine (hQ.mul ?_).mul hQ.inv
    refine continuous_matrixClass (continuous_matrix fun i j => ?_)
      fun t => det_holonomyMatrix_ne_zero B (fun e => Complex.exp_ne_zero _) g
    exact continuousOn_univ.1 (analyticOnNhd_holonomyMatrix B u g i j).continuousOn
  have hinj₁ := injective_holonomy_one B
  refine ⟨holonomy B fun _ => one_ne_zero, hinj₁, hR0 ▸ hpar' 0 (hR0 ▸ hinj₁),
    discreteTopology_range_of_int (exists_int_eq_holonomy_one B), fun g => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_int_eq_holonomy_one B g
    refine ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) A, Eq.trans (congrArg _ ?_) hA⟩
    exact Subtype.ext (Matrix.ext fun i j => by simp)
  have hconn : IsPreconnected ((fun t => ⇑(R t)) '' badᶜ) :=
    ((hcount.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected).image _
      hcont.continuousOn
  refine hconn.subset_connectedComponentIn ⟨0, hend 0 (hR0 ▸ hinj₁), by simp [hR0]⟩ ?_
    ⟨1, hend 1 (hR1 ▸ hr), by simp [hR1]⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨R t, hgood t ht, hpar' t (hgood t ht), rfl⟩

end IdealTriangulation

end FareySet
