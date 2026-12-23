/-
The Chebyshev-Frobenius map on the classes of the subsets in normal position with edge numbers
in the cone of a pants pattern.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.ClosedDomain.ClassIsotopy
import Canon.Lemmas.Skein.ClosedDomain.ConeInstance
import Canon.Lemmas.Skein.ClosedDomain.Fill
import Canon.Lemmas.Skein.ClosedDomain.NormalCable
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers

/-!
# The Chebyshev-Frobenius map on the cone of a pants pattern

Let `S` be a surface without boundary, `U` an open subset with a smooth ideal triangulation
`lam`, and `Ch` a Chebyshev-Frobenius homomorphism of level `N` between skein algebras of `S`.
A subset `C` of `U` in normal position is the union of the curves `γ a` of a normal curve
system, and `Ch` sends its class to the ordered product of the values `T_N [γ a]`: a combination
of the ordered products of powers `[γ a] ^ j a`, `j a ≤ N`, in which the product of the `N`-th
powers has the coefficient `1`.  Each of these products is the class of one subset in normal
position, isotopic in `U` to parallel copies of the curves, whose edge numbers are the
combination of the edge numbers of the curves with the exponents `j a`; it is a smooth
multicurve of `S` if `C` is.

## Main results

* `Skein.threadSum_sub_mem_span`: the greatest term of a sum threaded along monic polynomials.
* `Surface.PantsPattern.sum_nsmul_mem_coneVectors`: the cone of a pants pattern contains the
  combinations of the parts of its members.
* `Skein.IsChebyshevFrobenius.map_curveClass_iUnion_range`: the value of a Chebyshev-Frobenius
  homomorphism on the class of a curve system.
* `Skein.curveClass_image_val_eq_prod_pow_of_smoothIsotopic_pushoff`: the class of parallel
  copies of the curves of a normal curve system, in normal position.
* `Skein.IsChebyshevFrobenius.exists_isNormalCurve_map_curveClass_eq_threadSum`: the value on
  the class of a normal curve system, as a combination of classes of subsets in normal
  position.
* `Skein.IsChebyshevFrobenius.exists_isNormalCurve_nsmul_sub_mem_span`: on the cone of a pants
  pattern, the class with the edge numbers `k` goes to a class with the edge numbers `N • k`
  plus a combination of classes with smaller edge numbers in the cone.
-/

open scoped Manifold ContDiff
open Polynomial TopologicalSpace Set Surface Sum

noncomputable section

namespace Skein

section ThreadSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {M : Type*}
  [AddCommGroup M] [Module R M]

/-- **The greatest term of a threaded sum.**  For monic polynomials `P i`, the sum of the
`g k` weighted by the products of the coefficients of the `P i` is `g` at the degrees of the
`P i` plus a combination of the `g k` at the multi-degrees `k` below the degrees. -/
theorem threadSum_sub_mem_span (P : ι → R[X]) (hP : ∀ i, (P i).Monic) (g : (ι → ℕ) → M) :
    threadSum P g - g (fun i => (P i).natDegree) ∈
      Submodule.span R (g '' {k | k < fun i => (P i).natDegree}) := by
  rw [threadSum_eq_sum_of_subset P g (fun i => Finset.range ((P i).natDegree + 1))
      (fun i => supp_subset_range_natDegree_succ),
    ← Finset.add_sum_erase _ _ (a := fun i => (P i).natDegree)
      (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_self _))]
  have h1 : ∏ i, (P i).coeff (P i).natDegree = 1 :=
    Finset.prod_eq_one fun i _ => (hP i).coeff_natDegree
  rw [h1, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_, rfl⟩)
  rw [Finset.mem_erase, Fintype.mem_piFinset] at hk
  exact lt_of_le_of_ne (fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk.2 i))) hk.1

end ThreadSum

end Skein

namespace Surface

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- **The cone contains the combinations of the parts of its members.**  Let edge numbers
`κ a`, each a sum of corner numbers of the triangles, add up to edge numbers in the cone of a
pants pattern.  Then every combination of the `κ a` with natural coefficients is in the cone:
the corner numbers of the parts vanish where those of the sum do. -/
theorem sum_nsmul_mem_coneVectors {n : ℕ} {κ : Fin n → Γ ⊕ P × Fin 3 × Bool → ℤ}
    (hκ : ∀ a, ∃ x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
      ∀ f j, κ a (Q.side f j) = x f j + x f (j + 1))
    (hk : ∑ a, κ a ∈ Q.coneVectors) (m : Fin n → ℕ) : ∑ a, m a • κ a ∈ Q.coneVectors := by
  choose x hx using hκ
  obtain ⟨y, hy, hy0⟩ := hk
  -- the corner numbers of the sum are the sums of the corner numbers
  have hsum : ∀ f j, ∑ a, x a f j = y f j := fun f j => by
    have h1 := Q.cornerTwice_eq hy f j
    have h2 : Q.cornerTwice (∑ a, κ a) f j = ∑ a, Q.cornerTwice (κ a) f j := by
      simp only [cornerTwice, Finset.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2, Finset.sum_congr rfl fun a _ => Q.cornerTwice_eq (hx a) f j, ← Finset.mul_sum] at h1
    exact_mod_cast mul_left_cancel₀ (two_ne_zero' ℤ) h1
  have hzero : ∀ a p j, x a (p, inr j) 1 = 0 := fun a p j => by
    have h1 := hsum (p, inr j) 1
    rw [hy0 p j] at h1
    exact Finset.sum_eq_zero_iff.1 h1 a (Finset.mem_univ a)
  refine ⟨fun f j => ∑ a, m a * x a f j, fun f j => ?_, fun p j => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, hx, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_eq_zero fun a _ => by rw [hzero a p j, mul_zero]

end PantsPattern

end Surface

namespace Skein

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {R : Type*} [CommRing R]

/-- A Chebyshev-Frobenius map of degree `N` between the skein algebras of a surface sends the
class of a simple closed curve given by a regular parametrisation of period `1` to the
Chebyshev polynomial `T_N` evaluated at the class of the curve. -/
theorem IsChebyshevFrobenius.map_curveClass_range {o : Manifold.Orientation I F} {ε ζ : Rˣ}
    {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (h : IsChebyshevFrobenius N Ch) {c : ℝ → F} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hper : Function.Periodic c 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (c t)) :
    Ch (curveClass o R ε (range c)) = aeval (curveClass o R ζ (range c)) (Chebyshev.C R N) := by
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hc hper himm hinj hint
  rw [curveClass_of_forall_isInteriorPoint o R ε (by rintro _ ⟨t, rfl⟩; exact hint t),
    h 1 _ _ hb hK, thread, thread_eq_threadSum]
  exact threadSum_mk_cable_verticalBand o R ζ hc hper himm hinj hint _

end Curve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {R : Type*} [CommRing R]

/-- **A Chebyshev-Frobenius homomorphism on a curve system.**  A Chebyshev-Frobenius
homomorphism of level `N` sends the class of the union of the curves of a curve system to the
ordered product of the values of the Chebyshev polynomial `T_N` at the classes of the curves:
the combination of the ordered products of the powers `[γ a] ^ j a` weighted by the products of
the coefficients of `T_N`. -/
theorem IsChebyshevFrobenius.map_curveClass_iUnion_range {o : Manifold.Orientation (𝓡∂ 2) S}
    {ε ζ : Rˣ} {N : ℕ} {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) :
    Ch (curveClass o R ε (⋃ a, range (γ a))) =
      threadSum (fun _ : Fin n => Chebyshev.C R N) fun j =>
        (List.ofFn fun a => curveClass o R ζ (range (γ a)) ^ j a).prod := by
  rw [threadSum_ofFn_prod_pow, curveClass_iUnion_range o R ε hγ.contMDiff hγ.periodic
    hγ.mfderiv_ne_zero hγ.eq_imp hγ.isInteriorPoint, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
  exact hCh.map_curveClass_range (hγ.contMDiff a) (hγ.periodic a) (hγ.mfderiv_ne_zero a)
    (fun t t' e => (hγ.eq_imp a a t t' e).2) (hγ.isInteriorPoint a)

variable [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*} [Fintype F]

/-- **The class of parallel copies in normal position.**  Let `lam` be a smooth ideal
triangulation of an open subset `U` of a surface `S` without boundary, `γ` a normal curve
system and `b` a family of bands of `U` around its curves.  If a subset `D` of `U` in normal
position is smoothly isotopic in `U` to the parallel copies of the curves, `j a` copies of
`γ a`, then its class in every skein algebra of `S` is the ordered product of the powers
`[γ a] ^ j a` of the classes of the curves. -/
theorem curveClass_image_val_eq_prod_pow_of_smoothIsotopic_pushoff
    {o : Manifold.Orientation (𝓡∂ 2) S} {U : Opens S} {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {n : ℕ} {γ : Fin n → ℝ → U}
    (hγ : lam.IsNormalSystem γ) {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡∂ 2) b)
    (hlev : ∀ a, bandLevel (b a) 0 = range (γ a)) {j : Fin n → ℕ} {D : Set U} {k : E → ℤ}
    (hD : lam.IsNormalCurve D k) (hiso : SmoothIsotopic (pushoff b j) D) (A : Rˣ) :
    curveClass o R A (Subtype.val '' D : Set S) =
      (List.ofFn fun a => curveClass o R A (range fun t => (γ a t : S)) ^ j a).prod := by
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun y => (isInteriorPoint_opens_iff y).2 BoundarylessManifold.isInteriorPoint⟩
  have hdisc : ∀ a, ¬ BoundsSmoothDisk (bandLevel (b a) 0) := fun a => by
    rw [hlev a]
    exact hγ.not_boundsSmoothDisk_range h a
  obtain ⟨m, c, hc, hd, hPc⟩ := isSmoothMulticurve_pushoff hb hdisc j
  have hcl : curveClass (o.restrictOpens U) R A D =
      (List.ofFn fun a => curveClass (o.restrictOpens U) R A (range (γ a)) ^ j a).prod := by
    rw [← curveClass_eq_of_smoothIsotopic (o.restrictOpens U) R A (fun i => (hc i).1) hd
      (hPc ▸ hiso), ← hPc, curveClass_pushoff (o.restrictOpens U) R A hb j]
    simp only [hlev]
  rw [← SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve o R A hD, hcl, map_list_prod,
    List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun a => ?_))
  have ha := SkeinAlgebra.inclOpens_curveClass_of_isCurveSystem o R A
    (hγ.single a).toIsCurveSystem
  rw [iUnion_const, ← range_comp] at ha
  change SkeinAlgebra.inclOpens o R A U (_ ^ j a) = _
  rw [map_pow, ha]
  rfl

/-- **A Chebyshev-Frobenius homomorphism on a normal curve system.**  Let `lam` be a smooth
ideal triangulation of an open subset `U` of a surface `S` without boundary and `γ` a normal
curve system.  There are subsets `D j` of `U` in normal position, where `D j` meets every edge
`e` in `∑ a, j a * #(γ a ∩ e)` points, such that every Chebyshev-Frobenius homomorphism of level
`N` between skein algebras of `S` sends the class of the union of the curves to the combination
of the classes of the `D j` weighted by the products of the coefficients of the Chebyshev
polynomial `T_N`.  If the union of the curves is a smooth multicurve of `S`, so is every
`D j`. -/
theorem IsChebyshevFrobenius.exists_isNormalCurve_map_curveClass_eq_threadSum
    {o : Manifold.Orientation (𝓡∂ 2) S} {U : Opens S} {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {n : ℕ} {γ : Fin n → ℝ → U}
    (hγ : lam.IsNormalSystem γ) :
    ∃ D : (Fin n → ℕ) → Set U,
      (∀ j, lam.IsNormalCurve (D j)
        (fun e => ∑ a, (j a : ℤ) * ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ))) ∧
      (IsSmoothMulticurve (Subtype.val '' ⋃ a, range (γ a) : Set S) →
        ∀ j, IsSmoothMulticurve (Subtype.val '' D j : Set S)) ∧
      ∀ {ε ζ : Rˣ} {N : ℕ} {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ},
        IsChebyshevFrobenius N Ch.toLinearMap →
        Ch (curveClass o R ε (Subtype.val '' ⋃ a, range (γ a) : Set S)) =
          threadSum (fun _ : Fin n => Chebyshev.C R N) fun j =>
            curveClass o R ζ (Subtype.val '' D j : Set S) := by
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun y => (isInteriorPoint_opens_iff y).2 BoundarylessManifold.isInteriorPoint⟩
  have hγS : IsCurveSystem fun a t => (γ a t : S) := hγ.toIsCurveSystem.coe_opens
  -- parallel copies of the curves in `U`, in normal position
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_bandLevel_eq (o.restrictOpens U)
    (c := fun a => range (γ a)) hγ.toIsCurveSystem.isSmoothSimpleClosedCurve
    hγ.toIsCurveSystem.pairwise_disjoint_range
  choose D hD hDmc hiso using
    exists_isNormalCurve_smoothIsotopic_pushoff (o.restrictOpens U) lam h hγ hb hlev
  refine ⟨D, hD, fun hmc j => ?_, fun {ε ζ N Ch} hCh => ?_⟩
  · -- the parallel copies in `S` are a smooth multicurve with the class of `D j`
    rw [image_val_iUnion_range] at hmc
    have hdisc : ∀ a, ¬ BoundsSmoothDisk (range fun t => (γ a t : S)) := fun a hd => by
      obtain ⟨x, hx⟩ := (hγS.boundsSmoothDisk_range_iff o a).1 hd
      exact hγS.not_nullHomotopic o hmc a x hx
    obtain ⟨bS, hbS, hlevS⟩ := exists_isBandFamily_bandLevel_eq o
      (c := fun a => range fun t => (γ a t : S)) hγS.isSmoothSimpleClosedCurve
      hγS.pairwise_disjoint_range
    have hP : IsSmoothMulticurve (pushoff bS j) :=
      isSmoothMulticurve_pushoff hbS (fun a => by rw [hlevS a]; exact hdisc a) j
    refine (isSmoothMulticurve_and_smoothIsotopic_of_curveClass_eq o hP (hD j) ?_).1
    rw [curveClass_pushoff o ℤ 1 hbS j,
      curveClass_image_val_eq_prod_pow_of_smoothIsotopic_pushoff h hγ hb hlev (hD j) (hiso j)]
    simp only [hlevS]
  · rw [image_val_iUnion_range, hCh.map_curveClass_iUnion_range hγS]
    exact congrArg _ (funext fun j =>
      (curveClass_image_val_eq_prod_pow_of_smoothIsotopic_pushoff h hγ hb hlev (hD j)
        (hiso j) ζ).symm)

variable {P Γ : Type*} [Fintype P]

/-- **The leading term of the Chebyshev-Frobenius map on the cone.**  A Chebyshev-Frobenius
homomorphism of level `N > 0` sends the class of a subset in normal position with edge numbers
`k` in the cone of a pants pattern to the class of a subset in normal position with the edge
numbers `N • k`, plus a combination of classes of subsets in normal position with smaller edge
numbers in the cone.  If the first subset is a smooth multicurve of the surface, so is the
second. -/
theorem IsChebyshevFrobenius.exists_isNormalCurve_nsmul_sub_mem_span [Nontrivial R] (w : Rˣ)
    {o : Manifold.Orientation (𝓡∂ 2) S} {U : Opens S}
    {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {Q : PantsPattern P Γ}
    (hside : lam.side = Q.side) {Aε : Rˣ} {N : ℕ} (hN : 0 < N)
    {Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2)}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) {C : Set U}
    {k : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k) (hk : k ∈ Q.coneVectors) :
    ∃ C' : Set U, lam.IsNormalCurve C' (N • k) ∧
      (IsSmoothMulticurve (Subtype.val '' C : Set S) →
        IsSmoothMulticurve (Subtype.val '' C' : Set S)) ∧
      Ch (curveClass o R Aε (Subtype.val '' C : Set S)) -
          curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C') ∈
        Submodule.span R {z | ∃ (D : Set U) (l : Γ ⊕ P × Fin 3 × Bool → ℤ),
          lam.IsNormalCurve D l ∧ l ∈ Q.coneVectors ∧ l < N • k ∧
          z = curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D)} := by
  classical
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun y => (isInteriorPoint_opens_iff y).2 BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨n, γ, hγ, rfl, hkC⟩ := hC
  obtain ⟨D, hD, hDmc, hCh'⟩ :=
    IsChebyshevFrobenius.exists_isNormalCurve_map_curveClass_eq_threadSum (R := R) (o := o) h hγ
  -- the edge numbers of the curves, which add up to `k`
  set κ : Fin n → Γ ⊕ P × Fin 3 × Bool → ℤ :=
    fun a e => ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ) with hκ
  have hksum : k = ∑ a, κ a := funext fun e => by
    rw [hkC e, hγ.ncard_iUnion_inter_edgeSet e, Finset.sum_apply]
    push_cast
    rfl
  have hcomb : ∀ j : Fin n → ℕ,
      (fun e => ∑ a, (j a : ℤ) * ((range (γ a) ∩ lam.edgeSet e).ncard : ℤ)) =
        ∑ a, j a • κ a := fun j => funext fun e => by
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, hκ]
  have hcorner : ∀ a, ∃ x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
      ∀ f i, κ a (Q.side f i) = x f i + x f (i + 1) := fun a => by
    have hCa : lam.IsNormalCurve (range (γ a)) (κ a) :=
      ⟨1, fun _ => γ a, hγ.single a, (iUnion_const _).symm, fun e => rfl⟩
    obtain ⟨x, hx⟩ := hCa.exists_cornerNumbers h
    exact ⟨x, fun f i => hside ▸ hx f i⟩
  have hpos : ∀ a, ∃ e, 0 < κ a e := fun a => by
    obtain ⟨t, e, hte⟩ := hγ.exists_mem_edgeSet a
    have hfin : (range (γ a) ∩ lam.edgeSet e).Finite :=
      (IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem
        hγ.isEdgeTransverse).subset
        fun x hx => ⟨mem_iUnion.2 ⟨a, hx.1⟩, mem_iUnion.2 ⟨e, hx.2⟩⟩
    have hpos : 0 < (range (γ a) ∩ lam.edgeSet e).ncard :=
      (Set.ncard_pos hfin).2 ⟨γ a t, mem_range_self t, hte⟩
    exact ⟨e, Int.natCast_pos.2 hpos⟩
  have hnn : ∀ a e, 0 ≤ κ a e := fun a e => Int.natCast_nonneg _
  have hdeg : (fun _ : Fin n => (Chebyshev.C R (N : ℤ)).natDegree) = fun _ => N :=
    funext fun _ => Chebyshev.natDegree_C_natCast R N
  have hNk : N • k = ∑ a, N • κ a := by rw [hksum, Finset.smul_sum]
  refine ⟨D fun _ => N, ?_, fun hmc => hDmc hmc _, ?_⟩
  · have := hD fun _ => N
    rwa [hcomb, ← hNk] at this
  · rw [hCh' hCh]
    have hspan := threadSum_sub_mem_span (fun _ : Fin n => Chebyshev.C R (N : ℤ))
      (fun _ => Chebyshev.monic_C_natCast R hN.ne')
      fun j => curveClass o R (w⁻¹ ^ 2) (Subtype.val '' D j : Set S)
    rw [hdeg] at hspan
    refine Submodule.span_mono ?_ hspan
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨hle, a₀, ha₀⟩ := Pi.lt_def.1 hj
    refine ⟨D j, ∑ a, j a • κ a, hcomb j ▸ hD j,
      Q.sum_nsmul_mem_coneVectors hcorner (hksum ▸ hk) j, ?_, rfl⟩
    rw [hNk]
    refine Pi.lt_def.2 ⟨fun e => ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_le_sum fun a _ => nsmul_le_nsmul_left (hnn a e) (hle a)
    · obtain ⟨e, he⟩ := hpos a₀
      refine ⟨e, ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_lt_sum (fun a _ => nsmul_le_nsmul_left (hnn a e) (hle a))
        ⟨a₀, Finset.mem_univ _, nsmul_lt_nsmul_left he ha₀⟩

end Skein
