import Canon.Lemmas.MainEquivalence.Nilpotency.TraceForm
import Canon.Lemmas.MainEquivalence.Nilpotency.TangentSpan
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Linear forms on deformations as residues

A Higgs field at a point of a curve acts on the deformations at the point, `v ↦ res ⟨φ, v⟩`.  So a
linear form on the tangent vectors with poles that kills the integral ones is the residue of the
trace form with an integral tangent vector.

## Main results

* `LaurentSeries.eq_coeff_neg_one_mul`: linear forms on Laurent series that kill power series.
* `HopfAlgebra.IsReductive.exists_forall_eq_residue`: linear forms on tangent vectors.
* `HopfAlgebra.IsReductive.exists_integral_eq`: integral tangent vectors are those without residues.
-/

noncomputable section

universe u

open Matrix
open scoped PowerSeries LaurentSeries

namespace LaurentSeries

/-- Two additive functions of a Laurent series that agree on power series and on monomials with a
pole are equal. -/
theorem addMonoidHom_ext {K A : Type*} [CommRing K] [AddCommGroup A] {F G : K⸨X⸩ →+ A}
    (h0 : ∀ f : K⟦X⟧, F (HahnSeries.ofPowerSeries ℤ K f) = G (HahnSeries.ofPowerSeries ℤ K f))
    (h : ∀ (n : ℕ) a, F (HahnSeries.single (-(n + 1 : ℤ)) a) =
      G (HahnSeries.single (-(n + 1 : ℤ)) a)) :
    F = G := by
  have key (n : ℕ) (f : K⟦X⟧) :
      F (HahnSeries.single (-(n : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f) =
        G (HahnSeries.single (-(n : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f) := by
    induction n generalizing f with
    | zero => simpa using h0 f
    | succ n ih =>
      have hf : HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K f =
          HahnSeries.single (-(n : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) f) +
          HahnSeries.single (-(n + 1 : ℤ)) (PowerSeries.constantCoeff f) := by
        conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const f]
        rw [map_add, map_mul, mul_add, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
          HahnSeries.C_apply, HahnSeries.single_mul_single, mul_left_comm,
          HahnSeries.single_mul_single, mul_comm]
        simp
      rw [hf, map_add, map_add, ih, h]
  ext f
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ n + f.order := ⟨(-f.order).toNat, by omega⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  have hf : f = HahnSeries.single (-(n : ℤ)) 1 *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m * f.powerSeriesPart) := by
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
      ← hm, neg_add_cancel_left, one_mul, single_order_mul_powerSeriesPart]
  rw [hf, key]

/-- Power series have no residue. -/
theorem coeff_neg_one_ofPowerSeries {K : Type*} [CommRing K] (f : K⟦X⟧) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff (-1) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨m, hm⟩; simp at hm)

/-- A linear form on Laurent series that kills power series is a residue. -/
theorem eq_coeff_neg_one_mul {K : Type*} [CommRing K] {F : K⸨X⸩ →+ K}
    (hlin : ∀ a f, F (HahnSeries.C a * f) = a * F f)
    (h0 : ∀ f : K⟦X⟧, F (HahnSeries.ofPowerSeries ℤ K f) = 0) (f : K⸨X⸩) :
    F f = (f * HahnSeries.ofPowerSeries ℤ K
      (PowerSeries.mk fun m ↦ F (HahnSeries.single (-(m + 1 : ℤ)) 1))).coeff (-1) := by
  set φ := PowerSeries.mk fun m ↦ F (HahnSeries.single (-(m + 1 : ℤ)) 1)
  refine DFunLike.congr_fun (addMonoidHom_ext (F := F)
    (G := AddMonoidHom.mk' (fun f ↦ (f * HahnSeries.ofPowerSeries ℤ K φ).coeff (-1))
      fun f g ↦ by rw [add_mul, HahnSeries.coeff_add]) (fun g ↦ ?_) fun m a ↦ ?_) f
  · rw [h0, AddMonoidHom.mk'_apply, ← map_mul, coeff_neg_one_ofPowerSeries]
  · have ha : (HahnSeries.single (-(m + 1 : ℤ)) a : K⸨X⸩) =
        HahnSeries.C a * HahnSeries.single (-(m + 1 : ℤ)) 1 := by
      simp [HahnSeries.C_apply]
    have hm : (-1 : ℤ) = m + -(m + 1) := by ring
    rw [AddMonoidHom.mk'_apply, ha, hlin, mul_assoc, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, hm, HahnSeries.coeff_single_mul_add, one_mul,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

end LaurentSeries

namespace HopfAlgebra

section

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)

/-- Base change of tangent vectors is additive. -/
theorem tangentBaseChange_add (v w : tangentSpace k H R) :
    tangentBaseChange φ (v + w) = tangentBaseChange φ v + tangentBaseChange φ w :=
  Subtype.ext (LinearMap.ext fun x ↦ by simp [tangentBaseChange])

/-- Base change of tangent vectors is semilinear. -/
theorem tangentBaseChange_smul (r : R) (v : tangentSpace k H R) :
    tangentBaseChange φ (r • v) = φ r • tangentBaseChange φ v :=
  Subtype.ext (LinearMap.ext fun x ↦ by simp [tangentBaseChange])

/-- Base change of tangent vectors commutes with sums. -/
theorem tangentBaseChange_sum {α : Type*} (s : Finset α) (v : α → tangentSpace k H R) :
    tangentBaseChange φ (∑ i ∈ s, v i) = ∑ i ∈ s, tangentBaseChange φ (v i) :=
  map_sum (AddMonoidHom.mk' (tangentBaseChange (H := H) φ) (tangentBaseChange_add φ)) v s

/-- Base change of tangent vectors along a composite. -/
theorem tangentBaseChange_comp {Q : Type*} [CommRing Q] [Algebra k Q] (ψ : Q →ₐ[k] R)
    (v : tangentSpace k H Q) :
    tangentBaseChange φ (tangentBaseChange ψ v) = tangentBaseChange (φ.comp ψ) v :=
  rfl

end

section

variable {k H K : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K]

/-- An integral tangent vector as one with poles. -/
abbrev integral (v : tangentSpace k H K⟦X⟧) : tangentSpace k H K⸨X⸩ :=
  tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k K) v

/-- Multiples of constant tangent vectors by power series are integral. -/
theorem integral_smul_ofId (f : K⟦X⟧) (v : tangentSpace k H k) :
    integral (f • tangentBaseChange (Algebra.ofId k K⟦X⟧) v) =
      (HahnSeries.ofPowerSeries ℤ K f : K⸨X⸩) • tangentBaseChange (Algebra.ofId k K⸨X⸩) v := by
  have h : (LaurentSeries.ofPowerSeriesAlgHom k K).comp (Algebra.ofId k K⟦X⟧) =
      Algebra.ofId k K⸨X⸩ := Subsingleton.elim _ _
  rw [integral, tangentBaseChange_smul, tangentBaseChange_comp, h]
  rfl

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [CharZero k]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n} [Finite ι]
  [Module.Finite ℤ X] {K : Type*} [Field K] [Algebra k K]

include D in
/-- **Higgs fields are linear forms on the deformations.** A linear form that kills the integral
tangent vectors is the residue of the trace form with an integral tangent vector. -/
theorem IsReductive.exists_forall_eq_residue (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {θ : tangentSpace k H K⸨X⸩ →+ K}
    (hlin : ∀ (a : K) v, θ ((HahnSeries.C a : K⸨X⸩) • v) = a * θ v)
    (hθ : ∀ v, θ (integral v) = 0) :
    ∃ v : tangentSpace k H K⟦X⟧, ∀ w : tangentSpace k H K⸨X⸩,
      θ w = (V.tangentMat (integral v) * V.tangentMat w).trace.coeff (-1) := by
  let bc (ξ : tangentSpace k H k) : tangentSpace k H K⸨X⸩ :=
    tangentBaseChange (Algebra.ofId k K⸨X⸩) ξ
  have halg (a : k) : algebraMap k K⸨X⸩ a = HahnSeries.ofPowerSeries ℤ K (algebraMap k K⟦X⟧ a) :=
    ((LaurentSeries.ofPowerSeriesAlgHom k K).commutes a).symm
  have hbc (a : k) (ξ : tangentSpace k H k) :
      bc (a • ξ) = (HahnSeries.C (algebraMap k K a) : K⸨X⸩) • bc ξ := by
    refine (tangentBaseChange_smul _ _ _).trans ?_
    rw [Algebra.ofId_apply, halg, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  let φ : tangentSpace k H k →ₗ[k] K⟦X⟧ :=
    { toFun := fun ξ ↦
        PowerSeries.mk fun m ↦ θ ((HahnSeries.single (-(m + 1 : ℤ)) 1 : K⸨X⸩) • bc ξ)
      map_add' := fun v w ↦ by ext; simp [bc, tangentBaseChange_add]
      map_smul' := fun a v ↦ by
        ext m
        simp only [PowerSeries.coeff_mk, RingHom.id_apply, PowerSeries.coeff_smul]
        rw [hbc, smul_comm, hlin, Algebra.smul_def] }
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace hV φ
  refine ⟨v, fun w ↦ ?_⟩
  suffices h : ∀ f : K⸨X⸩, θ (f • w) =
      (V.tangentMat (integral v) * V.tangentMat (f • w)).trace.coeff (-1) by simpa using h 1
  have hw : w ∈ Submodule.span K⸨X⸩ (Set.range bc) := (D.span_tangentBaseChange K⸨X⸩).ge trivial
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, mul_add]
  | smul f x _ hx => exact fun g ↦ by rw [smul_smul]; exact hx _
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    have htr : (V.tangentMat (integral v) * V.tangentMat (bc ξ)).trace =
        HahnSeries.ofPowerSeries ℤ K (φ ξ) := by
      have h : V.tangentMat (bc ξ) =
          ((V.tangentMat ξ).map (algebraMap k K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) :=
        Matrix.ext fun i j ↦ halg _
      have h' : V.tangentMat (integral v) =
          (V.tangentMat v).map (HahnSeries.ofPowerSeries ℤ K) := rfl
      rw [hv, h, h', ← Matrix.map_mul]
      exact (AddMonoidHom.map_trace (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ →+ K⸨X⸩) _).symm
    intro f
    rw [V.tangentMat.map_smul, Matrix.mul_smul, trace_smul, htr, smul_eq_mul]
    exact LaurentSeries.eq_coeff_neg_one_mul
      (F := AddMonoidHom.mk' (fun f ↦ θ (f • bc ξ)) fun f g ↦ by rw [add_smul, map_add])
      (fun a f ↦ (congrArg θ (mul_smul _ _ _)).trans (hlin _ _))
      (fun g ↦ (congrArg θ (integral_smul_ofId g ξ).symm).trans (hθ _)) f

include D in
/-- Dual families for the trace form with coefficients. -/
theorem IsReductive.exists_forall_sum_trace_smul_eq (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) (R : Type*)
    [CommRing R] [Algebra k R] :
    ∃ (m : ℕ) (e f : Fin m → tangentSpace k H k), ∀ w : tangentSpace k H R,
      ∑ i, (V.tangentMat (tangentBaseChange (Algebra.ofId k R) (f i)) * V.tangentMat w).trace •
        tangentBaseChange (Algebra.ofId k R) (e i) = w := by
  obtain ⟨m, e, f, h⟩ := hG.exists_forall_sum_trace_eq hV
  refine ⟨m, e, f, fun w ↦ ?_⟩
  have hw := (D.span_tangentBaseChange R).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx =>
    simp only [map_smul, Matrix.mul_smul, trace_smul, smul_assoc]
    rw [← Finset.smul_sum, hx]
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    have h' (v : tangentSpace k H k) :
        (V.tangentMat (tangentBaseChange (Algebra.ofId k R) v) *
          V.tangentMat (tangentBaseChange (Algebra.ofId k R) ξ)).trace =
        Algebra.ofId k R (V.tangentMat v * V.tangentMat ξ).trace := by
      rw [V.map_tangentMat, V.map_tangentMat]
      refine (congrArg Matrix.trace (Matrix.map_mul (f := Algebra.ofId k R)).symm).trans ?_
      exact (AddMonoidHom.map_trace (Algebra.ofId k R : k →+ R) _).symm
    simp only [h', ← tangentBaseChange_smul]
    rw [← tangentBaseChange_sum, h]

include D in
/-- **Integral tangent vectors.** A tangent vector that has no residue against integral ones is
integral. -/
theorem IsReductive.exists_integral_eq (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {u : tangentSpace k H K⸨X⸩}
    (hu : ∀ w : tangentSpace k H K⟦X⟧,
      (V.tangentMat u * V.tangentMat (integral w)).trace.coeff (-1) = 0) :
    ∃ v : tangentSpace k H K⟦X⟧, integral v = u := by
  obtain ⟨m, e, f, h⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV K⸨X⸩
  have key (i) : ∃ q : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K q =
      (V.tangentMat (tangentBaseChange (Algebra.ofId k K⸨X⸩) (f i)) * V.tangentMat u).trace := by
    refine LaurentSeries.mem_degreeGE_zero_iff.1 fun m hm ↦ ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = -1 - l := ⟨(-1 - m).toNat, by omega⟩
    have h := hu ((PowerSeries.X ^ l : K⟦X⟧) • tangentBaseChange (Algebra.ofId k K⟦X⟧) (f i))
    have hl : (-1 : ℤ) = -1 - l + l := by ring
    rwa [integral_smul_ofId, V.tangentMat.map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      HahnSeries.ofPowerSeries_X_pow, hl, HahnSeries.coeff_single_mul_add, one_mul,
      trace_mul_comm] at h
  choose q hq using key
  refine ⟨∑ i, q i • tangentBaseChange (Algebra.ofId k K⟦X⟧) (e i), ?_⟩
  rw [integral, tangentBaseChange_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (h u)
  rw [← hq]
  exact integral_smul_ofId _ _

end HopfAlgebra
