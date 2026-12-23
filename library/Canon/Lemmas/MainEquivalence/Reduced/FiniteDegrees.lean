import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.MainEquivalence.Reduced.BoundedDegrees
import Canon.Lemmas.MainEquivalence.Reduced.CoordinateChange
import Canon.MainEquivalence.BundleDegrees

/-!
# Bundles with finitely many degrees

Bounds for the degrees of the lines of highest weights and values for those of the characters leave
finitely many degrees for reduced Borel forms. For finitely many degrees there is one twist in which
no bundle has first cohomology.

## Main results

* `HopfAlgebra.CellDatum.finite_degrees`
* `HopfAlgebra.CellDatum.exists_forall_surjective_cech`
-/

noncomputable section

universe u

open AlgebraicSet CurveField PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Finitely many degrees** satisfy bounds for the highest weights, the simple roots and the
characters. -/
theorem finite_degrees [Module.Finite ℤ Λ] [Module.Free ℤ Λ] {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ}
    {χ : Fin r → Λ} (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ)) (g : ℕ)
    (θ : b.support → ℤ) (d : Fin r → ℤ) :
    {μ : Λ →+ ℤ | (∀ i ∈ b.support, -(2 * g : ℤ) ≤ μ (D.P.root i)) ∧
      (∀ i, μ ((V i).weight 0) ≤ θ i) ∧ ∀ a, μ (χ a) = d a}.Finite := by
  let e := Module.Free.chooseBasis ℤ Λ
  choose B hB using fun i ↦ exists_forall_abs_degree_le V hχ θ d (2 * g) (e i)
  refine Set.Finite.of_injOn (f := fun μ i ↦ μ (e i)) (t := Set.pi Set.univ fun i ↦
    Set.Icc (-B i) (B i)) (fun μ ⟨h₁, h₂, h₃⟩ i _ ↦ abs_le.1 (hB i μ h₂ h₃ h₁))
    (fun μ _ ν _ h ↦ ?_) (Set.Finite.pi fun i ↦ Set.finite_Icc _ _)
  exact AddMonoidHom.toIntLinearMap_injective (e.ext fun i ↦ congrFun h i)

variable [IsAlgClosed k] [CharZero k] {F : Type u} [Field F] [Algebra k F] [IsCurveField k F]
  [D.P.IsReduced]

/-- **One twist for finitely many degrees**: no bundle with these degrees has first cohomology in
it. -/
theorem exists_forall_surjective_cech {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {S : Set (Λ →+ ℤ)} (hS : S.Finite) :
    ∃ m : ℤ, ∀ {L : Type u} [CommRing L] [HopfAlgebra k L] (φ : H →ₐc[k] L)
      (W : TwoChartTorsor L C k) (μ : Λ →+ ℤ), μ ∈ S → D.HasDegrees b φ ψ W μ →
        Function.Surjective (W.cech (fun i j ↦ φ (c i j)) m) := by
  obtain ⟨V, A, -, hV⟩ := exists_weightRep_conjugate D.torus hc htop
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hδ := (poleDivisor_spec (k := k) hψ.transcendental).2.2
  obtain ⟨B, hB⟩ := (hS.prod (Set.finite_univ (α := Fin n))).image
    (fun μp ↦ μp.1 (V.χ μp.2)) |>.bddAbove
  refine ⟨max (2 * genus k F + B) 0, fun {L} _ _ φ W μ hμ ↦ ?_⟩
  rintro ⟨w, β, m, rfl, hm⟩
  have hV' : Matrix.of (fun i j ↦ φ (c i j)) * (A : Matrix (Fin n) (Fin n) k).map (algebraMap k L) =
      (A : Matrix (Fin n) (Fin n) k).map (algebraMap k L) * Matrix.of fun i j ↦ φ (V.c i j) := by
    have h : (Matrix.of c) * (A : Matrix (Fin n) (Fin n) k).map (algebraMap k H) =
        (A : Matrix (Fin n) (Fin n) k).map (algebraMap k H) * Matrix.of V.c := by
      rw [hV, mul_assoc, ← Matrix.map_mul, A.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
        mul_one]
    have h' : ((A : Matrix (Fin n) (Fin n) k).map (algebraMap k H)).map φ =
        (A : Matrix (Fin n) (Fin n) k).map (algebraMap k L) :=
      Matrix.ext fun i j ↦ (φ : H →ₐ[k] L).commutes _
    have h'' := congrArg (Matrix.map · φ) h
    simp only [Matrix.map_mul, h'] at h''
    exact h''
  refine W.surjective_cech_of_mul_eq hV' A.mul_inv ?_
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  let a (p) := D.P.toLinearMap (V.χ p) r
  obtain ⟨B', hB'⟩ := Finite.bddAbove_range a
  have ha (p) : a p ≤ B' := hB' ⟨p, rfl⟩
  have hentry (x : Place k F) {p q} (h : a p ≤ a q) : pointHom (m x) (φ (V.c p q)) =
      (1 : Matrix (Fin n) (Fin n) F) p q * β.torus x (ofAdd (V.χ q)) := by
    refine (congrArg (pointHom · (V.c p q)) (hm x).1).trans ?_
    rw [β.pointHom_point V.isComatrix V.torus_c, D.pointMatrix_apply_of_le V.torus_c V.isComatrix hr
      (β.unipotent_mem x) h]
  refine TwoChartTorsor.surjective_cech_of_triangular hψ
    (LanglandsSpectral.isComatrix_comp φ V.isComatrix) (fun x ↦ (hm x).2)
    (deg := fun p ↦ (B' - a p).toNat) (fun x p q hpq ↦ ?_) fun p ↦ ?_
  · by_contra hn
    rw [not_or, not_lt] at hn
    have := ha p
    have := ha q
    rw [hentry x (by omega), Matrix.one_apply_ne hn.1, zero_mul] at hpq
    exact hpq rfl
  · simp only [hentry _ le_rfl, Matrix.one_apply_eq, one_mul]
    have h1 : β.degree (V.χ p) = -∑ᶠ x, ord x (β.torus x (ofAdd (V.χ p))) := rfl
    have h2 : β.degree (V.χ p) ≤ B := hB ⟨(β.degree, p), ⟨hμ, Set.mem_univ p⟩, rfl⟩
    have h3 := le_mul_of_one_le_right (le_max_right (2 * (genus k F : ℤ) + B) 0) hδ
    linarith [le_max_left (2 * (genus k F : ℤ) + B) 0]

end HopfAlgebra.CellDatum

end
