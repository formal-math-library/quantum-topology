import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.RescaleEuler
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Dominant
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.VacuumChart.LeviWeight
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionDegrees

/-!
# Families of bundles meet finitely many degrees

Let some families of bundles have loci with reductions to a torus of degrees that grow at one simple
root. Then every family of bundles meets finitely many of these loci. If the degree at this root is
large, then the bundles have deformations along negative roots only, among the roots that contain
it.

## Main results

* `SatakeTheory.CoarseFunctor.exists_neg_mem_positiveRoots`
* `SatakeTheory.CoarseFunctor.finite_setOf_meets`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct RightComodule
open HopfAlgebra (adjointCoact adjointComodule antipode IsReductive Pinning PointDerivation)
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open LanglandsSpectral (FamilyAlong)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The degrees where a twist has no first cohomology are bounded below. -/
theorem bddBelow_acyclicDegrees {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k)
    (m : ℤ) :
    BddBelow (acyclicDegrees C m) := by
  obtain ⟨N, hN⟩ := Bundle.exists_le_euler C m
  refine ⟨N, ?_⟩
  rintro _ ⟨K, _, _, L, rfl, hL⟩
  exact hN K L hL

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (D : TwoChartCover X.hom)

include hG in
omit [Algebra.FinitePresentation k H] in
/-- Degrees that are bounded below on the simple roots and large at one of them are large at the
positive roots that contain it. -/
theorem exists_lt_of_mem_positiveRoots {α₀ : Λ} (hα₀ : α₀ ∈ P.simpleRoots) {l : Λ →+ ℤ}
    (hl₀ : 0 < l α₀) (hl : ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) (e N : ℤ) :
    ∃ d₀ : ℤ, ∀ d : Λ →+ ℤ, d₀ ≤ d α₀ → (∀ α ∈ P.simpleRoots, e ≤ d α) →
      ∀ α ∈ P.positiveRoots, l α ≠ 0 → N < d α := by
  classical
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, -, hdeg, -⟩ := P.exists_isPositiveGrading_height hG
  obtain ⟨B, hB⟩ := (P.finite_positiveRoots.image deg).bddAbove
  refine ⟨|l α₀ * (N + |e| * B)| + 1, fun d hd he α hα hlα ↦ not_le.1 fun hN ↦ ?_⟩
  have h (β) (hβ : β ∈ P.simpleRoots) : 0 ≤ l β ∧
      0 ≤ l α₀ * (d β + |e| * deg β) - (d α₀ + |e| * deg α₀) * l β := by
    obtain rfl | hβ₀ := eq_or_ne β α₀
    · exact ⟨hl₀.le, by rw [mul_comm, sub_self]⟩
    · refine ⟨(hl β hβ hβ₀).ge, ?_⟩
      rw [hl β hβ hβ₀, mul_zero, sub_zero]
      refine mul_nonneg hl₀.le ?_
      have h₁ := he β hβ
      have h₂ := neg_abs_le e
      have h₃ := (hdeg β (P.simpleRoots_subset hβ)).1
      nlinarith [abs_nonneg e]
  have h₁ : 0 < l α := (HopfAlgebra.BorelTorus.isDominant_of_simpleRoots hG
    (fun β hβ ↦ (h β hβ).1) α hα).lt_of_ne' hlα
  have h₂ := HopfAlgebra.BorelTorus.isDominant_of_simpleRoots (P := P.toBorelTorus) hG
    (l := l α₀ • (d + |e| • deg) - (d α₀ + |e| * deg α₀) • l)
    (fun β hβ ↦ (h β hβ).2) α hα
  replace h₂ : (d α₀ + |e| * deg α₀) * l α ≤ l α₀ * (d α + |e| * deg α) := sub_nonneg.1 h₂
  have h₃ : d α + |e| * deg α ≤ N + |e| * B :=
    add_le_add hN (mul_le_mul_of_nonneg_left (hB ⟨α, hα, rfl⟩) (abs_nonneg e))
  have h₄ : 0 ≤ |e| * deg α₀ :=
    mul_nonneg (abs_nonneg e) (hdeg α₀ (P.simpleRoots_subset hα₀)).1.le
  have h₅ := le_abs_self (l α₀ * (N + |e| * B))
  have h₆ := abs_nonneg (l α₀ * (N + |e| * B))
  have h₇ := mul_le_mul_of_nonneg_left h₃ hl₀.le
  have h₈ := le_mul_of_one_le_right (show 0 ≤ d α₀ + |e| * deg α₀ by lia) h₁
  lia

include hG in
omit [Algebra.FinitePresentation k H] in
/-- **Rows of a deep bundle.** Let the degrees of a bundle of the torus be bounded below on the
simple roots, and large at one of them. The adjoint rows of weights that contain this root are Čech
differences, unless they belong to negative roots. -/
theorem exists_neg_mem_positiveRoots {α₀ : Λ} (hα₀ : α₀ ∈ P.simpleRoots) {l : Λ →+ ℤ}
    (hl₀ : 0 < l α₀) (hl : ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) (C : TwoChartCurve k) {n : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (e : ℤ) :
    ∃ d₀ : ℤ, ∀ {T : TwoChartTorsor H C k} {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
      (r : FamilyAlong P.torus T U), d₀ ≤ (characterBundle U α₀).euler →
      (∀ α ∈ P.simpleRoots, e ≤ (characterBundle U α).euler) → ∀ {ψ : Λ}, l ψ ≠ 0 →
        ∀ v ∈ weightRows r.hom (fun i j ↦ antipode k (d j i)) ψ, v ∉ LinearMap.range (T.cech _ 0) →
          -ψ ∈ P.positiveRoots ∧ l ψ < 0 := by
  let e₀ := (Bundle.trivial C k).euler
  obtain ⟨d₀, h₀⟩ := exists_lt_of_mem_positiveRoots hG hα₀ hl₀ hl (e - e₀)
    ((Bundle.trivial C k).h1 - e₀)
  refine ⟨d₀ + e₀, fun {T U} r hU₀ hU ψ hψ v hv hv₀ ↦ ?_⟩
  obtain ⟨δ, hδ, -⟩ := exists_degree U
  replace hδ (χ) := hδ k (.id k k) U ⟨.id _⟩ χ
  obtain rfl | h | h := mem_positiveRoots_of_weightRows_ne_bot hG r.hom hd fun h ↦
    hv₀ ((Submodule.mem_bot k).1 (h ▸ hv) ▸ zero_mem _)
  · exact absurd (map_zero l) hψ
  · have h₁ := h₀ δ (le_of_add_le_add_right (hU₀.trans_eq (hδ _)))
      (fun α hα ↦ sub_le_iff_le_add.2 ((hU α hα).trans_eq (hδ α))) ψ h hψ
    exact absurd (mem_range_cech_of_surjective r
      (FDComod.isComatrix_of_coact (M := adjointComodule k H) hd).transpose_antipode
      (Bundle.h1_eq_zero_iff.1 (Bundle.h1_eq_zero_of_lt_euler (hδ ψ ▸ sub_lt_iff_lt_add.1 h₁))) hv)
      hv₀
  · refine ⟨h, (neg_nonneg.1 ?_).lt_of_ne hψ⟩
    rw [← map_neg]
    refine HopfAlgebra.BorelTorus.isDominant_of_simpleRoots hG (fun α hα ↦ ?_) _ h
    obtain rfl | hα₁ := eq_or_ne α α₀
    · exact hl₀.le
    · exact (hl α hα hα₁).ge

include hG in
/-- **Families of bundles meet finitely many degrees.** -/
theorem finite_setOf_meets {α₀ : Λ} (hα₀ : α₀ ∈ P.simpleRoots) {l : Λ →+ ℤ} (hl₀ : l α₀ ≠ 0)
    (hl : ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) {J : Type*}
    {w : J → BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {A : ∀ j, Restriction D (w j)}
    {U : J → TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k}
    {I : ∀ j, Ideal (A j).obj.base} (hI : ∀ j, HasReductionDegrees P.torus l (U j) (I j))
    (hU₀ : ∀ N, {j | (characterBundle (U j) α₀).euler ≤ N}.Finite)
    (hU : ∀ α ∈ P.simpleRoots, BddBelow (Set.range fun j ↦ (characterBundle (U j) α).euler))
    (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    {j | ∃ (y : BunPoint X _) (_ : x ⟶ y) (g : w j ⟶ y), (I j).map g.map.hom ≠ ⊤}.Finite := by
  obtain ⟨n, c, ε, f, a, ha, ha₀, hψ⟩ := exists_isIsolatedWeight hG P hα₀
  have hψ := hψ l hl₀ hl
  obtain ⟨m, hm⟩ := (restriction D x).family.exists_surjective_cech hψ.isComatrix.transpose_antipode
  obtain ⟨N, hN⟩ := bddBelow_acyclicDegrees D.toTwoChartCurve m
  have key (j) (hj : ∃ (y : BunPoint X _) (_ : x ⟶ y) (g : w j ⟶ y), (I j).map g.map.hom ≠ ⊤) :
      N ≤ (characterBundle (U j) (-a.sum fun α n ↦ n • α)).euler := by
    obtain ⟨y, h, g, hg⟩ := hj
    refine hN (hI j hψ ((A j).arrow (restriction D y) g) m hg ?_)
    exact ((restriction D x).hom (restriction D y) h).surjective_cech
      hψ.isComatrix.transpose_antipode (hm m le_rfl)
  -- the degrees of the line bundles
  classical
  let e₀ := (Bundle.trivial D.toTwoChartCurve k).euler
  choose d hd using fun j ↦ (exists_degree (U j)).imp fun _ h ↦ h.1 k (.id k k) (U j) ⟨.id _⟩
  choose! M hM using hU
  let K := e₀ - N - ∑ α ∈ a.support.erase α₀, a α * (M α - e₀)
  refine (hU₀ (|K| + e₀)).subset fun j hj ↦ ?_
  have h := key j hj
  have h₁ : ∑ α ∈ a.support.erase α₀, a α * (M α - e₀) ≤
      ∑ α ∈ a.support.erase α₀, a α * d j α := Finset.sum_le_sum fun α hα ↦
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 (hd j α ▸ hM α (ha (Finset.mem_of_mem_erase hα))
      ⟨j, rfl⟩)) (Nat.cast_nonneg _)
  rw [hd, map_neg, Finsupp.sum, map_sum, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 ha₀)]
    at h
  simp only [map_nsmul, nsmul_eq_mul] at h
  have h₂ : a α₀ * d j α₀ ≤ K := by lia
  refine (hd j α₀).le.trans (add_le_add_left ?_ _)
  obtain h₃ | h₃ := le_total (d j α₀) 0
  · exact h₃.trans (abs_nonneg K)
  · exact (le_mul_of_one_le_left h₃ (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 ha₀))).trans
      (h₂.trans (le_abs_self K))

end SatakeTheory.CoarseFunctor
