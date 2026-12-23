/-
The classes of a disjoint union and its relative torsion.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PhaseGluing
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.SequenceExistence
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.TorsionProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionSpace
import Canon.FieldTheoryResults.BVBFV.TorsionFactor

/-!
# The classes and the torsion of a disjoint union

The classes relative to `∂₁M` of a disjoint union are the pairs of classes of the pieces.  Along
an empty seam the sequence of the gluing splits, so the relative torsion is the product of those
of the pieces in the union of their bases, and so is the torsion factor.

## Main definitions

* `QuantisationTheory.BVBFV.Union.classEquiv`: the classes of the union as pairs.
* `QuantisationTheory.BVBFV.Union.unionBasis`: the union of bases of the pieces.

## Main results

* `QuantisationTheory.BVBFV.Union.isRelativeTorsion_eq_mul`: the torsions multiply.
* `QuantisationTheory.BVBFV.Union.isTorsionFactor_mul`: the torsion factors multiply.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module Set Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]

/-- The classes on the union and their restrictions to the pieces. -/
theorem exists_classEquiv (q : ℕ) :
    ∃ E : P.cohomologyA q ≃ₗ[ℝ] P₁.cohomologyA q × P₂.cohomologyA q,
      ∀ (α : P.closedA q) (α₁ : P₁.closedA q) (α₂ : P₂.closedA q),
        α₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
        α₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
        E (P.classA q α) = (P₁.classA q α₁, P₂.classA q α₂) := by
  obtain ⟨res₁, r₁, hres₁, hr₁⟩ := G.exists_restrictionA q
  obtain ⟨res₂, r₂, hres₂, hr₂⟩ := exists_restrictionA_right G q
  have hE : ∀ α : P.closedA q,
      (r₁.prod r₂) (P.classA q α) = (P₁.classA q (res₁ α), P₂.classA q (res₂ α)) := fun α =>
    Prod.ext (hr₁ α) (hr₂ α)
  refine ⟨LinearEquiv.ofBijective (r₁.prod r₂) ⟨?_, ?_⟩, fun α α₁ α₂ h₁ h₂ => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨α, rfl⟩ := classA_surjective P q x
    rw [hE, Prod.mk_eq_zero] at hx
    exact (classA_eq_zero_iff G α (hres₁ α) (hres₂ α)).2 hx
  · rintro ⟨x, y⟩
    obtain ⟨α, rfl⟩ := classA_surjective P₁ q x
    obtain ⟨β, rfl⟩ := classA_surjective P₂ q y
    refine ⟨P.classA q (unionClosedA G α β), (hE _).trans ?_⟩
    rw [show res₁ (unionClosedA G α β) = α from
        Subtype.ext (Subtype.ext ((hres₁ _).trans (pullback_left_unionForm G _ _))),
      show res₂ (unionClosedA G α β) = β from
        Subtype.ext (Subtype.ext ((hres₂ _).trans (pullback_right_unionForm G _ _)))]
  · have e₁ : α₁ = res₁ α := Subtype.ext (Subtype.ext (h₁.trans (hres₁ α).symm))
    have e₂ : α₂ = res₂ α := Subtype.ext (Subtype.ext (h₂.trans (hres₂ α).symm))
    subst e₁ e₂
    exact (LinearEquiv.ofBijective_apply _ _).trans (hE α)

/-- The classes of the union as pairs of classes of the pieces. -/
def classEquiv (q : ℕ) : P.cohomologyA q ≃ₗ[ℝ] P₁.cohomologyA q × P₂.cohomologyA q :=
  (exists_classEquiv G q).choose

/-- The pair of a class is that of its restrictions. -/
theorem classEquiv_classA {q : ℕ} (α : P.closedA q) (α₁ : P₁.closedA q) (α₂ : P₂.closedA q)
    (h₁ : α₁.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (h₂ : α₂.1.1 = Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) :
    classEquiv G q (P.classA q α) = (P₁.classA q α₁, P₂.classA q α₂) :=
  (exists_classEquiv G q).choose_spec α α₁ α₂ h₁ h₂

/-- The union of bases of the classes of the pieces. -/
def unionBasis {q : ℕ} {ι₁ ι₂ : Type} (b₁ : Basis ι₁ ℝ (P₁.cohomologyA q))
    (b₂ : Basis ι₂ ℝ (P₂.cohomologyA q)) : Basis (ι₁ ⊕ ι₂) ℝ (P.cohomologyA q) :=
  (b₁.prod b₂).map (classEquiv G q).symm

/-- A member from the first piece. -/
theorem classEquiv_unionBasis_inl {q : ℕ} {ι₁ ι₂ : Type} (b₁ : Basis ι₁ ℝ (P₁.cohomologyA q))
    (b₂ : Basis ι₂ ℝ (P₂.cohomologyA q)) (i : ι₁) :
    classEquiv G q (unionBasis G b₁ b₂ (Sum.inl i)) = (b₁ i, 0) := by
  simp [unionBasis, Basis.prod_apply]

/-- A member from the second piece. -/
theorem classEquiv_unionBasis_inr {q : ℕ} {ι₁ ι₂ : Type} (b₁ : Basis ι₁ ℝ (P₁.cohomologyA q))
    (b₂ : Basis ι₂ ℝ (P₂.cohomologyA q)) (i : ι₂) :
    classEquiv G q (unionBasis G b₁ b₂ (Sum.inr i)) = (0, b₂ i) := by
  simp [unionBasis, Basis.prod_apply]

/-- The first map of the sequence of the gluing extends a class by zero. -/
theorem classEquiv_extension {a b δ aR bR δR} (hG : IsGluingSequence G a b δ aR bR δR) {q : ℕ}
    (y : P₂.cohomologyA q) : classEquiv G q (aR q y) = (0, y) := by
  obtain ⟨α, rfl⟩ := classA_surjective P₂ q y
  have hu : classEquiv G q (P.classA q (unionClosedA G 0 α)) = (0, P₂.classA q α) :=
    (classEquiv_classA G _ 0 α (pullback_left_unionForm G _ _).symm
      (pullback_right_unionForm G _ _).symm).trans (by rw [map_zero])
  rw [← hu]
  refine congrArg _ (sub_eq_zero.1 ?_)
  by_cases hq : q ≤ n + 1
  · refine eq_zero_of_classPairing_left P (q := n + 1 - q) (by omega) _ fun z => ?_
    obtain ⟨β, rfl⟩ := classB_surjective P _ z
    obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionB (n + 1 - q)
    rw [map_sub, hG.adjoint q _ (by omega) β (res β) (hres β), classPairing_apply,
      classPairing_apply, sub_eq_zero, G.wedgeIntegral_eq_add β.1.2.1 (unionClosedA G 0 α).1.2.1,
      hres β]
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (congrArg _ (pullback_left_unionForm G _ _))
      (congrArg _ (pullback_right_unionForm G _ _))).symm
    exact ((congrArg (· + _) (wedgeIntegral_zero_right P₁ _)).trans (zero_add _)).symm
  · have := _root_.BVBFV.subsingleton_cohomologyA P (not_le.1 hq)
    exact Subsingleton.elim _ _

/-- **The torsions of the pieces multiply.** -/
theorem isRelativeTorsion_eq_mul {k₁ k₂ k : ℕ → ℕ}
    (h₁ : ∀ q, Basis (Fin (k₁ q)) ℝ (P₁.cohomologyA q))
    (h₂ : ∀ q, Basis (Fin (k₂ q)) ℝ (P₂.cohomologyA q))
    (e : ∀ q, Fin (k₁ q) ⊕ Fin (k₂ q) ≃ Fin (k q)) {t₁ t₂ t₀ : ℝ}
    (ht₁ : IsRelativeTorsion P₁ h₁ t₁) (ht₂ : IsRelativeTorsion P₂ h₂ t₂)
    (ht₀ : IsRelativeTorsion P (fun q => (unionBasis G (h₁ q) (h₂ q)).reindex (e q)) t₀) :
    t₀ = t₁ * t₂ := by
  obtain ⟨a, b, δ, aR, bR, δR, hG⟩ := exists_isGluingSequence G
  let s : ∀ q, Fin (k₂ q) ⊕ Fin (k₁ q) ≃ Fin (k₁ q) ⊕ Fin (k₂ q) := fun q => Equiv.sumComm _ _
  let bA : ∀ q, Basis (Fin 0 ⊕ Fin (k₂ q)) ℝ (P₂.cohomologyA q) := fun q =>
    (h₂ q).reindex (Equiv.emptySum (Fin 0) (Fin (k₂ q))).symm
  let bC : ∀ q, Basis (Fin (k₁ q) ⊕ Fin 0) ℝ (P₁.cohomologyA q) := fun q =>
    (h₁ q).reindex (Equiv.sumEmpty (Fin (k₁ q)) (Fin 0)).symm
  let bB : ∀ q, Basis (Fin (k₂ q) ⊕ Fin (k₁ q)) ℝ (P.cohomologyA q) := fun q =>
    (unionBasis G (h₁ q) (h₂ q)).reindex (s q).symm
  have hbR : ∀ q x, bR q x = (classEquiv G q x).1 := fun q x => by
    obtain ⟨α, rfl⟩ := classA_surjective P q x
    obtain ⟨res₁, r₁, hres₁, -⟩ := G.exists_restrictionA q
    obtain ⟨res₂, r₂, hres₂, -⟩ := exists_restrictionA_right G q
    rw [classEquiv_classA G α _ _ (hres₁ α) (hres₂ α)]
    exact hG.restriction q α (res₁ α) (hres₁ α)
  have hδ : ∀ q x, δR q x = 0 := fun q x => LinearMap.mem_ker.1 <| by
    rw [← hG.exact_fst_real]
    exact ⟨(classEquiv G q).symm (x, 0), by rw [hbR, LinearEquiv.apply_symm_apply]⟩
  refine hG.torsion_eq_mul (r := fun _ => 0) (s := k₂) (t := k₁) rfl bA bB bC
    (fun q i => i.elim0) (fun q i => ?_) (fun q i => ?_) (fun q i => ?_) (fun q i => hδ q _)
    (fun q i => i.elim0) (fun q => Equiv.sumEmpty (Fin (k₁ q)) (Fin 0))
    (fun q => Equiv.emptySum (Fin 0) (Fin (k₂ q))) (fun q => (s q).trans (e q)) ?_ ?_ ?_
  · refine (classEquiv G q).injective ?_
    simp only [bA, bB, s, Basis.reindex_apply, Equiv.symm_symm, Equiv.emptySum_apply_inr,
      Equiv.sumComm_apply, Sum.swap_inl, classEquiv_extension G hG, classEquiv_unionBasis_inr]
  · rw [hbR]
    simp [bB, s, classEquiv_unionBasis_inr]
  · rw [hbR]
    simp [bB, bC, s, classEquiv_unionBasis_inl]
  · convert ht₁ using 1
    funext q
    exact Basis.eq_of_apply_eq fun i => by simp [bC]
  · convert ht₂ using 1
    funext q
    exact Basis.eq_of_apply_eq fun i => by simp [bA]
  · convert ht₀ using 1
    funext q
    exact Basis.eq_of_apply_eq fun i => by simp [bB, s]

omit [IsEmpty G.S] in
/-- A basis of classes relative to `∂₁M` has a dual basis of those relative to `∂₂M`. -/
theorem exists_dualBasis (gf : GaugeFixing P) (p : Fin (n + 2)) {k : ℕ}
    (b : Basis (Fin k) ℝ (P.cohomologyA p)) :
    ∃ b' : Basis (Fin k) ℝ (P.cohomologyB (n + 1 - p)), ∀ i j,
      P.wedgeIntegral (gf.repB _ (b' i)).1.1 (gf.repA _ (b j)).1.1 = if i = j then 1 else 0 := by
  have hp : (n + 1 - (p : ℕ)) + p = n + 1 := by have := p.2; omega
  have := P.finiteDimensional_cohomologyB (n + 1 - p)
  have hperf : (classPairing P p (n + 1 - p)).IsPerfPair :=
    .of_injective ((injective_iff_map_eq_zero _).2 fun y hy =>
        eq_zero_of_classPairing_right P hp y fun x => LinearMap.congr_fun hy x)
      ((injective_iff_map_eq_zero _).2 fun x hx =>
        eq_zero_of_classPairing_left P hp x fun y => LinearMap.congr_fun hx y)
  choose v hv using fun i => hperf.bijective_left.2 (b.coord i)
  have hdual : ∀ i j, classPairing P p (n + 1 - p) (v i) (b j) = if i = j then 1 else 0 :=
    fun i j => by rw [hv]; simp [Finsupp.single_apply, eq_comm]
  obtain ⟨b', hb'⟩ := exists_basis_of_dual _ b hdual fun y hy =>
    eq_zero_of_classPairing_right P hp y fun x => LinearMap.congr_fun hy x
  exact ⟨b', fun i j => by
    rw [← classPairing_apply, gf.classA_repA, gf.classB_repB, hb', hdual]⟩

/-- **The torsion factors of cohomological residual fields multiply** in the union of the
coordinates. -/
theorem isTorsionFactor_mul
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} {c₁ : ResidualBases gf₁}
    {c₂ : ResidualBases gf₂} {c : ResidualBases gf}
    (e : ∀ p, Fin (c₁.rank p) ⊕ Fin (c₂.rank p) ≃ Fin (c.rank p))
    (hc : ∀ p x, c.basisA p (e p x) = unionBasis G (c₁.basisA p) (c₂.basisA p) x)
    {N : ℕ} {κ₁ κ₂ : LaurentSeries ℂ} (h₁ : FieldTheoryResults.BVBFV.IsTorsionFactor c₁ N κ₁)
    (h₂ : FieldTheoryResults.BVBFV.IsTorsionFactor c₂ N κ₂) :
    FieldTheoryResults.BVBFV.IsTorsionFactor c N (κ₁ * κ₂) := by
  obtain ⟨k₁, b₁, t₁, hb₁, ht₁, rfl⟩ := h₁
  obtain ⟨k₂, b₂, t₂, hb₂, ht₂, rfl⟩ := h₂
  choose e₁ hb₁ using hb₁
  choose e₂ hb₂ using hb₂
  let k : ℕ → ℕ := fun q => k₁ q + k₂ q
  let σ : ∀ q, Fin (k₁ q) ⊕ Fin (k₂ q) ≃ Fin (k q) := fun q =>
    if hq : q < n + 2 then
      ((finCongr (e₁ ⟨q, hq⟩)).sumCongr (finCongr (e₂ ⟨q, hq⟩))).trans <| (e ⟨q, hq⟩).trans <|
        finCongr (show c.rank ⟨q, hq⟩ = k q by
          rw [← Fintype.card_fin (c.rank ⟨q, hq⟩), ← Fintype.card_congr (e ⟨q, hq⟩)]
          simp [k, e₁ ⟨q, hq⟩, e₂ ⟨q, hq⟩])
    else finSumFinEquiv
  let b : ∀ q, Basis (Fin (k q)) ℝ (P.cohomologyA q) := fun q =>
    (unionBasis G (b₁ q) (b₂ q)).reindex (σ q)
  obtain ⟨t, ht⟩ := htorsion k b
  refine ⟨k, b, t, fun p => ⟨?_, fun j => ?_⟩, ht, ?_⟩
  · rw [← Fintype.card_fin (c.rank p), ← Fintype.card_congr (e p)]
    simp [k, e₁ p, e₂ p]
  · simp only [b, σ, dif_pos p.2, Basis.reindex_apply]
    obtain ⟨x, hx⟩ : ∃ x, j = σ p x := ⟨(σ p).symm j, by simp⟩
    subst hx
    simp only [σ, dif_pos p.2, Equiv.symm_apply_apply]
    refine Eq.trans ?_ ((hc p (x.map (Fin.cast (e₁ p)) (Fin.cast (e₂ p)))).symm.trans
      (congrArg (c.basisA p) (Fin.ext ?_)))
    · rcases x with x | x <;> simp [unionBasis, Basis.prod_apply, hb₁, hb₂]
    · rcases x with x | x <;> simp
  · have hphase : phase (n + 1) 1 k₁ * phase (n + 1) 1 k₂ = phase (n + 1) 1 k := by
      simpa using phase_mul_phase (k₁ := k₁) (k₂ := k₂) (k := k) (r := fun _ => 0) (d := n + 1)
        (fun j _ => by simp [k]) rfl one_pos
    have horder : FieldTheoryResults.BVBFV.torsionOrder (n + 1) k₁ + FieldTheoryResults.BVBFV.torsionOrder (n + 1) k₂ =
        FieldTheoryResults.BVBFV.torsionOrder (n + 1) k := by
      simp [FieldTheoryResults.BVBFV.torsionOrder, k, mul_add, Finset.sum_add_distrib]
    rw [HahnSeries.single_mul_single, ← mul_add, horder, ← mul_pow,
      isRelativeTorsion_eq_mul G b₁ b₂ σ ht₁ ht₂ ht, ← hphase]
    push_cast
    congr 2
    ring

end QuantisationTheory.BVBFV.Union
