/-
Closed Reeb orbits as embedded circles, nondegenerate contact forms and orbit sets.
-/
import Canon.Lemmas.Manifold3.ReebField.Basic
import Canon.Lemmas.Manifold3.ReebFlow
import Canon.Lemmas.Manifold3.ReebReturn
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Embedded Reeb orbits

A closed orbit of the Reeb vector field `R` is a solution of `γ' = R(γ)` on a circle `ℝ / Tℤ`, up to
translation.  A contact form is nondegenerate if no linearised return map of such an orbit, simple
or multiple, has the eigenvalue one.  An orbit set is a finite set of pairs of an embedded orbit and
a positive multiplicity.

## Main results

* `Manifold3.Reeb.isReebOrbit_iff_isEmbedding`: embedded closed orbits are embedded circles.
* `Manifold3.Reeb.range_eq_range_iff`: they have the same image when they differ by a translation.
* `Manifold3.Reeb.isNondegenerateReeb_iff_not_hasEigenvalue`: nondegenerate forms.
* `Manifold3.exists_equiv_isOrbitSet`: orbit sets, and those which are admissible.
-/

universe u

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

variable (α) in
/-- **Orbit sets are finite sets of pairs** of an embedded closed orbit and a positive multiplicity,
with different orbits in different pairs.  They are admissible exactly when the hyperbolic orbits in
them have multiplicity one. -/
theorem exists_equiv_isOrbitSet :
    ∃ e : {m : Set M →₀ ℕ // IsOrbitSet α m} ≃ {s : Finset (Set M × ℕ) //
        InjOn Prod.fst (s : Set (Set M × ℕ)) ∧
          ∀ p ∈ s, (∃ γ T, IsReebOrbit α γ T ∧ range γ = p.1) ∧ 0 < p.2},
      (∀ m C k, (C, k) ∈ (e m).1 ↔ m.1 C = k ∧ k ≠ 0) ∧
        ∀ m, IsAdmissibleOrbitSet α m.1 ↔ ∀ p ∈ (e m).1, IsHyperbolicOrbit α p.1 → p.2 = 1 := by
  classical
  let f (m : {m : Set M →₀ ℕ // IsOrbitSet α m}) : {s : Finset (Set M × ℕ) //
      InjOn Prod.fst (s : Set (Set M × ℕ)) ∧
        ∀ p ∈ s, (∃ γ T, IsReebOrbit α γ T ∧ range γ = p.1) ∧ 0 < p.2} :=
    ⟨m.1.graph, fun p hp q hq h => Prod.ext h (by
      rw [← (Finsupp.mem_graph_iff.1 hp).1, ← (Finsupp.mem_graph_iff.1 hq).1, h]), fun p hp => by
      obtain ⟨h1, h2⟩ := Finsupp.mem_graph_iff.1 hp
      exact ⟨m.2 _ (Finsupp.mem_support_iff.2 (h1 ▸ h2)), h2.bot_lt⟩⟩
  have hf : f.Bijective := by
    refine ⟨fun m m' h => Subtype.ext (Finsupp.graph_injective _ _ (congrArg Subtype.val h)),
      fun ⟨s, hs, hs'⟩ => ?_⟩
    let m : Set M →₀ ℕ := .onFinset (s.image Prod.fst)
      (fun C => if h : ∃ k, (C, k) ∈ s then h.choose else 0) fun C hC => by
        by_contra h
        exact hC (dif_neg fun ⟨k, hk⟩ => h (Finset.mem_image_of_mem Prod.fst hk))
    have h1 : m.graph = s := by
      ext ⟨C, k⟩
      rw [Finsupp.mk_mem_graph_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨?_, (hs' _ h).2.ne'⟩⟩
      · by_cases h : ∃ k, (C, k) ∈ s
        · rw [← h1, show m C = h.choose from dif_pos h]
          exact h.choose_spec
        · exact (h2 (h1 ▸ dif_neg h)).elim
      · have h2 : ∃ k, (C, k) ∈ s := ⟨k, h⟩
        exact (dif_pos h2).trans (congrArg Prod.snd (hs h2.choose_spec h rfl))
    refine ⟨⟨m, fun C hC => (hs' (C, m C) ?_).1⟩, Subtype.ext h1⟩
    rw [← h1]
    exact Finsupp.mk_mem_graph m hC
  refine ⟨.ofBijective f hf, fun m C k => Finsupp.mk_mem_graph_iff, fun m => ?_⟩
  refine ⟨fun h p hp hh => ?_, fun h => ⟨m.2, fun C hC => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Finsupp.mem_graph_iff.1 hp
    exact le_antisymm (h1 ▸ h.2 _ hh) h2.bot_lt
  · by_cases h1 : m.1 C = 0
    · exact h1.trans_le zero_le_one
    · exact (h (C, m.1 C) (Finsupp.mk_mem_graph_iff.2 ⟨rfl, h1⟩) hC).le

namespace Reeb

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Embedded closed orbits** are the embeddings of the circle `ℝ / Tℤ` which solve the equation
`γ' = R(γ)` for the Reeb vector field `R`. -/
theorem isReebOrbit_iff_isEmbedding (hα : IsContactForm o α) {R : (x : M) → TangentSpace (𝓡 3) x}
    (hR : ∀ x, IsReebVector α x (R x)) {γ : ℝ → M} {T : ℝ} :
    IsReebOrbit α γ T ↔ 0 < T ∧ IsMIntegralCurve γ R ∧
      ∃ c : AddCircle T → M, Topology.IsEmbedding c ∧ ∀ t : ℝ, c t = γ t := by
  constructor
  · rintro ⟨hT, hγ, hper, hinj⟩
    have : Fact (0 < T) := ⟨hT⟩
    refine ⟨hT, (funext fun x => eq_field hα (hR x) : R = field hα) ▸ isMIntegralCurve_field hα hγ,
      hper.lift, ?_, fun t => hper.lift_coe t⟩
    have h1 : Continuous hper.lift :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hγ.1.continuous
    refine (h1.isClosedEmbedding fun x y hxy => ?_).isEmbedding
    obtain ⟨s, hs, rfl⟩ := (AddCircle.coe_image_Ico_eq T 0).symm.subset (mem_univ x)
    obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq T 0).symm.subset (mem_univ y)
    rw [zero_add] at hs ht
    exact congrArg _ (hinj hs ht hxy)
  · rintro ⟨hT, hγ, c, hc, hcγ⟩
    have : Fact (0 < T) := ⟨hT⟩
    refine ⟨hT, ⟨fun t => (hγ t).mdifferentiableAt, fun t => ?_⟩, fun t => ?_,
      fun s hs t ht hst => ?_⟩
    · have h1 : ((1 : ℝ →L[ℝ] ℝ).smulRight (R (γ t))) (1 : ℝ) = R (γ t) := one_smul ℝ _
      rw [(hγ t).mfderiv]
      exact h1.symm ▸ hR (γ t)
    · rw [← hcγ, ← hcγ, AddCircle.coe_add_period]
    · rw [← zero_add T] at hs ht
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).1
        (hc.injective ((hcγ s).trans (hst.trans (hcγ t).symm)))

variable [CompactSpace M]

/-- Two embedded closed orbits have the same image exactly when they differ by a translation of the
time.  Then their periods are equal. -/
theorem range_eq_range_iff (hα : IsContactForm o α) {γ γ' : ℝ → M} {T T' : ℝ}
    (hγ : IsReebOrbit α γ T) (hγ' : IsReebOrbit α γ' T') :
    range γ = range γ' ↔ T = T' ∧ ∃ r, ∀ t, γ' t = γ (t + r) := by
  refine ⟨fun h => ?_, fun ⟨_, r, h⟩ => ?_⟩
  · obtain ⟨r, hr⟩ : γ' 0 ∈ range γ := h ▸ mem_range_self 0
    have h1 (t : ℝ) : γ' t = γ (t + r) := by
      have h1 := trajectory_add_eq hα hγ'.2.1 hγ.2.1 hr.symm t
      rwa [zero_add, add_comm r] at h1
    refine ⟨le_antisymm (period_le hγ hγ'.1 fun t => ?_) (period_le hγ' hγ.1 fun t => ?_), r, h1⟩
    · have h2 := hγ'.2.2.1 (t - r)
      rwa [h1, h1, add_right_comm, sub_add_cancel] at h2
    · rw [h1, h1, add_right_comm, hγ.2.2.1]
  · refine Eq.trans ?_ (congrArg range (funext h)).symm
    exact ((Equiv.addRight r).surjective.range_comp γ).symm

/-- **Nondegenerate contact forms.**  The differential of the Reeb flow along a closed orbit, which
may be run through several times, gives an endomorphism `P` of the plane `ξ` of the form.  The form
is nondegenerate exactly when no `P` has the eigenvalue one. -/
theorem isNondegenerateReeb_iff_not_hasEigenvalue (hα : IsContactForm o α) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) :
    IsNondegenerateReeb α ↔ ∀ (γ : ℝ → M) (T : ℝ) (k : ℕ), IsReebOrbit α γ T → 0 < k →
      ∃ (ξ : Submodule ℝ E3) (P : End ℝ ξ), (∀ v, v ∈ ξ ↔ α (γ 0) (fun _ => v) = 0) ∧
        (∀ v : ξ, (P v : E3) = flowDifferential φ (k * T) (γ 0) v) ∧ ¬P.HasEigenvalue 1 := by
  have key {x y : M} (h : x = y) (v : E3) : α x (fun _ => v) = α y fun _ => v := by rw [h]
  constructor
  · rintro ⟨φ', hφ', h⟩ γ T k hγ hk
    obtain rfl := flow_unique hα hφ' hφ
    have h0 : φ' (k * T) (γ 0) = γ 0 := by
      rw [flow_trajectory hα hφ hγ.2.1, add_zero]
      simpa using hγ.2.2.1.nat_mul k 0
    have h1 (v : E3) : α (γ 0) (fun _ => flowDifferential φ' (k * T) (γ 0) v) =
        α (γ 0) fun _ => v :=
      (key h0 _).symm.trans (congrArg (fun β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ =>
        β (γ 0) fun _ => v) (pullback_flow hα.1 hφ (k * T)))
    refine ⟨LinearMap.ker (linearForm (α (γ 0))).toLinearMap,
      (flowDifferential φ' (k * T) (γ 0)).toLinearMap.restrict fun v hv => (h1 v).trans hv,
      fun v => Iff.rfl, fun v => rfl, fun hP => ?_⟩
    obtain ⟨v, hv⟩ := hP.exists_hasEigenvector
    refine hv.2 (Subtype.ext (h (γ 0) _ (mul_pos (Nat.cast_pos.2 hk) hγ.1).ne' h0 v v.2 ?_))
    exact congrArg Subtype.val (hv.apply_eq_smul.trans (one_smul ℝ v))
  · intro h
    -- a fixed vector after a positive time
    have h1 {x : M} {τ : ℝ} (hτ : 0 < τ) (hx : φ τ x = x) {v : E3} (hv : α x (fun _ => v) = 0)
        (hvτ : flowDifferential φ τ x v = v) : v = 0 := by
      have h0 : φ τ x = φ 0 x := hx.trans (hφ.2.1 x).symm
      obtain ⟨T, -, hT⟩ := exists_isReebOrbit hα (hφ.2.2 x) hτ h0
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, k * T = τ := by
        obtain ⟨-, -, c, hc, hcφ⟩ := (isReebOrbit_iff_isEmbedding hα (R := field hα) fun x =>
          (existsUnique_isReebVector hα x).choose_spec.1).1 hT
        obtain ⟨n, rfl⟩ := (AddCircle.coe_eq_zero_iff T).1
          (hc.injective ((hcφ τ).trans (h0.trans (hcφ 0).symm)))
        rw [zsmul_eq_mul] at hτ
        lift n to ℕ using Int.cast_nonneg_iff.1 ((pos_iff_pos_of_mul_pos hτ).2 hT.1).le
        exact ⟨n, by simp⟩
      obtain ⟨ξ, P, hξ, hP, h2⟩ := h _ T k hT (Nat.pos_of_ne_zero fun h => by simp [h] at hτ)
      by_contra hv0
      refine h2 (End.hasEigenvalue_of_hasEigenvector (x := ⟨v, (hξ v).2 ?_⟩)
        ⟨End.mem_eigenspace_iff.2 (Subtype.ext ((hP _).trans ?_)), fun h => hv0 ?_⟩)
      · exact (key (hφ.2.1 x) v).trans hv
      · show flowDifferential φ (k * T) (φ 0 x) v = (1 : ℝ) • v
        rw [hφ.2.1, hvτ, one_smul]
      · exact congrArg Subtype.val h
    refine ⟨φ, hφ, fun x τ hτ hx v hv hvτ => ?_⟩
    rcases hτ.lt_or_gt with hτ | hτ
    · have h2 := flow_trajectory hα hφ (hφ.2.2 x) (-τ) τ
      have h3 := flowDifferential_add hα hφ (-τ) τ x v
      have h4 : flowDifferential φ 0 x v = v := by
        rw [flowDifferential, show φ 0 = id from funext hφ.2.1, mfderiv_id]
        rfl
      rw [hx, neg_add_cancel, hφ.2.1] at h2
      rw [hx, hvτ, neg_add_cancel, h4] at h3
      exact h1 (neg_pos.2 hτ) h2 hv h3.symm
    · exact h1 hτ hx hv hvτ

end Reeb

end Manifold3
