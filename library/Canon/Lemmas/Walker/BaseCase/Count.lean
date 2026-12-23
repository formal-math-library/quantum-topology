/-
For integral homology spheres the irreducible count does not depend on the isotopy.
-/
import Canon.Lemmas.Walker.BaseCase.Central
import Canon.Lemmas.Walker.BaseCase.Meetings
import Canon.Lemmas.Walker.Exchange.CompactNumber

/-!
# Independence of the isotopy for integral homology spheres

Let `j₁` and `j₂` map the group `Γ` of a closed surface to the free groups `G₁` and `G₂` of the two
handlebodies of a Heegaard splitting of an integral homology sphere.  Then only the trivial
representation is a reducible one that extends to both handlebodies, and no irreducible ones are
near it, for any isotopy that fixes the reducible representations.  So the irreducible ones stay in
a compact set, and their number does not change.

## Main results

* `ComparisonTheorems.Walker.eq_one_of_surjective_abelianization`
* `ComparisonTheorems.Walker.exists_isotopy_intersectionNumber_eq`
-/

open Matrix SU2Rep Topology Filter Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

section Groups

variable {Γ G₁ G₂ H : Type*} [Group Γ] [Group G₁] [Group G₂] [Group H] {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}

/-- A homomorphism whose values commute takes the same value at two elements with the same class in
the abelianisation. -/
theorem map_eq_of_abelianization_eq {G : Type*} [Group G] {v : G →* H}
    (hv : ∀ a b, v a * v b = v b * v a) {a b : G} (h : Abelianization.of a = Abelianization.of b) :
    v a = v b := by
  have hle : commutator G ≤ v.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hv a b
  have h1 : a⁻¹ * b ∈ commutator G := QuotientGroup.eq.1 h
  have h2 := MonoidHom.mem_ker.1 (hle h1)
  rw [map_mul, map_inv] at h2
  exact inv_mul_eq_one.1 h2

/-- If `Γ` maps onto the product of the abelianisations of `G₁` and `G₂`, two homomorphisms of these
groups with commuting values that agree on `Γ` are trivial. -/
theorem eq_one_of_surjective_abelianization
    (hab : Surjective fun γ => (Abelianization.of (j₁ γ), Abelianization.of (j₂ γ)))
    {v : G₁ →* H} {w : G₂ →* H} (hv : ∀ a b, v a * v b = v b * v a)
    (hw : ∀ a b, w a * w b = w b * w a) (h : v.comp j₁ = w.comp j₂) : v = 1 ∧ w = 1 := by
  constructor
  · refine MonoidHom.ext fun y => ?_
    obtain ⟨γ, hγ⟩ := hab (Abelianization.of y, Abelianization.of 1)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hγ
    rw [← map_eq_of_abelianization_eq hv h1]
    exact (DFunLike.congr_fun h γ).trans ((map_eq_of_abelianization_eq hw h2).trans (map_one w))
  · refine MonoidHom.ext fun y => ?_
    obtain ⟨γ, hγ⟩ := hab (Abelianization.of 1, Abelianization.of y)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hγ
    rw [← map_eq_of_abelianization_eq hw h2]
    exact (DFunLike.congr_fun h γ).symm.trans
      ((map_eq_of_abelianization_eq hv h1).trans (map_one v))

/-- The values of a reducible representation commute. -/
theorem commute_of_not_isIrreducible {σ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : ¬SU2Rep.IsIrreducible σ) (a b : Γ) : σ a * σ b = σ b * σ a :=
  by_contra fun h => hσ ((forall_invariant_iff_exists_not_commute σ).2 ⟨a, b, h⟩)

/-- The trivial representation is reducible. -/
theorem not_isIrreducible_one : ¬SU2Rep.IsIrreducible (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  fun h => by
    obtain ⟨a, b, hab⟩ := (forall_invariant_iff_exists_not_commute _).1 h
    exact hab rfl

/-- A representation that becomes irreducible when restricted is irreducible. -/
theorem isIrreducible_of_comp {σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : SU2Rep.IsIrreducible (σ.comp j₁)) : SU2Rep.IsIrreducible σ := by
  obtain ⟨a, b, hab⟩ := (forall_invariant_iff_exists_not_commute _).1 h
  exact (forall_invariant_iff_exists_not_commute σ).2 ⟨j₁ a, j₁ b, hab⟩

end Groups

variable {Γ G : Type*} [Group Γ] [Group G]
  {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A smooth family of maps of representations is continuous. -/
theorem continuous_of_smoothFamily
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q) :
    Continuous fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) => f z.1 z.2 := by
  refine continuousOn_univ.1 (continuousOn_of_entries fun γ p q => Continuous.continuousOn ?_)
  obtain ⟨k, δ, F, hF, h⟩ := hf γ
  have hc : Continuous fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) =>
      F (z.1, fun i p q => (z.2 (δ i)).1 p q) :=
    hF.continuous.comp (continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun p =>
      continuous_pi fun q => ((continuous_subtype_val.comp
        ((continuous_hom_apply (δ i)).comp continuous_snd)).matrix_elem p q)))
  simp only [h] at hc
  exact continuous_pi_iff.1 (continuous_pi_iff.1 hc p) q

/-- A family of maps of representations that commute with conjugation and preserve irreducibility
induces maps of irreducible classes. -/
theorem exists_classFamily (hconj : ∀ t k σ, f t (conj k σ) = conj k (f t σ))
    (hirr : ∀ t σ, SU2Rep.IsIrreducible σ → SU2Rep.IsIrreducible (f t σ)) :
    ∃ F : ℝ × irreducibleLocus G → irreducibleLocus Γ,
      ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
        (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ) := by
  refine ⟨fun z => ⟨RepSpace.mk (f z.1 z.2.2.choose), _, rfl, hirr _ _ z.2.2.choose_spec.2⟩,
    fun t σ hσ => ?_⟩
  obtain ⟨k, hk⟩ := Quotient.exact hσ.choose_spec.1
  exact Quotient.sound (s := conjSetoid Γ) ⟨k, (hconj t k _).symm.trans (congrArg (f t) hk)⟩

/-- If a continuous family of maps pulls compact sets back to compact sets, each of them is
proper. -/
theorem isProperMap_of_isCompact_setOf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [WeaklyLocallyCompactSpace Y] {F : ℝ × X → Y} {T : Set ℝ} (hF : Continuous F)
    (h : ∀ S, IsCompact S → IsCompact {z : ℝ × X | z.1 ∈ T ∧ F z ∈ S}) {t : ℝ} (ht : t ∈ T) :
    IsProperMap fun x => F (t, x) :=
  have hc : Continuous fun x => F (t, x) := hF.comp (continuous_const.prodMk continuous_id)
  isProperMap_iff_isCompact_preimage.2 ⟨hc, fun S hS =>
    ((h S hS).image continuous_snd).of_isClosed_subset (hS.isClosed.preimage hc) fun x hx =>
      ⟨(t, x), ⟨ht, hx⟩, rfl⟩⟩

section Count

variable {g : ℕ} {G₁ G₂ : Type*} [Group G₁] [Group G₂] [HasTraceCharts G₁ (3 * g - 3)]
  [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)] {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Independence of the isotopy.**  Let `f t` move the representations of `Γ` that come from `G₁`,
with the reducible ones fixed.  If only the trivial homomorphisms of `Γ` to abelian groups come from
both `G₁` and `G₂`, the intersection number with the representations that come from `G₂` at the time
`1` is that at the time `0`, where a compactly supported isotopy `η` makes the intersection
transverse and finite. -/
theorem exists_isotopy_intersectionNumber_eq (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hab : Surjective fun γ => (Abelianization.of (j₁ γ), Abelianization.of (j₂ γ)))
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hconj : ∀ t k σ, f t (conj k σ) = conj k (f t σ))
    (hred : ∀ t σ, ¬SU2Rep.IsIrreducible σ → f t σ = σ.comp j₁)
    (hirr : ∀ t σ, SU2Rep.IsIrreducible σ → SU2Rep.IsIrreducible (f t σ))
    (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ))
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (r₁ ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f 1 σ))
    (hr₂ : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (r₂ ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (τ.comp j₂))
    (h₁ : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    ∃ (r₀ : irreducibleLocus G₁ → irreducibleLocus Γ)
      (η : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      (∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
        (r₀ ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f 0 σ)) ∧
      Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) η ∧
      Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (η 1 ∘ r₀) r₂ ∧
      {p : irreducibleLocus G₁ × irreducibleLocus G₂ | η 1 (r₀ p.1) = r₂ p.2}.Finite ∧
      Manifold.intersectionNumber o₁ o₂ oS (η 1 ∘ r₀) r₂ =
        Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := Γ)
  have := Manifold.locallyCompact_of_finiteDimensional (M := irreducibleLocus Γ) (𝓡 (6 * g - 6))
  obtain ⟨F, hF⟩ := exists_classFamily hconj hirr
  have hF₁ : (fun a => F (1, a)) = r₁ := by
    funext ⟨a, σ, ha, hσ⟩
    subst ha
    exact Subtype.ext ((hF 1 σ _).trans (hr₁ σ _).symm)
  have hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
        ∀ (t : ℝ) (τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ),
          F (t, fun i p q => (τ (δ i)).1 p q) = fun p q => ((τ.comp j₂) γ).1 p q := fun γ =>
    ⟨1, fun _ => j₂ γ, fun z => z.2 0, (contDiff_apply _ _ 0).comp contDiff_snd, fun _ _ => rfl⟩
  have hirr₂ : ∀ τ, SU2Rep.IsIrreducible τ → SU2Rep.IsIrreducible (τ.comp j₂) := fun τ hτ =>
    mk_mem_irreducibleLocus_iff.1 (hr₂ τ (mk_mem_irreducibleLocus_iff.2 hτ) ▸ (r₂ _).2)
  obtain ⟨K, hK, hFK⟩ := exists_isCompact_meetings (f := f) (h := fun _ τ => τ.comp j₂) (F := F)
    (H := fun z => r₂ z.2) (continuous_of_smoothFamily hf) (continuous_of_smoothFamily hh)
    (fun _ _ _ => rfl) hF (fun _ => hr₂) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun t _ σ τ he hn => by
      have hσ : ¬SU2Rep.IsIrreducible σ := fun hσ =>
        hn ⟨hσ, isIrreducible_of_comp (he ▸ hirr t σ hσ)⟩
      have hτ : ¬SU2Rep.IsIrreducible τ := fun hτ => hσ (isIrreducible_of_comp (j₁ := j₁)
        (hred t σ hσ ▸ he ▸ hirr₂ τ hτ))
      obtain ⟨rfl, rfl⟩ := eq_one_of_surjective_abelianization hab (commute_of_not_isIrreducible hσ)
        (commute_of_not_isIrreducible hτ) ((hred t σ hσ).symm.trans he)
      filter_upwards [eventually_eq_one_of_meeting x₁ x₂ hf hred (fun v w hvw =>
        eq_one_of_surjective_abelianization hab (fun a b => mul_comm _ _) (fun a b => mul_comm _ _)
          hvw) t] with z hz hez hirr
      exact not_isIrreducible_one ((hz hez).1 ▸ hirr.1)
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (3 * g - 3))) (𝓡 (6 * g - 6)) ∞ F :=
    contMDiff_classes (hasTangentCharts_of_freeGroupBasis x₁) hf hF
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (3 * g - 3))) (𝓡 (6 * g - 6)) ∞
      fun z : ℝ × irreducibleLocus G₂ => r₂ z.2 :=
    contMDiff_classes (hasTangentCharts_of_freeGroupBasis x₂) hh fun _ => hr₂
  have hFp : ∀ S, IsCompact S → IsCompact {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ F z ∈ S} := fun S hS =>
    isCompact_setOf_mem_of_family (continuous_of_smoothFamily hf) (fun t σ h => by_contra fun hσ =>
      hσ (isIrreducible_of_comp (j₁ := j₁) (hred t σ hσ ▸ h))) hF isCompact_Icc hS
  have hGp : ∀ S, IsCompact S →
      IsCompact {z : ℝ × irreducibleLocus G₂ | z.1 ∈ Icc (0 : ℝ) 1 ∧ r₂ z.2 ∈ S} := fun S hS =>
    isCompact_setOf_mem_of_family (f := fun _ τ => τ.comp j₂) (continuous_of_smoothFamily hh)
      (fun _ _ => isIrreducible_of_comp) (fun _ => hr₂) isCompact_Icc hS
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact {p : irreducibleLocus G₁ × irreducibleLocus G₂ | F (t, p.1) = r₂ p.2} := fun t ht =>
    hK.of_isClosed_subset (isClosed_eq
      (hFs.continuous.comp (continuous_const.prodMk continuous_fst))
      (hGs.continuous.comp (continuous_const (y := (0 : ℝ)).prodMk continuous_snd)))
      fun p hp => hFK t ht p.1 p.2 hp
  have hF' : ∀ t, ContMDiff (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) ∞ fun a => F (t, a) := fun t =>
    hFs.comp (contMDiff_const.prodMk contMDiff_id)
  have hG' : ContMDiff (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) ∞ r₂ :=
    hGs.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG'' : IsProperMap r₂ := isProperMap_of_isCompact_setOf (F := fun z => r₂ z.2) hGs.continuous
    hGp h0
  subst hF₁
  have hF₀ : IsProperMap fun a => F (0, a) :=
    isProperMap_of_isCompact_setOf hFs.continuous hFp h0
  obtain ⟨η, hη, ht, hfin⟩ := Published5.exists_isotopy_transverse o₁ o₂ oS hdim (hF' 0) hG' hF₀
    hG'' (hcomp 0 h0)
  refine ⟨fun a => F (0, a), η, hF 0, hη, ht, hfin, ?_⟩
  rw [← compactIntersectionNumber_eq_of_isotopy hdim (hF' 0) hG' hF₀ hG'' (hcomp 0 h0) hη ht,
    ← compactIntersectionNumber_eq hdim (hF' 1) hG'
    (isProperMap_of_isCompact_setOf hFs.continuous hFp h1) hG'' (hcomp 1 h1) h₁]
  exact compactIntersectionNumber_eq_of_homotopies (G := fun z => r₂ z.2) hdim hFs hGs hFp hGp hK
    hFK

end Count

end ComparisonTheorems.Walker
