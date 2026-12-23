/-
The two ends of a bordism to be built, as one structured family off the middle time.
-/
import Canon.Lemmas.StableMappingClass.Classifying.BundleMaps
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.MemberSurface

/-!
# The family of the two ends

Two objects give one structured family over the times other than a middle one: the first cylinder
below it and the second above.  It is invariant under translations that stay on one side, so the
line of time is vertical.

## Main definitions

* `StableMappingClass.HomSpaces.endGraph`: the graph of the family.

## Main results

* `StableMappingClass.HomSpaces.exists_endFamily`
* `StableMappingClass.HomSpaces.exists_translate_of_endFamily`
* `StableMappingClass.HomSpaces.timeVector_mem_verticalSpace`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram
open StableMappingClass.Classifying (exists_linear_of_bundleMap)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {A B : CobObj ComplexModel ComplexFibre 2 0} {m : ℝ}

/-- The times other than a middle one. -/
def offTime (m : ℝ) : Set ((Fin 1 → ℝ) × ExtSimplex 0) :=
  {q | q.1 0 ≠ m}

/-- The graph of the first cylinder below the middle time and of the second above it. -/
def endGraph (A B : CobObj ComplexModel ComplexFibre 2 0) (m : ℝ) :
    Set (GraphInf ComplexModel ComplexFibre 1 0) :=
  A.cylinder ∩ {z | graphTime z < m} ∪ B.cylinder ∩ {z | m < graphTime z}

/-- The two ends are one structured family. -/
theorem exists_endFamily (A B : CobObj ComplexModel ComplexFibre 2 0) (m : ℝ) :
    ∃ (r : ℕ) (M : Set (Total r 1 0)) (f : verticalBundle M → TotalSpace ComplexModel ComplexFibre),
      IsFamily 2 (offTime m) M ∧ IsBundleMap ComplexModel M f ∧
        bundleGraph f = endGraph A B m := by
  set Ω₁ : Set ((Fin 1 → ℝ) × ExtSimplex 0) := {q | q.1 0 < m}
  set Ω₂ : Set ((Fin 1 → ℝ) × ExtSimplex 0) := {q | m < q.1 0}
  have ho₁ : IsOpen Ω₁ := isOpen_lt ((continuous_apply 0).comp continuous_fst) continuous_const
  have ho₂ : IsOpen Ω₂ := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)
  have h₁ : endGraph A B m ∩ {z | z.1.1.2 ∈ Ω₁} = A.cylinder ∩ {z | z.1.1.2 ∈ Ω₁} := by
    ext z
    constructor
    · rintro ⟨⟨h, -⟩ | ⟨-, h⟩, hz⟩
      · exact ⟨h, hz⟩
      · exact (lt_irrefl _ (lt_trans (show graphTime z < m from hz) h)).elim
    · exact fun ⟨h, hz⟩ => ⟨Or.inl ⟨h, hz⟩, hz⟩
  have h₂ : endGraph A B m ∩ {z | z.1.1.2 ∈ Ω₂} = B.cylinder ∩ {z | z.1.1.2 ∈ Ω₂} := by
    ext z
    constructor
    · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, hz⟩
      · exact (lt_irrefl _ (lt_trans (show graphTime z < m from h) hz)).elim
      · exact ⟨h, hz⟩
    · exact fun ⟨h, hz⟩ => ⟨Or.inr ⟨h, hz⟩, hz⟩
  have hΩ : Ω₁ ∪ Ω₂ = offTime m := by
    ext q
    exact (lt_or_lt_iff_ne : q.1 0 < m ∨ m < q.1 0 ↔ q.1 0 ≠ m)
  have h : IsStructuredFamily ComplexModel ComplexFibre 2 (Ω₁ ∪ Ω₂) (endGraph A B m) :=
    IsStructuredFamily.union ho₁ ho₂ (h₁ ▸ A.isFamily.restrict ho₁ (subset_univ _))
      (h₂ ▸ B.isFamily.restrict ho₂ (subset_univ _))
      fun z hz => hz.imp (fun h => h.2) fun h => h.2
  rw [hΩ] at h
  exact h.exists_isFamily_zero

/-- On each side the graph is invariant under translation. -/
theorem graphTranslate_mem_endGraph {z : GraphInf ComplexModel ComplexFibre 1 0}
    (hz : z ∈ endGraph A B m) {c : ℝ}
    (hc : 0 < (graphTime z - m) * (graphTime z + c - m)) : graphTranslate c z ∈ endGraph A B m := by
  rcases hz with ⟨h, ht⟩ | ⟨h, ht⟩
  · exact Or.inl ⟨A.translate_mem c z h, show graphTime z + c < m by
      by_contra hle
      nlinarith [show graphTime z < m from ht]⟩
  · exact Or.inr ⟨B.translate_mem c z h, show m < graphTime z + c by
      by_contra hle
      nlinarith [show m < graphTime z from ht]⟩

variable {r : ℕ} {M : Set (Total r 1 0)}
  {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}

/-- A vertical vector translated on one side is vertical, with the same image. -/
theorem exists_translate_of_endFamily (hG : bundleGraph f = endGraph A B m)
    {y : (Fin r → ℝ) × (Fin 1 → ℝ)} {u : (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M)
    (hu : u ∈ verticalSpace M (y.1, y.2, ExtSimplex.vertex 0)) {c : ℝ}
    (hc : 0 < (y.2 0 - m) * (y.2 0 + c - m)) :
    ∃ (h₁ : (y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0) ∈ M)
      (h₂ : u ∈ verticalSpace M (y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0)),
      f ⟨((y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0), u), h₁, h₂⟩ =
        f ⟨((y.1, y.2, ExtSimplex.vertex 0), u), hy, hu⟩ := by
  let q : verticalBundle M := ⟨((y.1, y.2, ExtSimplex.vertex 0), u), hy, hu⟩
  let z : GraphInf ComplexModel ComplexFibre 1 0 :=
    ((Total.toInf q.1.1, (extendZero r q.1.2.1, q.1.2.2)), f q)
  have hz : z ∈ endGraph A B m := hG ▸ ⟨q, rfl⟩
  have hm := graphTranslate_mem_endGraph hz (c := c) hc
  rw [← hG] at hm
  obtain ⟨q', hq'⟩ := hm
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq'
  simp only [z, graphTranslate, Total.toInf, Prod.ext_iff] at h1
  obtain ⟨⟨e1, e2, e3⟩, e4, e5⟩ := h1
  have hpt : q'.1 = ((y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0), u) :=
    Prod.ext (Prod.ext (extendZero_injective r e1) (Prod.ext e2 e3))
      (Prod.ext (extendZero_injective r e4) e5)
  have hq2 := q'.2
  rw [show q' = ⟨q'.1, q'.2⟩ from rfl] at h2
  simp only [hpt] at h2
  have h₁ : (y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0) ∈ M := by
    have := hq2.1
    rwa [hpt] at this
  have h₂ : u ∈ verticalSpace M (y.1, (fun i => y.2 i + c), ExtSimplex.vertex 0) := by
    have := hq2.2
    rwa [hpt] at this
  exact ⟨h₁, h₂, h2⟩

/-- The line of time is vertical on the family of the ends. -/
theorem timeVector_mem_verticalSpace (hG : bundleGraph f = endGraph A B m)
    {y : (Fin r → ℝ) × (Fin 1 → ℝ)} (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M)
    (hym : y.2 0 ≠ m) :
    ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
      verticalSpace M (y.1, y.2, ExtSimplex.vertex 0) := by
  classical
  set e : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1) with he
  let J : ℝ → (Fin r → ℝ) × (Fin 1 → ℝ) := fun t =>
    if 0 < (y.2 0 - m) * (y.2 0 + t - m) then y + t • e else y
  have hmem : ∀ t, ((J t).1, (J t).2, ExtSimplex.vertex 0) ∈ M := fun t => by
    by_cases ht : 0 < (y.2 0 - m) * (y.2 0 + t - m)
    · obtain ⟨h₁, -, -⟩ := exists_translate_of_endFamily hG hy (Submodule.zero_mem _) ht
      simp only [J, if_pos ht]
      simpa [he, Pi.add_def] using h₁
    · simpa only [J, if_neg ht] using hy
  have h0 : 0 < (y.2 0 - m) * (y.2 0 + 0 - m) := by
    rw [add_zero]
    exact mul_self_pos.2 (sub_ne_zero.2 hym)
  have hev : J =ᶠ[𝓝 0] fun t => y + t • e := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun t : ℝ => (y.2 0 - m) * (y.2 0 + t - m))).mem_nhds h0] with t ht
    exact if_pos ht
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J 0
      (ContinuousLinearMap.toSpanSingleton ℝ e) :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add
        y).hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq
      hev |>.congr_mfderiv (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) (one_smul ℝ e))
  have hJ0 : J 0 = y := by simp [hev.self_of_nhds]
  have h := mfderiv_mem_verticalSpace (J := J) hmem hd.mdifferentiableAt (1 : ℝ)
  rw [hd.mfderiv, hJ0] at h
  have e1 : (ContinuousLinearMap.toSpanSingleton ℝ e) (1 : ℝ) = e := one_smul ℝ e
  exact e1 ▸ h

/-- The vertical spaces of a family with a bundle map are planes. -/
theorem finrank_verticalSpace (hf : IsBundleMap ComplexModel M f) (x : M) :
    finrank ℝ (verticalSpace M x.1) = 2 := by
  obtain ⟨b, L, -⟩ := hf.2 x
  exact L.finrank_eq.trans (TangentialFibre.finrank_eq _)

/-- The first vectors of the frames give the rest of a vertical plane with the line of time. -/
theorem exists_eq_smul_timeVector_add (hf : IsBundleMap ComplexModel M f)
    (hG : bundleGraph f = endGraph A B m) {y : (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M) (hym : y.2 0 ≠ m)
    {u : (Fin r → ℝ) × (Fin 1 → ℝ)} (hu : u ∈ verticalSpace M (y.1, y.2, ExtSimplex.vertex 0))
    (hu0 : u.2 0 = 0) (hne : u ≠ 0) :
    ∀ v ∈ verticalSpace M (y.1, y.2, ExtSimplex.vertex 0),
      ∃ a b : ℝ, v = a • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) + b • u := by
  intro v hv
  set x : M := ⟨(y.1, y.2, ExtSimplex.vertex 0), hy⟩
  let T : ℝ × ℝ →ₗ[ℝ] verticalSpace M x.1 :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight ⟨_, timeVector_mem_verticalSpace hG hy hym⟩ +
      (LinearMap.snd ℝ ℝ ℝ).smulRight ⟨u, hu⟩
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun p hp => by
    have h := congrArg Subtype.val hp
    have h2 := congrFun (congrArg Prod.snd h) 0
    simp [T, hu0] at h2
    have h3 : p.2 • u = 0 := by simpa [T, h2] using h
    exact Prod.ext h2 ((smul_eq_zero.1 h3).resolve_right hne)
  have hs : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_verticalSpace hf x]; simp)).1 hT
  obtain ⟨⟨a, b⟩, hab⟩ := hs ⟨v, hv⟩
  exact ⟨a, b, (congrArg Subtype.val hab).symm⟩

end StableMappingClass.HomSpaces
