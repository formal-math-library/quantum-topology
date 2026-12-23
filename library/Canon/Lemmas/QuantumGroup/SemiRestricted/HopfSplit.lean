/-
Direct sum decompositions in the category of representations of a Hopf algebra with generators of
`U_q sl(2)` at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfModules
import Canon.Lemmas.Hopf.FDRepSemisimple

/-!
# Decompositions by degree and into modules `V_γ`, with projections and inclusions

## Main results

* `QuantumGroup.SemiRestricted.HopfGenerators.exists_degree_splitting`: every representation with
  `E ^ r = F ^ r = 0` and diagonalisable `K` is a direct sum of such representations of degrees.
* `QuantumGroup.SemiRestricted.HopfGenerators.exists_typical_splitting`: in a degree outside `ℤ`
  it is a direct sum of modules `V_γ`.
-/

open CategoryTheory

namespace QuantumGroup

namespace SemiRestricted

namespace HopfGenerators

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {A : Type*} [Ring A] [HopfAlgebra ℂ A] {e f k k' : A}
  (h : HopfGenerators r e f k k')

include h

/-- A representation with `E ^ r = F ^ r = 0` and diagonalisable `K` is the direct sum of
finitely many representations of the same kind, each of one degree. -/
theorem exists_degree_splitting (hr : r ≠ 0) (M : Hopf.FDRep ℂ A) (hEr : M.ρ e ^ r = 0)
    (hFr : M.ρ f ^ r = 0) (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) :
    ∃ (n : ℕ) (g : Fin n → ℂ) (N : Fin n → Hopf.FDRep ℂ A) (π : ∀ i, M ⟶ N i)
      (ι : ∀ i, N i ⟶ M), ∑ i, π i ≫ ι i = 𝟙 M ∧ (∀ i, ι i ≫ π i = 𝟙 (N i)) ∧
      (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∀ i, (N i).ρ e ^ r = 0 ∧ (N i).ρ f ^ r = 0 ∧
        (⨆ μ : ℂ, Module.End.eigenspace ((N i).ρ k) μ = ⊤) ∧
        (N i).ρ k ^ r = Complex.exp (Real.pi * Complex.I * g i) • 1 := by
  classical
  obtain ⟨S, P, hsum, hidem, horth, hcomm, hexp⟩ := exists_degree_projections hr
    (E := M.ρ e) (F := M.ρ f) (K := M.ρ k) (K' := M.ρ k')
    (by rw [← map_mul, h.inv_mul, map_one])
    (by rw [← map_mul, ← map_mul, h.conj_E, map_smul])
    (by rw [← map_mul, ← map_mul, h.conj_F, map_smul]) hdiag
  let c : Fin S.card → ℂ := fun i => S.equivFin.symm i
  choose g hg using fun i => hexp (c i) (S.equivFin.symm i).2
  let T : Fin S.card → (M ⟶ M) := fun i =>
    ⟨P (c i), h.isRepHom_of_comm (hcomm _).1.eq (hcomm _).2.1.eq (hcomm _).2.2.1.eq⟩
  let N : Fin S.card → Hopf.FDRep ℂ A := fun i =>
    M.sub _ (Hopf.FDRep.isStable_range (T i))
  let π : ∀ i, M ⟶ N i := fun i =>
    Hopf.FDRep.subLift (T i) _ (Hopf.FDRep.isStable_range (T i))
      fun v => LinearMap.mem_range_self _ v
  let ι : ∀ i, N i ⟶ M := fun i =>
    Hopf.FDRep.subInclusion M _ (Hopf.FDRep.isStable_range (T i))
  have hfix : ∀ i (w : (N i).V), P (c i) ((ι i).1 w) = (ι i).1 w := fun i w => by
    obtain ⟨w', m, rfl⟩ := (show LinearMap.range (T i).1 from w)
    exact LinearMap.congr_fun (hidem (c i)) m
  have hval : ∀ i (a : A) (w : (N i).V), (ι i).1 ((N i).ρ a w) = M.ρ a ((ι i).1 w) :=
    fun _ _ _ => rfl
  have hpow : ∀ i (a : A) (m : ℕ) (w : (N i).V),
      (ι i).1 (((N i).ρ a ^ m) w) = (M.ρ a ^ m) ((ι i).1 w) := fun i a m w => by
    rw [← map_pow, ← map_pow]
    exact hval i _ w
  refine ⟨S.card, g, N, π, ι, ?_, fun i => ?_, fun i j hij => ?_, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine Hopf.FDRep.hom_ext ?_
    have hv : ∀ s : Finset (Fin S.card), (∑ i ∈ s, π i ≫ ι i).1 = ∑ i ∈ s, P (c i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Hopf.FDRep.add_val, ih]
        rfl
    rw [hv, Fintype.sum_equiv S.equivFin.symm (fun i => P (c i)) (fun x => P x) fun _ => rfl,
      Finset.sum_coe_sort S P, hsum]
    rfl
  · exact Hopf.FDRep.hom_ext (LinearMap.ext fun w => Subtype.ext (hfix i w))
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    have hne : c i ≠ c j := fun hc => hij (S.equivFin.symm.injective (Subtype.ext hc))
    change P (c j) ((ι i).1 w) = 0
    rw [← hfix i w, ← Module.End.mul_apply, horth _ _ hne]
    rfl
  · exact LinearMap.ext fun w => Subtype.ext ((hpow i e r w).trans (LinearMap.congr_fun hEr _))
  · exact LinearMap.ext fun w => Subtype.ext ((hpow i f r w).trans (LinearMap.congr_fun hFr _))
  · refine eq_top_iff.mpr fun w _ => ?_
    have hw : w = (π i).1 ((ι i).1 w) := Subtype.ext (hfix i w).symm
    rw [hw]
    generalize (ι i).1 w = m
    have hm : m ∈ ⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ := hdiag ▸ Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | mem μ m hm =>
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [← (π i).2.apply k m, Module.End.mem_eigenspace_iff.mp hm, map_smul]
  · refine LinearMap.ext fun w => Subtype.ext ((hpow i k r w).trans ?_)
    rw [hg, ← hfix i w, ← Module.End.mul_apply, (hcomm (c i)).2.2.2, LinearMap.smul_apply, hfix]
    rfl

/-- A representation of degree `g ∉ ℤ` with `E ^ r = F ^ r = 0` and diagonalisable `K` is the
direct sum of finitely many modules `V_γ` with `γ + r - 1 ∈ g + 2ℤ`. -/
theorem exists_typical_splitting (hr : 0 < r)
    (hEF : e * f - f * e = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (k - k'))
    (M : Hopf.FDRep ℂ A) (hEr : M.ρ e ^ r = 0) (hFr : M.ρ f ^ r = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) {g : ℂ} (hg : ∀ a : ℤ, g ≠ a)
    (hdeg : M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (N : Fin n → Hopf.FDRep ℂ A) (π : ∀ i, M ⟶ N i)
      (ι : ∀ i, N i ⟶ M) (Φ : ∀ i, (Fin r → ℂ) ≃ₗ[ℂ] (N i).V),
      ∑ i, π i ≫ ι i = 𝟙 M ∧ (∀ i, ι i ≫ π i = 𝟙 (N i)) ∧
      (∀ i i', i ≠ i' → ι i ≫ π i' = 0) ∧ ∀ i, ((∀ a : ℤ, γ i ≠ a) ∧
          ((γ i + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) ∧
        ∀ x : Fin r → ℂ,
          (N i).ρ e (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ E x) ∧
          (N i).ρ f (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ F x) ∧
          (N i).ρ k (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ K x) ∧
          (N i).ρ k' (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ Kinv x) := by
  classical
  obtain ⟨n, γ, Ψ, hγ, hΨ⟩ := h.exists_decomposition hr hEF M hEr hFr hdiag hg hdeg
  let j : ∀ i, (Fin r → ℂ) →ₗ[ℂ] M.V := fun i =>
    Ψ.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ => Fin r → ℂ) i
  let p : ∀ i, M.V →ₗ[ℂ] (Fin r → ℂ) := fun i => LinearMap.proj i ∘ₗ Ψ.symm.toLinearMap
  have hpj : ∀ i, p i ∘ₗ j i = LinearMap.id := fun i => LinearMap.ext fun x => by simp [p, j]
  have hj : ∀ i x, M.ρ e (j i x) = j i ((typicalModule r (γ i)).obj.ρ E x) ∧
      M.ρ f (j i x) = j i ((typicalModule r (γ i)).obj.ρ F x) ∧
      M.ρ k (j i x) = j i ((typicalModule r (γ i)).obj.ρ K x) ∧
      M.ρ k' (j i x) = j i ((typicalModule r (γ i)).obj.ρ Kinv x) := by
    intro i x
    have hs : ∀ u : UnrolledSl2 ℂ (rootQ r),
        (fun i' => (typicalModule r (γ i')).obj.ρ u
          (LinearMap.single ℂ (fun _ => Fin r → ℂ) i x i')) =
        LinearMap.single ℂ (fun _ => Fin r → ℂ) i ((typicalModule r (γ i)).obj.ρ u x) :=
      fun u => funext fun i' => by
        by_cases hi : i' = i
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
    simp only [j, LinearMap.comp_apply, LinearEquiv.coe_coe, (hΨ _).1, (hΨ _).2.1,
      (hΨ _).2.2.1, (hΨ _).2.2.2, hs]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hP : ∀ i (a : A) (u : UnrolledSl2 ℂ (rootQ r)),
      (∀ y, M.ρ a (Ψ y) = Ψ (fun i' => (typicalModule r (γ i')).obj.ρ u (y i'))) →
      (∀ x, M.ρ a (j i x) = j i ((typicalModule r (γ i)).obj.ρ u x)) →
      (j i ∘ₗ p i) ∘ₗ M.ρ a = M.ρ a ∘ₗ (j i ∘ₗ p i) := by
    intro i a u ha hja
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := Ψ.surjective v
    simp only [LinearMap.comp_apply, hja]
    congr 1
    simp [p, ha]
  let T : Fin n → (M ⟶ M) := fun i => ⟨j i ∘ₗ p i, h.isRepHom_of_comm
    (hP i e E (fun y => (hΨ y).1) fun x => (hj i x).1)
    (hP i f F (fun y => (hΨ y).2.1) fun x => (hj i x).2.1)
    (hP i k K (fun y => (hΨ y).2.2.1) fun x => (hj i x).2.2.1)⟩
  let W : ∀ i, Submodule ℂ M.V := fun i => LinearMap.range (T i).1
  have hjW : ∀ i x, j i x ∈ W i := fun i x =>
    ⟨j i x, congrArg (j i) (LinearMap.congr_fun (hpj i) x)⟩
  let Φ : ∀ i, (Fin r → ℂ) ≃ₗ[ℂ] W i := fun i =>
    LinearEquiv.ofLinearMap ((j i).codRestrict (W i) (hjW i)) (p i ∘ₗ (W i).subtype)
      (LinearMap.ext fun w => by
        obtain ⟨m, hm⟩ := w.2
        refine Subtype.ext ?_
        change j i (p i (w : M.V)) = w
        rw [← hm]
        exact congrArg (j i) (LinearMap.congr_fun (hpj i) (p i m)))
      (LinearMap.ext fun x => LinearMap.congr_fun (hpj i) x)
  refine ⟨n, γ, fun i => M.sub (W i) (Hopf.FDRep.isStable_range (T i)),
    fun i => Hopf.FDRep.subLift (T i) _ (Hopf.FDRep.isStable_range (T i))
      fun v => LinearMap.mem_range_self _ v,
    fun i => Hopf.FDRep.subInclusion M _ (Hopf.FDRep.isStable_range (T i)), Φ, ?_, fun i => ?_,
    fun i i' hii => ?_, fun i => ⟨hγ i, fun x => ?_⟩⟩
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_)
    have hv : ∀ s : Finset (Fin n), (∑ i ∈ s,
        Hopf.FDRep.subLift (T i) _ (Hopf.FDRep.isStable_range (T i))
          (fun v => LinearMap.mem_range_self _ v) ≫
        Hopf.FDRep.subInclusion M _ (Hopf.FDRep.isStable_range (T i))).1 v =
          ∑ i ∈ s, j i (p i v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Hopf.FDRep.add_val, LinearMap.add_apply,
          ih]
        rfl
    rw [hv]
    simp only [j, p, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
      LinearMap.coe_single]
    rw [← map_sum, Finset.univ_sum_single, LinearEquiv.apply_symm_apply]
    rfl
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    exact congrArg Subtype.val ((Φ i).apply_symm_apply w)
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => Subtype.ext ?_)
    obtain ⟨w', m, rfl⟩ := (show W i from w)
    change j i' (p i' (j i (p i m))) = 0
    simp [p, j, Pi.single_eq_of_ne hii.symm]
  · exact ⟨Subtype.ext (hj i x).1, Subtype.ext (hj i x).2.1, Subtype.ext (hj i x).2.2.1,
      Subtype.ext (hj i x).2.2.2⟩

end HopfGenerators

end SemiRestricted

end QuantumGroup
