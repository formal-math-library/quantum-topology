/-
Modules over the De Concini-Kac form graded by depths, and their highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationHom

/-!
# Modules of the specialised form that are graded by depths

Let `ρ` be an action of the specialised form `U_ζ` on a vector space `L`.

* `Uq.specPart`: the homogeneous parts of `U_ζ` for its grading by the root lattice; they span
  (`Uq.iSup_specPart`);
* `Uq.IsDepthGrading`: submodules `P δ` of `L` that the generators shift; then the elements of
  degree `γ` shift by `γ` (`Uq.IsDepthGrading.apply_mem`);
* `Uq.IsDepthGrading.exists_apply_eq`: if a vector of depth `0` generates `L`, the vectors of depth
  `δ` come from it by elements of degree `-δ`;
* `Uq.IsHighest`: a vector that all `E_i` kill, an eigenvector of all `K_μ`;
* `Uq.IsGradedSimple`: every homogeneous vector other than zero generates `L`.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

namespace Uq

universe u v

section Parts

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ}
  (hg : IsGoodValue C ζ)

/-- The homogeneous part of the specialised form `U_ζ` of degree `γ`: `E_i` has degree `α_i`, `F_i`
has degree `-α_i` and `K_μ` has degree `0`. -/
def specPart (γ : I →₀ ℤ) : Submodule k (deConciniKacSpecialization k C ζ) :=
  (gradedPart k ζ (RootDatum.rootLattice C) γ).map (specHom hg).toLinearMap

/-- The element `E_i` has degree `α_i`. -/
theorem E_mem_specPart (i : I) :
    deConciniKacSpecialization.E k C ζ i ∈ specPart hg (single i 1) :=
  ⟨_, E_mem_gradedPart k ζ (RootDatum.rootLattice C) i, specHom_E hg i⟩

/-- The element `F_i` has degree `-α_i`. -/
theorem F_mem_specPart (i : I) :
    deConciniKacSpecialization.F k C ζ i ∈ specPart hg (-single i 1) :=
  ⟨_, F_mem_gradedPart k ζ (RootDatum.rootLattice C) i, specHom_F hg i⟩

/-- The elements `K_μ` have degree `0`. -/
theorem K_mem_specPart (μ : I →₀ ℤ) :
    deConciniKacSpecialization.K k C ζ μ ∈ specPart hg 0 :=
  ⟨_, K_mem_gradedPart k ζ (RootDatum.rootLattice C) μ, specHom_K hg μ⟩

/-- The degrees of a product add up. -/
theorem mul_mem_specPart {γ δ : I →₀ ℤ} {x y : deConciniKacSpecialization k C ζ}
    (hx : x ∈ specPart hg γ) (hy : y ∈ specPart hg δ) : x * y ∈ specPart hg (γ + δ) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul (specHom hg) x y⟩

/-- The unit has degree `0`. -/
theorem one_mem_specPart : (1 : deConciniKacSpecialization k C ζ) ∈ specPart hg 0 :=
  ⟨1, SetLike.one_mem_graded (gradedPart k ζ (RootDatum.rootLattice C)), map_one (specHom hg)⟩

/-- The homogeneous parts span the specialised form. -/
theorem iSup_specPart : iSup (specPart hg) = ⊤ := by
  have h := congrArg (Submodule.map (specHom hg).toLinearMap)
    (iSup_gradedPart_eq_top k ζ (RootDatum.rootLattice C))
  rw [Submodule.map_iSup, Submodule.map_top,
    LinearMap.range_eq_top.mpr (specHom_surjective hg)] at h
  exact h

end Parts

section Modules

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ} {L : Type*}
  [AddCommGroup L] [Module k L]

/-- The submodules `P δ` are degrees for the action `ρ`, twisted by `w`: they are independent,
almost all of them are zero, the generators `E_i` and `F_i` shift them by the image of `α_i` under
`w`, and the `K_μ` keep them. -/
structure IsDepthGrading (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L)
    (P : (I →₀ ℤ) → Submodule k L) (w : (I →₀ ℤ) →+ (I →₀ ℤ)) : Prop where
  iSupIndep : iSupIndep P
  finite : {δ | P δ ≠ ⊥}.Finite
  E_mem : ∀ i δ, ∀ y ∈ P (δ + w (single i 1)), ρ (deConciniKacSpecialization.E k C ζ i) y ∈ P δ
  F_mem : ∀ i δ, ∀ y ∈ P δ, ρ (deConciniKacSpecialization.F k C ζ i) y ∈ P (δ + w (single i 1))
  K_mem : ∀ μ δ, ∀ y ∈ P δ, ρ (deConciniKacSpecialization.K k C ζ μ) y ∈ P δ

/-- The vector `v` of depth `γ` is not zero, all `E_i` kill it and the `K_μ` act on it by `χ`. -/
structure IsHighest (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L)
    (P : (I →₀ ℤ) → Submodule k L) (γ : I →₀ ℤ) (v : L) (χ : (I →₀ ℤ) → k) : Prop where
  mem : v ∈ P γ
  ne_zero : v ≠ 0
  E_apply : ∀ i, ρ (deConciniKacSpecialization.E k C ζ i) v = 0
  K_apply : ∀ μ, ρ (deConciniKacSpecialization.K k C ζ μ) v = χ μ • v

/-- A homogeneous vector that is not zero generates everything. -/
def IsGradedSimple (ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L)
    (P : (I →₀ ℤ) → Submodule k L) : Prop :=
  ∀ δ, ∀ y ∈ P δ, y ≠ 0 → ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → y ∈ N → N = ⊤

/-- The elements of degree `γ` shift the depths by the image of `γ` under the twist. -/
theorem IsDepthGrading.apply_mem {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L}
    {P : (I →₀ ℤ) → Submodule k L} {w : (I →₀ ℤ) →+ (I →₀ ℤ)} (h : IsDepthGrading ρ P w)
    (hg : IsGoodValue C ζ) {γ δ : I →₀ ℤ} {x : deConciniKacSpecialization k C ζ}
    (hx : x ∈ specPart hg γ) {y : L} (hy : y ∈ P (δ + w γ)) : ρ x y ∈ P δ := by
  obtain ⟨x, hx, rfl⟩ := hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    change ρ (specHom hg _) y ∈ _
    induction l generalizing δ with
    | nil => simpa using hy
    | cons s l ih =>
      rw [List.map_cons, List.sum_cons, map_add, ← add_assoc] at hy
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, Module.End.mul_apply]
      rcases s with i | i | μ
      · exact (specHom_E hg i).symm ▸ h.E_mem i δ _ (ih hy)
      · have h' := h.F_mem i _ _ (ih hy)
        rw [show symbolDegree (RootDatum.rootLattice C) (.inr (.inl i)) = -single i 1 from rfl,
          map_neg, neg_add_cancel_right] at h'
        exact (specHom_F hg i).symm ▸ h'
      · have h' := h.K_mem μ _ _ (ih hy)
        rw [show symbolDegree (RootDatum.rootLattice C) (.inr (.inr μ)) = 0 from rfl, map_zero,
          add_zero] at h'
        exact (specHom_K hg μ).symm ▸ h'

/-- If a vector `v` of depth `0` generates `L`, the vectors of depth `δ` are the `ρ x v` with `x` of
degree `-δ`. -/
theorem IsDepthGrading.exists_apply_eq {ρ : deConciniKacSpecialization k C ζ →ₐ[k] Module.End k L}
    {P : (I →₀ ℤ) → Submodule k L} (h : IsDepthGrading ρ P (AddMonoidHom.id _))
    (hg : IsGoodValue C ζ) {v : L} (h0 : v ∈ P 0)
    (hv : ∀ N : Submodule k L, (∀ u, N ≤ N.comap (ρ u)) → v ∈ N → N = ⊤) {δ : I →₀ ℤ} {y : L}
    (hy : y ∈ P δ) : ∃ x ∈ specPart hg (-δ), ρ x v = y := by
  let f : deConciniKacSpecialization k C ζ →ₗ[k] L := LinearMap.applyₗ v ∘ₗ ρ.toLinearMap
  have hf : LinearMap.range f = ⊤ := hv _ (by
    rintro u _ ⟨x, rfl⟩
    exact ⟨u * x, by simp [f]⟩) ⟨1, by simp [f]⟩
  have hle : ∀ δ, (specPart hg (-δ)).map f ≤ P δ := by
    rintro δ _ ⟨x, hx, rfl⟩
    exact h.apply_mem hg hx (by simpa using h0)
  have htop : ⨆ δ, (specPart hg (-δ)).map f = ⊤ := by
    have e : ⨆ δ, specPart hg (-δ) = ⊤ :=
      ((Equiv.neg (I →₀ ℤ)).iSup_comp (g := specPart hg)).trans (iSup_specPart hg)
    rw [← Submodule.map_iSup, e, Submodule.map_top, hf]
  have hd : ((specPart hg (-δ)).map f ⊔ ⨆ γ, ⨆ _ : γ ≠ δ, (specPart hg (-γ)).map f) ⊓ P δ =
      P δ := by
    rw [← iSup_split_single (fun γ => (specPart hg (-γ)).map f) δ, htop, top_inf_eq]
  rw [sup_inf_assoc_of_le _ (hle δ), inf_comm, ((h.iSupIndep δ).mono_right
    (iSup₂_mono fun γ _ => hle γ)).eq_bot, sup_bot_eq] at hd
  exact hd.ge hy

end Modules

end Uq

end QuantumGroup

end
