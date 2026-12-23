/-
Affine families over sets of complex vectors.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelAffine
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Torus

/-!
# Families of complex vectors

For sets of complex vectors, read in real coordinates through `complexCoord`: the solutions of a
rational affine system over a constructible set form a constructible set with the Euler
characteristic of the solvable locus, and a set moved freely by a torus of rank one has Euler
characteristic zero.

## Main results

* `SkeinStructure.Constructible.chi_affineFamily`: affine families.
* `SkeinStructure.Constructible.chi_eq_zero_of_scaling`: free torus actions.
-/

open Set Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {ι κ μ : Type} [Fintype ι]

omit [Fintype ι] in
/-- A coordinate of a complex vector is rational. -/
theorem isRationalOn_complexCoord (X : Set (ι × Bool → ℝ)) (i : ι) :
    IsRationalOn (fun z => complexCoord z i) X :=
  IsRationalOn.coord X (i, false) (i, true)

/-- A renaming of the coordinates keeps constructibility and the Euler characteristic. -/
theorem chi_preimage_equiv {σ τ : Type} [Fintype σ] [Fintype τ] {S : Set (σ → ℝ)}
    (hS : IsConstructible S) (e : σ ≃ τ) :
    chi ((fun x : τ → ℝ => x ∘ e) ⁻¹' S) = chi S :=
  chi_eq_of_bijOn (hS.preimage_coordMap e) hS _ (fun x => x ∘ e.symm) (isRegularOn_coordMap _ _)
    (isRegularOn_coordMap _ _)
    ⟨fun x _ => funext fun t => by simp, fun x _ => funext fun t => by simp⟩ (fun _ hx => hx)
    fun x hx => by simpa [Function.comp_def] using hx

/-- **Affine families.**  The solutions of a rational system over a constructible set of vectors
form a constructible set, with the Euler characteristic of the solvable locus. -/
theorem chi_affineFamily [Fintype κ] [Fintype μ] {S : Set (ι → ℂ)}
    (hS : IsConstructible (complexCoord ⁻¹' S)) (M : (ι → ℂ) → Matrix μ κ ℂ)
    (b : (ι → ℂ) → μ → ℂ)
    (hM : ∀ i k, IsRationalOn (fun z => M (complexCoord z) i k) (complexCoord ⁻¹' S))
    (hb : ∀ i, IsRationalOn (fun z => b (complexCoord z) i) (complexCoord ⁻¹' S)) :
    IsConstructible (complexCoord ⁻¹' {z : ι ⊕ κ → ℂ |
        z ∘ Sum.inl ∈ S ∧ M (z ∘ Sum.inl) *ᵥ (z ∘ Sum.inr) = b (z ∘ Sum.inl)}) ∧
      IsConstructible (complexCoord ⁻¹' {x ∈ S | ∃ u, M x *ᵥ u = b x}) ∧
      chi (complexCoord ⁻¹' {z : ι ⊕ κ → ℂ |
          z ∘ Sum.inl ∈ S ∧ M (z ∘ Sum.inl) *ᵥ (z ∘ Sum.inr) = b (z ∘ Sum.inl)}) =
        chi (complexCoord ⁻¹' {x ∈ S | ∃ u, M x *ᵥ u = b x}) := by
  classical
  let eμ := Fintype.equivFin μ
  let eκ := Fintype.equivFin κ
  let M' : (ι × Bool → ℝ) → Matrix (Fin (Fintype.card μ)) (Fin (Fintype.card κ)) ℂ :=
    fun z => (M (complexCoord z)).submatrix eμ.symm eκ.symm
  let b' : (ι × Bool → ℝ) → Fin (Fintype.card μ) → ℂ := fun z => b (complexCoord z) ∘ eμ.symm
  have hM' : ∀ i k, IsRationalOn (fun z => M' z i k) (complexCoord ⁻¹' S) := fun i k => hM _ _
  have hb' : ∀ i, IsRationalOn (fun z => b' z i) (complexCoord ⁻¹' S) := fun i => hb _
  have hiff : ∀ z u, M' z *ᵥ u = b' z ↔ M (complexCoord z) *ᵥ (u ∘ eκ) = b (complexCoord z) := by
    intro z u
    rw [show M' z *ᵥ u = (M (complexCoord z) *ᵥ (u ∘ eκ)) ∘ eμ.symm from
      submatrix_mulVec_equiv _ _ _ _]
    exact eμ.symm.surjective.injective_comp_right.eq_iff
  have hsolv : complexCoord ⁻¹' {x ∈ S | ∃ u, M x *ᵥ u = b x} =
      {z ∈ complexCoord ⁻¹' S | ∃ u, M' z *ᵥ u = b' z} := by
    ext z
    refine and_congr_right fun _ =>
      ⟨fun ⟨u, hu⟩ => ⟨u ∘ eκ.symm, (hiff z _).2 (by rwa [Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id])⟩, fun ⟨u, hu⟩ => ⟨_, (hiff z u).1 hu⟩⟩
  let e : (ι × Bool) ⊕ (Fin (Fintype.card κ) × Bool) ≃ (ι ⊕ κ) × Bool :=
    ((Equiv.refl _).sumCongr (eκ.symm.prodCongr (Equiv.refl _))).trans
      (Equiv.sumProdDistrib ι κ Bool).symm
  have hfam : complexCoord ⁻¹' {z : ι ⊕ κ → ℂ |
      z ∘ Sum.inl ∈ S ∧ M (z ∘ Sum.inl) *ᵥ (z ∘ Sum.inr) = b (z ∘ Sum.inl)} =
      (fun x : (ι ⊕ κ) × Bool → ℝ => x ∘ e) ⁻¹' affineBundle (complexCoord ⁻¹' S) M' b' := by
    ext z
    simp only [affineBundle, mem_preimage, mem_ofPred_eq, hiff]
    have hl : complexCoord ((z ∘ e) ∘ Sum.inl) = complexCoord z ∘ Sum.inl := rfl
    have hr : complexCoord ((z ∘ e) ∘ Sum.inr) ∘ eκ = complexCoord z ∘ Sum.inr := by
      funext k
      simp [complexCoord, e]
    rw [hl, hr]
  rw [hfam, hsolv]
  exact ⟨(isConstructible_affineBundle hS hM' hb').preimage_coordMap _,
    isConstructible_solvable hS hM' hb',
    (chi_preimage_equiv (isConstructible_affineBundle hS hM' hb') e).trans
      (chi_affineBundle hS hM' hb')⟩

/-- **Free torus actions.**  An invariant constructible set without fixed points has Euler
characteristic zero. -/
theorem chi_eq_zero_of_scaling {S : Set (ι → ℂ)} (hS : IsConstructible (complexCoord ⁻¹' S))
    (w : ι → ℤ) (hinv : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ S, (fun i => t ^ w i * z i) ∈ S)
    (hfree : ∀ z ∈ S, ∃ i, w i ≠ 0 ∧ z i ≠ 0) : chi (complexCoord ⁻¹' S) = 0 := by
  rw [chi_eq_chi_fixed (w := w) hS fun t ht z hz => by
    show complexCoord (torusAct w t z) ∈ S
    rw [torusAct, complexCoord_realCoord]
    exact hinv t ht _ hz]
  refine (congrArg chi (eq_empty_of_forall_notMem ?_)).trans chi_empty
  rintro z ⟨hz, hfix⟩
  obtain ⟨i, hw, hzi⟩ := hfree _ hz
  exact hzi (hfix i hw)

end SkeinStructure.Constructible

end
