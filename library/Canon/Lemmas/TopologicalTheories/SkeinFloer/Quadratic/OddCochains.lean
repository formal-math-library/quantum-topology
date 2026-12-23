/-
Odd cochains of a trivial double covering.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Odd cochains of a trivialised double cover

Cochains of a double cover that change their sign with the sheet.  When the cover has a continuous
section, that is a choice of sign (a square root of the function that defines the cover), they
are the cochains of the base, by pull-back along the section; the other choice gives the opposite
identification.

## Main results

* `FarTopology.SkeinFloer.oddCochains` and its stability under coboundary and pull-back.
* `FarTopology.SkeinFloer.bijective_restrict_oddCochains`: odd cochains are those of the base.
* `FarTopology.SkeinFloer.singularCochainMap_otherSheet`: the other sign gives the opposite.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v w

noncomputable section

namespace FarTopology.SkeinFloer

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {R : Type w} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- The pulled-back cochain on a simplex is the cochain on the composed simplex. -/
theorem singularCochainMap_apply_ofMap (g : C(E, B)) (φ : singularCochain B A n)
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    singularCochainMap R A n g φ σ =
      φ (SingularSimplex.ofMap (g.comp (SingularSimplex.toMap σ))) :=
  rfl

variable (R A) in
/-- The cochains that change their sign with the sheet. -/
def oddCochains (τ : C(E, E)) (n : ℕ) : Submodule R (singularCochain E A n) :=
  LinearMap.ker (singularCochainMap R A n τ + LinearMap.id)

variable {τ : C(E, E)}

/-- A cochain is odd when the change of sheet negates it. -/
theorem mem_oddCochains_iff {φ : singularCochain E A n} :
    φ ∈ oddCochains R A τ n ↔ singularCochainMap R A n τ φ = -φ := by
  rw [oddCochains, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- **The other choice of sign gives the opposite cochain of the base.** -/
theorem singularCochainMap_otherSheet (s : C(B, E)) {φ : singularCochain E A n}
    (h : φ ∈ oddCochains R A τ n) :
    singularCochainMap R A n (τ.comp s) φ = -singularCochainMap R A n s φ := by
  rw [singularCochainMap_comp, LinearMap.comp_apply, mem_oddCochains_iff.1 h, map_neg]

variable [T2Space E] {p : C(E, B)} {s : C(B, E)}

/-- A singular simplex lies in one of the two sheets. -/
theorem simplex_sheet_cases
    (hcover : ∀ e, e = s (p e) ∨ e = τ (s (p e))) (hfree : ∀ b, τ (s b) ≠ s b)
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    s.comp (p.comp (SingularSimplex.toMap σ)) = SingularSimplex.toMap σ ∨
      τ.comp (s.comp (p.comp (SingularSimplex.toMap σ))) = SingularSimplex.toMap σ := by
  set f := SingularSimplex.toMap σ with hf
  have hcl : IsClopen {e | s (p e) = e} := by
    refine ⟨isClosed_eq (by fun_prop) continuous_id, ?_⟩
    have : {e | s (p e) = e} = {e | τ (s (p e)) = e}ᶜ := by
      ext e
      refine ⟨fun h h' => hfree (p e) (h'.trans h.symm), fun h => ?_⟩
      exact ((hcover e).resolve_right fun h' => h h'.symm).symm
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_id).isOpen_compl
  rcases isClopen_iff.1 (hcl.preimage f.continuous) with h | h
  · refine Or.inr (ContinuousMap.ext fun t => ?_)
    exact ((hcover (f t)).resolve_left fun h' =>
      (h ▸ (show t ∈ f ⁻¹' {e | s (p e) = e} from h'.symm) : t ∈ (∅ : Set _))).symm
  · refine Or.inl (ContinuousMap.ext fun t => ?_)
    exact (h ▸ Set.mem_univ t : t ∈ f ⁻¹' {e | s (p e) = e})

/-- **Odd cochains of a trivialised double cover are the cochains of the base.** -/
theorem bijective_restrict_oddCochains (hs : p.comp s = ContinuousMap.id B) (hpτ : p.comp τ = p)
    (hττ : τ.comp τ = ContinuousMap.id E)
    (hcover : ∀ e, e = s (p e) ∨ e = τ (s (p e))) (hfree : ∀ b, τ (s b) ≠ s b) :
    Function.Bijective ((singularCochainMap R A n s).domRestrict (oddCochains R A τ n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨φ, hφ⟩ h
    rw [LinearMap.domRestrict_apply] at h
    refine Subtype.ext (funext fun σ => ?_)
    rw [← SingularSimplex.ofMap_toMap σ]
    rcases simplex_sheet_cases hcover hfree σ with e | e <;> rw [← e]
    · exact congrFun h (SingularSimplex.ofMap (p.comp (SingularSimplex.toMap σ)))
    · have h' := singularCochainMap_otherSheet (R := R) s hφ
      rw [h, neg_zero] at h'
      exact congrFun h' (SingularSimplex.ofMap (p.comp (SingularSimplex.toMap σ)))
  · intro φ
    classical
    let ψ : singularCochain E A n := fun σ =>
      if s.comp (p.comp (SingularSimplex.toMap σ)) = SingularSimplex.toMap σ then
        φ (SingularSimplex.ofMap (p.comp (SingularSimplex.toMap σ)))
      else -φ (SingularSimplex.ofMap (p.comp (SingularSimplex.toMap σ)))
    have hψ : ψ ∈ oddCochains R A τ n := by
      refine mem_oddCochains_iff.2 (funext fun σ => ?_)
      rw [singularCochainMap_apply_ofMap, Pi.neg_apply]
      set f := SingularSimplex.toMap σ with hf
      have hp : p.comp (τ.comp f) = p.comp f := by rw [← ContinuousMap.comp_assoc, hpτ]
      have hneg : (s.comp (p.comp f) = τ.comp f) ↔ ¬ s.comp (p.comp f) = f := by
        constructor
        · intro h h'
          have t₀ := Classical.arbitrary (stdSimplex ℝ (Fin (n + 1)))
          exact hfree (p (f t₀)) ((congrArg τ (DFunLike.congr_fun h' t₀)).trans
            (DFunLike.congr_fun h t₀).symm)
        · intro h
          have e := (simplex_sheet_cases hcover hfree σ).resolve_left h
          exact (((congrArg τ.comp e).symm.trans (ContinuousMap.comp_assoc τ τ _).symm).trans
            (by rw [hττ, ContinuousMap.id_comp])).symm
      simp only [ψ, SingularSimplex.toMap_ofMap, hp, ← hf, hneg]
      split_ifs <;> simp
    refine ⟨⟨ψ, hψ⟩, funext fun ρ => ?_⟩
    rw [LinearMap.domRestrict_apply, singularCochainMap_apply_ofMap]
    have e : p.comp (s.comp (SingularSimplex.toMap ρ)) = SingularSimplex.toMap ρ := by
      rw [← ContinuousMap.comp_assoc, hs, ContinuousMap.id_comp]
    simp only [ψ, SingularSimplex.toMap_ofMap, e, SingularSimplex.ofMap_toMap, if_true]

end FarTopology.SkeinFloer
