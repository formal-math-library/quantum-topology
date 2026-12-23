import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FiniteCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsComplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Homotopy

/-!
# Cohomology of forms with values in flat connections

The complex of forms on a Lie–Rinehart ring `L` with values in a flat connection `N` is exact as
soon as an invariant pairing acts bijectively on `N`.  Its cohomology is finitely generated over a
noetherian ring of horizontal scalars if `N` is, and is then spanned by finitely many closed forms.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.acyclic_forms_iff`: exactness in terms of closed forms.
* `SatakeTheory.CoarseFunctor.Fibres.acyclic_forms_of_bijective`: exactness by an invariant pairing.
* `SatakeTheory.CoarseFunctor.Fibres.isOntoOnForms_iff`: maps that are onto on cohomology.
* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_forms`: finite generation.
* `SatakeTheory.CoarseFunctor.Fibres.exists_form_span`: spanning closed forms.
-/

universe u v w t

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {Λ : Type t} [Ring Λ] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L]
  {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N] [IsFlatConnection A L N]
  [Module Λ N] [SMulCommClass A Λ N] [IsHorizontalSMul Λ L N]

theorem sc_g_eq_zero_iff {p : ℕ} {θ : L [⋀^Fin p]→ₗ[A] N} :
    ((formsComplex A Λ L N).sc p).g.hom θ = 0 ↔ diff p θ = 0 := by
  have h (q : ℕ) (hq : p + 1 = q) :
      ((formsComplex A Λ L N).d p q).hom θ = 0 ↔ diff p θ = 0 := by
    subst hq
    rw [formsComplex_d]
    rfl
  exact h _ (CochainComplex.next ℕ p).symm

theorem exists_sc_f_eq_iff {p : ℕ} {θ : L [⋀^Fin (p + 1)]→ₗ[A] N} :
    (∃ η, ((formsComplex A Λ L N).sc (p + 1)).f.hom η = θ) ↔ ∃ η, diff p η = θ := by
  have h (q : ℕ) (hq : p = q) :
      (∃ η, ((formsComplex A Λ L N).d q (p + 1)).hom η = θ) ↔ ∃ η, diff p η = θ := by
    subst hq
    rw [formsComplex_d]
    rfl
  exact h _ (CochainComplex.prev_nat_succ p).symm

theorem exists_sc_f_eq_zero_iff {θ : L [⋀^Fin 0]→ₗ[A] N} :
    (∃ η, ((formsComplex A Λ L N).sc 0).f.hom η = θ) ↔ θ = 0 := by
  have h : ((formsComplex A Λ L N).sc 0).f = 0 := (formsComplex A Λ L N).shape _ _ (by simp)
  rw [h]
  exact ⟨fun ⟨η, hη⟩ => hη.symm, fun h => ⟨0, h.symm⟩⟩

/-- **The complex of forms is exact** exactly if closed forms are exact. -/
theorem acyclic_forms_iff : (formsComplex A Λ L N).Acyclic ↔
    (∀ θ : L [⋀^Fin 0]→ₗ[A] N, diff 0 θ = 0 → θ = 0) ∧
      ∀ p (θ : L [⋀^Fin (p + 1)]→ₗ[A] N), diff (p + 1) θ = 0 → ∃ η, diff p η = θ := by
  have h (p : ℕ) := ShortComplex.moduleCat_exact_iff ((formsComplex A Λ L N).sc p)
  refine ⟨fun hK => ⟨fun θ hθ => exists_sc_f_eq_zero_iff.1 ((h 0).1 (hK 0) θ
      (sc_g_eq_zero_iff.2 hθ)), fun p θ hθ => exists_sc_f_eq_iff.1 ((h _).1 (hK (p + 1)) θ
      (sc_g_eq_zero_iff.2 hθ))⟩, fun hK i => (h i).2 fun θ hθ => ?_⟩
  cases i with
  | zero => exact exists_sc_f_eq_zero_iff.2 (hK.1 θ (sc_g_eq_zero_iff.1 hθ))
  | succ p => exact exists_sc_f_eq_iff.2 (hK.2 p θ (sc_g_eq_zero_iff.1 hθ))

/-- **The complex of forms is exact** if the operator of an invariant pairing is bijective on the
values. -/
theorem acyclic_forms_of_bijective {ι : Type*} [Fintype ι] {T : ι → N →ₗ[A] N} {e : ι → L}
    (h : IsInvariantPairing T e) {Ω : N →ₗ[A] N} (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆)
    (hb : Function.Bijective Ω) : (formsComplex A Λ L N).Acyclic :=
  acyclic_forms_iff.2 ⟨fun _ => eq_zero_of_diff_eq_zero hΩ hb.1, fun _ _ => exists_diff_eq h hΩ hb⟩

variable {N' : Type w} [AddCommGroup N'] [Module A N'] [LieRingModule L N']
  [IsFlatConnection A L N'] [Module Λ N'] [SMulCommClass A Λ N'] [IsHorizontalSMul Λ L N']

omit [Module Λ N] [SMulCommClass A Λ N] [IsHorizontalSMul Λ L N] [Module Λ N']
  [SMulCommClass A Λ N'] [IsHorizontalSMul Λ L N'] in
variable (L) in
/-- Closed forms come from closed forms along a map of flat connections, up to exact forms. -/
structure IsOntoOnForms (f : N →ₗ[A] N') : Prop where
  exists_form_eq {θ : L [⋀^Fin 0]→ₗ[A] N'} (hθ : diff 0 θ = 0) :
    ∃ θ₀ : L [⋀^Fin 0]→ₗ[A] N, diff 0 θ₀ = 0 ∧ θ = f.compAlternatingMap θ₀
  exists_form_add_diff {p : ℕ} {θ : L [⋀^Fin (p + 1)]→ₗ[A] N'} (hθ : diff (p + 1) θ = 0) :
    ∃ (θ₀ : L [⋀^Fin (p + 1)]→ₗ[A] N) (η : L [⋀^Fin p]→ₗ[A] N'), diff (p + 1) θ₀ = 0 ∧
      θ = f.compAlternatingMap θ₀ + diff p η

/-- A map of flat connections is onto on closed forms up to exact ones if and only if it is onto on
cohomology, whatever the horizontal scalars. -/
theorem isOntoOnForms_iff {f : N →ₗ[A] N'} (hf : IsHorizontal Λ L f) : IsOntoOnForms L f ↔
    ∀ p, Function.Surjective (HomologicalComplex.homologyMap (formsMap hf) p) := by
  have key (p : ℕ) := surjective_homologyMap_iff
    ((HomologicalComplex.shortComplexFunctor _ _ p).map (formsMap hf))
  refine ⟨fun h p => (key p).2 fun θ hθ => ?_, fun h => ⟨fun {θ} hθ => ?_, fun {p θ} hθ => ?_⟩⟩
  · have hθ := sc_g_eq_zero_iff.1 hθ
    cases p with
    | zero =>
      obtain ⟨θ₀, h₀, h⟩ := h.exists_form_eq hθ
      refine ⟨θ₀, 0, sc_g_eq_zero_iff.2 h₀, h.trans ?_⟩
      rw [map_zero, add_zero]
      rfl
    | succ p =>
      obtain ⟨θ₀, η, h₀, h⟩ := h.exists_form_add_diff hθ
      obtain ⟨y, hy⟩ := (exists_sc_f_eq_iff (Λ := Λ)).2 ⟨η, rfl⟩
      exact ⟨θ₀, y, sc_g_eq_zero_iff.2 h₀, h.trans (congrArg (_ + ·) hy.symm)⟩
  · obtain ⟨θ₀, y, h₀, h⟩ := (key 0).1 (h 0) θ (sc_g_eq_zero_iff.2 hθ)
    have hy : ((formsComplex A Λ L N').sc 0).f.hom y = 0 := exists_sc_f_eq_zero_iff.1 ⟨y, rfl⟩
    exact ⟨θ₀, sc_g_eq_zero_iff.1 h₀, h.trans ((congrArg (_ + ·) hy).trans (add_zero _))⟩
  · obtain ⟨θ₀, y, h₀, h⟩ := (key (p + 1)).1 (h (p + 1)) θ (sc_g_eq_zero_iff.2 hθ)
    obtain ⟨η, hη⟩ := exists_sc_f_eq_iff.1 ⟨y, rfl⟩
    exact ⟨θ₀, η, sc_g_eq_zero_iff.1 h₀, h.trans (congrArg (_ + ·) hη.symm)⟩

/-- Finite generation of cohomology passes along maps that are onto on cohomology. -/
theorem IsOntoOnForms.finite_homology {f : N →ₗ[A] N'} (h : IsOntoOnForms L f)
    (hf : IsHorizontal Λ L f) (hN : ∀ p, Module.Finite Λ ((formsComplex A Λ L N).homology p))
    (p : ℕ) : Module.Finite Λ ((formsComplex A Λ L N').homology p) :=
  have := hN p
  Module.Finite.of_surjective (HomologicalComplex.homologyMap (formsMap hf) p).hom
    ((isOntoOnForms_iff hf).1 h p)

/-- Exactness passes along maps that are onto on cohomology. -/
theorem IsOntoOnForms.acyclic {f : N →ₗ[A] N'} (h : IsOntoOnForms L f)
    (hf : ∀ (x : L) n, f ⁅x, n⁆ = ⁅x, f n⁆) (hN : (formsComplex A Λ L N).Acyclic) :
    (formsComplex A Λ L N').Acyclic := by
  rw [acyclic_forms_iff] at hN ⊢
  refine ⟨fun θ hθ => ?_, fun p θ hθ => ?_⟩
  · obtain ⟨θ₀, h₀, rfl⟩ := h.exists_form_eq hθ
    rw [hN.1 θ₀ h₀]
    exact AlternatingMap.ext fun v => map_zero f
  · obtain ⟨θ₀, η, h₀, rfl⟩ := h.exists_form_add_diff hθ
    obtain ⟨η₀, rfl⟩ := hN.2 p θ₀ h₀
    exact ⟨f.compAlternatingMap η₀ + η, by rw [map_add, Point.diff_compAlternatingMap hf]⟩

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]
  [IsHorizontalSMul Λ L N] in
/-- Forms with finitely generated values are finitely generated. -/
theorem finite_forms [IsNoetherianRing Λ] [Module.Finite A L] [Module.Free A L] [Module.Finite Λ N]
    (p : ℕ) : Module.Finite Λ (L [⋀^Fin p]→ₗ[A] N) := by
  let b := (Module.Free.chooseBasis A L).reindex (Fintype.equivFin _)
  let φ : (L [⋀^Fin p]→ₗ[A] N) →ₗ[Λ] (Set.powersetCard (Fin _) p → N) :=
    { toFun := formCoords b p
      map_add' := map_add (formCoords b p)
      map_smul' := fun r θ => funext fun s =>
        (formCoords_apply b p _ s).trans (congrArg (r • ·) (formCoords_apply b p θ s).symm) }
  exact Module.Finite.of_injective φ (formCoords b p).injective

/-- The cohomology of forms with finitely generated values is finitely generated. -/
theorem finite_homology_forms [IsNoetherianRing Λ] [Module.Finite A L] [Module.Free A L]
    [Module.Finite Λ N] (p : ℕ) : Module.Finite Λ ((formsComplex A Λ L N).homology p) := by
  have : Module.Finite Λ ((formsComplex A Λ L N).sc p).X₂ := finite_forms p
  exact finite_homology _

/-- **Finitely many closed forms span finitely generated cohomology** in degree zero. -/
theorem exists_form_span_zero [Module.Finite Λ ((formsComplex A Λ L N).homology 0)] :
    ∃ (m : ℕ) (z : Fin m → L [⋀^Fin 0]→ₗ[A] N), (∀ j, diff 0 (z j) = 0) ∧
      ∀ θ : L [⋀^Fin 0]→ₗ[A] N, diff 0 θ = 0 → ∃ r : Fin m → Λ, θ = ∑ j, r j • z j := by
  have : Module.Finite Λ ((formsComplex A Λ L N).sc 0).homology := ‹_›
  obtain ⟨m, z, hz, h⟩ := exists_cocycle_span ((formsComplex A Λ L N).sc 0)
  refine ⟨m, z, fun j => sc_g_eq_zero_iff.1 (hz j), fun θ hθ => ?_⟩
  obtain ⟨r, y, h⟩ := h θ (sc_g_eq_zero_iff.2 hθ)
  have hy : ((formsComplex A Λ L N).sc 0).f.hom y = 0 := exists_sc_f_eq_zero_iff.1 ⟨y, rfl⟩
  exact ⟨r, h.trans ((congrArg (_ + ·) hy).trans (add_zero _))⟩

/-- **Finitely many closed forms span finitely generated cohomology** up to exact forms. -/
theorem exists_form_span (p : ℕ) [Module.Finite Λ ((formsComplex A Λ L N).homology (p + 1))] :
    ∃ (m : ℕ) (z : Fin m → L [⋀^Fin (p + 1)]→ₗ[A] N), (∀ j, diff (p + 1) (z j) = 0) ∧
      ∀ θ : L [⋀^Fin (p + 1)]→ₗ[A] N, diff (p + 1) θ = 0 →
        ∃ (r : Fin m → Λ) (η : L [⋀^Fin p]→ₗ[A] N), θ = ∑ j, r j • z j + diff p η := by
  have : Module.Finite Λ ((formsComplex A Λ L N).sc (p + 1)).homology := ‹_›
  obtain ⟨m, z, hz, h⟩ := exists_cocycle_span ((formsComplex A Λ L N).sc (p + 1))
  refine ⟨m, z, fun j => sc_g_eq_zero_iff.1 (hz j), fun θ hθ => ?_⟩
  obtain ⟨r, y, h⟩ := h θ (sc_g_eq_zero_iff.2 hθ)
  obtain ⟨η, hη⟩ := exists_sc_f_eq_iff.1 ⟨y, rfl⟩
  exact ⟨r, η, h.trans (congrArg (_ + ·) hη.symm)⟩

end SatakeTheory.CoarseFunctor.Fibres
