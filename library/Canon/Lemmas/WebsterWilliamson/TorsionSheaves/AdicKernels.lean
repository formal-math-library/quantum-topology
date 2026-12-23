import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSystem
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Kernels of maps between adic systems

The `m`-th member of an adic system is the quotient of the next one by `c ^ m`. The kernel of an
epimorphism from an adic system to one of flat modules is an adic system. So the torsion in a
constructible `ℓ`-adic sheaf is a constructible `ℓ`-adic sheaf.

## Main result

* `Supplements.WebsterWilliamson.isAdicSystem_of_shortExact`
-/

open CategoryTheory Limits Opposite Preadditive
open FurtherNotions.WebsterWilliamson (HasRoots hasRoots_of_add_eq)

namespace Supplements.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] {c : ℕ}

/-- The `m`-th member of an adic system is killed by `c ^ m`. -/
theorem pow_smul_id_eq_zero_of_isAdicSystem {H : ℕᵒᵖ ⥤ A} (hH : IsAdicSystem c H) (m : ℕ) :
    c ^ m • 𝟙 (H.obj (op m)) = 0 := by
  obtain ⟨w, ⟨h⟩⟩ := hH m
  have : Epi (H.map (homOfLE m.le_succ).op) := Cofork.IsColimit.epi h
  rw [← cancel_epi (H.map (homOfLE m.le_succ).op), comp_zero, ← w, comp_nsmul, nsmul_comp,
    Category.comp_id, Category.id_comp]

/-- The kernel of an epimorphism from an adic system to an adic system of flat modules is an adic
system. -/
theorem isAdicSystem_of_shortExact {S : ShortComplex (ℕᵒᵖ ⥤ A)} (hS : S.ShortExact)
    (h₂ : IsAdicSystem c S.X₂) (h₃ : IsAdicSystem c S.X₃)
    (hr : ∀ m : ℕ, HasRoots c 1 m (S.X₃.obj (op (m + 1)))) : IsAdicSystem c S.X₁ := fun m ↦ by
  have hS' (m : ℕᵒᵖ) := hS.map_of_exact ((evaluation _ A).obj m)
  have mono (m : ℕᵒᵖ) : Mono (S.f.app m) := (hS' m).mono_f
  have epi (m : ℕᵒᵖ) : Epi (S.g.app m) := (hS' m).epi_g
  have w (m : ℕᵒᵖ) : S.f.app m ≫ S.g.app m = 0 := congr(($S.zero).app m)
  let t (H : ℕᵒᵖ ⥤ A) : H.obj (op (m + 1)) ⟶ H.obj (op m) := H.map (homOfLE m.le_succ).op
  have hf : t S.X₁ ≫ S.f.app _ = S.f.app _ ≫ t S.X₂ := S.f.naturality _
  have hg : t S.X₂ ≫ S.g.app _ = S.g.app _ ≫ t S.X₃ := S.g.naturality _
  have ht {H : ℕᵒᵖ ⥤ A} (hH : IsAdicSystem c H) : c ^ m • t H = 0 := by
    rw [← Category.comp_id (t H), ← comp_nsmul, pow_smul_id_eq_zero_of_isAdicSystem hH, comp_zero]
  have exact {H : ℕᵒᵖ ⥤ A} (hH : IsAdicSystem c H) {X : A} (x : X ⟶ H.obj (op (m + 1)))
      (hx : x ≫ t H = 0) : ∃ (Y : A) (q : Y ⟶ X) (_ : Epi q) (y : Y ⟶ _), q ≫ x = c ^ m • y := by
    obtain ⟨w, ⟨h⟩⟩ := hH m
    obtain ⟨Y, q, hq, y, hy⟩ := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w) h)
      |>.exact_up_to_refinements x hx
    exact ⟨Y, q, hq, y, by simpa using hy⟩
  have lift {X : A} (v : X ⟶ S.X₂.obj (op (m + 1))) (hv : v ≫ S.g.app _ = 0) :
      ∃ y, y ≫ S.f.app _ = v := by
    have : Mono (S.map ((evaluation _ A).obj (op (m + 1)))).f := mono _
    exact ⟨(hS' _).exact.lift v hv, (hS' _).exact.lift_f v hv⟩
  have e₁ : Epi (t S.X₁) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro X y
    have : Epi (t S.X₂) := by
      obtain ⟨_, ⟨h⟩⟩ := h₂ m
      exact Cofork.IsColimit.epi h
    obtain ⟨X₁, q₁, _, v, hv⟩ := surjective_up_to_refinements_of_epi (t S.X₂) (y ≫ S.f.app _)
    obtain ⟨X₂, q₂, _, u, hu⟩ := exact h₃ (v ≫ S.g.app _) (by
      rw [Category.assoc, ← hg, ← Category.assoc, ← hv, Category.assoc, Category.assoc, w,
        comp_zero, comp_zero])
    obtain ⟨X₃, q₃, _, z, hz⟩ := surjective_up_to_refinements_of_epi (S.g.app (op (m + 1))) u
    obtain ⟨x, hx⟩ := lift (q₃ ≫ q₂ ≫ v - c ^ m • z) (by
      rw [sub_comp, Category.assoc, Category.assoc, hu, nsmul_comp, ← hz, comp_nsmul, sub_self])
    refine ⟨X₃, q₃ ≫ q₂ ≫ q₁, inferInstance, x, ?_⟩
    rw [← cancel_mono (S.f.app (op m)), Category.assoc x, hf, ← Category.assoc x, hx, sub_comp,
      nsmul_comp, ← comp_nsmul, ht h₂, comp_zero, sub_zero]
    simp [hv]
  have w₁ : (c ^ m • 𝟙 _) ≫ t S.X₁ = 0 := by
    rw [← cancel_mono (S.f.app (op m)), Category.assoc, hf, nsmul_comp, Category.id_comp,
      ← comp_nsmul, ht h₂, comp_zero, zero_comp]
  have hT : (ShortComplex.mk _ _ w₁).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro X x (hx : x ≫ t S.X₁ = 0)
    obtain ⟨X₁, q₁, _, v, hv⟩ := exact h₂ (x ≫ S.f.app _) (by
      rw [Category.assoc, ← hf, reassoc_of% hx, zero_comp])
    obtain ⟨X₂, q₂, _, u, hu⟩ := hasRoots_of_add_eq (hr m) rfl (v ≫ S.g.app _) (by
      rw [← nsmul_comp, ← hv, Category.assoc, Category.assoc, w, comp_zero, comp_zero])
    obtain ⟨X₃, q₃, _, z, hz⟩ := surjective_up_to_refinements_of_epi (S.g.app (op (m + 1))) u
    obtain ⟨y, hy⟩ := lift (q₃ ≫ q₂ ≫ v - c ^ 1 • z) (by
      rw [sub_comp, Category.assoc, Category.assoc, hu, nsmul_comp, ← hz, comp_nsmul, sub_self])
    refine ⟨X₃, q₃ ≫ q₂ ≫ q₁, inferInstance, y, ?_⟩
    have h : c ^ (m + 1) • z = 0 := by
      rw [← Category.comp_id z, ← comp_nsmul, pow_smul_id_eq_zero_of_isAdicSystem h₂, comp_zero]
    change _ = y ≫ (c ^ m • 𝟙 _)
    rw [← cancel_mono (S.f.app (op (m + 1))), comp_nsmul, Category.comp_id, nsmul_comp, hy,
      nsmul_sub, smul_smul, ← pow_add, h, sub_zero]
    simp [hv]
  have : Epi (ShortComplex.mk _ _ w₁).g := e₁
  exact ⟨w₁, ⟨hT.gIsCokernel⟩⟩

end Supplements.WebsterWilliamson
