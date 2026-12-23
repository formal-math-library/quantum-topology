import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.TorsionTargets
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf

/-!
# The complex of the maps to a complex of torsion elements

Let `K` be a complex of adic systems of flat modules, and let `L` be the system of the torsion
elements of a complex of injective sheaves. Then the complex `Hom(K, L)` of the sheaves of maps
consists of adic systems of flat modules.

## Main results

* `WebsterWilliamson.isAdicFlat_homComplex`
-/

open CategoryTheory Limits Opposite Supplements.WebsterWilliamson
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {c : ℕ}

/-- A criterion for adic systems of flat modules, on sections. -/
theorem isAdicFlat_of_sections {M : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R)}
    (h₀ : ∀ m p (x : (M.obj (op m)).obj.obj (op p)), c ^ m • x = 0)
    (h₁ : ∀ (m : ℕ) p, Function.Surjective ((M.map (homOfLE m.le_succ).op).hom.app (op p)))
    (h₂ : ∀ (m : ℕ) p x, (M.map (homOfLE m.le_succ).op).hom.app (op p) x = 0 → c • x = 0)
    (h₃ : ∀ m p (x : (M.obj (op (m + 1))).obj.obj (op p)), c • x = 0 → ∃ y, c ^ m • y = x) :
    IsAdicFlat c M := by
  have h (m : ℕ) (p : C) (x : (M.obj (op (m + 1))).obj.obj (op p)) (hx : c • x = 0) {q : C}
      (f : q ⟶ p) : ∃ y, c ^ m • y = (M.obj (op (m + 1))).obj.map f.op x :=
    h₃ m q _ (by rw [← map_nsmul, hx, map_zero])
  refine isAdicFlat_iff.2 fun m ↦ ⟨epi_of_locally fun p y ↦ ⟨⊤, J.top_mem _, fun q f _ ↦ h₁ m q _⟩,
    ⟨?_, exact_of_locally _ fun p x hx ↦ ⟨⊤, J.top_mem _, fun q f _ ↦ h m p x (h₂ m p x hx) f⟩⟩,
    ⟨?_, exact_of_locally _ fun p x hx ↦ ⟨⊤, J.top_mem _, fun q f _ ↦ h m p x hx f⟩⟩⟩
  · ext p x
    exact (map_nsmul ((M.map (homOfLE m.le_succ).op).hom.app p).hom (c ^ m) x).trans (h₀ m _ _)
  · ext p x
    refine Eq.trans ?_ (h₀ (m + 1) p.unop x)
    exact (smul_smul c (c ^ m) x).trans (by rw [pow_succ'])

variable [EssentiallySmall.{0} (ℕ × C)]
  {K L : CochainComplex (Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)) ℤ}

/-- The complex of the maps from a complex of adic systems of flat modules to the system of the
torsion elements of a complex of injective sheaves consists of adic systems of flat modules. -/
theorem isAdicFlat_homComplex (hK : ∀ n, IsAdicFlat c ((sheafSystem ℕ J _).obj (K.X n)))
    {I : ℤ → Sheaf J (ModuleCat.{0} R)} [∀ n, Injective (I n)]
    (e : ∀ n, (sheafSystem ℕ J _).obj (L.X n) ≅ (torsionSystem c).obj (I n)) (n : ℤ) :
    IsAdicFlat c ((sheafSystem ℕ J _).obj ((homComplex K L).X n)) := by
  let S (m : ℕ) (p : C) : (((sheafSystem ℕ J _).obj ((homComplex K L).X n)).obj (op m)).obj.obj
      (op p) ≃ₗ[R] CochainComplex.HomComplex.Cochain (restrictedComplex K ((Prod.sectR m C).obj p))
        (restrictedComplex L ((Prod.sectR m C).obj p)) n := Shrink.linearEquiv R _
  have hS (m : ℕ) (p : C) (x) : S m p ((((sheafSystem ℕ J _).obj ((homComplex K L).X n)).map
      (homOfLE m.le_succ).op).hom.app (op p) x) = fun t ↦ restrictLevel (S (m + 1) p x t) :=
    (Shrink.linearEquiv R _).apply_symm_apply _
  refine isAdicFlat_of_sections (fun m p x ↦ (S m p).injective (funext fun t ↦ ?_))
    (fun m p x ↦ ?_) (fun m p x hx ↦ (S _ p).injective (funext fun t ↦ ?_)) fun m p x hx ↦ ?_
  · rw [map_nsmul, map_zero]
    exact pow_smul_eq_zero_of_isAdicSystem (e t.q) (hK t.p).1 (S m p x t)
  · choose y hy using fun t : CochainComplex.HomComplex.Triplet n ↦
      exists_restrictLevel_eq (m := m) (p := p) (e t.q) (hK t.p) (S m p x t)
    exact ⟨(S (m + 1) p).symm y, (S m p).injective ((hS m p _).trans (funext fun t ↦
      (congrArg restrictLevel (congrFun ((S _ p).apply_symm_apply y) t)).trans (hy t)))⟩
  · rw [map_nsmul, map_zero]
    refine smul_eq_zero_of_restrictLevel (e t.q) (hK t.p).1 ?_
    exact (congrFun (hS m p x) t).symm.trans (by rw [hx, map_zero]; rfl)
  · choose y hy using fun t : CochainComplex.HomComplex.Triplet n ↦
      exists_pow_smul_eq (m := m) (p := p) (e t.q) (hK t.p) (β := S (m + 1) p x t)
        ((congrFun (map_nsmul (S (m + 1) p) c x) t).symm.trans (by rw [hx, map_zero]; rfl))
    exact ⟨(S (m + 1) p).symm y, (S _ p).injective ((map_nsmul (S _ p) _ _).trans (funext fun t ↦
      (congrArg (c ^ m • ·) (congrFun ((S _ p).apply_symm_apply y) t)).trans (hy t)))⟩

end WebsterWilliamson
