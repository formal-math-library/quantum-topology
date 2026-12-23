import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The complex of forms with values in a flat connection

Let `L` be a Lie–Rinehart ring over `A`.  The forms on `L` with values in a flat connection `N` are
a cochain complex of modules over every ring `Λ` that acts on `N` by horizontal maps.  If `L` is
finite free over `A`, short exact sequences of flat connections give short exact sequences of
complexes.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.formsComplex`: the complex.
* `SatakeTheory.CoarseFunctor.Fibres.formsMap`: its functoriality.
* `SatakeTheory.CoarseFunctor.Fibres.shortExact_forms`: exactness.
-/

universe u v w t

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Fibres

/-- The scalars `Λ` act on `N` by maps that commute with `L`. -/
class IsHorizontalSMul (Λ L N : Type*) [SMul Λ N] [Bracket L N] : Prop where
  lie_smul_comm (x : L) (r : Λ) (n : N) : ⁅x, r • n⁆ = r • ⁅x, n⁆

instance (L N : Type*) [LieRing L] [AddCommGroup N] [LieRingModule L N] :
    IsHorizontalSMul ℤ L N where
  lie_smul_comm x r n := lie_zsmul x n r

section Horizontal

variable {A : Type*} [CommRing A] (Λ : Type*) [Ring Λ] (L : Type*) [LieRing L]
  {N N' N'' : Type*} [AddCommGroup N] [Module A N] [LieRingModule L N] [Module Λ N]
  [AddCommGroup N'] [Module A N'] [LieRingModule L N'] [Module Λ N']
  [AddCommGroup N''] [Module A N''] [LieRingModule L N''] [Module Λ N'']

/-- A map of flat connections that commutes with `L` and with the scalars `Λ`. -/
structure IsHorizontal (g : N →ₗ[A] N') : Prop where
  map_lie (x : L) (n : N) : g ⁅x, n⁆ = ⁅x, g n⁆
  map_smul (r : Λ) (n : N) : g (r • n) = r • g n

variable {Λ L}

theorem IsHorizontal.comp {g' : N' →ₗ[A] N''} {g : N →ₗ[A] N'} (hg' : IsHorizontal Λ L g')
    (hg : IsHorizontal Λ L g) : IsHorizontal Λ L (g' ∘ₗ g) where
  map_lie x n := by rw [LinearMap.comp_apply, hg.map_lie, hg'.map_lie]; rfl
  map_smul r n := by rw [LinearMap.comp_apply, hg.map_smul, hg'.map_smul]; rfl

end Horizontal

variable {A : Type u} [CommRing A] (Λ : Type t) [Ring Λ] (L : Type v) [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L]
  {N N' N'' : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N] [IsFlatConnection A L N]
  [Module Λ N] [SMulCommClass A Λ N] [IsHorizontalSMul Λ L N]
  [AddCommGroup N'] [Module A N'] [LieRingModule L N'] [IsFlatConnection A L N']
  [Module Λ N'] [SMulCommClass A Λ N'] [IsHorizontalSMul Λ L N']
  [AddCommGroup N''] [Module A N''] [LieRingModule L N''] [IsFlatConnection A L N'']
  [Module Λ N''] [SMulCommClass A Λ N''] [IsHorizontalSMul Λ L N'']

/-- The differential of forms, as a map of modules over the horizontal scalars. -/
def diffLinear (p : ℕ) : (L [⋀^Fin p]→ₗ[A] N) →ₗ[Λ] (L [⋀^Fin (p + 1)]→ₗ[A] N) where
  toFun := diff p
  map_add' := map_add (diff p)
  map_smul' r θ := Point.diff_compAlternatingMap
    (g := { toFun := fun n => r • n, map_add' := smul_add r, map_smul' := fun a n =>
      (smul_comm a r n).symm }) (fun x n => (IsHorizontalSMul.lie_smul_comm x r n).symm) p θ

variable (A N) in
/-- **The complex of forms** on a Lie–Rinehart ring with values in a flat connection. -/
def formsComplex : CochainComplex (ModuleCat.{max v w} Λ) ℕ :=
  CochainComplex.of (fun p => ModuleCat.of Λ (L [⋀^Fin p]→ₗ[A] N))
    (fun p => ModuleCat.ofHom (diffLinear Λ L p))
    fun p => ModuleCat.hom_ext (LinearMap.ext fun θ => diff_diff p θ)

theorem formsComplex_d (p : ℕ) :
    (formsComplex A Λ L N).d p (p + 1) = ModuleCat.ofHom (diffLinear Λ L p) := by
  exact CochainComplex.of_d (fun p => ModuleCat.of Λ (L [⋀^Fin p]→ₗ[A] N))
    (fun p => ModuleCat.ofHom (diffLinear Λ L p)) p

variable {Λ L}

/-- The map of complexes of forms of a horizontal map. -/
def formsMap {g : N →ₗ[A] N'} (hg : IsHorizontal Λ L g) :
    formsComplex A Λ L N ⟶ formsComplex A Λ L N' :=
  CochainComplex.ofHom
    (fun p => ModuleCat.ofHom (X := L [⋀^Fin p]→ₗ[A] N) (Y := L [⋀^Fin p]→ₗ[A] N')
      { toFun := g.compAlternatingMap
        map_add' := fun θ θ' => AlternatingMap.ext fun v => map_add g _ _
        map_smul' := fun r θ => AlternatingMap.ext fun v => hg.map_smul r _ })
    fun p => by
      rw [formsComplex_d, formsComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun θ =>
        Point.diff_compAlternatingMap hg.map_lie p θ)

theorem formsMap_comp {g' : N' →ₗ[A] N''} {g : N →ₗ[A] N'} (hg' : IsHorizontal Λ L g')
    (hg : IsHorizontal Λ L g) : formsMap (hg'.comp hg) = formsMap hg ≫ formsMap hg' :=
  rfl

theorem formsMap_congr {g g' : N →ₗ[A] N'} (hg : IsHorizontal Λ L g) (hg' : IsHorizontal Λ L g')
    (h : ∀ n, g n = g' n) : formsMap hg = formsMap hg' := by
  obtain rfl : g = g' := LinearMap.ext h
  rfl

/-- The short complex of forms of two composable horizontal maps with composition zero. -/
def formsShortComplex {f : N →ₗ[A] N'} {g : N' →ₗ[A] N''} (hf : IsHorizontal Λ L f)
    (hg : IsHorizontal Λ L g) (h : Function.Exact f g) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} Λ) ℕ) :=
  .mk (formsMap hf) (formsMap hg) <| HomologicalComplex.hom_ext _ _ fun p =>
    ModuleCat.hom_ext <| LinearMap.ext fun θ : L [⋀^Fin p]→ₗ[A] N =>
      AlternatingMap.ext fun v => h.apply_apply_eq_zero (θ v)

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]
  [LieRingModule L N'] [IsFlatConnection A L N'] in
/-- Forms lift along surjections. -/
theorem exists_compAlternatingMap_eq [Module.Finite A L] [Module.Free A L] {g : N →ₗ[A] N'}
    (hg : Function.Surjective g) {p : ℕ} (θ : L [⋀^Fin p]→ₗ[A] N') :
    ∃ θ' : L [⋀^Fin p]→ₗ[A] N, g.compAlternatingMap θ' = θ := by
  let b := (Module.Free.chooseBasis A L).reindex (Fintype.equivFin _)
  refine ⟨(formCoords b p).symm fun s => (hg (formCoords b p θ s)).choose,
    (formCoords b p).injective (funext fun s => ?_)⟩
  rw [formCoords_apply, LinearMap.compAlternatingMap_apply, ← formCoords_apply,
    LinearEquiv.apply_symm_apply]
  exact (hg _).choose_spec

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]
  [LieRingModule L N'] [IsFlatConnection A L N'] in
/-- Forms with values in the range of an injection come from forms. -/
theorem exists_compAlternatingMap_eq_of_forall_mem {f : N →ₗ[A] N'} (hf : Function.Injective f)
    {p : ℕ} {θ : L [⋀^Fin p]→ₗ[A] N'} (hθ : ∀ v, θ v ∈ LinearMap.range f) :
    ∃ θ' : L [⋀^Fin p]→ₗ[A] N, f.compAlternatingMap θ' = θ :=
  ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.compAlternatingMap (θ.codRestrict _ hθ),
    AlternatingMap.ext fun v => congrArg Subtype.val
      ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨θ v, hθ v⟩)⟩

/-- **A short exact sequence of flat connections gives one of complexes of forms.** -/
theorem shortExact_forms [Module.Finite A L] [Module.Free A L] {f : N →ₗ[A] N'} {g : N' →ₗ[A] N''}
    (hf : IsHorizontal Λ L f) (hg : IsHorizontal Λ L g) (h : Function.Exact f g)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g) :
    (formsShortComplex hf hg h).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p =>
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun (θ : L [⋀^Fin p]→ₗ[A] N') hθ =>
        exists_compAlternatingMap_eq_of_forall_mem hinj fun v =>
          (h (θ v)).1 (DFunLike.congr_fun (F := L [⋀^Fin p]→ₗ[A] N'') hθ v)
      mono_f := (ModuleCat.mono_iff_injective _).2 fun (_ _ : L [⋀^Fin p]→ₗ[A] N) e =>
        AlternatingMap.ext fun v => hinj (DFunLike.congr_fun (F := L [⋀^Fin p]→ₗ[A] N') e v)
      epi_g := (ModuleCat.epi_iff_surjective _).2 (exists_compAlternatingMap_eq hsurj) }

end SatakeTheory.CoarseFunctor.Fibres
