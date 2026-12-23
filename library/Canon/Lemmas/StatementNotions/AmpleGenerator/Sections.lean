import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Sections of modules on a stack with a universal object

The global sections of a module on a stack with a universal object are those of its value there.

## Main results

* `StatementNotions.map_comp_app`: the comparison map along a composite, on sections.
* `StatementNotions.sections_ne_bot_iff`: non-zero sections.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

/-- The structure sheaf of a non-empty scheme has a non-zero section. -/
theorem exists_structureModule_ne_zero (X : Scheme.{u}) [Nonempty X] :
    ∃ s : Γ(structureModule X, ⊤), s ≠ 0 :=
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  ⟨(1 : Γ(X, ⊤)), (one_ne_zero : (1 : Γ(X, ⊤)) ≠ 0)⟩

/-- Isomorphic modules have non-zero sections together. -/
theorem exists_ne_zero_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : ∃ s : Γ(M, ⊤), s ≠ 0) : ∃ s : Γ(N, ⊤), s ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨e.hom.app ⊤ s, fun h => hs ?_⟩
  exact congr(($(e.hom_inv_id)).app ⊤ s).symm.trans
    ((congrArg (e.inv.app ⊤) h).trans (map_zero _))

/-- A composite of maps of modules, on sections. -/
theorem comp_app_apply {X : Scheme.{u}} {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : X.Opens)
    (x : Γ(M, U)) : (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := rfl

/-- A composite of comparison maps, on sections. -/
theorem comp_app_pullbackSection {X X' X'' : Scheme.{u}} {p : X ⟶ X'} {q : X' ⟶ X''} {r : X ⟶ X''}
    (e : r = p ≫ q) {N : X''.Modules} {N' : X'.Modules} {N'' : X.Modules}
    (φ : (Scheme.Modules.pullback q).obj N ⟶ N') (ψ : (Scheme.Modules.pullback p).obj N' ⟶ N'')
    {U : X''.Opens} {V : X'.Opens} {W : X.Opens} (hV : V ≤ q ⁻¹ᵁ U) (hW : W ≤ p ⁻¹ᵁ V)
    (hU : W ≤ r ⁻¹ᵁ U) (x : Γ(N, U)) :
    ((pullbackCongr e).hom.app N ≫ (pullbackComp p q).inv.app N ≫
      (Scheme.Modules.pullback p).map φ ≫ ψ).app W (pullbackSectionHom r N hU x) =
      ψ.app W (pullbackSectionHom p N' hW (φ.app V (pullbackSectionHom q N hV x))) := by
  have h₁ := (congrArg ((pullbackComp p q).inv.app N |>.app W)
    ((pullbackCongr_hom_pullbackSection r e N hU x).trans
      (pullbackComp_hom_pullbackSection p q N hV hW x).symm)).trans
    congr(($((pullbackComp p q).hom_inv_id_app N)).app W $(rfl))
  have h₂ := (congrArg (fun t => ((Scheme.Modules.pullback p).map φ).app W t) h₁).trans
    (pullbackSection_naturality φ hW _)
  have h₃ := congrArg (fun t => ψ.app W t) h₂
  exact (comp_app_apply _ _ _ _).trans ((comp_app_apply _ _ _ _).trans
    ((comp_app_apply _ _ _ _).trans h₃))

/-- The comparison map of an identity, on sections. -/
theorem id_app_pullbackSection {X : Scheme.{u}} {p : X ⟶ X} (e : p = 𝟙 X) (N : X.Modules)
    (h : ⊤ ≤ p ⁻¹ᵁ ⊤) (x : Γ(N, ⊤)) :
    ((pullbackCongr e).hom.app N ≫ (pullbackId X).hom.app N).app ⊤ (pullbackSectionHom p N h x) =
      x :=
  (comp_app_apply _ _ _ _).trans ((congrArg (fun t => ((pullbackId X).hom.app N).app ⊤ t)
    (pullbackCongr_hom_pullbackSection p e N h x)).trans
      ((pullbackId_hom_pullbackSection N le_rfl x).trans (res_self x)))

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π}

/-- The comparison map along a composite, on sections. -/
theorem map_comp_app (_ : L.IsLineBundle) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c}
    (e : h = f ≫ g) {U : (π.obj c).left.Opens} {V : (π.obj b).left.Opens}
    {W : (π.obj a).left.Opens} (hV : V ≤ (π.map g).left ⁻¹ᵁ U) (hW : W ≤ (π.map f).left ⁻¹ᵁ V)
    (hU : W ≤ (π.map h).left ⁻¹ᵁ U) (x : Γ(L.obj c, U)) :
    (L.map h).app W (pullbackSectionHom (π.map h).left _ hU x) =
      (L.map f).app W (pullbackSectionHom (π.map f).left _ hW
        ((L.map g).app V (pullbackSectionHom (π.map g).left _ hV x))) :=
  congr(($(L.map_eq_comp f g h e)).app W (pullbackSectionHom (π.map h).left _ hU x)).trans
    (comp_app_pullbackSection _ (L.map g) (L.map f) hV hW hU x)

/-- The comparison map of an identity, on sections. -/
theorem map_id_app (_ : L.IsLineBundle) {a : Y} {f : a ⟶ a} (e : f = 𝟙 a)
    (h : ⊤ ≤ (π.map f).left ⁻¹ᵁ ⊤) (x : Γ(L.obj a, ⊤)) :
    (L.map f).app ⊤ (pullbackSectionHom (π.map f).left _ h x) = x := by
  subst e
  exact congr(($(L.map_id a)).app ⊤ (pullbackSectionHom (π.map (𝟙 a)).left _ h x)).trans
    (id_app_pullbackSection _ (L.obj a) h x)

/-- **A module has a non-zero section exactly if its value at the universal object has.** -/
theorem sections_ne_bot_iff {t : Y} (ht : IsTerminal t) :
    L.sections ≠ ⊥ ↔ ∃ s : Γ(L.obj t, ⊤), s ≠ 0 := by
  have hsec : ∀ {X X' : Scheme.{u}} (q : X ⟶ X') (N : X'.Modules) (y : Γ(N, ⊤)),
      pullbackSec q N ⊤ y = pullbackSectionHom q N (V := ⊤) le_rfl y :=
    fun q N y => (res_self _).symm
  rw [Submodule.ne_bot_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ => ⟨σ t, fun h0 => h (funext fun y => ?_)⟩, fun ⟨s, hs⟩ =>
    ⟨fun y => (L.map (ht.from y)).app ⊤ (pullbackSec _ _ ⊤ s), fun a b f => ?_, fun h => hs ?_⟩⟩
  · rw [← hσ y t (ht.from y), h0, map_zero]
    exact map_zero _
  · dsimp only
    rw [hsec, hsec, hsec]
    exact (congr(($(L.map_eq_comp f (ht.from b) _ (ht.hom_ext _ _))).app ⊤ $(rfl)).trans
      (comp_app_pullbackSection _ _ _ le_rfl le_rfl le_rfl s)).symm
  · have h' := congrFun h t
    dsimp only at h'
    rw [hsec, ht.hom_ext (ht.from t) (𝟙 t)] at h'
    exact (congr(($(L.map_id t)).app ⊤ $(rfl)).trans
      (id_app_pullbackSection _ (L.obj t) le_rfl s)).symm.trans h'

end StatementNotions
