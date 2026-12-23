import Canon.Lemmas.PDG.Derived.Compact
import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.Coproducts

/-!
# Compactness along cones

With a left calculus of fractions the inclusion into a cone is a weak cokernel in the derived
category (`PDG.exists_coneIncl_comp_eq_derived`), so the target of a morphism is compact when its
source and its cone are (`PDG.IsCompact.of_cone`). Objects of the derived category that come from
trivial modules are compact (`PDG.IsCompact.of_subsingleton`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}
  [(quasiIso A).HasLeftCalculusOfFractions] {M N : Mod A}

/-- A morphism from the derived image of a module that kills the image of `u` factors through
the inclusion into the cone of `u`. -/
theorem exists_coneIncl_comp_eq_derived [Fact p.Prime] [CharP k p] (u : M ⟶ N)
    {W : DerivedCategory A} (f : (derivedQ A).obj ((toHomotopy A).obj N) ⟶ W)
    (h : (derivedQ A).map ((toHomotopy A).map u) ≫ f = 0) :
    ∃ g : (derivedQ A).obj ((toHomotopy A).obj (Mod.cone u)) ⟶ W,
      (derivedQ A).map ((toHomotopy A).map (Mod.coneIncl u)) ≫ g = f := by
  have := Localization.essSurj (derivedQ A) (quasiIso A)
  let e := (derivedQ A).objObjPreimageIso W
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (derivedQ A) (quasiIso A) (f ≫ e.inv)
  have h₀ : (derivedQ A).map ((toHomotopy A).map u ≫ φ.f) = (derivedQ A).map 0 := by
    have hf : f ≫ e.inv ≫ (derivedQ A).map φ.s = (derivedQ A).map φ.f := by
      rw [← Category.assoc, hφ, MorphismProperty.LeftFraction.map_comp_map_s]
    rw [Functor.map_comp, ← hf, ← Category.assoc, h, zero_comp, Functor.map_zero]
  obtain ⟨Z, s, hs, hzero⟩ := ((quasiIso A).map_eq_iff_postcomp (derivedQ A) _ _).1 h₀
  obtain ⟨Z, rfl⟩ : ∃ Z₀, (toHomotopy A).obj Z₀ = Z := ⟨Z.as, rfl⟩
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : N ⟶ Z, (toHomotopy A).map f₀ = φ.f ≫ s :=
    (toHomotopy A).map_surjective _
  have hnull : IsNullHomotopic A.carrier (M := M) (N := Z)
      fun m => (u ≫ f₀).toLinearMap m := by
    refine ((functor_map_eq_iff (u ≫ f₀) 0).1 ?_).congr fun m => sub_zero _
    rw [Functor.map_comp, hf₀, Functor.map_zero]
    exact ((Category.assoc _ _ _).symm.trans hzero).trans zero_comp
  obtain ⟨g₀, hg₀⟩ := Mod.exists_coneIncl_comp_eq u f₀ hnull
  have := Localization.inverts (derivedQ A) (quasiIso A) s hs
  have := Localization.inverts (derivedQ A) (quasiIso A) φ.s φ.hs
  refine ⟨(derivedQ A).map ((toHomotopy A).map g₀) ≫ inv ((derivedQ A).map s) ≫
    inv ((derivedQ A).map φ.s) ≫ e.hom, ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hg₀, hf₀, Functor.map_comp,
    Category.assoc, IsIso.hom_inv_id_assoc]
  have hf := congrArg (· ≫ e.hom) hφ
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    MorphismProperty.LeftFraction.map] at hf
  exact hf.symm

variable [HasCoproducts.{u} (DerivedCategory A)]

/-- The target of a morphism is compact when its source and its cone are. -/
theorem IsCompact.of_cone [Fact p.Prime] [CharP k p] (u : M ⟶ N)
    (hM : IsCompact.{u} (toDerived M)) (hC : IsCompact.{u} (toDerived (Mod.cone u))) :
    IsCompact.{u} (toDerived N) :=
  IsCompact.of_weakCokernel hM hC ((derivedQ A).map ((toHomotopy A).map u))
    ((derivedQ A).map ((toHomotopy A).map (Mod.coneIncl u)))
    fun f hf => exists_coneIncl_comp_eq_derived u f hf

/-- The image of a trivial module is compact. -/
theorem IsCompact.of_subsingleton (M : Mod A) [Subsingleton M.carrier] :
    IsCompact.{u} (toDerived M) := by
  rw [isCompact_iff_exists_sigma]
  intro ι Y f
  refine ⟨∅, 0, ?_⟩
  have h : 𝟙 (toDerived M) = 0 := by
    have h₁ : 𝟙 M = 0 := Mod.hom_ext fun m => Subsingleton.elim _ _
    have h₂ : (derivedQ A).map ((toHomotopy A).map (𝟙 M)) = 0 := by
      rw [h₁, Functor.map_zero, Functor.map_zero]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h₂
    exact h₂
  rw [zero_comp, ← Category.id_comp f, h, zero_comp]

end PDG
