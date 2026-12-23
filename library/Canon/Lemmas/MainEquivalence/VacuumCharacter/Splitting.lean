import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback

/-!
# Splittings of extensions of the functions from local lifts

A map `W → O` of modules on a scheme splits if `1` has lifts on two opens of a cover that agree on
the intersection.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {W : Y.Modules} {π : W ⟶ structureModule Y}

/-- Lifts of `1` on two opens that agree on the intersection split a map to the functions. -/
theorem exists_section_of_lifts {U₀ U₁ : Y.Opens} (hcov : U₀ ⊔ U₁ = ⊤) (w₀ : Γ(W, U₀))
    (w₁ : Γ(W, U₁))
    (h₀ : π.app U₀ w₀ = (show Γ(structureModule Y, U₀) from (1 : Γ(Y, U₀))))
    (h₁ : π.app U₁ w₁ = (show Γ(structureModule Y, U₁) from (1 : Γ(Y, U₁))))
    (h : sectionRes W (inf_le_left : U₀ ⊓ U₁ ≤ U₀) w₀ =
      sectionRes W (inf_le_right : U₀ ⊓ U₁ ≤ U₁) w₁) :
    ∃ s : structureModule Y ⟶ W, s ≫ π = 𝟙 _ := by
  have hr {V V' V'' : Y.Opens} (a : V' ≤ V) (b : V'' ≤ V') (x : Γ(W, V)) :
      sectionRes W b (sectionRes W a x) = sectionRes W (b.trans a) x :=
    (ConcreteCategory.congr_hom (W.presheaf.map_comp (homOfLE a).op (homOfLE b).op) x).symm
  let U : ULift.{u} Bool → Y.Opens := fun b => bif b.down then U₁ else U₀
  let s : ∀ b, Γ(W, U b)
    | ⟨false⟩ => w₀
    | ⟨true⟩ => w₁
  obtain ⟨w, hw, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨W.presheaf, W.isSheaf⟩ U ⊤
    (fun _ => homOfLE le_top) (fun z _ => Opens.mem_iSup.2 (by
      rcases (show z ∈ U₀ ⊔ U₁ from hcov ▸ trivial) with h | h
      exacts [⟨⟨false⟩, h⟩, ⟨⟨true⟩, h⟩])) s (by
      rintro ⟨_ | _⟩ ⟨_ | _⟩
      · rfl
      · exact h
      · have e := congrArg (sectionRes W (inf_comm U₁ U₀).le) h.symm
        rwa [hr, hr] at e
      · rfl)
  let z : SheafOfModules.sections W := ⟨fun V => sectionRes W le_top w, fun {V V'} f =>
    hr le_top f.unop.le w⟩
  have hπ : π.app ⊤ w = (show Γ(structureModule Y, ⊤) from (1 : Γ(Y, ⊤))) := by
    refine TopCat.Sheaf.eq_of_locally_eq₂ (⟨Y.presheaf, Y.IsSheaf⟩ : TopCat.Sheaf CommRingCat Y)
      (homOfLE le_top : U₀ ⟶ ⊤) (homOfLE le_top : U₁ ⟶ ⊤) hcov.ge _ _ ?_ ?_
    · refine (app_sectionRes π (le_top : U₀ ≤ ⊤) w).symm.trans ?_
      exact (congrArg (π.app U₀) (hw ⟨false⟩)).trans (h₀.trans
        (map_one (Y.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op).hom).symm)
    · refine (app_sectionRes π (le_top : U₁ ≤ ⊤) w).symm.trans ?_
      exact (congrArg (π.app U₁) (hw ⟨true⟩)).trans (h₁.trans
        (map_one (Y.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op).hom).symm)
  refine ⟨(SheafOfModules.unitHomEquiv W).symm z, (SheafOfModules.unitHomEquiv _).injective
    (Subtype.ext (funext fun V => ?_))⟩
  have hs : ((SheafOfModules.unitHomEquiv W).symm z).val.app V (show Γ(Y, V.unop) from 1) =
      sectionRes W le_top w :=
    congrArg (fun t : SheafOfModules.sections W => t.1 V)
      ((SheafOfModules.unitHomEquiv W).apply_symm_apply z)
  refine (congrArg (π.val.app V) hs).trans ?_
  refine (app_sectionRes π (le_top : V.unop ≤ ⊤) w).trans ((congrArg _ hπ).trans ?_)
  exact map_one (Y.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op).hom

end AlgebraicGeometry.Scheme.Modules
