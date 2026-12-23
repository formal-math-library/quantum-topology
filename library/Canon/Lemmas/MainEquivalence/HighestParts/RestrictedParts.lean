import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples
import Canon.Lemmas.MainEquivalence.HighestParts.Subfunctors

/-!
# Highest parts and maps of groups

Let a map of groups respect their one-parameter groups and their maps from Levi subgroups. The
restriction of a graded representation with bounded weights has bounded weights, and its highest
part is the restriction of the highest part.

## Main definitions

* `MainEquivalence.restrictLevels`: the restriction.

## Main results

* `MainEquivalence.HighestPart.exists_restrict_iso`: restriction keeps highest parts.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H K L₀ L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] [CommRing L₀] [HopfAlgebra k L₀] [CommRing L] [HopfAlgebra k L]
  {f : H →ₐc[k] K} {g : L₀ →ₐc[k] L} {ψ₀ : H →ₐc[k] AddMonoidAlgebra k ℤ}
  {ψ : K →ₐc[k] AddMonoidAlgebra k ℤ} {j₀ : H →ₐc[k] L₀} {j : K →ₐc[k] L}

variable (f) in
/-- A map of groups, as a map of graded groups. -/
abbrev gradedMap : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] K ⊗[k] AddMonoidAlgebra k ℤ :=
  Bialgebra.TensorProduct.map f (BialgHom.id k _)

/-- Maps of graded groups are equal if they are so in all degrees. -/
theorem bialgHom_ext_ofDegree {φ φ' : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] K}
    (h : ∀ w a, φ (ofDegree k H w a) = φ' (ofDegree k H w a)) : φ = φ' :=
  BialgHom.ext fun t => LinearMap.congr_fun (f := φ.toCoalgHom.toLinearMap)
    (g := φ'.toCoalgHom.toLinearMap) (ext_ofDegree fun w => LinearMap.ext (h w)) t

theorem graphHom_comp_gradedMap (h : j.comp f = g.comp j₀) :
    (graphHom j 1).comp (gradedMap f) = g.comp (graphHom j₀ 1) :=
  bialgHom_ext_ofDegree fun w a => by
    change graphHom j 1 (ofDegree k K w (f a)) = g (graphHom j₀ 1 (ofDegree k H w a))
    rw [graphHom_one_ofDegree, graphHom_one_ofDegree]
    exact BialgHom.congr_fun h a

theorem levelCocharacter_comp_gradedMap (h : ψ.comp f = ψ₀) :
    (levelCocharacter ψ).comp (gradedMap f) = levelCocharacter ψ₀ :=
  bialgHom_ext_ofDegree fun w a => by
    change levelCocharacter ψ (ofDegree k K w (f a)) = _
    rw [levelCocharacter_ofDegree, levelCocharacter_ofDegree, ← h]
    rfl

/-- **Restriction** of graded representations with bounded weights. -/
def restrictLevels (h : ψ.comp f = ψ₀) :
    (levelRepresentations ψ₀).FullSubcategory ⥤ (levelRepresentations ψ).FullSubcategory :=
  (levelRepresentations ψ).lift
    ((levelRepresentations ψ₀).ι ⋙ corestrict (gradedMap f).toCoalgHom) fun V n hn =>
      (LanglandsSatake.weightSpace_corestrictObj_comp (gradedMap f) (levelCocharacter ψ) V.obj
        n).trans (levelCocharacter_comp_gradedMap h ▸ V.property n hn)

/-- **Restriction keeps highest parts.** -/
theorem HighestPart.exists_restrict_iso (D : HighestPart ψ j) (D₀ : HighestPart ψ₀ j₀)
    (hψ : ψ.comp f = ψ₀) (h : j.comp f = g.comp j₀) :
    Nonempty (D₀.functor ⋙ corestrict g.toCoalgHom ≅ restrictLevels hψ ⋙ D.functor) := by
  have key (V : (levelRepresentations ψ₀).FullSubcategory) :
      ∃ e : (corestrict g.toCoalgHom).obj (D₀.functor.obj V) ≅
        D.functor.obj ((restrictLevels hψ).obj V),
          Hom.toLinearMap (D.incl.app ((restrictLevels hψ).obj V)) ∘ₗ Hom.toLinearMap e.hom =
            Hom.toLinearMap (D₀.incl.app V) := by
    let c : H ⊗[k] AddMonoidAlgebra k ℤ →ₗc[k] L := (g.comp (graphHom j₀ 1)).toCoalgHom
    let t : corestrictObj g.toCoalgHom (corestrictObj (graphHom j₀ 1).toCoalgHom V.obj) ≅
      corestrictObj c V.obj := corestrictObjComp (fun _ => rfl) V.obj
    let t' : corestrictObj (graphHom j 1).toCoalgHom (corestrictObj (gradedMap f).toCoalgHom
        V.obj) ≅ corestrictObj c V.obj :=
      corestrictObjComp (BialgHom.congr_fun (graphHom_comp_gradedMap h)) V.obj
    let i₀ : (corestrict g.toCoalgHom).obj (D₀.functor.obj V) ⟶ corestrictObj g.toCoalgHom
        (corestrictObj (graphHom j₀ 1).toCoalgHom V.obj) :=
      (corestrict g.toCoalgHom).map (D₀.incl.app V)
    let i : D.functor.obj ((restrictLevels hψ).obj V) ⟶ corestrictObj (graphHom j 1).toCoalgHom
      (corestrictObj (gradedMap f).toCoalgHom V.obj) := D.incl.app ((restrictLevels hψ).obj V)
    have hi : Function.Injective (Hom.toLinearMap (i ≫ t'.hom)) := D.injective _
    have hi₀ : Function.Injective (Hom.toLinearMap (i₀ ≫ t.hom)) := D₀.injective V
    have hw : weightSpace (levelCocharacter ψ) (corestrictObj (gradedMap f).toCoalgHom V.obj) 0 =
        weightSpace (levelCocharacter ψ₀) V.obj 0 := by
      rw [LanglandsSatake.weightSpace_corestrictObj_comp, levelCocharacter_comp_gradedMap hψ]
    have h₁ : LinearMap.range (Hom.toLinearMap (i₀ ≫ t.hom)) =
      weightSpace (levelCocharacter ψ₀) V.obj 0 := D₀.range_eq V
    have h₂ : LinearMap.range (Hom.toLinearMap (i ≫ t'.hom)) =
        weightSpace (levelCocharacter ψ) (corestrictObj (gradedMap f).toCoalgHom V.obj) 0 :=
      D.range_eq ((restrictLevels hψ).obj V)
    obtain ⟨e, he⟩ := exists_iso_hom_comp_eq hi hi₀ (h₁.trans (hw.symm.trans h₂.symm))
    exact ⟨e, congrArg Hom.toLinearMap he⟩
  choose e he using key
  refine ⟨NatIso.ofComponents e fun {V W} u => hom_ext (LinearMap.ext fun x => D.injective _ ?_)⟩
  have h₁ := LinearMap.congr_fun (he W) (Hom.toLinearMap (D₀.functor.map u) x)
  have h₂ := LinearMap.congr_fun (he V) x
  have h₃ := LinearMap.congr_fun (congrArg Hom.toLinearMap (D₀.incl.naturality u)) x
  have h₄ := LinearMap.congr_fun (congrArg Hom.toLinearMap (D.incl.naturality
    ((restrictLevels hψ).map u))) (Hom.toLinearMap (e V).hom x)
  exact h₁.trans (h₃.trans ((congrArg (Hom.toLinearMap u.hom) h₂.symm).trans h₄.symm))

end MainEquivalence

end
