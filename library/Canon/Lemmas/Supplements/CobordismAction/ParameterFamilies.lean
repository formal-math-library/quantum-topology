import Canon.HigherCat.MonoidalFunAction

/-!
# Families of transformations as transformations with parameters

A simplex of the space of homotopy coherent transformations from `F` to `E` is a family of
transformations over the parameters in a standard simplex.  So it is one transformation out of the
product of `F` with that simplex.  Let a simplicial group act on `F`.  Restricting a family along
an operator and turning it by a simplex of the group is restriction along a map of such products.

## Main definitions

* `Supplements.timesSpace F L`: the product of a diagram with a space.
* `Supplements.timesSpace.turn`: its maps that move the parameters and turn by a family.
* `Supplements.overParameters`: a family as a transformation out of a product.

## Main results

* `Supplements.overParameters_smulApp`: restricted and turned families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

universe u

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {F E : K ⥤ SSet.{u}} {L L' : SSet.{u}}

/-- A diagram times a space. -/
abbrev timesSpace (F : K ⥤ SSet.{u}) (L : SSet.{u}) : K ⥤ SSet.{u} where
  obj d := F.obj d ⊗ L
  map f := F.map f ▷ L

/-- A simplex of transformations, as one transformation out of the product of the diagram with a
standard simplex. -/
def overParameters {a : SimplexCategory} (x : (coherentNat F E).obj (op a)) :
    (coherentNat (timesSpace F (SSet.stdSimplex.obj a)) E) _⦋0⦌ :=
  ⟨fun _ σ => lift (fst _ _ ≫ fst _ _) (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) ≫ x.1 _ σ,
    fun k n θ σ => by
      ext q ⟨⟨a, l⟩, t, -⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (x.2 k n θ σ) q) ⟨a, t, l⟩⟩

variable (G : SSet.{u}) [GrpObj G] [∀ d, ModObj G (F.obj d)]
  [∀ (d d' : K) (f : d ⟶ d'), IsModHom G (F.map f)]

/-- The map of products that moves the parameters along `β` and turns by the family `γ`. -/
def timesSpace.turn (γ : L ⟶ G) (β : L ⟶ L') : timesSpace F L ⟶ timesSpace F L' where
  app d :=
    { app c := ↾fun x => (smulApp G (F.obj d) (γ.app c x.2) x.1, β.app c x.2)
      naturality c c' θ := by
        ext x
        refine Prod.ext ?_ ?_
        · change smulApp G (F.obj d) (γ.app c' (L.map θ x.2)) ((F.obj d).map θ x.1) =
            (F.obj d).map θ (smulApp G (F.obj d) (γ.app c x.2) x.1)
          rw [map_smulApp]
          exact congrArg (fun g => smulApp G (F.obj d) g _)
            (ConcreteCategory.congr_hom (γ.naturality θ) x.2)
        · exact ConcreteCategory.congr_hom (β.naturality θ) x.2 }
  naturality d d' f := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (((isModHom_iff_smulApp G _ _ (F.map f)).1 inferInstance) c _ x.1).symm rfl

/-- Restricting a family of transformations and turning it by the inverse of a simplex is
restriction along the map of products. -/
theorem overParameters_smulApp {a b : SimplexCategory} (α : a ⟶ b) (g : G.obj (op a))
    (x : (coherentNat F E).obj (op b)) :
    letI := coherentNat.modObj G F E
    overParameters (smulApp G (coherentNat F E) (invApp G g) ((coherentNat F E).map α.op x)) =
      (coherentNat.precomp (timesSpace.turn G (SSet.yonedaEquiv.symm g) (SSet.stdSimplex.map α))
        E).app _ (overParameters x) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext q ⟨⟨p, l⟩, t, u⟩
  have h : invApp G ((SSet.yonedaEquiv.symm (invApp G g)).app q l) =
      (SSet.yonedaEquiv.symm g).app q l := by
    change invApp G (G.map _ (invApp G g)) = G.map _ g
    rw [map_invApp]
    exact mulApp_right_cancel G ((invApp_mulApp G _).trans (mulApp_invApp G _).symm)
  exact congrArg (fun y => (x.1 n σ).app q
    (⟨smulApp G (F.obj σ.left) y p, t, (SSet.stdSimplex.map α).app q l⟩ :
      (F.obj σ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj b).obj q)) h

end Supplements

end
