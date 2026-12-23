import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Transparency in ind-completions of braided fusion categories

A natural transformation out of a cocontinuous functor on the ind-completion of a finite
semisimple category is determined at the compact objects. So an object centralizing all compact
objects is transparent, and if the only compact ones are sums of units, the compact objects form
a braided fusion category with trivial Müger centre.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u v' u'

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

namespace IsIndFiniteSemisimple

include k in
/-- A natural transformation out of a cocontinuous functor is determined at the compact objects. -/
theorem natTrans_ext_compact [IsIndFiniteSemisimple k C] {E : Type u'} [Category.{v'} E]
    {F G : C ⥤ E} [PreservesColimitsOfSize.{v, v} F] {η η' : F ⟶ G}
    (h : ∀ X : C, IsFinitelyPresentable.{v} X → η.app X = η'.app X) : η = η' := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
  refine (cancel_epi (F.map a.hom)).1 ?_
  rw [η.naturality, η'.naturality]
  congr 1
  refine (isColimitOfPreserves F hc).hom_ext fun j => ?_
  change F.map (c.ι.app j) ≫ η.app c.pt = F.map (c.ι.app j) ≫ η'.app c.pt
  exact (η.naturality (c.ι.app j)).trans ((congrArg (· ≫ G.map (c.ι.app j))
    (h _ (isFinitelyPresentable_simple (k := k) _ (hf j.as)))).trans
      (η'.naturality (c.ι.app j)).symm)

end IsIndFiniteSemisimple

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

namespace IsIndMultifusionCategory

include k in
/-- An object centralizing all compact objects centralizes every object. -/
theorem centralizes_of_compact [IsIndMultifusionCategory k C] {X : C}
    (h : centralizer (C := C) (fun Y => IsFinitelyPresentable.{v} Y) X) (Y : C) :
    Centralizes X Y := by
  have := preservesColimits_tensorLeft (k := k) X
  let η : tensorLeft X ⟶ tensorLeft X :=
    { app := fun Y => (β_ X Y).hom ≫ (β_ Y X).hom
      naturality := fun Y Y' f => by simp }
  exact congrArg (fun e : tensorLeft X ⟶ tensorLeft X => e.app Y)
    (IsIndFiniteSemisimple.natTrans_ext_compact k (η := η) (η' := 𝟙 _) fun Z hZ => h Z hZ)

end IsIndMultifusionCategory

namespace IsIndFusionCategory

variable [IsIndFusionCategory k C]
  [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderSubobjects]
  [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderQuotients]
  [(isCardinalPresentable C Cardinal.aleph0.{v}).ContainsZero]
  [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderFiniteProducts]
  [(isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal]

omit [BraidedCategory C] in
/-- The compact objects of the ind-completion of a fusion category form a fusion category. -/
theorem isFusionCategory_compact
    [RigidCategory (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory] :
    IsFusionCategory k (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory :=
  have := IsIndMultifusionCategory.isMultifusionCategory_compact k (C := C)
  { toIsMultifusionCategory := this
    finrank_end_unit := by
      have := IsIndFusionCategory.simple_unit (k := k) (C := C)
      refine finrank_eq_one (𝟙 _) (fun h => id_nonzero (𝟙_ C) (congrArg (fun u => u.hom) h))
        fun f => ?_
      obtain ⟨c, hc⟩ := end_unit (k := k) f.hom
      exact ⟨c, ObjectProperty.hom_ext _ hc⟩ }

end IsIndFusionCategory

omit [MonoidalPreadditive C] in
/-- If the only compact objects centralizing all compact objects are sums of units, the compact
objects have trivial Müger centre. -/
theorem hasTrivialMuegerCentre_compact
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal]
    (h : ∀ X : C, IsFinitelyPresentable.{v} X →
      centralizer (C := C) (fun Y => IsFinitelyPresentable.{v} Y) X →
      ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ C),
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    HasTrivialMuegerCentre (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory := by
  intro X hX
  let P := isCardinalPresentable C Cardinal.aleph0.{v}
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h X.obj X.property fun Y hY =>
    congrArg P.ι.map (hX ⟨Y, hY⟩ trivial)
  let b' : Bicone fun _ : Fin n => 𝟙_ P.FullSubcategory :=
    { pt := ⟨b.pt, P.prop_of_iso e X.property⟩
      π := fun i => ObjectProperty.homMk (b.π i)
      ι := fun i => ObjectProperty.homMk (b.ι i)
      ι_π := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · exact ObjectProperty.hom_ext _ (by simp)
        · exact ObjectProperty.hom_ext _ (by simp [hij, bicone_ι_π_ne b hij]) }
  refine ⟨n, b', ⟨isBilimitOfTotal b' (P.ι.map_injective ?_)⟩, ⟨P.isoMk e⟩⟩
  rw [Functor.map_sum, CategoryTheory.Functor.map_id]
  exact IsBilimit.total hb

end Canon
