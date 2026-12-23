import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.FlatComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.Members
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SystemHom

/-!
# Maps from adic systems of Weil sheaves to torsion elements

Let `K` be a complex of adic systems of flat modules on a quotient stack, and let `L` be the system
of the torsion elements of a complex `I` of injective sheaves. Then the complex `Hom(K, L)` consists
of adic systems of flat modules, and its member of level `m` is the complex of the maps from the
member of `K` of level `m` to `I`.

## Main results

* `WebsterWilliamson.Weil.isAdicFlat_homSystem`
* `WebsterWilliamson.Weil.nonempty_member_homSystem_iso`
-/

open CategoryTheory Limits Opposite Supplements.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] [EssentiallySmall.{0} (ℕ × C)]
  {J : GrothendieckTopology C} {R : Type} [CommRing R] {c : ℕ} {A : Type*} [Category* A]
  [Preadditive A] (T : A ⥤ Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)) [T.Additive]
  {U : A ⥤ ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R)} (u : T ⋙ sheafSystem ℕ J _ ≅ U)
  {K L : CochainComplex A ℤ}

/-- The complex of the sheaves of maps between the images of two complexes. -/
abbrev homAlong : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤
    CochainComplex (Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)) ℤ :=
  (T.mapHomologicalComplex _).op.prod (T.mapHomologicalComplex _) ⋙ homFunctor _ R

include u in
theorem isAdicFlat_homAlong (hK : ∀ n, IsAdicFlat c (U.obj (K.X n)))
    {I : ℤ → Sheaf J (ModuleCat.{0} R)} [∀ n, Injective (I n)]
    (e : ∀ n, U.obj (L.X n) ≅ (torsionSystem c).obj (I n)) (n : ℤ) :
    IsAdicFlat c ((sheafSystem ℕ J _).obj (((homAlong T).obj (op K, L)).X n)) :=
  isAdicFlat_homComplex (K := (T.mapHomologicalComplex _).obj K)
    (L := (T.mapHomologicalComplex _).obj L)
    (fun n ↦ (hK n).of_iso (u.symm.app (K.X n))) (fun n ↦ u.app (L.X n) ≪≫ e n) n

variable [U.Additive] {m : ℕ}

variable (U m) in
/-- The members of level `m` of complexes. -/
abbrev memberComplex : CochainComplex A ℤ ⥤ CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ :=
  (U ⋙ (evaluation _ _).obj (op m)).mapHomologicalComplex _

variable (K m) in
/-- The members of level `m` of complexes of sheaves on the pairs of a level and an object. -/
def memberComplexIso : (inverseImageComplex J _ R (Prod.sectR m C)).obj
    ((T.mapHomologicalComplex _).obj K) ≅ (memberComplex U m).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (u.app (K.X n)).app (op m))
    fun i j _ ↦ congr_app (u.hom.naturality (K.d i j)).symm (op m)

include u in
theorem nonempty_member_homAlong_iso {I : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}
    (hK : ∀ n, IsAdicFlat c (U.obj (K.X n)))
    {e : ∀ n, U.obj (L.X n) ≅ (torsionSystem c).obj (I.X n)} {l : (memberComplex U m).obj L ⟶ I}
    (hl : ∀ n, l.f n = (e n).hom.app (op m) ≫ (torsionι c (op m)).app (I.X n)) :
    Nonempty ((inverseImageComplex J _ R (Prod.sectR m C)).obj ((homAlong T).obj (op K, L)) ≅
      (homFunctor J R).obj (op ((memberComplex U m).obj K), I)) := by
  have := isIso_inverseImageHomMap_sectR (K := (T.mapHomologicalComplex _).obj K)
    (l := (memberComplexIso T u L m).hom ≫ l) (c := c)
    (fun n ↦ ((hK n).of_iso (u.symm.app (K.X n))).1) (fun n ↦ u.app (L.X n) ≪≫ e n) fun n ↦
      (congrArg ((u.hom.app (L.X n)).app (op m) ≫ ·) (hl n)).trans (Category.assoc _ _ _).symm
  exact ⟨asIso (inverseImageHomMap _ ((memberComplexIso T u L m).hom ≫ l)) ≪≫
    (homFunctor _ R).mapIso ((memberComplexIso T u K m).symm.op.prod (Iso.refl I))⟩

end

namespace Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

variable (S F R) in
/-- The projective system of the sheaf on the pairs that a Weil sheaf is. -/
def toSheafSystemIso : toSheaf S F R ⋙ sheafSystem ℕ _ _ ≅ forgetSystem S F R :=
  NatIso.ofComponents (fun V ↦ (systemUnitIso ℕ _ _).symm.app V.obj.a) fun f ↦
    (systemUnitIso ℕ _ _).inv.naturality f.hom.f

theorem homSheaf_eq : homSheaf S F R = homAlong (toSheaf S F R) :=
  rfl

variable {K L : CochainComplex (WeilSystem S F R) ℤ} (hK : ∀ n, IsAdicFlat ℓ (K.X n).obj.a)

include hK

/-- Let `K` be a complex of adic systems of flat modules, and `L` the system of the torsion elements
of a complex of injective sheaves. Then the complex `Hom(K, L)` consists of adic systems of flat
modules. -/
theorem isAdicFlat_homSystem {I : ℤ → Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    [∀ n, Injective (I n)] (e : ∀ n, (L.X n).obj.a ≅ (torsionSystem ℓ).obj (I n)) (n : ℤ) :
    IsAdicFlat ℓ (((homSystem S F R).obj (op K, L)).X n).obj.a := by
  have h := isAdicFlat_homAlong (toSheaf S F R) (toSheafSystemIso S F R) hK e n
  rw [← homSheaf_eq] at h
  exact h

/-- The member of level `m` of `Hom(K, L)` is the complex of the maps from the member of `K` of
level `m` to the complex of injective sheaves. -/
theorem nonempty_member_homSystem_iso {m : ℕ}
    {I : CochainComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) ℤ}
    {e : ∀ n, (L.X n).obj.a ≅ (torsionSystem ℓ).obj (I.X n)}
    {l : (memberComplex (forgetSystem S F R) m).obj L ⟶ I}
    (hl : ∀ n, l.f n = (e n).hom.app (op m) ≫ (torsionι ℓ (op m)).app (I.X n)) :
    Nonempty ((memberComplex (forgetSystem S F R) m).obj ((homSystem S F R).obj (op K, L)) ≅
      (homFunctor _ R).obj (op ((memberComplex (forgetSystem S F R) m).obj K), I)) := by
  have h := nonempty_member_homAlong_iso (toSheaf S F R) (toSheafSystemIso S F R) hK hl
  rw [← homSheaf_eq] at h
  obtain ⟨e'⟩ := h
  let e : (memberComplex (forgetSystem S F R) m).obj ((homSystem S F R).obj (op K, L)) ≅
      (inverseImageComplex _ (pairTopology S F) R (Prod.sectR m _)).obj
        ((homSheaf S F R).obj (op K, L)) :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦
      (Category.id_comp _).trans (Category.comp_id _).symm
  exact ⟨e ≪≫ e'⟩

end Weil

end WebsterWilliamson
