import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValueSheaves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafSigns
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.OutputValues

/-!
# Maps out of universal values on a prestack

Let a section have a universal value at an output.  If a prestack over the chains at the start sees
the maps from the tensor product of the values there to the pullback of a sheaf at the output, then
the maps on the prestack from the tuple of values to this pullback are those of sheaves at the
output.

## Main results

* `SatakeTheory.existsUnique_pulled_valueHom`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.Operators

namespace SatakeTheory

namespace UniversalMaps

section Abstract

variable {𝒮 𝒬 𝒵 𝒰 𝒱 𝒱' 𝒲 : Type*} [Category* 𝒮] [Category* 𝒬] [Category* 𝒵] [Category* 𝒰]
  [Category* 𝒱] [Category* 𝒱'] [Category* 𝒲]

/-- An arrow that factors by a universal one gives the maps out of it, read along a functor. -/
theorem existsUnique_map_comp_eq {P : 𝒮 ⥤ 𝒬} {t : 𝒬 ⥤ 𝒵} {F : 𝒰 ⥤ 𝒮} {Φ : 𝒰 ⥤ 𝒱} {T : 𝒱 ⥤ 𝒱'}
    {E : 𝒱' ⥤ 𝒬} (e : F ⋙ P ≅ Φ ⋙ T ⋙ E) {t' : 𝒱' ⥤ 𝒲} {E' : 𝒲 ⥤ 𝒵} (e' : E ⋙ t ≅ t' ⋙ E')
    {A : 𝒮} {B y : 𝒰} {m : 𝒱'} {v : A ⟶ F.obj B} {θ : P.obj A ⟶ E.obj m}
    {d : m ⟶ T.obj (Φ.obj B)} (hv : P.map v ≫ e.hom.app B = θ ≫ E.map d)
    (hΦ : Function.Bijective (Φ.map : (B ⟶ y) → _)) (hd : T.IsUniversalArrowTo d)
    (ht : Function.Bijective (t'.map : (m ⟶ T.obj (Φ.obj y)) → _))
    {g : t.obj (P.obj A) ⟶ t.obj (P.obj (F.obj y))}
    (hg : ∃! χ : t'.obj m ⟶ t'.obj (T.obj (Φ.obj y)),
      (t.map θ ≫ e'.hom.app m) ≫ E'.map χ = g ≫ t.map (e.hom.app y) ≫ e'.hom.app _) :
    ∃! ψ : B ⟶ y, t.map (P.map (v ≫ F.map ψ)) = g := by
  have key (ψ : B ⟶ y) : t.map (P.map (v ≫ F.map ψ)) = g ↔
      (t.map θ ≫ e'.hom.app m) ≫ E'.map (t'.map (d ≫ T.map (Φ.map ψ))) =
        g ≫ t.map (e.hom.app y) ≫ e'.hom.app _ := by
    have h₁ : P.map (F.map ψ) ≫ e.hom.app y = e.hom.app B ≫ E.map (T.map (Φ.map ψ)) :=
      e.hom.naturality ψ
    have h₂ : t.map (E.map (d ≫ T.map (Φ.map ψ))) ≫ e'.hom.app _ =
        e'.hom.app m ≫ E'.map (t'.map (d ≫ T.map (Φ.map ψ))) := e'.hom.naturality _
    have h : t.map (P.map (v ≫ F.map ψ)) ≫ t.map (e.hom.app y) ≫ e'.hom.app _ =
        (t.map θ ≫ e'.hom.app m) ≫ E'.map (t'.map (d ≫ T.map (Φ.map ψ))) := by
      rw [Category.assoc, ← h₂, ← t.map_comp_assoc, ← t.map_comp_assoc, P.map_comp, Category.assoc,
        h₁, reassoc_of% hv, E.map_comp]
    rw [← h, cancel_mono (t.map (e.hom.app y) ≫ e'.hom.app _)]
  have hb : Function.Bijective fun ψ : B ⟶ y => t'.map (d ≫ T.map (Φ.map ψ)) :=
    ht.comp ((hd (Φ.obj y)).comp hΦ)
  obtain ⟨χ, hχ, hu⟩ := hg
  obtain ⟨ψ, rfl⟩ := hb.2 χ
  exact ⟨ψ, (key ψ).2 hχ, fun ψ' h => hb.1 (hu _ ((key ψ').1 h))⟩

end Abstract

/-- A map of simplicial sets on homotopy categories. -/
abbrev ho {X Y : SSet.{u}} (f : X ⟶ Y) := mapHomotopyCategory ((truncation 2).map f)

section Tensor

variable (D : SymmetricMonoidalInfinityCategory.{u})

/-- The objects among the tuples of a symmetric monoidal infinity-category. -/
abbrev toTuples := ho (underlying D.proj).ι

/-- **Arrows out of a coCartesian arrow to an object** are arrows of objects. -/
theorem existsUnique_edgeClass_comp {x : D.total _⦋0⦌} {m : (underlying D.proj : SSet.{u}) _⦋0⦌}
    {θ : Edge x m.1} (hθ : IsCoCartesianEdge D.proj θ.edge) {a : FinPtd.{u}}
    {φ : a ⟶ FinPtd.of.{u} 1} (hφ : D.proj.app _ θ.edge = ComposableArrows.mk₁ φ)
    {N : ((truncation 2).obj (underlying D.proj : SSet.{u})).HomotopyCategory}
    {g : HomotopyCategory.mk x ⟶ (toTuples D).obj N} (hg : (homotopyIndex D.proj).IsHomLift φ g) :
    ∃! χ : HomotopyCategory.mk m ⟶ N,
      edgeClass D θ ≫ (toTuples D).map χ = g := by
  have hu := isUniversalArrow_edgeClass D hθ
  have hl : (homotopyIndex D.proj).IsHomLift φ (edgeClass D θ) :=
    isHomLift_homMk (projNerve D) θ φ hφ
  have := hu.isStronglyCocartesian hl
  let E := underlyingToColours D
  have hE {M N : ((truncation 2).obj (underlying D.proj : SSet.{u})).HomotopyCategory}
      (χ : M ⟶ N) : (E.map χ).1 = (toTuples D).map χ := by
    obtain ⟨M, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
    obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    obtain ⟨χ, rfl⟩ := TwoCells.exists_homMk_eq χ
    rfl
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨r, ⟨hr, hrg⟩, huniq⟩ := Functor.IsStronglyCocartesian.universal_property
    (homotopyIndex D.proj) φ (edgeClass D θ) (𝟙 (FinPtd.of.{u} 1)) φ (Category.comp_id φ).symm g
  obtain ⟨χ, hχ⟩ := E.map_surjective (⟨r, hr⟩ : E.obj (HomotopyCategory.mk m) ⟶
    E.obj (HomotopyCategory.mk N))
  refine ⟨χ, ?_, fun χ' h => ?_⟩
  · exact (congrArg (edgeClass D θ ≫ ·) ((hE χ).symm.trans (congrArg Subtype.val hχ))).trans hrg
  · refine E.map_injective ((Subtype.ext ?_).trans hχ.symm)
    exact huniq _ ⟨(E.map χ').2, (congrArg (edgeClass D θ ≫ ·) (hE χ')).trans h⟩

variable {D} in
/-- The same along a symmetric monoidal functor. -/
theorem existsUnique_map_edgeClass_comp {D' : SymmetricMonoidalInfinityCategory.{u}}
    {f : D.total ⟶ D'.total} (hf : IsSymMonFunctor D.proj D'.proj f)
    (ht : ho (underlying D.proj).ι ⋙ ho f =
      ho (underlyingMap f hf.1) ⋙ ho (underlying D'.proj).ι)
    {x : D.total _⦋0⦌} {m : (underlying D.proj : SSet.{u}) _⦋0⦌}
    {θ : Edge x m.1} (hθ : IsCoCartesianEdge D.proj θ.edge) {a b : FinPtd.{u}} {φ : a ⟶ b}
    (hφ : D.proj.app _ θ.edge = ComposableArrows.mk₁ φ) (hb : b = FinPtd.of.{u} 1)
    {N : ((truncation 2).obj (underlying D.proj : SSet.{u})).HomotopyCategory}
    {g : (ho f).obj (HomotopyCategory.mk x) ⟶ (ho f).obj ((toTuples D).obj N)}
    (hg : (homotopyIndex D'.proj).IsHomLift φ g) :
    ∃! χ : (ho (underlyingMap f hf.1)).obj (HomotopyCategory.mk m) ⟶
        (ho (underlyingMap f hf.1)).obj N,
      ((ho f).map (edgeClass D θ) ≫ (eqToIso ht).hom.app (HomotopyCategory.mk m)) ≫
        (toTuples D').map χ = g ≫ (eqToIso ht).hom.app N := by
  subst hb
  obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  have h := existsUnique_edgeClass_comp D' (θ := θ.map f) (m := (underlyingMap f hf.1).app _ m)
    (hf.2 _ hθ) (φ := φ) ((ConcreteCategory.congr_hom (NatTrans.congr_app hf.1 _) _).trans hφ)
    (N := HomotopyCategory.mk ((underlyingMap f hf.1).app _ N)) (g := g) hg
  refine (existsUnique_congr fun χ => ?_).2 h
  refine Eq.congr ?_ ?_
  · exact congrArg (· ≫ (toTuples D').map χ) ((congrArg ((ho f).map (edgeClass D θ) ≫ ·)
      (eqToHom_app ht _)).trans (Category.comp_id _))
  · exact (congrArg (g ≫ ·) (eqToHom_app ht _)).trans (Category.comp_id _)

end Tensor

section Iso

/-- Pullbacks along equal composites of maps of spaces. -/
theorem sectionsPullback_comp_eq {B E K K₁ K₂ L : SSet.{u}} (p : E ⟶ B ⊗ NFin.{u}) {a : K ⟶ B}
    {a₁ : K₁ ⟶ B} {a₂ : K₂ ⟶ B} {b : L ⟶ B} {f₁ : K₁ ⟶ K} (hf₁ : f₁ ≫ a = a₁) {f₂ : K₂ ⟶ K}
    (hf₂ : f₂ ≫ a = a₂) {g₁ : L ⟶ K₁} (hg₁ : g₁ ≫ a₁ = b) {g₂ : L ⟶ K₂} (hg₂ : g₂ ≫ a₂ = b)
    (h : g₁ ≫ f₁ = g₂ ≫ f₂) : sectionsPullback p f₁ hf₁ ≫ sectionsPullback p g₁ hg₁ =
      sectionsPullback p f₂ hf₂ ≫ sectionsPullback p g₂ hg₂ := by
  rw [sectionsPullback_comp, sectionsPullback_comp]
  simp only [h]

/-- Maps of homotopy categories compose. -/
theorem ho_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : ho f ⋙ ho g = ho (f ≫ g) :=
  (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)).symm

/-- Equal composites on homotopy categories. -/
theorem ho_comp_eq {X₀ X₁ X₂ X₃ Y₁ Y₂ : SSet.{u}} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃}
    {g₁ : X₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ X₃} (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃) :
    (ho f₁ ⋙ ho f₂) ⋙ ho f₃ = ho g₁ ⋙ ho g₂ ⋙ ho g₃ := by
  rw [ho_comp, ho_comp, ho_comp, ho_comp, Category.assoc, h]

/-- The map of objects of an isomorphism of tuples is an isomorphism. -/
theorem isIso_underlyingMap {P V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : P ⟶ NFin.{u}} (F : P ⟶ V)
    [IsIso F] (h : F ≫ q = p) : IsIso (underlyingMap F h) := by
  refine ⟨underlyingMap (inv F) (by rw [← h, IsIso.inv_hom_id_assoc]), ?_, ?_⟩
  · rw [← cancel_mono (underlying p).ι, Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (underlying q).ι, Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Pullback along an isomorphism of spaces is an isomorphism. -/
theorem isIso_sectionsPullback {B E K K' : SSet.{u}} (p : E ⟶ B ⊗ NFin.{u}) {a : K ⟶ B}
    {a' : K' ⟶ B} (f : K' ⟶ K) [IsIso f] (hf : f ≫ a = a') : IsIso (sectionsPullback p f hf) := by
  have h : inv f ≫ a' = a := by rw [← hf, IsIso.inv_hom_id_assoc]
  refine ⟨sectionsPullback p (inv f) h, ?_, ?_⟩
  · rw [sectionsPullback_comp]
    simp only [IsIso.inv_hom_id]
    exact sectionsPullback_id p
  · rw [sectionsPullback_comp]
    simp only [IsIso.hom_inv_id]
    exact sectionsPullback_id p

end Iso

section Edges

/-- **Maps out of the source of a universal arrow**, in terms of edges. -/
theorem existsUnique_ho_map {S S' U V : SSet.{u}} {D D' : SymmetricMonoidalInfinityCategory.{u}}
    {P : S ⟶ D.total} {f : D.total ⟶ D'.total} (hf : IsSymMonFunctor D.proj D'.proj f)
    {F : U ⟶ S'} {F' : S' ⟶ S} {Φ : U ⟶ V} [IsIso Φ] {T : V ⟶ (underlying D.proj : SSet.{u})}
    (e : F ≫ F' ≫ P = Φ ≫ T ≫ (underlying D.proj).ι)
    {A : S _⦋0⦌} {B y : U _⦋0⦌} {v : Edge A (F'.app _ (F.app _ B))}
    {m : (underlying D.proj : SSet.{u}) _⦋0⦌}
    {θ : Edge (P.app _ A) m.1} {d : Edge m (T.app _ (Φ.app _ B))}
    {g₁ : Edge (P.app _ A) (T.app _ (Φ.app _ B)).1}
    (hg₁ : g₁.edge = P.app _ v.edge) (hc : Edge.CompStruct θ (d.map (Subfunctor.ι _)) g₁)
    {a b : FinPtd.{u}} {φ : a ⟶ b} (hφ : D.proj.app _ θ.edge = ComposableArrows.mk₁ φ)
    (hb : b = FinPtd.of.{u} 1) (hθ : IsCoCartesianEdge D.proj θ.edge)
    (hd : (ho T).IsUniversalArrowTo (N := (ho Φ).obj (HomotopyCategory.mk B))
      (HomotopyCategory.homMk d.toTruncated))
    (hT : Function.Bijective ((ho (underlyingMap f hf.1)).map :
      (HomotopyCategory.mk m ⟶ (ho T).obj ((ho Φ).obj (HomotopyCategory.mk y))) → _))
    {g : (ho f).obj ((ho P).obj (HomotopyCategory.mk A)) ⟶
      (ho f).obj ((ho P).obj ((ho F').obj ((ho F).obj (HomotopyCategory.mk y))))}
    (hg : (homotopyIndex D'.proj).IsHomLift φ g) :
    ∃! ψ : HomotopyCategory.mk B ⟶ HomotopyCategory.mk y, (ho f).map ((ho P).map
      (HomotopyCategory.homMk v.toTruncated ≫ (ho F').map ((ho F).map ψ))) = g := by
  have hF : (ho F ⋙ ho F') ⋙ ho P = ho Φ ⋙ ho T ⋙ ho (underlying D.proj).ι := ho_comp_eq e
  have ht : ho (underlying D.proj).ι ⋙ ho f =
      ho (underlyingMap f hf.1) ⋙ ho (underlying D'.proj).ι :=
    (ho_comp _ _).trans ((congrArg ho (underlyingMap_ι _ hf.1).symm).trans (ho_comp _ _).symm)
  refine existsUnique_map_comp_eq (eqToIso hF) (eqToIso ht) (A := HomotopyCategory.mk A)
    (B := HomotopyCategory.mk B) (y := HomotopyCategory.mk y) (m := HomotopyCategory.mk m)
    (v := HomotopyCategory.homMk v.toTruncated) (θ := HomotopyCategory.homMk θ.toTruncated)
    (d := HomotopyCategory.homMk d.toTruncated) ?_ ?_ hd hT ?_
  · refine eq_of_heq ((heq_of_eq (congrArg (_ ≫ ·) (eqToHom_app hF _))).trans
      ((CategoryTheory.comp_eqToHom_heq _ _).trans ?_))
    exact (homMk_heq_of_edge_eq P v g₁ hg₁.symm).symm.trans
      (heq_of_eq (HomotopyCategory.homMk_comp_homMk hc.toTruncated).symm)
  · have : (ho Φ).IsEquivalence := (Cat.equivOfIso (asIso (hoFunctor.map Φ))).isEquivalence_functor
    exact ⟨(ho Φ).map_injective, (ho Φ).map_surjective⟩
  · have h₁ : (ho f).map ((eqToIso hF).hom.app (HomotopyCategory.mk y)) =
        eqToHom (congrArg (ho f).obj (Functor.congr_obj hF (HomotopyCategory.mk y))) :=
      (congrArg (ho f).map (eqToHom_app hF _)).trans (eqToHom_map (ho f) _)
    have h := existsUnique_map_edgeClass_comp hf ht hθ hφ hb (N := (ho T).obj ((ho Φ).obj
      (HomotopyCategory.mk y))) (g := g ≫ (ho f).map ((eqToIso hF).hom.app (HomotopyCategory.mk y)))
      (h₁ ▸ (IsHomLift.eqToHom_comp_lift_iff (homotopyIndex D'.proj) φ g _).2 hg)
    refine (existsUnique_congr fun χ => ?_).2 h
    exact Eq.congr_right (Category.assoc _ _ _).symm

end Edges

section Sections

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k} {K K' : SSet.{u + 1}}
  {b : K ⟶ DGAlgebra k} {b' : K' ⟶ DGAlgebra k} {I : (Prestack.dgPoints X : SSet.{u + 1}) ≅ K}
  (hI : I.hom ≫ b = Prestack.dgPoints.algebra X) {I' : (Prestack.dgPoints Y : SSet.{u + 1}) ≅ K'}
  (hI' : I'.hom ≫ b' = Prestack.dgPoints.algebra Y)

/-- The homotopy category of objects of sections. -/
abbrev ObjectsHo (b' : K' ⟶ DGAlgebra k) := ((truncation 2).obj (underlying
  (coCartesianSectionsProj (moduleFamilyProj k) (b' ▷ NFin.{u + 1})) :
    SSet.{u + 1})).HomotopyCategory

/-- The objects of sections, as sheaves. -/
def toSheaves : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (b' ▷ NFin.{u + 1})) :
    SSet.{u + 1}) ⟶ Prestack.QCoh Y :=
  underlyingMap (sectionsPullback (moduleFamilyProj k) I'.hom hI')
    (sectionsPullback_proj (moduleFamilyProj k) _ _)

instance : IsIso (toSheaves hI') :=
  @isIso_underlyingMap _ _ _ _ _ (isIso_sectionsPullback _ I'.hom hI') _

/-- Pullback of objects of sections is pullback of sheaves. -/
theorem toSheaves_pullback {f : K ⟶ K'} (hf : f ≫ b' = b) {D : X ⟶ Y}
    (hD : I.hom ≫ f = Prestack.dgPointsMap D ≫ I'.hom) :
    (underlying _).ι ≫ sectionsPullback (moduleFamilyProj k) f hf ≫
        sectionsPullback (moduleFamilyProj k) I.hom hI =
      toSheaves hI' ≫ Prestack.underlyingPullback D ≫ (underlying _).ι := by
  have hS : sectionsPullback (moduleFamilyProj k) f hf ≫
      sectionsPullback (moduleFamilyProj k) I.hom hI =
        sectionsPullback (moduleFamilyProj k) I'.hom hI' ≫ Prestack.pullback D :=
    (sectionsPullback_comp_eq _ hf hI' hI (Prestack.dgPointsMap_algebra D) hD).trans
      (congrArg (sectionsPullback (moduleFamilyProj k) I'.hom hI' ≫ ·)
        (LanglandsTheory.sectionsPullback_dgPointsMap D))
  exact (congrArg (Subfunctor.ι _ ≫ ·) hS).trans ((congrArg (· ≫ Prestack.pullback D)
      (underlyingMap_ι _ (sectionsPullback_proj _ I'.hom hI')).symm).trans
        (congrArg (toSheaves hI' ≫ ·) (underlyingMap_ι _ (Prestack.pullback_proj D)).symm))

/-- Pullback to a space over the dg points. -/
theorem sectionsFunctor_pullback {t : Z ⟶ X} {d : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ K}
    (hd : d = Prestack.dgPointsMap t ≫ I.hom) (hd' : d ≫ b = Prestack.dgPoints.algebra Z) :
    sectionsFunctor (moduleFamilyProj k) I.hom hI ⋙ ho (Prestack.pullback t) =
      sectionsFunctor (moduleFamilyProj k) d hd' := by
  subst hd
  exact (congrArg (fun F => sectionsFunctor (moduleFamilyProj k) I.hom hI ⋙ ho F)
    (LanglandsTheory.sectionsPullback_dgPointsMap t).symm).trans
      (sectionsFunctor_comp _ I.hom hI _ (Prestack.dgPointsMap_algebra _))

/-- **Maps out of the source of a universal arrow of sheaves**, over spaces identified with those of
dg points. -/
theorem existsUnique_sectionsFunctor_map {f : K ⟶ K'} (hf : f ≫ b' = b) {D : X ⟶ Y}
    (hD : I.hom ≫ f = Prestack.dgPointsMap D ≫ I'.hom) {t : Z ⟶ X}
    {A : (sectionsOn (moduleFamilyProj k) b) _⦋0⦌} {B' : (sectionsOn (moduleFamilyProj k) b') _⦋0⦌}
    {v : Edge A ((sectionsPullback (moduleFamilyProj k) f hf).app _ B')}
    {c₁ c₂ : FinPtd.{u + 1}} {φ : c₁ ⟶ c₂}
    (h : ∃ (x : (Prestack.QCohTensor X : SSet.{u + 1}) _⦋0⦌)
        (m : (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌) (n : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge x m.1) (d : Edge m ((Prestack.underlyingPullback D).app _ n))
        (g : Edge x ((Prestack.pullback D).app _ n.1)),
      x = (sectionsPullback (moduleFamilyProj k) I.hom hI).app _ A ∧
      n.1 = (sectionsPullback (moduleFamilyProj k) I'.hom hI').app _ B' ∧
      g.edge = (sectionsPullback (moduleFamilyProj k) I.hom hI).app _ v.edge ∧
      (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁ φ ∧
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge ∧
      Nonempty (Edge.CompStruct θ (d.map (Subfunctor.ι _)) g) ∧
      (Prestack.sheafPullback D).IsUniversalArrowTo (N := HomotopyCategory.mk n)
        (HomotopyCategory.homMk d.toTruncated))
    (hc₂ : c₂ = FinPtd.of 1)
    {B y : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (b' ▷ NFin.{u + 1})) :
      SSet.{u + 1}) _⦋0⦌} (hB : B.1 = B') {N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hN : N.1 = (sectionsPullback (moduleFamilyProj k) I'.hom hI').app _ y.1)
    {T : ((truncation 2).obj (Prestack.QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((truncation 2).obj (Prestack.QCoh Z : SSet.{u + 1})).HomotopyCategory}
    (hT : ho (Prestack.underlyingPullback t) = T)
    {T' : ((truncation 2).obj (Prestack.QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤
      ((truncation 2).obj (Prestack.QCoh X : SSet.{u + 1})).HomotopyCategory}
    (hT' : ho (Prestack.underlyingPullback D) = T')
    (hb : ∀ {m : (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌}
        (θ : Edge ((sectionsPullback (moduleFamilyProj k) I.hom hI).app _ A) m.1),
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁ φ →
      Function.Bijective (T.map : (HomotopyCategory.mk m ⟶ T'.obj (HomotopyCategory.mk N)) → _))
    {R : SectionsHo (moduleFamilyProj k) b ⥤
      SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra Z)}
    (hR : sectionsFunctor (moduleFamilyProj k) I.hom hI ⋙ ho (Prestack.pullback t) = R)
    {J : ObjectsHo b' ⥤ SectionsHo (moduleFamilyProj k) b'} (hJ : ho (Subfunctor.ι _) = J)
    {v' : (HomotopyCategory.mk A : SectionsHo (moduleFamilyProj k) b) ⟶
      (sectionsFunctor (moduleFamilyProj k) f hf).obj (J.obj (HomotopyCategory.mk B))}
    (hv : HomotopyCategory.homMk v.toTruncated ≍ v')
    {g : R.obj (HomotopyCategory.mk A : SectionsHo (moduleFamilyProj k) b) ⟶
      R.obj ((sectionsFunctor (moduleFamilyProj k) f hf).obj (J.obj (HomotopyCategory.mk y)))}
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift φ g) :
    ∃! ψ : (HomotopyCategory.mk B : ObjectsHo b') ⟶ HomotopyCategory.mk y,
      R.map (v' ≫ (sectionsFunctor (moduleFamilyProj k) f hf).map (J.map ψ)) = g := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨_, _, n, θ, _, _, rfl, hn, hg₁, hφ, hθ, ⟨hc⟩, hd⟩ := h
  subst hB hT hT' hR hJ
  obtain rfl : n = (toSheaves hI').app _ B := Subtype.ext hn
  obtain rfl : N = (toSheaves hI').app _ y := Subtype.ext hN
  cases hv
  let D₁ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj X, Prestack.isSymmetricMonoidal_qcohProj hm _⟩
  let D₂ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hm _⟩
  have H := @existsUnique_ho_map _ _ _ _ D₁ D₂ _ _ (Prestack.isSymMonFunctor_pullback hm t) _ _
    (toSheaves hI') _ _ (toSheaves_pullback hI hI' hf hD) _ B y _ _ _ _ _ hg₁ hc _ _ _ hφ hc₂ hθ
      hd (hb θ hθ hφ)
  exact H hg

end Sections

end UniversalMaps

open UniversalMaps

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  {r : Fin (π.obj (σ.obj 1)).card} (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
  (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (pushHom r))
  (hT : (fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
    Prestack.dgPointsMap (deRhamMap (operationTransport q hlift hfac
      ((SubOperation.toOperation σ).map (pushHom r)))) ≫ (fibreSpaceIso hlift hfac hc hW _).hom)

include hu hT in
/-- **Maps out of a universal value**, read on a prestack over the chains at the start. -/
theorem existsUnique_pulled_valueHom {Z : ClassicalPrestack k}
    (t : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory)
    {y : (outputSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) r : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCoh (partFibre hlift hfac (endPart (π := π) r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : N.1 = (sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW _).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).app _ y.1)
    (hb : ∀ {m : (Prestack.QCoh (partFibre hlift hfac (startPart (π := π) r)).deRham :
        SSet.{u + 1}) _⦋0⦌} (θ : Edge (startTuple hlift hfac hc hW hs r) m.1),
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge → (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) →
      Function.Bijective ((hoPullback t).map : (hoObj m ⟶ (hoPullback (operationTransport q hlift
        hfac ((SubOperation.toOperation σ).map (pushHom r)))).obj (hoObj N)) → _))
    {d : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) (startPart (π := π) r)}
    (hd : d = Prestack.dgPointsMap (deRhamMap t) ≫ (fibreSpaceIso hlift hfac hc hW _).hom)
    (hd' : d ≫ partSpace.base _ (pullback.snd a (toAnimated k)) _ =
      Prestack.dgPoints.algebra Z.deRham)
    {g : (sectionsFunctor (moduleFamilyProj k) d hd').obj (valueObj hs (startPart r)) ⟶
      (sectionsFunctor (moduleFamilyProj k) d hd').obj ((sectionsFunctor (moduleFamilyProj k)
        T.target T.target_base).obj (HomotopyCategory.mk y.1))}
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom r)) g) :
    ∃! ψ : (HomotopyCategory.mk (outputValue r hs) : ((truncation 2).obj (outputSections
        (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k) r :
          SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk y,
      (sectionsFunctor (moduleFamilyProj k) d hd').map (T.valueHom hs ≫
        (sectionsFunctor (moduleFamilyProj k) T.target T.target_base).map
          ((outputFunctor _ _ _ r).map ψ)) = g :=
  existsUnique_sectionsFunctor_map (fibreSpaceIso_hom_base hlift @hfac hc hW _)
    (fibreSpaceIso_hom_base hlift @hfac hc hW _) T.target_base hT
    (exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT) (toFinPtd_endPart r)
    (B := outputValue r hs) rfl hN (T := hoPullback t)
    (T' := hoPullback (operationTransport q hlift _ _)) rfl rfl hb
    (sectionsFunctor_pullback _ hd hd') rfl HEq.rfl hg

end SatakeTheory
