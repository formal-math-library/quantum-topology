import Canon.Lemmas.MainEquivalence.Hecke.InducedOffPoints
import Canon.Lemmas.MainEquivalence.Hecke.OffModifications

/-!
# Induced modifications

A homomorphism of groups takes modifications of a bundle at some points of a tuple to those of the
induced bundle.

## Main results

* `SatakeTheory.MainEquivalence.OffPoint.map_ofIso_comp_eq`: modifications of two bundles and of
  induced ones that extend them are compatible.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver existsUnique_induced_desc)

namespace SatakeTheory.MainEquivalence.OffPoint

/-- Composites with one map agree when squares commute. -/
theorem comp_eq_comp_of_five {C : Type*} [Category* C] {R A B D E I J : C} {r : R ⟶ A} {m : A ⟶ B}
    {n : B ⟶ I} {q : I ⟶ J} {a : B ⟶ J} {b : A ⟶ D} {c : D ⟶ J} {d : R ⟶ E} {v : E ⟶ D} {e : E ⟶ J}
    {t : R ⟶ I} (h₁ : n ≫ q = a) (h₂ : m ≫ a = b ≫ c) (hr : r ≫ b = d ≫ v) (hv : v ≫ c = e)
    (h₅ : t ≫ q = d ≫ e) : (r ≫ m ≫ n) ≫ q = t ≫ q := by
  rw [Category.assoc, Category.assoc, h₁, h₂, reassoc_of% hr, hv, h₅]

/-- Two commutative squares side by side. -/
theorem comp_eq_comp_of_two {C : Type*} [Category* C] {A B D E I J : C} {p : A ⟶ B} {q : B ⟶ I}
    {a : A ⟶ D} {u : D ⟶ I} {s : D ⟶ E} {t : E ⟶ J} {v : I ⟶ J} (e : p ≫ q = a ≫ u)
    (e' : s ≫ t = u ≫ v) : a ≫ s ≫ t = p ≫ q ≫ v := by
  rw [e', reassoc_of% e]

/-- Composites through an isomorphism and its inverse agree. -/
theorem comp_eq_comp_of_inv {C : Type*} [Category* C] {Q Q' S S' I J : C} {t : Q ⟶ Q'} {b : Q' ⟶ I}
    {B : I ⟶ J} {i : Q ⟶ I} {j : S ⟶ J} {β : S ≅ Q} {β' : S' ≅ Q'} {r : S ⟶ S'} {a : S' ⟶ J}
    (hb : t ≫ b = i) (hB : i ≫ B = (β.inv ≫ 𝟙 S) ≫ j) (h : β.hom ≫ t = r ≫ β'.hom)
    (ha : r ≫ a = j) : t ≫ b ≫ B = t ≫ (β'.inv ≫ 𝟙 S') ≫ a := by
  have e : t ≫ β'.inv = β.inv ≫ r := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, β.inv_hom_id_assoc]
  rw [reassoc_of% hb, hB, Category.comp_id, Category.comp_id, reassoc_of% e, ha]

/-- Maps out of an induced torsor are determined on the torsor. -/
theorem hom_eq_of_equivariant {B : Scheme.{u}} {H H' : Over B} [GrpObj H] [GrpObj H'] {π : H ⟶ H'}
    [IsMonHom π] {Y Y' : Over B} {E : SchemeTorsor H Y'} {E' : SchemeTorsor H' Y'}
    {P : SchemeTorsor H' Y} {t : E.tot ⟶ E'.tot} (ht : t ≫ E'.proj = E.proj)
    (ht' : E.act ≫ t = lift (fst _ _ ≫ t) (snd _ _ ≫ π) ≫ E'.act) {f g : Y' ⟶ Y}
    {m : MapOver f E' P} {n : MapOver g E' P} (h : t ≫ m.hom = t ≫ n.hom) : m.hom = n.hom := by
  obtain rfl : f = g := E.cancel_proj (by
    rw [← ht, Category.assoc, Category.assoc, ← m.isPullback.w, ← n.isPullback.w, reassoc_of% h])
  exact (existsUnique_induced_desc π t ht ht' (q := f) (F := P) (t ≫ n.hom)
    (by rw [Category.assoc, n.isPullback.w, ← Category.assoc, ht])
    (by rw [reassoc_of% ht', n.act_hom, comp_lift_assoc]; simp)).unique
    ⟨h, m.isPullback.w, m.act_hom⟩ ⟨rfl, n.isPullback.w, n.act_hom⟩

variable {k : CommRingCat.{u}} {X G G' : Over (Spec k)} [GrpObj G] [GrpObj G']
  [IsSeparated X.hom] {π : G ⟶ G'} [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] {ι σ : Type u} [Fintype ι] {l : ι → σ}

/-- Morphisms over an identity lie over that of the complement. -/
theorem bundle_hom_proj {R : CommAlgCat.{u} k} {x : σ → ((algSpec k).obj (op R) ⟶ X)}
    {S Q : SchemeTorsor G (graphsComplement fun i => x (l i))}
    (m : (⟨R, x, S⟩ : OffPoint X G l) ⟶ ⟨R, x, Q⟩) (hm : m.map = 𝟙 R) :
    m.bundle.hom ≫ S.proj = Q.proj := by
  have e : graphsComplementMap ((algSpec k).map m.map.op) (fun i => x (l i)) (fun i => x (l i))
      (fun i => m.points_eq (l i)) = 𝟙 _ := by
    obtain ⟨f, p, b⟩ := m
    obtain rfl : f = 𝟙 R := hm
    exact graphsComplementMap_id _
  exact m.bundle.isPullback.w.trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))

/-- The restriction of an induced bundle is induced from the restriction. -/
theorem comp_inducedRestriction_restrictionMap {P : BunPoint X G}
    {F : SchemeTorsor G' (X ⊗ (algSpec k).obj (op P.algebra))}
    {s : (LanglandsTheory.BunPicard.inducedFunctor X π).obj P ⟶ ⟨P.algebra, F⟩}
    (hs : s.map = 𝟙 P.algebra) {x : σ → ((algSpec k).obj (op P.algebra) ⟶ X)}
    (h : ∀ i, x i = (algSpec k).map (𝟙 P.algebra).op ≫ x i)
    (h' : ∀ i, x i = (algSpec k).map s.map.op ≫ x i) {v : P.torsor.tot ⟶ F.tot}
    (hv : v ≫ s.torsor.hom = toInducedAlong π P.torsor)
    {r : (P.torsor.pullback (graphsComplementι fun i => x (l i))).tot ⟶
      (F.pullback (graphsComplementι fun i => x (l i))).tot}
    (hr : r ≫ F.pullbackFst _ = P.torsor.pullbackFst _ ≫ v)
    (hp : r ≫ (F.pullback _).proj = (P.torsor.pullback _).proj) :
    r ≫ (inducedRestriction (l := l) π P h ≫ restrictionMap s h').bundle.hom =
      toInducedAlong π (P.torsor.pullback (graphsComplementι fun i => x (l i))) := by
  have h₁ := bundle_hom_proj (inducedRestriction (l := l) π P h ≫ restrictionMap s h')
    ((Category.id_comp s.map).trans hs)
  exact (inducedMapOver π (MapOver.ofPullback P.torsor _)).isPullback.hom_ext
    (comp_eq_comp_of_five (inducedRestriction_hom (l := l) π P h)
      (restrictionMap_hom_fst (l := l) s h') hr hv (toInducedAlong_inducedMapOver (π := π)
        (MapOver.ofPullback P.torsor (graphsComplementι fun i => x (l i)))))
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) h₁).trans
      (hp.trans (toInducedAlong_proj π _).symm)))

/-- **Modifications of bundles and of induced ones** are compatible. -/
theorem map_ofIso_comp_eq {R : CommAlgCat.{u} k} {x : σ → ((algSpec k).obj (op R) ⟶ X)}
    {S Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    {S' Q' : SchemeTorsor G' (X ⊗ (algSpec k).obj (op R))}
    {β : S.pullback (graphsComplementι fun i => x (l i)) ≅
      Q.pullback (graphsComplementι fun i => x (l i))}
    {β' : S'.pullback (graphsComplementι fun i => x (l i)) ≅
      Q'.pullback (graphsComplementι fun i => x (l i))}
    {a : (inducedFunctor X π l).obj (restriction l ⟨R, S⟩ x) ⟶ restriction l ⟨R, S'⟩ x}
    {b : (inducedFunctor X π l).obj (restriction l ⟨R, Q⟩ x) ⟶ restriction l ⟨R, Q'⟩ x}
    (hab : a.map = b.map)
    {r : (S.pullback (graphsComplementι fun i => x (l i))).tot ⟶
      (S'.pullback (graphsComplementι fun i => x (l i))).tot}
    {t : (Q.pullback (graphsComplementι fun i => x (l i))).tot ⟶
      (Q'.pullback (graphsComplementι fun i => x (l i))).tot}
    (ht : t ≫ (Q'.pullback _).proj = (Q.pullback _).proj)
    (ht' : (Q.pullback _).act ≫ t = lift (fst _ _ ≫ t) (snd _ _ ≫ π) ≫ (Q'.pullback _).act)
    (ha : r ≫ a.bundle.hom = toInducedAlong π _) (hb : t ≫ b.bundle.hom = toInducedAlong π _)
    (h : β.hom.hom ≫ t = r ≫ β'.hom.hom) :
    (inducedFunctor X π l).map (ofIso β) ≫ b = a ≫ ofIso β' :=
  let γ : (S.pullback (graphsComplementι fun i => x (l i))).tot ≅ (Q.pullback _).tot :=
    ⟨β.hom.hom, β.inv.hom, congrArg SchemeTorsor.Hom.hom β.hom_inv_id,
      congrArg SchemeTorsor.Hom.hom β.inv_hom_id⟩
  let γ' : (S'.pullback (graphsComplementι fun i => x (l i))).tot ≅ (Q'.pullback _).tot :=
    ⟨β'.hom.hom, β'.inv.hom, congrArg SchemeTorsor.Hom.hom β'.hom_inv_id,
      congrArg SchemeTorsor.Hom.hom β'.inv_hom_id⟩
  Hom.ext ((Category.id_comp _).trans (hab.symm.trans (Category.comp_id _).symm))
    (hom_eq_of_equivariant ht ht' (m := ((inducedFunctor X π l).map (ofIso β) ≫ b).bundle)
      (n := (a ≫ ofIso β').bundle) (comp_eq_comp_of_inv (β := γ) (β' := γ') hb
        (toInducedAlong_inducedMapOver (π := π) (ofIso (l := l) (x := x) β).bundle) h ha))

/-- Restriction commutes with induction and with a map from the induced bundle. -/
theorem inducedRestriction_comp_eq {b : BunPoint X G} {b' : BunPoint X G'}
    (s : (LanglandsTheory.BunPicard.inducedFunctor X π).obj b ⟶ b')
    {x x₁ y : σ → ((algSpec k).obj (op b.algebra) ⟶ X)}
    {x₂ x₃ : σ → ((algSpec k).obj (op b'.algebra) ⟶ X)}
    (h : ∀ i, x₁ i = (algSpec k).map (𝟙 b.algebra).op ≫ x i)
    (h₁ : ∀ i, x₂ i = (algSpec k).map s.map.op ≫ x₁ i)
    (h₂ : ∀ i, x₃ i = (algSpec k).map (BunPoint.Hom.map (𝟙 b')).op ≫ x₂ i)
    (h₃ : ∀ i, y i = (algSpec k).map (BunPoint.Hom.map (𝟙 b)).op ≫ x i)
    (h₄ : ∀ i, y i = (algSpec k).map (𝟙 b.algebra).op ≫ y i)
    (h₅ : ∀ i, x₃ i = (algSpec k).map s.map.op ≫ y i) :
    inducedRestriction (l := l) π b h ≫ restrictionMap s h₁ ≫ restrictionMap (𝟙 b') h₂ =
      (inducedFunctor X π l).map (restrictionMap (𝟙 b) h₃) ≫ inducedRestriction π b h₄ ≫
        restrictionMap s h₅ := by
  have hx (i) : y i = (algSpec k).map (BunPoint.Hom.map
      ((LanglandsTheory.BunPicard.inducedFunctor X π).map (𝟙 b))).op ≫ x₁ i :=
    (h₃ i).trans (congrArg (_ ≫ ·) ((eq_map_id_comp (x i)).trans (h i).symm))
  have e := inducedRestriction_naturality (l := l) π (𝟙 b) h h₄ h₃ hx
  have e₂ : restrictionMap (l := l) s h₁ ≫ restrictionMap (𝟙 b') h₂ =
      restrictionMap ((LanglandsTheory.BunPicard.inducedFunctor X π).map (𝟙 b)) hx ≫
        restrictionMap s h₅ :=
    restrictionMap_square ((Category.comp_id s).trans ((Category.id_comp s).symm.trans
      (congrArg (· ≫ s) ((LanglandsTheory.BunPicard.inducedFunctor X π).map_id b).symm))) _ _ _ _
  exact comp_eq_comp_of_two e e₂

end SatakeTheory.MainEquivalence.OffPoint
