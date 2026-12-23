import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RestrictedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionColumns

/-!
# Natural columns of sections

The values of a sheaf `K` on `B` at torsors are identified with columns of functions on the torsors.
Then a section of the pullback of `K` to `Y` has a column at every point of a family of dg points of
`Y` whose values are torsors.  The columns are natural in the point, and a map from the pullback of
`K` along `Z ⟶ B` to a sheaf on `Z` acts on them by a natural transformation.

## Main definitions

* `SatakeTheory.MainEquivalence.pointColumn`: the column of a section at a point.

## Main results

* `SatakeTheory.MainEquivalence.map_pointColumn`: the columns are natural.
* `SatakeTheory.MainEquivalence.exists_natural_columns`: maps of sheaves on the columns.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Columns

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B Y : Prestack k} {n : ℕ} {c : Fin n → Fin n → H} (g : Y ⟶ B) {J : Type (u + 1)}
  [Category.{u} J] {P : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} {T : J ⥤ LocallyTrivialTorsor k H}
  {s : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints B : SSet.{u + 1})}
  (θ : nerveToHo ⋙ mapHo (P ≫ dgPointsMap g) ≅ T ⋙ nerveToHo ⋙ mapHo s)
  {K : StableHomotopy (isStableCategory_qcoh B)}
  (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ torsorColumns c)

/-- The column at the point `q` of a section of the pullback of a sheaf. -/
def pointColumn (q : J) : (unitObject Y ⟶ (hoPull g).obj K) →+ columnSections c (T.obj q).torsor :=
  sectionColumn g K (v := P.app (op ⦋0⦌) (nerveEquiv.symm q)) rfl (valueColumns θ τ q)

/-- The columns of a section are natural in the point. -/
theorem map_pointColumn {q q' : J} (m : q ⟶ q') (u : unitObject Y ⟶ (hoPull g).obj K) :
    ((torsorColumns c).map (T.map m)).map (pointColumn g θ τ q u) = pointColumn g θ τ q' u := by
  have h := congrArg (fun φ => RingModule.Hom.map φ (pullbackValue g K
    (v := P.app (op ⦋0⦌) (nerveEquiv.symm q)) rfl u)) (valueColumns_naturality θ τ m)
  refine h.symm.trans (congrArg (valueColumns θ τ q').map ?_)
  exact sheafValueMap_pullbackValue g rfl rfl ((nerve.edgeMk m).map P) u

/-- A section with column zero has value zero. -/
theorem sectionValue_eq_zero_of_column {q : J} {u : CoarseFunctor.unitObject Y ⟶ (hoPull g).obj K}
    (h : ((sheafPointHomology K.as.as).map (θ.hom.app q) ≫ τ.hom.app (T.obj q)).map
      (pullbackValue g K (v := P.app (op ⦋0⦌) (nerveEquiv.symm q)) rfl u) = 0) :
    CoarseFunctor.sectionValue _ (P.app (op ⦋0⦌) (nerveEquiv.symm q)) u = 0 := by
  have h₁ := (bijective_elementColumn (valueColumns θ τ q) (isIso_valueColumns θ τ q)).1
    (h.trans (map_zero (elementColumn (valueColumns θ τ q))).symm)
  exact (bijective_eqToHom_map (sheafValue_pullback_eq g K rfl)).1 (h₁.trans (map_zero _).symm)

end Columns

section Values

/-- Values of equal functors at the maps of their source. -/
theorem map_app_eqToHom {A A' D D' : Type*} [Category* A] [Category* A'] [Category* D]
    [Category* D'] {k : Type u} [CommRing k] {F : A ⥤ D ⥤ RingModule k}
    {F' : A' ⥤ D' ⥤ RingModule k} {P : A ⥤ A'} {b : D} {v : D'}
    (h : F.flip.obj b = P ⋙ F'.flip.obj v) {K K' : A} (φ : K ⟶ K')
    (a : (F'.obj (P.obj K)).obj v = (F.obj K).obj b)
    (a' : (F'.obj (P.obj K')).obj v = (F.obj K').obj b) (x : ((F'.obj (P.obj K)).obj v).module) :
    ((F.map φ).app b).map ((eqToHom a).map x) =
      (eqToHom a').map (((F'.map (P.map φ)).app v).map x) := by
  have h' : Arrow.mk ((F.map φ).app b) = Arrow.mk ((F'.map (P.map φ)).app v) :=
    congrArg (fun G => Arrow.mk (G.map φ)) h
  exact map_eqToHom_of_arrowMk h' a a' x

variable {k : Type u} [Field k] [CharZero k] {B Y : Prestack k} (g : Y ⟶ B)
  {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {b : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
  (e : (dgPointsMap g).app (op ⦋0⦌) v = b)

theorem pullbackValue_apply (K : StableHomotopy (isStableCategory_qcoh B))
    (x : unitObject Y ⟶ (hoPull g).obj K) : pullbackValue g K e x =
      (eqToHom (sheafValue_pullback_eq g K e)).map (sectionValue _ v x) :=
  (DFunLike.congr_fun (Eq.refl (pullbackValue g K e)) x).trans (AddMonoidHom.comp_apply _ _ x)

/-- **Maps of sheaves** take the values of sections of pullbacks to those of their images. -/
theorem pullbackValue_map {K K' : StableHomotopy (isStableCategory_qcoh B)} (φ : K ⟶ K')
    (x : unitObject Y ⟶ (hoPull g).obj K) :
    pullbackValue g K' e (x ≫ (hoPull g).map φ) =
      (((sheafValues B).map φ).app (HomotopyCategory.mk b)).map (pullbackValue g K e x) := by
  subst e
  refine (pullbackValue_apply g rfl K' _).trans (Eq.symm ?_)
  refine (congrArg (((sheafValues B).map φ).app _).map (pullbackValue_apply g rfl K x)).trans ?_
  refine (map_app_eqToHom (sheafValues_pullback g v) φ _ (sheafValue_pullback_eq g K' rfl) _).trans
    ?_
  exact congrArg _ (sheafValues_map_sectionValue _ x ((hoPull g).map φ))

/-- The values of sections of a pullback along a composite. -/
theorem pullbackValue_hoPullComp {Y' : Prestack k} {j : Y' ⟶ Y} {g' : Y' ⟶ B} (w : j ≫ g = g')
    {K : StableHomotopy (isStableCategory_qcoh B)}
    {v' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (ej : (dgPointsMap j).app (op ⦋0⦌) v' = v)
    (e' : (dgPointsMap g').app (op ⦋0⦌) v' = b)
    (x : unitObject Y' ⟶ (hoPull j).obj ((hoPull g).obj K)) :
    pullbackValue g' K e' (x ≫ (hoPullComp w).hom.app K) =
      (eqToHom (sheafValue_pullback_eq g K e)).map (pullbackValue j ((hoPull g).obj K) ej x) := by
  obtain ⟨h, hw⟩ := exists_sectionValue_comp (exists_eqToHom_of_app (exists_hoPullComp_app w K))
    x v'
  refine (congrArg (eqToHom (sheafValue_pullback_eq g' K e')).map hw).trans ?_
  exact eqToHom_map_eqToHom_map _ _ (sheafValue_pullback_eq j ((hoPull g).obj K) ej)
    (sheafValue_pullback_eq g K e) _

end Values

section Induced

/-- Composites of functors with equal parts. -/
theorem exists_iso_of_comp_eq {J C₁ C₂ C₃ R : Type*} [Category* J] [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* R] (G : J ⥤ C₁) {F₁ : C₁ ⥤ C₂} {F₂ : C₂ ⥤ C₃} {F : C₁ ⥤ C₃}
    (h : F₁ ⋙ F₂ = F) {S' : C₂ ⥤ R} {S : C₃ ⥤ R} (h' : S' = F₂ ⋙ S) :
    ∃ ε : G ⋙ F₁ ⋙ S' ≅ (G ⋙ F) ⋙ S, ∀ T, ∃ e, ε.hom.app T = eqToHom e := by
  subst h h'
  exact ⟨Iso.refl _, fun T => ⟨rfl, rfl⟩⟩

/-- Images of a square, followed by a square. -/
theorem map_comp_comp_eq {D R : Type*} [Category* D] [Category* R] (S : D ⥤ R) {x₀ x₁ x₂ x₃ y : D}
    {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {θ : x₀ ⟶ y} {σ : y ⟶ x₃} {z z' : R}
    {t : S.obj y ⟶ z} {t' : S.obj x₃ ⟶ z'} {m : z ⟶ z'} (h : a ≫ b ≫ c = θ ≫ σ)
    (h' : S.map σ ≫ t' = t ≫ m) :
    (S.map θ ≫ t) ≫ m = S.map a ≫ S.map b ≫ S.map c ≫ t' := by
  rw [Category.assoc, ← h', ← S.map_comp_assoc, ← h]
  simp

section Modules

variable {k : Type u} [CommRing k] {M₀ M₁ M₂ M₃ N₁ N₂ N₃ N₄ N₅ : RingModule k}

theorem map_comp_comp_apply {a : M₀ ⟶ M₁} {b : M₁ ⟶ M₂} {c : M₂ ⟶ M₃} {i : N₁ ⟶ M₁} {i' : N₂ ⟶ M₂}
    {θ : N₁ ⟶ N₂} {x : M₀.module} {z : N₁.module} (h : i.map z = a.map x)
    (h' : b.map (i.map z) = i'.map (θ.map z)) :
    (a ≫ b ≫ c).map x = (i' ≫ c).map (θ.map z) := by
  change c.map (b.map (a.map x)) = c.map (i'.map (θ.map z))
  rw [← h, h']

theorem map_comp_apply_eq {γ : N₁ ⟶ N₃} {θ : N₁ ⟶ N₂} {θ' : N₃ ⟶ N₄} {γ' : N₂ ⟶ N₄} {t : N₄ ⟶ N₅}
    {δ : N₂ ⟶ M₁} {δ' : M₁ ⟶ N₂} {z : N₁.module} {p : N₃.module} {c : M₁.module}
    (hp : p = γ.map z) (h : θ ≫ γ' = γ ≫ θ') (hc : c = δ.map (θ.map z)) (hδ : δ ≫ δ' = 𝟙 _) :
    (θ' ≫ t).map p = (δ' ≫ γ' ≫ t).map c := by
  subst hp hc
  have h₁ := congrArg (fun m => t.map (RingModule.Hom.map m z)) h
  have h₂ := congrArg (fun m => t.map (γ'.map (RingModule.Hom.map m (θ.map z)))) hδ
  exact h₁.symm.trans h₂.symm

end Modules

variable {k : Type u} [Field k] [CharZero k] {B Z : Prestack k} {f : Z ⟶ B}
  {L L' : Type (u + 1)} [Category.{u} L] [Category.{u} L'] {I : L' ⥤ L}
  {s : nerve L ⟶ (dgPoints B : SSet.{u + 1})} {s' : nerve L' ⟶ (dgPoints Z : SSet.{u + 1})}
  (β : nerveToHo ⋙ mapHo (s' ≫ dgPointsMap f) ≅ I ⋙ nerveToHo ⋙ mapHo s)
  {K : StableHomotopy (isStableCategory_qcoh B)} {C : L ⥤ RingModule k}
  (τ : nerveToHo ⋙ mapHo s ⋙ sheafPointHomology K.as.as ≅ C)

/-- The values of the pullback of a sheaf, from an isomorphism of the values of the map. -/
theorem exists_pulledValues :
    ∃ δ : nerveToHo ⋙ mapHo s' ⋙ sheafPointHomology ((hoPull f).obj K).as.as ≅ I ⋙ C,
      ∀ T, δ.hom.app T =
        eqToHom (sheafValue_pullback f K (s'.app (op ⦋0⦌) (nerveEquiv.symm T))) ≫
          (sheafPointHomology K.as.as).map (β.hom.app T) ≫ τ.hom.app (I.obj T) := by
  obtain ⟨ε, hε⟩ := exists_iso_of_comp_eq (nerveToHo (C := L'))
    (SegalFibration.mapHo_comp s' (dgPointsMap f)).symm (sheafPointHomology_pullback f K.as.as)
  refine ⟨ε ≪≫ Functor.isoWhiskerRight β (sheafPointHomology K.as.as) ≪≫
    Functor.isoWhiskerLeft I τ, fun T => ?_⟩
  obtain ⟨e, he⟩ := hε T
  exact congrArg (· ≫ (sheafPointHomology K.as.as).map (β.hom.app T) ≫ τ.hom.app (I.obj T)) he

section Squares

variable {Y Y' : Prestack k} {g : Y ⟶ B} {g' : Y' ⟶ Z} {j : Y' ⟶ Y} (w : j ≫ g = g' ≫ f)
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
  (d : Edge y ((dgPointsMap j).app (op ⦋0⦌) y'))
  (e : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap j).app (op ⦋0⦌) y') =
    (dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap g').app (op ⦋0⦌) y'))
  {u : unitObject Y ⟶ (hoPull g).obj K} {x : unitObject Y' ⟶ (hoPull g').obj ((hoPull f).obj K)}
  (hx : x ≫ (hoPullComp (Eq.refl (g' ≫ f))).hom.app K = restrictSection w u)

include hx in
/-- The values of the pullback of a section along a square. -/
theorem pullbackValue_of_square :
    (eqToHom (sheafValue_pullback f K ((dgPointsMap g').app (op ⦋0⦌) y'))).map
        (pullbackValue g' ((hoPull f).obj K) (Eq.refl ((dgPointsMap g').app (op ⦋0⦌) y')) x) =
      (sheafValueMap K ((d.map (dgPointsMap g)).ofEq rfl e)).map
        (pullbackValue g K (Eq.refl ((dgPointsMap g).app (op ⦋0⦌) y)) u) := by
  have e' : (dgPointsMap (g' ≫ f)).app (op ⦋0⦌) y' =
      (dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap g').app (op ⦋0⦌) y') :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_comp g' f) (op ⦋0⦌)) y'
  refine (pullbackValue_hoPullComp f rfl (Eq.refl (g' ≫ f)) rfl e' x).symm.trans ?_
  refine (congrArg (pullbackValue (g' ≫ f) K e') hx).trans ?_
  exact pullbackValue_pullSection g rfl w e' d e u

variable {β τ} {δ : nerveToHo ⋙ mapHo s' ⋙ sheafPointHomology ((hoPull f).obj K).as.as ≅ I ⋙ C}
  {T : L} {T' : L'} (hδ : δ.hom.app T' =
    eqToHom (sheafValue_pullback f K (s'.app (op ⦋0⦌) (nerveEquiv.symm T'))) ≫
      (sheafPointHomology K.as.as).map (β.hom.app T') ≫ τ.hom.app (I.obj T'))
  {α : T ⟶ I.obj T'}
  {θ : (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) y) :
    ((truncation 2).obj (dgPoints B : SSet.{u + 1})).HomotopyCategory) ⟶
      HomotopyCategory.mk (s.app (op ⦋0⦌) (nerveEquiv.symm T))}
  {θ' : (HomotopyCategory.mk ((dgPointsMap g').app (op ⦋0⦌) y') :
    ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶
      HomotopyCategory.mk (s'.app (op ⦋0⦌) (nerveEquiv.symm T'))}
  (h : HomotopyCategory.homMk ((d.map (dgPointsMap g)).ofEq rfl e).toTruncated ≫
      (mapHo (dgPointsMap f)).map θ' ≫ β.hom.app T' = θ ≫ (mapHo s).map (nerveToHo.map α))

include hx hδ h in
/-- Its columns. -/
theorem map_column_of_square :
    (C.map α).map (((sheafPointHomology K.as.as).map θ ≫ τ.hom.app T).map
        (pullbackValue g K (Eq.refl ((dgPointsMap g).app (op ⦋0⦌) y)) u)) =
      (δ.hom.app T').map (((sheafPointHomology ((hoPull f).obj K).as.as).map θ').map
        (pullbackValue g' ((hoPull f).obj K) (Eq.refl ((dgPointsMap g').app (op ⦋0⦌) y')) x)) := by
  have h₁ := map_eqToHom_of_arrowMk
    (congrArg (fun F => Arrow.mk (F.map θ')) (sheafPointHomology_pullback f K.as.as).symm)
    (sheafValue_pullback f K ((dgPointsMap g').app (op ⦋0⦌) y'))
    (sheafValue_pullback f K (s'.app (op ⦋0⦌) (nerveEquiv.symm T')))
    (pullbackValue g' ((hoPull f).obj K) (Eq.refl ((dgPointsMap g').app (op ⦋0⦌) y')) x)
  have h₂ := pullbackValue_of_square w d e hx
  have hM := map_comp_comp_eq (sheafPointHomology K.as.as) h (τ.hom.naturality α)
  refine (congrArg (fun m => RingModule.Hom.map m (pullbackValue g K
    (Eq.refl ((dgPointsMap g).app (op ⦋0⦌) y)) u)) hM).trans ?_
  refine (map_comp_comp_apply h₂ h₁).trans ?_
  exact congrArg (fun m => RingModule.Hom.map m _) hδ.symm

end Squares

/-- **Columns of pullbacks of sections**: maps from the pullback of a sheaf act on the columns by a
natural transformation. -/
theorem exists_natural_columns {K' : StableHomotopy (isStableCategory_qcoh Z)}
    (φ : (hoPull f).obj K ⟶ K') {C' : L' ⥤ RingModule k}
    (τ' : nerveToHo ⋙ mapHo s' ⋙ sheafPointHomology K'.as.as ≅ C') :
    ∃ G : I ⋙ C ⟶ C', ∀ {Y Y' : Prestack k} {g : Y ⟶ B} {g' : Y' ⟶ Z} {j : Y' ⟶ Y}
      (w : j ≫ g = g' ≫ f) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} (d : Edge y ((dgPointsMap j).app (op ⦋0⦌) y'))
      (e : (dgPointsMap g).app (op ⦋0⦌) ((dgPointsMap j).app (op ⦋0⦌) y') =
        (dgPointsMap f).app (op ⦋0⦌) ((dgPointsMap g').app (op ⦋0⦌) y'))
      {u : unitObject Y ⟶ (hoPull g).obj K} {x : unitObject Y' ⟶ (hoPull g').obj ((hoPull f).obj K)}
      (_ : x ≫ (hoPullComp (Eq.refl (g' ≫ f))).hom.app K = restrictSection w u)
      {T : L} {T' : L'} {α : T ⟶ I.obj T'}
      {θ : (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) y) :
        ((truncation 2).obj (dgPoints B : SSet.{u + 1})).HomotopyCategory) ⟶
          HomotopyCategory.mk (s.app (op ⦋0⦌) (nerveEquiv.symm T))}
      {θ' : (HomotopyCategory.mk ((dgPointsMap g').app (op ⦋0⦌) y') :
        ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶
          HomotopyCategory.mk (s'.app (op ⦋0⦌) (nerveEquiv.symm T'))}
      (_ : HomotopyCategory.homMk ((d.map (dgPointsMap g)).ofEq rfl e).toTruncated ≫
        (mapHo (dgPointsMap f)).map θ' ≫ β.hom.app T' = θ ≫ (mapHo s).map (nerveToHo.map α)),
      ((sheafPointHomology K'.as.as).map θ' ≫ τ'.hom.app T').map
          (pullbackValue g' K' (Eq.refl ((dgPointsMap g').app (op ⦋0⦌) y'))
            (x ≫ (hoPull g').map φ)) =
        (G.app T').map ((C.map α).map (((sheafPointHomology K.as.as).map θ ≫ τ.hom.app T).map
          (pullbackValue g K (Eq.refl ((dgPointsMap g).app (op ⦋0⦌) y)) u))) := by
  obtain ⟨δ, hδ⟩ := exists_pulledValues β τ
  refine ⟨δ.inv ≫ Functor.whiskerLeft (nerveToHo ⋙ mapHo s') ((sheafValues Z).map φ) ≫ τ'.hom, ?_⟩
  intro Y Y' g g' j w y y' d e u x hx T T' α θ θ' h
  exact map_comp_apply_eq (pullbackValue_map g' rfl φ x) (((sheafValues Z).map φ).naturality θ')
    (map_column_of_square w d e hx (hδ T') h) (δ.hom_inv_id_app T')

end Induced

end SatakeTheory.MainEquivalence
