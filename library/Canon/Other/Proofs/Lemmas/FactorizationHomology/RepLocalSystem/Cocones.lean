import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.SystemMonodromy

/-!
# Cocones on the disc algebra as monodromy data

A cocone on the disc algebra of representations is the system of its monodromy, and maps of such
cocones are maps of the functors intertwining the data. So a category receiving a cocontinuous
functor from the representations with a universal monodromy datum is the bicolimit of the disc
algebra.
-/

open CategoryTheory Limits TopologicalSpace Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Canon

universe v v' w w' u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M]

namespace RepMonodromy

variable {Γ : Type u} [Group Γ] {E : Type w} [Category.{v} E] {F F' F'' : AlgebraicRep G ⥤ E}
  {θ : RepMonodromy Γ F} {θ' : RepMonodromy Γ F'} {θ'' : RepMonodromy Γ F''}

/-- A monodromy datum followed by a functor. -/
def map (θ : RepMonodromy Γ F) {E' : Type w'} [Category.{v'} E'] (Φ : E ⥤ E') :
    RepMonodromy Γ (F ⋙ Φ) where
  hom I _ :=
    { toFun γ := (Functor.isoWhiskerRight (θ.hom I γ) Φ :
        restrict (powerDiag G I) ⋙ F ⋙ Φ ≅ restrict (powerDiag G I) ⋙ F ⋙ Φ)
      map_one' := Iso.ext <| NatTrans.ext <| funext fun W => by
        show Φ.map ((θ.hom I 1).hom.app W) = 𝟙 _
        rw [map_one]
        exact Φ.map_id _
      map_mul' γ δ := Iso.ext <| NatTrans.ext <| funext fun W => by
        show Φ.map ((θ.hom I (γ * δ)).hom.app W) =
          Φ.map ((θ.hom I δ).hom.app W) ≫ Φ.map ((θ.hom I γ).hom.app W)
        rw [map_mul]
        exact Φ.map_comp _ _ }
  hom_comp f δ W := congrArg Φ.map (θ.hom_comp f δ W)

/-- Intertwining maps compose. -/
theorem Intertwines.comp {e : F ⟶ F'} {e' : F' ⟶ F''} (h : θ.Intertwines θ' e)
    (h' : θ'.Intertwines θ'' e') : θ.Intertwines θ'' (e ≫ e') := fun I _ γ W => by
  simp only [NatTrans.comp_app, Category.assoc, ← h' I γ W]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h I γ W))).trans
      (Category.assoc _ _ _)

/-- The inverse of an intertwining isomorphism intertwines. -/
theorem Intertwines.inv {e : F ≅ F'} (h : θ.Intertwines θ' e.hom) : θ'.Intertwines θ e.inv :=
  fun I _ γ W => by
  refine (cancel_epi (e.hom.app ((restrict (powerDiag G I)).obj W))).1 ?_
  refine Eq.trans ?_ (e.hom_inv_id_app_assoc _ _).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h I γ W).symm)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.hom_inv_id_app _)).trans
    (Category.comp_id _))

end RepMonodromy

namespace DiscSystem

variable {E : Type w} [Category.{v} E] {T T' : DiscSystem G n M E}
  [IsHausdorffLocallyEuclidean n M] {x₀ : M} {m : ∀ U, T.app U ⟶ T'.app U}

/-- Compatible isomorphisms give isomorphisms of base functors. -/
theorem isIso_baseMap (hm : Compatible m) (h : ∀ U, IsIso (m U)) : IsIso (baseMap x₀ hm) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  obtain ⟨b, hb⟩ := (DiscBox.isDownDirectedCover' (n := n) (M := M)
    (I := PUnit.{u + 1})).covers fun _ => x₀
  let W := (restrict (powerEval G PUnit.{u + 1} PUnit.unit)).obj X
  show IsIso (((stalkMap hm PUnit.{u + 1}).app ⟨fun _ => x₀⟩).app W)
  have e := germ_stalkMap hm b (fun _ => x₀) hb W
  have := h b.disc
  have : IsIso ((((T.localSystem PUnit.{u + 1}).germ b (fun _ => x₀) hb).hom.app W) ≫
      ((stalkMap hm PUnit.{u + 1}).app ⟨fun _ => x₀⟩).app W) := by
    rw [e]
    have h₁ : IsIso ((m b.disc).app ((restrict (groupFunctorPiMap G b.index)).obj W)) :=
      inferInstance
    exact IsIso.comp_isIso' h₁ (((T'.localSystem PUnit.{u + 1}).germ b _ hb).app W).isIso_hom
  exact IsIso.of_isIso_comp_left (((T.localSystem PUnit.{u + 1}).germ b _ hb).hom.app W) _

/-- A square of three squares. -/
theorem chain_square {C : Type*} [Category C] {X A A' B X' A₁ A₁' B' : C} {g : X ⟶ A} {a : A ⟶ A'}
    {b : A' ⟶ B} {g' : X' ⟶ A₁} {a' : A₁ ⟶ A₁'} {b' : A₁' ⟶ B'} {c : A ⟶ A₁} {c' : A' ⟶ A₁'}
    {e : B ⟶ B'} {f : X ⟶ X'} (hg : g ≫ c = f ≫ g') (hn : a ≫ c' = c ≫ a')
    (hb : b ≫ e = c' ≫ b') : (g ≫ a ≫ b) ≫ e = f ≫ g' ≫ a' ≫ b' := by
  rw [Category.assoc, Category.assoc, hb, reassoc_of% hn, reassoc_of% hg]

/-- The normal forms commute with compatible maps. -/
theorem normalForm_natural (sp : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y)
    (hm : Compatible m) (U : DiscOpens n M)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (T.normalForm sp U).hom.app W ≫ (baseMap x₀ hm).app ((restrict (powerDiag G _)).obj W) =
      (m U).app W ≫ (T'.normalForm sp U).hom.app W := by
  rw [normalForm_app, normalForm_app]
  exact chain_square (germ_stalkMap hm ⟨U, id⟩ _ (mem_box_point U) W)
    (NatTrans.congr_app ((stalkMap hm U.components).naturality
      (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1))) W)
    (pullAt_stalkMap hm (fun _ : U.components => PUnit.unit) (fun _ => x₀) W)

end DiscSystem

/-- A component read off through two normal forms which invert the comparisons. -/
theorem normalForm_chain {C : Type*} [Category C] {X X' B B' : C} {e' : B' ⟶ X'}
    {n₁ : X ⟶ B} {n₂ : X' ⟶ B'} {bm : B ⟶ B'} {f : X ⟶ X'} (i : B ≅ X) (h₁ : n₁ ≫ i.hom = 𝟙 X)
    (h₂ : n₂ ≫ e' = 𝟙 X') (h : n₁ ≫ bm = f ≫ n₂) : i.inv ≫ bm ≫ e' = f := by
  rw [show i.inv = n₁ by rw [← cancel_mono i.hom, h₁, Iso.inv_hom_id], reassoc_of% h, h₂,
    Category.comp_id]

section Bicolimit

variable {hobj : ∀ U : DiscOpens n M,
    IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k G U.components))}
  {hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
    PreservesColimitsOfSize.{u, u} (discRestrict G n M h)}
  [IsHausdorffLocallyEuclidean n M] {x₀ : M}
  (sp : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y)
  {D : PresentableLinearCategory.{u, u, u + 1} k} (L : AlgebraicRep G ⥤ D) [L.Additive]
  [L.Linear k] [PreservesColimitsOfSize.{u, u} L]
  (θ : RepMonodromy (FundamentalGroup M x₀) L)

instance (U : DiscOpens n M) : ((θ.systemAlong sp).app U).Additive :=
  inferInstanceAs (restrict (powerDiag G U.components) ⋙ L).Additive

instance (U : DiscOpens n M) : ((θ.systemAlong sp).app U).Linear k :=
  inferInstanceAs ((restrict (powerDiag G U.components) ⋙ L).Linear k)

instance (U : DiscOpens n M) : PreservesColimitsOfSize.{u, u} ((θ.systemAlong sp).app U) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (restrict (powerDiag G U.components) ⋙ L))

/-- The cocone of a monodromy datum along chosen paths. -/
def monodromyCocone : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ D :=
  (θ.systemAlong sp).toCocone

omit [IsHausdorffLocallyEuclidean n M] in
/-- An inclusion acts on the cocone of a datum followed by a functor as the image of the action of
its loops. -/
theorem coconeIso_monodromyCocone_postcomp {E : PresentableLinearCategory.{u, u, u + 1} k}
    (Φ : D ⟶ E) {U V : DiscOpens n M} (h : U ≤ V)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (coconeIso (monodromyCocone (hobj := hobj) (hmap := hmap) sp L θ ≫ constPseudofunctorMap Φ)
        h).hom.app W =
      (((θ.map Φ.functor).systemAlong sp).iso h).hom.app W :=
  (coconeIso_postcomp _ Φ h W).trans
    (congrArg Φ.functor.map (DiscSystem.coconeIso_toCocone (θ.systemAlong sp) h W))

/-- A cocone whose functor at the base point carries the monodromy of a datum followed by a
functor is that datum's cocone followed by the functor. -/
theorem nonempty_postcomp_iso {E : PresentableLinearCategory.{u, u, u + 1} k}
    (τ : repDiscPseudofunctor G n M hobj hmap ⟶ constPseudofunctor _ E) (Φ : D ⟶ E)
    (e : L ⋙ Φ.functor ≅ (DiscSystem.ofCocone τ).baseFunctor x₀)
    (he : (θ.map Φ.functor).Intertwines ((DiscSystem.ofCocone τ).monodromy x₀) e.hom) :
    Nonempty (monodromyCocone sp L θ ≫ constPseudofunctorMap Φ ≅ τ) := by
  let T := DiscSystem.ofCocone τ
  refine ⟨coconeIsoMk (fun U => (Functor.isoWhiskerLeft (restrict (powerDiag G U.components)) e ≪≫
    (T.normalForm sp U).symm : _)) fun U V h W => ?_⟩
  rw [coconeIso_monodromyCocone_postcomp]
  refine (cancel_mono ((T.normalForm sp U).hom.app W)).1 ?_
  show ((e.hom.app _ ≫ (T.normalForm sp V).inv.app ((discRestrict G n M h).obj W)) ≫
      (T.iso h).hom.app W) ≫ (T.normalForm sp U).hom.app W =
    (_ ≫ e.hom.app ((restrict (powerDiag G U.components)).obj W) ≫
      (T.normalForm sp U).inv.app W) ≫ (T.normalForm sp U).hom.app W
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((T.normalForm sp U).inv_hom_id_app W)).trans (Category.comp_id _))))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.iso_normalForm sp h W)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((T.normalForm sp V).inv_hom_id_app_assoc _ _)).trans ?_)
  exact (he U.components ((DiscPaths.ofSpokes sp).loop h) W).symm

include sp in
/-- A category with a universal monodromy datum is the bicolimit of the disc algebra: every
cocontinuous linear functor with a datum factors through it, and maps of two factorisations are the
intertwining maps. -/
theorem isBicolimit_monodromyCocone (hsp : sp x₀ = 𝟙 _)
    (exists_factor : ∀ (E : PresentableLinearCategory.{u, u, u + 1} k)
      (F : AlgebraicRep G ⥤ E) [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{u, u} F]
      (θF : RepMonodromy (FundamentalGroup M x₀) F), ∃ (Φ : D ⟶ E) (e : L ⋙ Φ.functor ≅ F),
        (θ.map Φ.functor).Intertwines θF e.hom)
    (exists_lift : ∀ (E : PresentableLinearCategory.{u, u, u + 1} k) (Φ Φ' : D ⟶ E)
      (e : L ⋙ Φ.functor ≅ L ⋙ Φ'.functor),
      (θ.map Φ.functor).Intertwines (θ.map Φ'.functor) e.hom →
        ∃ η : Φ.functor ≅ Φ'.functor, ∀ X, η.hom.app (L.obj X) = e.hom.app X)
    (hom_ext : ∀ (E : PresentableLinearCategory.{u, u, u + 1} k) (Φ Φ' : D ⟶ E)
      (η η' : Φ.functor ≅ Φ'.functor),
      (∀ X, η.hom.app (L.obj X) = η'.hom.app (L.obj X)) → η = η') :
    IsBicolimit (monodromyCocone (hobj := hobj) (hmap := hmap) sp L θ) := by
  intro E
  obtain ⟨b, hb⟩ := (DiscBox.isDownDirectedCover' (n := n) (M := M)
    (I := PUnit.{u + 1})).covers fun _ => x₀
  have : (coconePostcomp (monodromyCocone (hobj := hobj) (hmap := hmap) sp L θ) E).Faithful :=
    ⟨fun {Φ Φ' η η'} h => CoreHom.ext (hom_ext E Φ Φ' η.iso η'.iso fun X =>
      congrArg (fun z => z.iso.hom.app
          ((restrict (powerEval G b.disc.components (b.index PUnit.unit))).obj X))
        (congrArg (fun z => z.as.app ⟨b.disc⟩) h))⟩
  have : (coconePostcomp (monodromyCocone (hobj := hobj) (hmap := hmap) sp L θ) E).Full := by
    refine ⟨fun {Φ Φ'} m => ?_⟩
    let S := (θ.map Φ.functor).systemAlong sp (n := n)
    let S' := (θ.map Φ'.functor).systemAlong sp (n := n)
    let mc : ∀ U, S.app U ⟶ S'.app U := fun U => (m.as.app ⟨U⟩).iso.hom
    have hm : DiscSystem.Compatible mc := fun U V h W => by
      refine ((congrArg (_ ≫ ·) (coconeIso_monodromyCocone_postcomp sp L θ Φ' h W).symm).trans
        (modification_app_comm m h W)).trans ?_
      exact congrArg (· ≫ _) (coconeIso_monodromyCocone_postcomp sp L θ Φ h W)
    have := DiscSystem.isIso_baseMap (x₀ := x₀) hm fun U => (m.as.app ⟨U⟩).iso.isIso_hom
    let ε := (θ.map Φ.functor).baseFunctorIso sp (n := n)
    let ε' := (θ.map Φ'.functor).baseFunctorIso sp (n := n)
    let e := ε.symm ≪≫ asIso (DiscSystem.baseMap x₀ hm) ≪≫ ε'
    obtain ⟨η, hη⟩ := exists_lift E Φ Φ' e
      ((((θ.map Φ.functor).intertwines_baseFunctorIso sp hsp).inv).comp
        ((DiscSystem.intertwines_baseMap x₀ hm).comp
          ((θ.map Φ'.functor).intertwines_baseFunctorIso sp hsp)))
    refine ⟨⟨η⟩, Pseudofunctor.StrongTrans.homCategory.ext fun U =>
      PresentableLinearCategory.hom₂_ext fun W => (hη _).trans ?_⟩
    exact normalForm_chain (ε.app _)
      ((θ.map Φ.functor).normalForm_baseFunctorIso sp hsp U.as W)
      ((θ.map Φ'.functor).normalForm_baseFunctorIso sp hsp U.as W)
      (DiscSystem.normalForm_natural sp hm U.as W)
  have : (coconePostcomp (monodromyCocone (hobj := hobj) (hmap := hmap) sp L θ) E).EssSurj := by
    refine ⟨fun τ => ?_⟩
    let T := DiscSystem.ofCocone τ
    let F₀ := restrict (powerEval G PUnit PUnit.unit) ⋙ T.pulled b
    let e₀ : F₀ ≅ T.baseFunctor x₀ :=
      Functor.isoWhiskerLeft _ ((T.localSystem PUnit.{u + 1}).germ b _ hb)
    have : (T.app b.disc).Additive := (τ.app ⟨b.disc⟩).additive
    have : (T.app b.disc).Linear k := (τ.app ⟨b.disc⟩).linear
    have : PreservesColimitsOfSize.{u, u} (T.app b.disc) := (τ.app ⟨b.disc⟩).preservesColimits
    have hA : F₀.Additive := inferInstanceAs (restrict (powerEval G PUnit PUnit.unit) ⋙
      restrict (groupFunctorPiMap G b.index) ⋙ T.app b.disc).Additive
    have hL : F₀.Linear k := inferInstanceAs ((restrict (powerEval G PUnit PUnit.unit) ⋙
      restrict (groupFunctorPiMap G b.index) ⋙ T.app b.disc).Linear k)
    have hP : PreservesColimitsOfSize.{u, u} F₀ := inferInstanceAs (PreservesColimitsOfSize.{u, u}
      (restrict (powerEval G PUnit PUnit.unit) ⋙
        restrict (groupFunctorPiMap G b.index) ⋙ T.app b.disc))
    have := Functor.additive_of_iso e₀
    have := Functor.linear_of_iso k e₀
    have : PreservesColimitsOfSize.{u, u} (T.baseFunctor x₀) :=
      preservesColimits_of_natIso e₀
    obtain ⟨Φ, e, he⟩ := exists_factor E (T.baseFunctor x₀) (T.monodromy x₀)
    exact ⟨Φ, nonempty_postcomp_iso sp L θ τ Φ e he⟩
  exact Functor.IsEquivalence.mk

end Bicolimit

end Canon

end
