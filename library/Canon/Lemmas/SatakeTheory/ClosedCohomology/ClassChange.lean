import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Restriction

/-!
# Restriction of classes does not depend on the fundamental class

Two fundamental classes of a closed immersion differ by an automorphism of the structure sheaf,
which commutes with every class on a closed subset. So they restrict classes in the same way.

## Main results

* `SatakeTheory.IsRestriction.of_isFundamentalClass`
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

/-- A natural endomorphism of the identity of an abelian category extends to the derived category,
where it commutes with shifts. -/
theorem DerivedCategory.exists_natTrans {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory A] (θ : 𝟭 A ⟶ 𝟭 A) :
    ∃ Θ : 𝟭 (DerivedCategory A) ⟶ 𝟭 (DerivedCategory A),
      (∀ M, Θ.app ((singleFunctor A 0).obj M) = (singleFunctor A 0).map (θ.app M)) ∧
        ∀ (K : DerivedCategory A) (a : ℤ), Θ.app (K⟦a⟧) = (Θ.app K)⟦a⟧' := by
  let τ : 𝟭 (CochainComplex A ℤ) ⟶ 𝟭 (CochainComplex A ℤ) :=
    { app := fun K => { f := fun n => θ.app (K.X n), comm' := fun i j _ => (θ.naturality _).symm }
      naturality := fun K L f => by ext n; exact θ.naturality (f.f n) }
  let Θ : 𝟭 (DerivedCategory A) ⟶ 𝟭 (DerivedCategory A) :=
    Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) Q Q _ _
      (Functor.whiskerRight τ Q)
  have hΘ : ∀ K, Θ.app (Q.obj K) = Q.map (τ.app K) := fun K => by simp [Θ]
  refine ⟨Θ, fun M => (hΘ ((CochainComplex.singleFunctor A 0).obj M)).trans (congrArg Q.map ?_),
    fun K a => ?_⟩
  · change τ.app ((HomologicalComplex.single A _ 0).obj M) =
      (HomologicalComplex.single A _ 0).map (θ.app M)
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.single_map_f_self, ← Category.assoc, Iso.eq_comp_inv]
    exact (θ.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom).symm
  · let L := Q.objPreimage K
    let e : Q.obj (L⟦a⟧) ≅ K⟦a⟧ := (Q.commShiftIso a).app L ≪≫
      (shiftFunctor _ a).mapIso (Q.objObjPreimageIso K)
    have h1 : Q.map (τ.app (L⟦a⟧)) ≫ e.hom = e.hom ≫ (Θ.app K)⟦a⟧' := by
      have h2 := (Q.commShiftIso a).hom.naturality (τ.app L)
      have h3 := Θ.naturality (Q.objObjPreimageIso K).hom
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at h2 h3
      simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc,
        ← Functor.map_comp, h3]
      rw [hΘ, Functor.map_comp, ← reassoc_of% h2]
      rfl
    rw [← cancel_epi e.hom, ← h1, ← hΘ]
    exact Θ.naturality e.hom

/-- A map that exchanges two classes still does so after a map with which one of them commutes. -/
theorem CategoryTheory.ShiftedHom.comp_eq_comp_of_commutes {C D : Type*} [Category C]
    [HasShift C ℤ] [Category D] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] {K : D} {L : C}
    {a d : ℤ} {x : ShiftedHom K K a} {y : ShiftedHom L L a} {r : ShiftedHom K (F.obj L) d}
    (h : x.comp r rfl = r.comp (y.map F) (add_comm _ _)) {t : L ⟶ L} (ht : t ≫ y = y ≫ t⟦a⟧' ) :
    x.comp (r ≫ (F.map t)⟦d⟧' ) rfl =
      ShiftedHom.comp (r ≫ (F.map t)⟦d⟧' ) (y.map F) (add_comm _ _) := by
  have h₁ : (y.map F).comp (ShiftedHom.mk₀ 0 rfl (F.map t)) (zero_add a) =
      (ShiftedHom.mk₀ 0 rfl (F.map t)).comp (y.map F) (add_zero a) := by
    rw [← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp, ← ShiftedHom.map_comp, ShiftedHom.comp_mk₀,
      ShiftedHom.mk₀_comp, ht]
  rw [← ShiftedHom.comp_mk₀ r 0 rfl, ← ShiftedHom.comp_assoc x r _ rfl (zero_add d) (by omega), h,
    ShiftedHom.comp_assoc r _ _ (add_comm _ _) (zero_add a) (by omega), h₁,
    ShiftedHom.comp_assoc r _ _ (zero_add d) (add_zero a) (by omega)]

/-- A map read on a source, followed by an endomorphism that comes from one of the source. -/
theorem CategoryTheory.comp_map_eq_of_naturality {C D E : Type*} [Category C] [Category D]
    [Category E] (S : D ⥤ E) (G : C ⥤ D) {A B : E} {T : D} {U K : C} {u : A ⟶ B}
    {r : B ⟶ S.obj (G.obj K)} {c : A ⟶ S.obj T} {s : T ⟶ G.obj U} {η : U ⟶ K}
    (hr : u ≫ r = c ≫ S.map (s ≫ G.map η)) {t : K ⟶ K} {f : U ⟶ U} (ht : η ≫ t = f ≫ η)
    {f' : T ⟶ T} (hf : f' ≫ s = s ≫ G.map f) :
    u ≫ r ≫ S.map (G.map t) = (c ≫ S.map f') ≫ S.map (s ≫ G.map η) := by
  rw [← Category.assoc, hr, Category.assoc, Category.assoc, ← S.map_comp, ← S.map_comp,
    Category.assoc, ← G.map_comp, ht, G.map_comp, reassoc_of% hf]

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsProper X.hom] [IsProper Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left] {Z : Set X.left} {hZ : IsClosed Z} {Z' : Set Y.left}
  {hZ' : IsClosed Z'}

/-- **All fundamental classes restrict in the same way.** -/
theorem IsRestriction.of_isFundamentalClass [Nonempty X.left] (hsub : ∀ x ∈ Z, g.left x ∈ Z')
    {d d' : ℕ} (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d)) {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
    {γ' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d'}
    (hγ : IsFundamentalClass γ) (hγ' : IsFundamentalClass γ') {a : ℕ}
    {x : closedCohomology Y hZ' a} {y : closedCohomology X hZ a} (h : IsRestriction γ x y) :
    IsRestriction γ' x y := by
  obtain ⟨p⟩ := ‹Nonempty X.left›
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top p))
  obtain rfl : d' = d := degree_eq_of_isFundamentalClass g hc hγ' (n := n)
    fun h0 => (h0 ▸ hn : p ∈ (⊥ : X.left.Opens))
  obtain ⟨α, rfl⟩ := exists_iso_of_isFundamentalClass g hc hγ hγ'
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_structureModule α.hom
  obtain ⟨Θ, h₁, h₂⟩ := DerivedCategory.exists_natTrans θ
  obtain ⟨r, hr, -⟩ := existsUnique_restriction hZ hZ' hsub γ
  intro r' hr'
  have h₃ : toConstantComplex X hZ ≫ Θ.app (constantComplex X hZ) =
      (singleFunctor _ 0).map α.hom ≫ toConstantComplex X hZ :=
    (Θ.naturality (toConstantComplex X hZ)).trans
      (congrArg (· ≫ toConstantComplex X hZ) ((h₁ _).trans (congrArg _ hθ)))
  have key := comp_map_eq_of_naturality (shiftFunctor _ (d' : ℤ))
    (pushforwardDModule g).mapDerivedCategory hr h₃
    (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).inv.naturality α.hom)
  have h₄ : (γ.comp (Ext.mk₀ ((pushforwardDModule g).map α.hom)) (add_zero d')).hom =
      γ.hom ≫ ((singleFunctor _ 0).map ((pushforwardDModule g).map α.hom))⟦(d' : ℤ)⟧' := by
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  obtain rfl := (existsUnique_restriction hZ hZ' hsub _).unique hr'
    (key.trans (congrArg (· ≫ _) h₄.symm))
  exact ShiftedHom.comp_eq_comp_of_commutes _ (h r hr) ((Θ.naturality y).symm.trans
    (congrArg (y ≫ ·) (h₂ _ _)))

end SatakeTheory

end
