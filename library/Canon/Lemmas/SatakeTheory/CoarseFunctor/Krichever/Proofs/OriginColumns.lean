import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorValues

/-!
# Vectors of representations as standard columns

The modules of the sheaf of a representation at the torsors are the sections of the bundles of the
representation.  The sections of the sheaf on the slice under the trivial torsor that come from a
basis of the representation have the standard columns as values at the trivial torsor.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sheafHomologyIso`: the modules at the trivial torsors.
* `SatakeTheory.CoarseFunctor.sliceHomology_eq`: the values at a dg point of the slice.
* `SatakeTheory.CoarseFunctor.exists_vectorColumns`: the columns.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.HomotopyAction DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  InfinityCat.SymmetricMonoidalInfinityCategory HopfAlgebra SatakeTheory.RepValue
  LanglandsSpectral.RankOne
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Isomorphic functors, up to equality. -/
theorem exists_iso_of_eq {C D : Type*} [Category* C] [Category* D] {F G F' G' : C ⥤ D} (σ : F ≅ G)
    (hF : F' = F) (hG : G' = G) :
    ∃ σ' : F' ≅ G', ∀ a, Arrow.mk (σ'.hom.app a) = Arrow.mk (σ.hom.app a) := by
  subst hF hG
  exact ⟨σ, fun _ => rfl⟩

/-- The component of an equivalence over a base, in a fibre. -/
theorem exists_fibre_component {C D S : SSet.{u}} {q : D ⟶ S} {F G : C ⟶ D} {Θ : C ⊗ Δ[1] ⟶ D}
    (hinv : ∀ x : C _⦋0⦌, ∃ e : (fibre q ((F ≫ q).app _ x) : SSet.{u}) _⦋1⦌,
      e.1 = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ Θ) ∧ IsInvertibleEdge (Edge.mk' e))
    (h₀ : ι₀ ≫ Θ = F) (h₁ : ι₁ ≫ Θ = G) {t : S _⦋0⦌} {x : C _⦋0⦌}
    {c c' : (fibre q t : SSet.{u}) _⦋0⦌} (hc : c.1 = F.app _ x) (hc' : c'.1 = G.app _ x) :
    ∃ ε : Edge c c', IsInvertibleEdge ε ∧ ε.edge.1 = (MapEdge.component Θ h₀ h₁ x).edge := by
  obtain rfl : (F ≫ q).app _ x = t :=
    (congrArg (q.app _) hc).symm.trans ((vertex_mem_fibre_iff _ _ _).1 c.2)
  obtain ⟨e, he, he'⟩ := hinv x
  let ε : Edge c c' := Edge.mk e (Subtype.ext ((congrArg (D.δ 1) he).trans
    ((MapEdge.component Θ h₀ h₁ x).src_eq.trans hc.symm))) (Subtype.ext ((congrArg (D.δ 0) he).trans
    ((MapEdge.component Θ h₀ h₁ x).tgt_eq.trans hc'.symm)))
  exact ⟨ε, isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (f' := ε) rfl he', he⟩

/-- Maps of the underlying infinity-category are determined by those of the total space. -/
theorem arrowMk_eq_of_underlyingToColours {D : SymmetricMonoidalInfinityCategory.{u}}
    {A B : ((truncation 2).obj (underlying D.proj : SSet.{u})).HomotopyCategory} {n : A ⟶ B}
    {x y : (underlying D.proj : SSet.{u}) _⦋0⦌} {e : Edge x y}
    (h : Arrow.mk ((underlyingToColours D).map n).1 =
      Arrow.mk (HomotopyCategory.homMk (e.map (underlying D.proj).ι).toTruncated)) :
    Arrow.mk n = Arrow.mk (HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective A
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective B
  obtain rfl : a = x := Subtype.ext (congrArg (fun f => (Comma.left f).as.as) h)
  obtain rfl : b = y := Subtype.ext (congrArg (fun f => (Comma.right f).as.as) h)
  have := isEquivalence_underlyingToColours D
  exact congrArg Arrow.mk ((underlyingToColours D).map_injective (Subtype.ext
    (Arrow.mk_injective _ _ h)))

/-- Elements along equal functors. -/
theorem exists_element_of_eq {k : Type u} [CommRing k] {C : Type*} [Category* C]
    {W W' : C ⥤ RingModule k} (h : W = W') {O : C} {o' : (W'.obj O).module}
    (ho : Function.Bijective fun r : (W'.obj O).ring => r • o') :
    ∃ o : (W.obj O).module, (Function.Bijective fun r : (W.obj O).ring => r • o) ∧
      ∀ {K} (x : O ⟶ K), (W.map x).map o =
        (eqToHom (Functor.congr_obj h K).symm).map ((W'.map x).map o') := by
  subst h
  exact ⟨o', ho, fun x => rfl⟩

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P Z : Prestack k}
  {E : (qcohMonoidal hm P).total ⟶ (groundModules k).total}
  (hE : IsSymmetricMonoidalFunctor (qcohMonoidal hm P) (groundModules k) E)

/-- The homology of the values at a dg point. -/
theorem sliceHomology_eq {w : (dgPoints P : SSet.{u + 1}) _⦋0⦌}
    (hι : E ≫ (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) w) :
    sliceHomology hE = (sheafValues P).flip.obj (HomotopyCategory.mk w) := by
  have h : underlyingMap E hE.1 ≫ toSingleModules (algebraVertex (resolvedGround k)) =
      lift (SSet.const w) (𝟙 _) ≫ qcohSingle P := by
    refine (cancel_mono (singleModules k).ι).1 ?_
    have h₁ : underlyingMap E hE.1 ≫ (underlying (groundModules k).proj).ι =
      (underlying (qcohProj P)).ι ≫ E := rfl
    have h₂ : qcohFamily P = MonoidalClosed.uncurry ((underlying (qcohProj P)).ι ≫
      (coCartesianSections (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1})).ι ≫
        fst _ _) := rfl
    have h₃ {A B C D : SSet.{u + 1}} (f : A ⟶ B) (w : D _⦋0⦌) (g : D ⊗ B ⟶ C) :
        f ≫ lift (SSet.const w) (𝟙 B) ≫ g = lift (SSet.const w) (𝟙 A ≫ f) ≫ g := by
      rw [comp_lift_assoc, SSet.comp_const, Category.id_comp, Category.comp_id]
    rw [Category.assoc, Category.assoc, qcohSingle_ι, toSingleModules, Subcomplex.lift_ι]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans ?_)
    rw [h₂, MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc]
    exact h₃ _ _ _
  have h₀ : mapHomotopyCategory ((truncation 2).map (𝟙 (QCoh P : SSet.{u + 1}))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  have h₁ : mapHomotopyCategory ((truncation 2).map (lift (SSet.const w) (𝟙 _) ≫ qcohSingle P)) =
      mapHomotopyCategory ((truncation 2).map (lift (SSet.const w) (𝟙 (QCoh P : SSet.{u + 1})))) ⋙
        mapHomotopyCategory ((truncation 2).map (qcohSingle P)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h₂ : mapHomotopyCategory ((truncation 2).map
      (underlyingMap E hE.1 ≫ toSingleModules (algebraVertex (resolvedGround k)))) =
        HoCat.functor (underlyingFunctor hE) ⋙ mapHomotopyCategory ((truncation 2).map
          (toSingleModules (algebraVertex (resolvedGround k)))) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [← pointHomology_eq]
  refine (congrArg (· ⋙ singleHomologyIn k 0) (h₂.symm.trans ((congrArg (fun f =>
    mapHomotopyCategory ((truncation 2).map f)) h).trans h₁))).trans ?_
  rw [mapHomotopyCategory_lift, mapHomotopyCategory_const, h₀]
  rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  {hR : s ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} = resolutionsMap k H ▷ NFin.{u + 1}}
  {Θ : (sections k H : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sections k H : SSet.{u + 1})}
  {F : (sections k H : SSet.{u + 1}) ⟶ (sections k H : SSet.{u + 1})}
  (hF : F = G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hR)
  (h₀ : ι₀ ≫ Θ = F) (h₁ : ι₁ ≫ Θ = 𝟙 _)
  (hinv : ∀ x : (TrivialTorsors.sections k H : SSet.{u + 1}) _⦋0⦌,
    ∃ e : (fibre (sectionsProj k H) ((F ≫ sectionsProj k H).app _ x) : SSet.{u + 1}) _⦋1⦌,
      e.1 = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ Θ) ∧ IsInvertibleEdge (Edge.mk' e))

include hF hinv in
/-- **The sheaf of a representation at the trivial torsors** has the modules of the representation;
over the field this is the isomorphism of values. -/
theorem exists_sheafHomologyIso (V : FDComod.{u, u} k H) :
    ∃ σ : nerveModules (sheafVertex hl V) s ≅ representationHomology V,
      ∀ {A} {n : A ⟶ HomotopyCategory.mk (valueVertex V)},
        Arrow.mk ((underlyingToColours (groundModules k)).map n).1 =
          Arrow.mk (HomotopyCategory.homMk ((MapEdge.component Θ h₀ h₁ ((toSections k H).app _
            (nerveEquiv.symm (single (degreeZero V))))).map (sectionsValue k H)).toTruncated) →
        Arrow.mk (σ.hom.app (origin k H)) = Arrow.mk ((moduleHomology _).map n) := by
  let c' := (fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _
    (objectVertex (degreeZero V))
  let R := coCartesianSectionsRestrictTo (moduleFamilyProj k) s hR
  let c : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌ :=
    (fibreMap R (coCartesianSectionsRestrictTo_proj _ _) (NFin.pt.{u + 1} 1)).app _
      (sheafVertex hl V)
  obtain ⟨ε, hε, he⟩ := exists_fibre_component (c := c) (c' := c') hinv h₀ h₁ (x := c'.1)
    (congrArg (fun f => f.app (op ⦋0⦌) c'.1) hF).symm rfl
  obtain ⟨σ, hσ⟩ := exists_sectionHomologyIso hε
  have hc : singleSection c = s ≫ sheafSingle (sheafVertex hl V) := by
    refine (cancel_mono (singleModules k).ι).1 ?_
    rw [Category.assoc, singleSection, sheafSingle, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact vertexModules_restrict hR (sheafVertex hl V) rfl
  have hc' : singleSection c' = singleTorsorModules V := by
    refine (cancel_mono (singleModules k).ι).1 ?_
    rw [singleSection, singleTorsorModules, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact vertexModules_toSections (degreeZero V)
  obtain ⟨τ, hτ⟩ := exists_iso_of_eq (F' := nerveModules (sheafVertex hl V) s)
    (G' := representationHomology V) σ (by
      rw [sectionHomology, hc, toBaseHo_comp]
      rfl) (by rw [sectionHomology, hc'])
  refine ⟨τ, fun {A n} hn => (hτ _).trans (hσ.trans ?_)⟩
  have h := arrowMk_eq_of_underlyingToColours (D := groundModules k) (n := n)
    (e := ε.map (sectionsValueUnderlying k H)) (hn.trans (HomotopyCategory.congr_arrowMk_homMk _ _
      (congrArg ((sectionsValue k H).app _) he.symm)))
  exact (arrowMk_map_congr (moduleHomology _) h).symm

variable (p : P ⟶ Z) {ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
    originOperators k H ⋙ complexModules k}

include hF hinv in
/-- **The columns of a basis**: the values at the torsors of the sheaf of a representation are the
sections of the bundles, and the values of the vectors of a basis are the standard columns. -/
theorem exists_vectorColumns {w : (dgPoints P : SSet.{u + 1}) _⦋0⦌}
    (hw : (dgPointsMap p).app _ w = s.app _ (originVertex k H))
    (hι : E ≫ (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) w)
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h)
    (hν' : ∀ X, Arrow.mk (ν.hom.app X) = Arrow.mk (HomotopyCategory.homMk ((MapEdge.component Θ h₀
      h₁ ((toSections k H).app _ (nerveEquiv.symm X))).map (sectionsValue k H)).toTruncated))
    {v : ∀ V : FDComod.{u, u} k H, (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ pullbackColourMap hm p).obj (repColour V)}
    (hv : ∀ V, ((valueColours hE).map (v V)).1 ≫ ν.hom.app (repColour V).1 =
      ν.hom.app ((trivialTuples k H).obj (repColour V).1) ≫
        (complexModules k).map (trivialValue (repColour V).1).hom)
    (y : (toColours hm P).obj (unitObject P) ⟶
      (groundSheaves hl p).obj (repColour (𝟙_ (FDComod.{u, u} k k)))) [IsIso y]
    {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (ht : t ≫ dgPoints.algebra Z = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    (γ : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s) ≅
      torsorClassifyingFunctor k H ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t))
    {q : (HomotopyCategory.mk ((dgPointsMap p).app _ w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))}
    (hq : q = eqToHom (congrArg HomotopyCategory.mk hw) ≫ γ.hom.app (origin k H))
    (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V) :
    ∃ τ : nerveModules (sheafVertex hl V) t ≅ torsorColumns (V.coeff b),
      ∀ i (x : unitObject P ⟶ (hoPull p).obj (hoObj (sheafVertex hl V))),
        (toColours hm P).map x = y ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
          (fromGround (V := forgetRep V) (b i)) ≫ v V →
        (show columnSections (V.coeff b) (AffineTorsor.trivial k H (origin k H).base) from
          (τ.hom.app _).map (((sheafPointHomology (sheafVertex hl V)).map q).map
            ((eqToHom (sheafValue_pullback p (hoObj (sheafVertex hl V)) w)).map
              (sectionValue _ w x)))).1 = fun l =>
            (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
              (antipode k (V.coeff b l i)) := by
  subst hq
  obtain ⟨o, ho, ho'⟩ := exists_element_of_eq (sliceHomology_eq hE hι) (O := unitObject P)
    (hasUnit_unitValue w).bijective_smul
  obtain ⟨r, hr, h⟩ := exists_vectorValue hl p hE ν hν hv y ho
  obtain ⟨m, hm', hv'⟩ := h V
  obtain ⟨σ, hσ⟩ := exists_sheafHomologyIso hl hF h₀ h₁ hinv V
  have hσ' := hσ (n := m) ((congrArg Arrow.mk hm').trans (hν' _))
  let β : torsorClassifyingFunctor k H ⋙ nerveModules (sheafVertex hl V) t ≅
      representationHomology V :=
    Functor.isoWhiskerRight γ.symm (sheafPointHomology (sheafVertex hl V)) ≪≫ σ
  obtain ⟨τ, -, hτ⟩ := exists_torsorColumns_of_iso ht β b hr
  refine ⟨τ, fun i x hx => hτ _ i ?_⟩
  have h₁ : ((moduleHomology _).map m).map ((eqToHom (Functor.congr_obj (sliceHomology_eq hE hι)
      ((hoPull p).obj (hoObj (sheafVertex hl V)))).symm).map (sectionValue _ w x)) =
        valueElement V (r • b i) := (congrArg _ (ho' x).symm).trans (hv' (b i) x hx)
  let S := sheafPointHomology (sheafVertex hl V)
  have h₂ (e : (HomotopyCategory.mk ((dgPointsMap p).app (op ⦋0⦌) w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) =
        HomotopyCategory.mk (s.app (op ⦋0⦌) (originVertex k H))) (m) :
      (S.map (γ.inv.app (origin k H))).map ((S.map (eqToHom e ≫ γ.hom.app (origin k H))).map m) =
        (eqToHom (congrArg S.obj e)).map m := by
    refine congrArg (fun f => RingModule.Hom.map f m) ((S.map_comp _ _).symm.trans
      ((congrArg S.map ((Category.assoc _ _ _).trans ?_)).trans (eqToHom_map S e)))
    exact (congrArg (eqToHom e ≫ ·) (γ.hom_inv_id_app _)).trans (Category.comp_id _)
  refine (congrArg (fun m => (eqToHom (representationHomology_obj V (origin k H))).map
    ((σ.hom.app (origin k H)).map m)) (h₂ _ _)).trans ?_
  exact map_eq_of_arrowMk hσ' h₁

end SatakeTheory.CoarseFunctor

end
