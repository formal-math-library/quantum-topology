import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Replacement.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.RelativeNerveValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ShiftFillers

/-!
# Sections over a colimit of bases with isomorphic restrictions

Let `K` be the colimit of a diagram of bases, in the sense that coCartesian sections over `K`
descend to the replacement of the diagram.  Two such sections are equivalent as soon as their
restrictions to the bases of the diagram are isomorphic in the homotopy categories, compatibly with
restriction, and have no maps into negative shifts.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.vertexIso_of_restrictions`
* `SatakeTheory.CoarseFunctor.nonempty_iso_of_values`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends sectionsAt)
open InfinityCat.Monadicity InfinityCat.replacement
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)
open Export (relativeNerve)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section RelativeNerve

variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {Γ : SSet.{u}}

/-- A map into a relative nerve over an arrow pushes forward its values at the start if it does so
with last values. -/
theorem eq_whiskerRight_pushHom {i j : J} (f : i ⟶ j) (m : Γ ⟶ F.obj i)
    (H : Γ ⊗ Δ[1] ⟶ relativeNerve F)
    (hH : H ≫ Export.relativeNerve.proj F = snd _ _ ≫ yonedaEquiv.symm (homEdge f))
    (hm : ∀ (k : SimplexCategory) (a : (Γ ⊗ Δ[1] : SSet.{u}).obj (op k)),
      (Family.ofHom H hH).val k a = (F.map ((homEdge f).map (homOfLE (Fin.zero_le
        ((stdSimplex.objEquiv a.2).toOrderHom (Fin.last k.len)))))).app (op k) (m.app _ a.1)) :
    H = m ▷ Δ[1] ≫ pushHom F f := by
  refine hom_ext hH rfl fun k a => (hm k a).trans ?_
  exact (congrArg (fun φ : Family _ F => φ.val k ((m ▷ Δ[1]).app (op k) a))
    (pushFamily F f).ofHom_toHom).symm

end RelativeNerve

section Base

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S] (hq : IsCoCartesianFibration q)

variable (v ε) in
/-- The sections over the base, as sections of the relative nerve. -/
abbrev baseValues :
    nerve J ⊗ (sectionsOver q v : SSet.{u}) ⟶ relativeNerve (sectionsDiagram q v ε) :=
  nerve J ◁ baseSectionsMap v ε hq ≫ familyOver _ (𝟙 (nerve J))

/-- Their arrows are the pushforwards of the restrictions along the maps of the diagram. -/
theorem baseValues_edge {i j : J} (f : i ⟶ j) :
    lift (snd _ _ ≫ yonedaEquiv.symm (homEdge f)) (fst _ _) ≫ baseValues v ε hq =
      restriction q (ε.app (op i)) (rfl : _ = levelBase ε v i) ▷ Δ[1] ≫
        pushHom (sectionsDiagram q v ε) f := by
  have hσ := restriction_sectionsIso_proj (ε := ε) (v := v) hq
  refine eq_whiskerRight_pushHom f _ _ (by rw [Category.assoc, hσ, lift_fst]) fun k a => ?_
  refine (lastValue_restriction hq _ a.1 _).trans ?_
  have h {l : J} (g : i ⟶ l) : restriction q (ε.app (op i)) (rfl : _ = levelBase ε v i) ≫
      (sectionsDiagram q v ε).map g = restriction q (ε.app (op l)) (rfl : _ = levelBase ε v l) := by
    refine (MarkedPair.restriction_comp rfl (map_op_levelBase g)).trans ?_
    congr 1
    exact (ε.naturality g.op).trans (Category.comp_id _)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h ((homEdge f).map (homOfLE
    (Fin.zero_le ((stdSimplex.objEquiv a.2).toOrderHom (Fin.last k.len)))))) (op k)) a.1).symm

/-- The arrows of the section of the relative nerve that an object over the base gives. -/
theorem arrowMk_nerveHoFunctor_baseValues [Quasicategory (relativeNerve (sectionsDiagram q v ε))]
    (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) {i j : J} (f : i ⟶ j) :
    Arrow.mk ((nerveHoFunctor (lift (𝟙 _) (SSet.const M) ≫ baseValues v ε hq)).map f) =
      Arrow.mk ((InfinityCat.SegalFibration.homotopyHo (pushHom (sectionsDiagram q v ε) f)
        (ι₀_pushHom f) (ι₁_pushHom f)).app (HomotopyCategory.mk
          ((restriction q (ε.app (op i)) (rfl : _ = levelBase ε v i)).app _ M))) := by
  refine HomotopyCategory.congr_arrowMk_homMk _ _ ?_
  have h := congrArg (fun φ => yonedaEquiv (lift (SSet.const M) (𝟙 Δ[1]) ≫ φ))
    (baseValues_edge (ε := ε) (v := v) hq f)
  refine Eq.trans (Eq.trans ?_ h) ?_
  · have e : lift (SSet.const M) (𝟙 Δ[1]) ≫
        lift (snd _ _ ≫ yonedaEquiv.symm (homEdge f)) (fst _ _) =
          yonedaEquiv.symm (homEdge f) ≫ lift (𝟙 _) (SSet.const M) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
    refine Eq.trans ?_ (congrArg yonedaEquiv ((congrArg (· ≫ baseValues v ε hq) e).symm.trans
      (Category.assoc _ _ _)))
    rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · refine congrArg yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans ?_)
    rw [const_comp]
    rfl

end Base

section Restrictions

/-- Sections over a map are equivalent when their families are. -/
theorem vertexIso_of_familyOver {E S K : SSet.{u}} [Quasicategory S] {q : E ⟶ S} [InnerFibration q]
    {v : K ⟶ S} {x y : (sectionsOver q v : SSet.{u}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver q (lift (𝟙 K) (SSet.const x) ≫ familyOver q v)
      (lift (𝟙 K) (SSet.const y) ≫ familyOver q v)) :
    (sectionsOver q v : SSet.{u}).VertexIso x y := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := MarkedPair.quasicategory_sectionsOver (show InnerFibration q from inferInstance) v
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have := isIso_fibre_ι_point (coCartesianSectionsProj q (fst K Δ[0] ≫ v)) pt
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (fst K Δ[0]) h
  have hx (x : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
      fst K Δ[0] ≫ lift (𝟙 K) (SSet.const x) ≫ familyOver q v =
        familyOf ((SSet.const x : Δ[0] ⟶ _) ≫ (sectionsAt q (fst K Δ[0] ≫ v) pt).ι) := by
    have e : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const x) = K ◁ SSet.const x :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, e, ← MonoidalClosed.uncurry_natural_left, familyOf, Category.assoc]
  rw [hx, hx] at h'
  have he := (AreNaturallyEquivalentOver.areNaturallyEquivalent
    (areNaturallyEquivalentOver_of_familyOf
      (by simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]) h')).comp_right
        (inv (sectionsAt q (fst K Δ[0] ≫ v) pt).ι)
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at he
  exact SSet.const_app_vertex x pt ▸ SSet.const_app_vertex y pt ▸
    ⟨he.nonempty_iso_hoFunctor.some.app ((hoFunctor.obj.equiv _).symm pt)⟩

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hd : Descends q v (desc ε)) {M M' : (sectionsOver q v : SSet.{u}) _⦋0⦌}

include hq hd

/-- **Sections over a colimit of bases** with compatibly isomorphic restrictions are equivalent,
if the mapping spaces between the restrictions are discrete. -/
theorem vertexIso_of_restrictions {a a' : ∀ j, (sectionsDiagram q v ε).obj j _⦋0⦌}
    (ha : ∀ j, (restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)).app _ M = a j)
    (ha' : ∀ j, (restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)).app _ M' = a' j)
    (hfill : ∀ j, ∀ x ∈ ({a j, a' j} : Set _), ∀ z ∈ ({a j, a' j} : Set _), ∀ (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u}) ⟶ ((sectionsDiagram q v ε).obj j).mapSpace x z),
        ∃ σ : Δ[n + 2] ⟶ ((sectionsDiagram q v ε).obj j).mapSpace x z, ∂Δ[n + 2].ι ≫ σ = β)
    (e : ∀ j, HomotopyCategory.mk (V := (truncation 2).obj ((sectionsDiagram q v ε).obj j)) (a j) ≅
      HomotopyCategory.mk (V := (truncation 2).obj ((sectionsDiagram q v ε).obj j)) (a' j))
    (he : ∀ {i j : J} (f : i ⟶ j),
      Arrow.mk ((mapHo ((sectionsDiagram q v ε).map f)).map (e i).hom) = Arrow.mk (e j).hom) :
    (sectionsOver q v : SSet.{u}).VertexIso M M' := by
  let F := sectionsDiagram q v ε
  have hF : ∀ j, Quasicategory (F.obj j) := fun j => MarkedPair.quasicategory_sectionsOver hq.1 _
  have := innerFibration_proj F hF
  have := quasicategory_of_innerFibration (Export.relativeNerve.proj F)
  have hσ := restriction_sectionsIso_proj (ε := ε) (v := v) hq
  have hy (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
      (lift (𝟙 _) (SSet.const M) ≫ baseValues v ε hq) ≫ Export.relativeNerve.proj F = 𝟙 _ := by
    rw [Category.assoc, hσ, lift_fst]
  have hM (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) : lift (𝟙 _) (SSet.const M) ≫ baseValues v ε hq =
      lift (𝟙 _) (SSet.const ((baseSectionsMap v ε hq).app _ M)) ≫ familyOver _ _ := by
    rw [lift_whiskerLeft_assoc, const_comp]
  have hc (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) (e) :
      IsCoCartesianEdge (Export.relativeNerve.proj F)
        ((lift (𝟙 _) (SSet.const M) ≫ baseValues v ε hq).app _ e) := by
    rw [hM]
    exact (congrArg (fun z => IsCoCartesianEdge (Export.relativeNerve.proj F)
      ((familyOver (Export.relativeNerve.proj F) (𝟙 (nerve J))).app (op ⦋1⦌) (e, z)))
        (const_app_one ((baseSectionsMap v ε hq).app _ M) e)).mpr
          (MarkedPair.isCoCartesianEdge_sectionFamily e _)
  have hv (M : (sectionsOver q v : SSet.{u}) _⦋0⦌) (j : J) :
      (lift (𝟙 _) (SSet.const M) ≫ baseValues v ε hq).app _ (objVertex j) = (valueIncl F j).app _
        ((restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)).app _ M) :=
    congrArg (fun f : Arrow (((truncation 2).obj (relativeNerve F)).HomotopyCategory) =>
      hoFunctor.obj.equiv (relativeNerve F) f.left) (arrowMk_nerveHoFunctor_baseValues hq M (𝟙 j))
  obtain rfl : _ = a := funext ha
  obtain rfl : _ = a' := funext ha'
  have h := areNaturallyEquivalentOver_of_values hF (hy M) (hy M') (hc M) (hc M') (hv M) (hv M')
    (arrowMk_nerveHoFunctor_baseValues hq M) (arrowMk_nerveHoFunctor_baseValues hq M') hfill e he
  rw [hM, hM] at h
  have := isEquivalence_hoFunctor_map (isEquivalence_baseSectionsMap hq hd)
  exact ⟨(hoFunctor.map (baseSectionsMap v ε hq)).toFunctor.preimageIso
    (vertexIso_of_familyOver h).some⟩

end Restrictions

/-- A square of maps gives one of functors on homotopy categories. -/
theorem arrowMk_mapHo_map {A B C D : SSet.{w}} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {i : C ⟶ D}
    (e : f ≫ g = h ≫ i) {x y : ((truncation 2).obj A).HomotopyCategory} (φ : x ⟶ y) :
    Arrow.mk ((mapHo g).map ((mapHo f).map φ)) = Arrow.mk ((mapHo i).map ((mapHo h).map φ)) := by
  have key := SegalFibration.mapHo_comp f g
  rw [e, SegalFibration.mapHo_comp] at key
  exact congrArg (fun F => F.mapArrow.obj (Arrow.mk φ)) key.symm

section Conjugates

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hd : Descends q v (desc ε)) {Q : SSet.{u}} {R : J → SSet.{u}} {c : Q ⟶ sectionsOver q v}
  (hc : IsEquivalence c) {d : ∀ j, R j ⟶ (sectionsDiagram q v ε).obj j}
  (hdj : ∀ j, IsEquivalence (d j)) {r : ∀ j, Q ⟶ R j}
  (hr : ∀ j, r j ≫ d j = c ≫ restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j))
  {T : ∀ {i j : J}, (i ⟶ j) → (R i ⟶ R j)}
  (hT : ∀ {i j : J} (f : i ⟶ j), T f ≫ d j = d i ≫ (sectionsDiagram q v ε).map f)
  (hR : ∀ j, IsStableCategory (R j)) [∀ j, HasShift (hoFunctor.obj (R j)) ℤ]
  (ψ : ∀ j, InfinityFoundations.SuspensionIso (R j) (shiftFunctor (hoFunctor.obj (R j)) (1 : ℤ)))
  {ℛ : ∀ j, hoFunctor.obj Q ⥤ hoFunctor.obj (R j)}
  (hℛ : ∀ j, (hoFunctor.map (r j)).toFunctor = ℛ j)
  {𝒯 : ∀ {i j : J}, (i ⟶ j) → (hoFunctor.obj (R i) ⥤ hoFunctor.obj (R j))}
  (h𝒯 : ∀ {i j : J} (f : i ⟶ j), (hoFunctor.map (T f)).toFunctor = 𝒯 f)

include hq hd hc hdj hr hT hR ψ hℛ h𝒯 in
/-- **Isomorphic restrictions**, for categories equivalent to those of sections: objects whose
restrictions are compatibly isomorphic and have no maps into negative shifts are isomorphic. -/
theorem nonempty_iso_of_values {M M' : hoFunctor.obj Q} (e : ∀ j, (ℛ j).obj M ≅ (ℛ j).obj M')
    (he : ∀ {i j : J} (f : i ⟶ j), Arrow.mk ((𝒯 f).map (e i).hom) = Arrow.mk (e j).hom)
    (hneg : ∀ j, ∀ m : ℤ, m < 0 → Subsingleton ((ℛ j).obj M ⟶ ((ℛ j).obj M')⟦m⟧)) :
    Nonempty (M ≅ M') := by
  obtain rfl : _ = ℛ := funext hℛ
  obtain ⟨m, rfl⟩ := HomotopyCategory.mk_surjective (V := (truncation 2).obj Q) M
  obtain ⟨m', rfl⟩ := HomotopyCategory.mk_surjective (V := (truncation 2).obj Q) M'
  have ha (m : Q _⦋0⦌) (j) : (restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)).app _
      (c.app _ m) = (d j).app _ ((r j).app _ m) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hr j).symm _) m
  have he' {i j} (f : i ⟶ j) : Arrow.mk ((mapHo (T f)).map (e i).hom) = Arrow.mk (e j).hom :=
    (congrArg (fun F : hoFunctor.obj (R i) ⥤ hoFunctor.obj (R j) => Arrow.mk (F.map (e i).hom))
      (h𝒯 f)).trans (he f)
  have h := vertexIso_of_restrictions hq hd (ha m) (ha m') (fun j x hx z hz n β => ?_)
    (fun j => (mapHo (d j)).mapIso (e j)) fun f => (arrowMk_mapHo_map (hT f) (e _).hom).symm.trans
      (congrArg (mapHo (d _)).mapArrow.obj (he' f))
  · have := isEquivalence_hoFunctor_map hc
    exact ⟨(hoFunctor.map c).toFunctor.preimageIso h.some⟩
  · refine exists_filler_mapSpace_of_shift (hR j) (hdj j) (ψ j) (hneg j) ?_ ?_ n β
    · obtain rfl | rfl := hx
      exacts [⟨Iso.refl _⟩, ⟨((hoFunctor.map (d j)).toFunctor.mapIso (e j)).symm⟩]
    · obtain rfl | rfl := hz
      exacts [⟨(hoFunctor.map (d j)).toFunctor.mapIso (e j)⟩, ⟨Iso.refl _⟩]

end Conjugates

end SatakeTheory.CoarseFunctor

end
