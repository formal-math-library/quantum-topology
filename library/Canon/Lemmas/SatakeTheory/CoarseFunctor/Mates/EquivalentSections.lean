import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges

/-!
# Objects given by equivalent sections

CoCartesian sections with equivalent values are isomorphic.  So objects of a family on
correspondences are isomorphic if their sections are equivalent.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_iso_sectionsAt`: the case of sections.
* `SatakeTheory.CoarseFunctor.nonempty_iso_sectionSimplex`: the case of a family on correspondences.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Sections

open InfinityCat.MarkedPair

variable {X S T K : SSet.{u}} {q : X ⟶ S} {g : K ⊗ T ⟶ S} {t : T _⦋0⦌}

/-- **Sections with equivalent values are isomorphic.** -/
theorem nonempty_iso_sectionsAt [Quasicategory S] [Quasicategory T]
    {x y : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver q (lift (𝟙 K) (SSet.const x) ≫ MarkedPair.sectionFamily q g t)
      (lift (𝟙 K) (SSet.const y) ≫ MarkedPair.sectionFamily q g t)) :
    Nonempty (hoObj x ≅ hoObj y) := by
  have hi := h.innerFibration
  have := quasicategory_of_innerFibration q
  have := quasicategory_sectionsAt (g := g) (t := t) hi
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  let F := MarkedPair.sectionFamily q g t
  have key (z : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌)
      (hz : lift (𝟙 K) (SSet.const v) ≫ H = lift (𝟙 K) (SSet.const z) ≫ F) (a : K _⦋1⦌) :
      IsCoCartesianEdge q (H.app _ (a, (Δ[1] : SSet.{u}).σ 0 v)) := by
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (isCoCartesianEdge_sectionFamily a z)
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hz _) a).symm.trans ?_)
    · exact congrArg (fun w => F.app _ (a, w)) (const_app_one z a).symm
    · exact congrArg (fun w => H.app _ (a, w)) (const_app_one v a)
  obtain ⟨e, he⟩ := exists_hom_sectionsAt (q := q) (g := g) (t := t) H
    (by rw [hq, Category.assoc, sectionFamily_comp, lift_fst_assoc, Category.id_comp])
    (fun a v => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · exact key x _ h₀ a
      · exact key y _ h₁ a)
  obtain ⟨E, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  obtain ⟨I⟩ := nonempty_invStruct_sectionsAt hi E fun k => by
    rw [he]
    have := (SSet.isInvertibleEdge_iff_isIso_homMk _).2
      ((isInvertibleEdge_iff_isIso_class _).1 (hH k))
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (isCoCartesianEdge_of_isInvertibleEdge hi _ this)
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp]
    exact congrArg (fun w => H.app _ (w, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      (const_app_one (A := Δ[1]) k (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  have hc {L : SSet.{u}} (w : L _⦋0⦌) : K ◁ SSet.const (X := Δ[0]) w =
      fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (SSet.const w) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, comp_const]
  have hend (i j : Fin 2) (hij : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm j))
      (z : (MarkedPair.sectionsAt q g t : SSet.{u}) _⦋0⦌)
      (hz : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H =
        lift (𝟙 K) (SSet.const z) ≫ F) : (MarkedPair.sectionsAt q g t : SSet.{u}).δ i E = z := by
    refine SSet.yonedaEquiv.symm.injective (sectionsAt_hom_ext ?_)
    rw [← yonedaEquiv_symm_δ, MonoidalCategory.whiskerLeft_comp_assoc, he, hij,
      SSet.yonedaEquiv_symm_zero, hc, hc, Category.assoc, Category.assoc, hz]
  obtain rfl := hend 1 0 stdSimplex.δ_one_eq_const x h₀
  obtain rfl := hend 0 1 stdSimplex.δ_zero_eq_const y h₁
  have := (SSet.isInvertibleEdge_iff_isIso_homMk (Edge.mk' E)).1 ⟨I.ofEq rfl⟩
  exact ⟨@asIso _ _ _ _ _ this⟩

end Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- **Objects over a tuple given by equivalent sections are isomorphic.** -/
theorem nonempty_iso_sectionSimplex [Quasicategory (B ⊗ NFin.{w})]
    {s s' : partPoints ω (constantChain σ₀ 0) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s)
    (hs' : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s')
    (h : AreNaturallyEquivalentOver p s s') :
    Nonempty (hoObj (sectionSimplex hs) ≅ hoObj (sectionSimplex hs')) := by
  have : Quasicategory (Δ[0] : SSet.{w}) := HomInitial.quasicategory_point.{w}
  let g : Fin 1 →o LevelTriple 0 := OrderHom.const (Fin 1) (mkTriple (n := 0) 0 0 0)
  let t : partPoints ω (constantChain σ₀ 0) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have e {s : partPoints ω (constantChain σ₀ 0) ⟶ E}
      (hs : IsCorrespondenceSection ω β p (constantChain σ₀ 0) s) :
      lift (𝟙 _) (SSet.const (valueVertex hs (mkTriple 0 0 0))) ≫ vertexFamily ω β p σ₀ =
        (lift (𝟙 _) t ≫ insertParts ω σ₀ g) ≫ s := by
    have h : valueSimplex ω β p σ₀ hs g = SSet.const (valueVertex hs (mkTriple 0 0 0)) :=
      (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    have h' := whiskerLeft_valueSimplex ω β p σ₀ hs g
    rw [Category.assoc, ← h', h, lift_whiskerLeft_assoc, comp_const]
  obtain ⟨i⟩ := nonempty_iso_sectionsAt (q := p) (x := valueVertex hs (mkTriple 0 0 0))
    (y := valueVertex hs' (mkTriple 0 0 0)) ((congrArg₂ (AreNaturallyEquivalentOver p) (e hs)
      (e hs')).mpr (CatTransfer.areNaturallyEquivalentOver_comp_left _ h))
  let i' := (SegalFibration.mapHo (toFibre ω β p σ₀)).mapIso i
  exact ⟨(eqToIso (congrArg hoObj (toFibre_valueVertex hs))).symm ≪≫ i' ≪≫
    eqToIso (congrArg hoObj (toFibre_valueVertex hs'))⟩

end SatakeTheory.CoarseFunctor
