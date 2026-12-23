import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartHoms
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepMorphisms

/-!
# Morphisms of chains from those of two parts

Let two parts of a chain on the curve have together all its cuts.  Morphisms to the parts that agree
at one common bundle come from one to the chain.

## Main results

* `SatakeTheory.MainEquivalence.exists_chainHom_of_parts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.SegalSquare (comp_eq_of_isCarried torsor_eq_of_agree_top)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B P Q : GlobalChain.{u, u + 1} X (hopfGroup k H)}

/-- A square after an epimorphism. -/
private theorem comp_eq_of_epi {C : Type*} [Category* C] {E E' F F' G G' : C} {x : E ⟶ F}
    {s : F ⟶ G} {y : E ⟶ G} (h : x ≫ s = y) {b : F ⟶ F'} {t : F' ⟶ G'} {a : G ⟶ G'}
    (ht : b ≫ t = s ≫ a) {p : E ⟶ E'} [Epi p] {w : E' ⟶ F'} (hw : x ≫ b = p ≫ w) {z : E' ⟶ G'}
    (hz : y ≫ a = p ≫ z) : w ≫ t = z := by
  rw [← cancel_epi p, ← hz, ← h, Category.assoc, ← ht, ← Category.assoc, ← Category.assoc, hw]

section Part

variable {u : A ⟶ P} {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')]
  {o : A.operation ⟶ B.operation}
  {hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u}
  {c : GlobalCut B.operation} {s : A.cutBundle (c.lift o).1 (c.lift o).2 ⟶ B.cutBundle c.1 c.2}
  {hp : ∀ i, B.points i =
    testHom (BunPoint.Hom.map s) ≫ A.points (ModuleOperation.labelMap o i)}
  {t : NodeMap o (BunPoint.Hom.map s) hp c.1}
  (ht : (B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2) ≫ t.hom =
    (BunPoint.Hom.torsor s).hom ≫ (A.torsor (c.lift o).1).pullbackFst
      ((c.lift o).1.wholeCurve A.points (c.lift o).2))
  {e : GlobalCut P.operation} (he : c.1 ≤ e.1.lift (GlobalChain.Hom.operation u'))
  (he' : (c.lift o).1 ≤ e.1.lift (GlobalChain.Hom.operation u))
  (hs : s ≫ GlobalChain.cutMap u' he = GlobalChain.cutMap u he')

include ht hs in
omit [IsAlgClosed k] in
/-- A map of bundles at a cut over those to a part agrees with the maps that the part carries. -/
theorem agree_of_cutMap {t' : NodeMap o (BunPoint.Hom.map s) hp
      (e.1.lift (GlobalChain.Hom.operation u'))} (h : IsCarried u u' hu e.1 t') :
    Agree he t t' := by
  have := isIso_torsor_hom u' e.1
  have := LanglandsTheory.PlainChain.isIso_pullbackFst_wholeCurve P e.1 e.2
  have h₁ : (GlobalChain.Hom.torsor u' e.1).hom ≫ (B.restrict he).hom ≫ t.hom =
      (GlobalChain.Hom.torsor u e.1).hom ≫ (A.restrict he').hom :=
    (Category.assoc _ _ _).symm.trans (comp_eq_of_epi
      (congrArg (fun m => (BunPoint.Hom.torsor m).hom) hs) ht
      (GlobalChain.cutMap_pullbackFst u' he) (GlobalChain.cutMap_pullbackFst u he'))
  refine (cancel_epi (GlobalChain.Hom.torsor u' e.1).hom).1 (h₁.trans ?_)
  rw [← h]
  simp only [Category.assoc, A.restrict_trans]
  rfl

include ht hs in
omit [IsAlgClosed k] in
/-- The maps that a part carries agree with the map off all labels of one at a cut. -/
theorem exists_isCarried_agree {top : NodeMap o (BunPoint.Hom.map s) hp (wholeNode B.operation)}
    (htop : Agree (le_wholeNode c.1) t top) (n : GlobalNode P.operation) :
    ∃ t', IsCarried u u' hu n t' ∧ Agree (le_wholeNode _) t' top := by
  have hm : BunPoint.Hom.map s ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u :=
    congrArg BunPoint.Hom.map hs
  obtain ⟨t₁, h₁⟩ := exists_isCarried (hp := hp) (ho := hu) hm e.1
  obtain ⟨t₂, h₂⟩ := exists_isCarried (hp := hp) (ho := hu) hm n
  obtain ⟨t₃, h₃⟩ := exists_isCarried (hp := hp) (ho := hu) hm (wholeNode P.operation)
  obtain ⟨top', h⟩ := exists_agree (le_wholeNode _) t₃
  obtain rfl : top' = top := MapOver.hom_ext_of_comp (A.restrict _)
    ((((agree_of_cutMap ht he he' hs h₁).trans (h₁.agree (le_wholeNode e.1) h₃)).trans h).symm.trans
      htop)
  exact ⟨t₂, h₂, (h₂.agree (le_wholeNode n) h₃).trans h⟩

end Part

/-- **Morphisms to two parts that have together all cuts and agree at a common one come from one to
the chain.** -/
theorem exists_chainHom_of_parts {u : A ⟶ P} {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')]
    {v : A ⟶ Q} {v' : B ⟶ Q} [IsIso (GlobalChain.Hom.map v')] {o : A.operation ⟶ B.operation}
    (hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u)
    (hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v)
    (hl : Function.Surjective (ModuleOperation.labelMap (GlobalChain.Hom.operation u')))
    (hcut : ∀ c : GlobalCut B.operation,
      (∃ e, c = GlobalCut.lift (GlobalChain.Hom.operation u') e) ∨
        ∃ e, c = GlobalCut.lift (GlobalChain.Hom.operation v') e)
    {c : GlobalCut B.operation} {c' : GlobalCut A.operation} (hc : c' = c.lift o)
    (s : A.cutBundle c'.1 c'.2 ⟶ B.cutBundle c.1 c.2)
    {e : GlobalCut P.operation} (he : c.1 ≤ e.1.lift (GlobalChain.Hom.operation u'))
    (he' : c'.1 ≤ e.1.lift (GlobalChain.Hom.operation u))
    (hs : s ≫ GlobalChain.cutMap u' he = GlobalChain.cutMap u he')
    {d : GlobalCut Q.operation} (hd : c.1 ≤ d.1.lift (GlobalChain.Hom.operation v'))
    (hd' : c'.1 ≤ d.1.lift (GlobalChain.Hom.operation v))
    (hs' : s ≫ GlobalChain.cutMap v' hd = GlobalChain.cutMap v hd') :
    ∃ f : A ⟶ B, GlobalChain.Hom.operation f = o ∧ f ≫ u' = u ∧ f ≫ v' = v := by
  subst hc
  obtain ⟨φ, s⟩ := s
  have hm : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u := congrArg BunPoint.Hom.map hs
  have hm' : φ ≫ GlobalChain.Hom.map v' = GlobalChain.Hom.map v := congrArg BunPoint.Hom.map hs'
  have hp (i) : B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i) := by
    obtain ⟨j, rfl⟩ := hl i
    have : IsIso (testHom (GlobalChain.Hom.map u')) :=
      inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (GlobalChain.Hom.map u').op))
    have h₁ : testHom (GlobalChain.Hom.map u') ≫
          B.points (ModuleOperation.labelMap (GlobalChain.Hom.operation u') j) =
        testHom (GlobalChain.Hom.map u') ≫ testHom φ ≫ A.points (ModuleOperation.labelMap o
          (ModuleOperation.labelMap (GlobalChain.Hom.operation u') j)) := by
      rw [← GlobalChain.Hom.points_eq u', GlobalChain.Hom.points_eq u, ← Category.assoc,
        ← PuncturedDiscData.testHom_comp, hm]
      exact congrArg (fun o => _ ≫ A.points (ModuleOperation.labelMap o j)) hu.symm
    exact (cancel_epi _).1 h₁
  obtain ⟨t, ht⟩ := exists_torsor_of_whole o hp c s
  obtain ⟨top, htop⟩ := exists_agree (le_wholeNode c.1) t
  have h₁ := exists_isCarried_agree (hu := hu) (hp := hp) (s := ⟨φ, s⟩) ht he he' hs htop
  have h₂ := exists_isCarried_agree (hu := hv) (hp := hp) (s := ⟨φ, s⟩) ht hd hd' hs' htop
  obtain ⟨f, rfl, rfl, hf⟩ := exists_torsor_of_cuts o φ hp top fun c hc => by
    obtain ⟨⟨e₁, _⟩, h⟩ | ⟨⟨e₁, _⟩, h⟩ := hcut ⟨c, hc⟩
    · obtain rfl : c = _ := congrArg Subtype.val h
      exact (h₁ e₁).imp fun _ h => h.2
    · obtain rfl : c = _ := congrArg Subtype.val h
      exact (h₂ e₁).imp fun _ h => h.2
  obtain rfl : GlobalChain.Hom.torsor f (wholeNode B.operation) = top :=
    MapOver.ext ((GlobalChain.comp_restrict_self _ _).symm.trans hf)
  obtain ⟨t₁, ht₁, ht₁'⟩ := h₁ (wholeNode P.operation)
  obtain ⟨t₂, ht₂, ht₂'⟩ := h₂ (wholeNode Q.operation)
  refine ⟨f, rfl, comp_eq_of_isCarried hu hm ?_, comp_eq_of_isCarried hv hm' ?_⟩
  · rwa [torsor_eq_of_agree_top f _ _ ht₁']
  · rwa [torsor_eq_of_agree_top f _ _ ht₂']

end SatakeTheory.MainEquivalence

end
