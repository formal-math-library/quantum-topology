import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ThroughImage

/-!
# Inverse images of families of sheaves that come from a base

Let a space `V'` over a space `V` have a section `z`, and let pullback of sheaves from `V` to `V'`
be fully faithful at each colour.  Let `b` be a map from `V'` to a third space, over the operations
and the algebras.  If inverse images of sheaves along `b` are at each colour the pullbacks from `V`
of those along `z ≫ b`, then they are so as families of sheaves over the operators.

## Main results

* `MainEquivalence.isFullyFaithful_fibreMap_pullback`
* `MainEquivalence.areNaturallyEquivalentOver_pullback_of_constant`
-/

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory SSet InfinityCat DerivedGeometry
  LanglandsStatement SatakeTheory

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') [InnerFibration (sheafFamily.proj ω a)]
  [InnerFibration (sheafFamily.proj ω' a')]

/-- **Pullback of sheaves over a tuple is fully faithful** if it is so at each colour. -/
theorem isFullyFaithful_fibreMap_pullback
    (h : ∀ Y i, (colourPullbackHo hV hV' hω ha Y i).Full ∧
      (colourPullbackHo hV hV' hω ha Y i).Faithful) (s) :
    InfinityCat.IsFullyFaithful (fibreMap (sheafFamily.pullback g hω ha)
      (sheafFamily.pullback_proj g hω ha) s) := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective s
  have hst := isStableCategory_fibreQCat ω a Y
  have hst' := isStableCategory_fibreQCat ω' a' Y
  have := hst.quasicategory
  have := hst'.quasicategory
  have hP : (Functor.pi' (colourSheafHo hV Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have hP' : (Functor.pi' (colourSheafHo hV' Y)).IsEquivalence :=
    isEquivalence_pi'_colourSheaf hV' Y
  let e i := (nonempty_tuplePullbackHo_comp hV hV' hω ha Y i).some
  have key (A B) : Function.Bijective ((tuplePullbackHo hω ha Y).map : (A ⟶ B) → _) := by
    refine (Function.Bijective.of_comp_iff' ((Functor.FullyFaithful.ofFullyFaithful
      (Functor.pi' (colourSheafHo hV' Y))).map_bijective _ _) _).1 ?_
    have h₁ := (Functor.FullyFaithful.ofFullyFaithful
      (Functor.pi' (colourSheafHo hV Y))).map_bijective A B
    have h₂ : Function.Bijective (Pi.map fun i => (colourPullbackHo hV hV' hω ha Y i).map
        (X := (colourSheafHo hV Y i).obj A) (Y := (colourSheafHo hV Y i).obj B)) :=
      .piMap fun i => by
        obtain ⟨_, _⟩ := h Y i
        exact (Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _
    have h₃ := (Equiv.piCongrRight fun i =>
      Iso.homCongr ((e i).symm.app A) ((e i).symm.app B)).bijective
    refine Eq.mp (congrArg Function.Bijective (funext fun f => funext fun i => ?_))
      (h₃.comp (h₂.comp h₁))
    have h₅ : (colourSheafHo hV' Y i).map ((tuplePullbackHo hω ha Y).map f) =
      (e i).hom.app A ≫ (colourPullbackHo hV hV' hω ha Y i).map ((colourSheafHo hV Y i).map f) ≫
        (e i).inv.app B := by
      have h₆ := (e i).hom.naturality f
      dsimp only [Functor.comp_map] at h₆
      rw [← reassoc_of% h₆, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    exact h₅.symm
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
      inferInstanceAs (InnerFibration (sheafFamily.proj ω a))
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) :=
      inferInstanceAs (InnerFibration (sheafFamily.proj ω' a'))
  have := quasicategory_fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)
  have := quasicategory_fibre (sheafFamily.proj ω' a') (nerveEquiv.symm Y)
  exact isFullyFaithful_iff.2 fun x y => isHomotopyEquivalence_mapSpaceMap_of_bijective_map hst hst'
    (preservesSmallColimits_fibreMap_pullback _ _ _ _) (fun _ => inferInstance)
    (fun z => key (SSet.Truncated.HomotopyCategory.mk x) (SSet.Truncated.HomotopyCategory.mk z)) y

section Constant

variable {U : SSet.{u + 1}} {ν : U ⟶ nerve FactorisationOperation.{u + 1}}
  {c : U ⟶ animatedAlgebras k} (hU : leftFibrations (lift ν c))
  [InnerFibration (sheafFamily.proj ν c)] {b : V' ⟶ U} (hbω : b ≫ ν = ω') (hba : b ≫ c = a')
  {b₀ : V ⟶ U} (hbω₀ : b₀ ≫ ν = ω) (hba₀ : b₀ ≫ c = a)

include hU hV hV' in
/-- Sheaves that come from the base at each colour do so over a tuple. -/
theorem mem_fibrewiseImage_of_constant
    (hb : ∀ Y i N, Nonempty ((colourPullbackHo hU hV' hbω hba Y i).obj N ≅
      (colourPullbackHo hV hV' hω ha Y i).obj ((colourPullbackHo hU hV hbω₀ hba₀ Y i).obj N)))
    (x : (sheafFamily ν c) _⦋0⦌) : (sheafFamily.pullback b hbω hba).app _ x ∈
      fibrewiseImage (sheafFamily.proj ω' a') (sheafFamily.pullback g hω ha) := by
  obtain ⟨Y, hY⟩ := nerveEquiv.symm.surjective ((sheafFamily.proj ν c).app _ x)
  let y : (fibre (sheafFamily.proj ν c) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fibre_iff _ _ _).2 hY.symm⟩
  let y₀ := (fibreMap (sheafFamily.pullback b₀ hbω₀ hba₀) (sheafFamily.pullback_proj b₀ hbω₀ hba₀)
    (nerveEquiv.symm Y)).app _ y
  refine ⟨nerveEquiv.symm Y, (fibreMap (sheafFamily.pullback b hbω hba)
    (sheafFamily.pullback_proj b hbω hba) (nerveEquiv.symm Y)).app _ y,
      ⟨y₀.1, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, rfl, ?_⟩
  · rw [sheafFamily.pullback_proj]
    exact (vertex_mem_fibre_iff _ _ _).1 y₀.2
  have hP : (Functor.pi' (colourSheafHo hV' Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV' Y
  let A : StableHomotopy (isStableCategory_fibreQCat ν c Y) :=
    SSet.Truncated.HomotopyCategory.mk y
  let i (r) : (colourSheafHo hV' Y r).obj ((tuplePullbackHo hbω hba Y).obj A) ≅
      (colourSheafHo hV' Y r).obj ((tuplePullbackHo hω ha Y).obj
        ((tuplePullbackHo hbω₀ hba₀ Y).obj A)) :=
    (nonempty_tuplePullbackHo_comp hU hV' hbω hba Y r).some.app A ≪≫ (hb Y r _).some ≪≫
      (colourPullbackHo hV hV' hω ha Y r).mapIso
        ((nonempty_tuplePullbackHo_comp hU hV hbω₀ hba₀ Y r).some.app A).symm ≪≫
      ((nonempty_tuplePullbackHo_comp hV hV' hω ha Y r).some.app _).symm
  have j := (Functor.pi' (colourSheafHo hV' Y)).preimageIso (Pi.isoMk i)
  exact ⟨j.symm⟩

include hU hV hV' in
/-- **Pullback of sheaves that come from the base at each colour** comes from the base, as a map of
families over the operators. -/
theorem areNaturallyEquivalentOver_pullback_of_constant {z : V ⟶ V'} (hz : z ≫ g = 𝟙 V)
    (hzb : z ≫ b = b₀) (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    (hq' : IsCoCartesianFibration (sheafFamily.proj ω' a'))
    (hc : ∀ e, IsCoCartesianEdge (sheafFamily.proj ω a) e →
      IsCoCartesianEdge (sheafFamily.proj ω' a') ((sheafFamily.pullback g hω ha).app _ e))
    (h : ∀ Y i, (colourPullbackHo hV hV' hω ha Y i).Full ∧
      (colourPullbackHo hV hV' hω ha Y i).Faithful)
    (hb : ∀ Y i N, Nonempty ((colourPullbackHo hU hV' hbω hba Y i).obj N ≅
      (colourPullbackHo hV hV' hω ha Y i).obj ((colourPullbackHo hU hV hbω₀ hba₀ Y i).obj N))) :
    AreNaturallyEquivalentOver (sheafFamily.proj ω' a') (sheafFamily.pullback b hbω hba)
      (sheafFamily.pullback b₀ hbω₀ hba₀ ≫ sheafFamily.pullback g hω ha) := by
  obtain ⟨Φ, -, hΦ, -⟩ := Tori.exists_map_through_fibrewiseImage
    (r := sheafFamily.proj ω a) (r' := sheafFamily.proj ω' a') (ρ := 𝟙 _)
    (sheafFamily.pullback_proj g hω ha) hq' hq hc
    (isFullyFaithful_fibreMap_pullback hV hV' hω ha h) (isIsofibration_of_isCoCartesianFibration hq)
    (sheafFamily.pullback_proj g hω ha) (Category.comp_id _)
    (mem_fibrewiseImage_of_constant hV hV' hω ha hU hbω hba hbω₀ hba₀ hb)
  have hzω : z ≫ ω' = ω := by rw [← hω, reassoc_of% hz]
  have hza : z ≫ a' = a := by rw [← ha, reassoc_of% hz]
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := sheafFamily.proj ω a)
    (sheafFamily.pullback z hzω hza) (sheafFamily.pullback_proj z hzω hza) hΦ
  rw [Category.assoc, LanglandsTheory.sheafFamily_pullback_comp hz hω ha hzω hza
    (Category.id_comp _) (Category.id_comp _), LanglandsTheory.sheafFamily_pullback_eq_id rfl,
    Category.comp_id, LanglandsTheory.sheafFamily_pullback_comp hzb hbω hba hzω hza hbω₀ hba₀] at h₁
  exact CatTransfer.areNaturallyEquivalentOver_trans hq'
    (CatTransfer.areNaturallyEquivalentOver_symm hq' hΦ)
    (CatTransfer.areNaturallyEquivalentOver_comp_right (sheafFamily.pullback g hω ha)
      (sheafFamily.pullback_proj g hω ha) h₁)

end Constant

end MainEquivalence

end
