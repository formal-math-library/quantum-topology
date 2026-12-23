import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceFamilies
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Transports in families of modules from sections along spaces

Let some objects of a family on correspondences with values in modules form a coCartesian fibration.
A family of them over the start of an operator with one output is carried by transport to a family
over its end as soon as a transformation of sections along a space, from the tuple of the values at
the inputs to the value at the output, is universal.

## Main results

* `SatakeTheory.carries_of_isUniversalEdge`: transports from families of universal edges.
* `SatakeTheory.carries_of_spaces`: transports from universal transformations along a space.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  (hW : leftFibrations (lift ω β))
  {A : (correspondenceFamily ω β (moduleFamilyProj k)).Subcomplex}
  {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
  (hP : A = InfinityCat.fullSubcomplex _ P)
  (hA : IsCoCartesianFibration (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)))
  {Y Z : O} {f : Y ⟶ Z}
  {a : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) :
    SSet.{u + 1})}
  {b : K ⟶ (fibre (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) :
    SSet.{u + 1})}

include hW hP hA

/-- **A family of edges with universal values** between objects of the fibration is a transport. -/
theorem carries_of_isUniversalEdge {F : K ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
    (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
    (h₀ : ι₀ ≫ F = a ≫ (fibre _ _).ι ≫ A.ι) (h₁ : ι₁ ≫ F = b ≫ (fibre _ _).ι ≫ A.ι)
    (hu : ∀ l : K _⦋0⦌, IsUniversalEdge ω β (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F))) :
    Carries (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b := by
  subst hP
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hi : ∀ e, IsUniversalEdge ω β (moduleFamilyProj k) e →
      IsInitialEdge ω β (moduleFamilyProj k) e := fun e he =>
    isInitialEdge_of_isBoxInitial hW hp hpart e fun c =>
      isBoxInitial_of_isUniversalValue hW e.2.2 c (he c)
  have hr : SSet.Subcomplex.range F ≤ InfinityCat.fullSubcomplex _ P := by
    refine range_le_fullSubcomplex _ fun ⟨l, t⟩ => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have key : ∀ {x : O} (c : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
          correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm x) : SSet.{u + 1})),
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ F =
            c ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι →
          F.app _ (l, stdSimplex.obj₀Equiv.symm i) ∈ (InfinityCat.fullSubcomplex _ P).obj _ :=
      fun c hc => (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) l) ▸
        (c.app _ l).1.2
    refine (vertex_mem_fullSubcomplex_iff _).1 ?_
    fin_cases i
    exacts [key a h₀, key b h₁]
  refine ⟨Subcomplex.lift F hr, ⟨?_, fun l => ?_⟩, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc]
    exact hF
  · exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex
        (fillsHornsOverEdge_of_isInitialEdge hp (extendsFromSpines_of_leftFibration hW hp hpart)
          (hi _ (hu l)))))
  · rw [← cancel_mono (InfinityCat.fullSubcomplex _ P).ι, Category.assoc, Subcomplex.lift_ι, h₀,
      Category.assoc]
  · rw [← cancel_mono (InfinityCat.fullSubcomplex _ P).ι, Category.assoc, Subcomplex.lift_ι, h₁,
      Category.assoc]

/-- **Transports along an operator with one output from sections along spaces.** -/
theorem carries_of_spaces {c : Fin (π.obj Z).card} (hc : ∀ c', c' = c) {r : ℕ}
    (hr : (startPart (π := π) (σ := ComposableArrows.mk₁ f) c).leaves.card = r)
    {i₀ : Fin r → Fin (π.obj Y).card} (hi₀ : StrictMono i₀)
    (f' : ∀ i, startPart (σ := ComposableArrows.mk₁ f) c ⟶ inputPart (i₀ i))
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ A.ι = a' ≫ toFamily _ _ _ _) (v : ∀ i, PositionValue a' (i₀ i))
    {b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1})}
    (hb : b ≫ (fibre _ _).ι ≫ A.ι = b' ≫ toFamily _ _ _ _) (n : PositionValue b' c)
    (hn : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) n.map)
    {T : SSet.{u + 1}} {t : T ⟶ DGAlgebra k}
    {J : partSpace ω (startPart (σ := ComposableArrows.mk₁ f) c) ⟶ T}
    (hJ : J ≫ t = partSpace.base ω β _)
    (hJd : MarkedPair.Descends (moduleFamilyProj k) (lift t (SSet.const (NFin.pt 1))) J)
    {g : ∀ i, T ⟶ (v i).space} (hg : ∀ i, g i ≫ (v i).base = t)
    (hgv : ∀ i, IsTransportedMap β (f' i) (v i).base (J ≫ g i) (v i).map)
    {g' : T ⟶ n.space} (hg' : g' ≫ n.base = t)
    (hgn : IsTransportedMap β (pushHom (σ := ComposableArrows.mk₁ f) c) n.base (J ≫ g') n.map)
    {x : K ⟶ sectionsOn (moduleFamilyProj k) t}
    {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) t)}
    {u : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) t}
    (hu : IsUniversalTransformation (fun i => ((v i).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g i) (hg i))
      (n.sections ≫ (underlying _).ι) g' hg' x pr u) :
    Carries (A.ι ≫ correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b := by
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_spaces hW hc hr hi₀ f' v n hn hJ hJd hg hgv hg'
    hgn hu
  exact carries_of_isUniversalEdge hW hP hA hF (hF₀.trans ha.symm) (hF₁.trans hb.symm) hFu

end SatakeTheory

end
