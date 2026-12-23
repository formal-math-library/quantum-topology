import Canon.Lemmas.InfinityCat.Proofs.GeneratedConservative
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ImageColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TupleFibres

/-!
# Sections in a given image, by induction over the labels

Two families are embedded in the sections of colours.  If the objects of the first one over a module
with labels are generated under colimits by those that colours make from objects over another
operator, and the latter have sections that come from the second family, then all have.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.ColourEmbedding.map_mem_fibrewiseImage_of_generation`
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- What is carried along an arrow is joined by a coCartesian edge over it. -/
theorem Carries.exists_edge {C : Type w} [Category.{0} C] {A K : SSet.{w}} {p : A ⟶ nerve C}
    {x y : C} {f : x ⟶ y} {a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{w})}
    {b : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{w})} (h : Carries p f a b) (k : K _⦋0⦌) :
    ∃ e : A _⦋1⦌, IsCoCartesianEdge p e ∧ p.app _ e = ComposableArrows.mk₁ f ∧
      A.δ 1 e = (a.app _ k).1 ∧ A.δ 0 e = (b.app _ k).1 := by
  obtain ⟨H, ⟨hp, hc⟩, h₀, h₁⟩ := h
  refine ⟨_, hc k, ?_, (InfinityCat.δ_one_component H k).trans ?_,
    (InfinityCat.δ_zero_component H k).trans ?_⟩
  · rw [← yonedaEquiv_comp, Category.assoc, hp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
    rfl
  · rw [h₀]
    rfl
  · rw [h₁]
    rfl

namespace ColourEmbedding

variable {A B R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {qA : A ⟶ nerve PlainOperator.{w}} {qB : B ⟶ nerve PlainOperator.{w}} {colA : A ⟶ R}
  {colB : B ⟶ R} (YA : ColourEmbedding qA r colA) (YB : ColourEmbedding qB r colB)

/-- **Sections from the second family, by induction**: if this holds for the modules over `o`, so it
does for the modules that colours make from them, and for those which these generate. -/
theorem map_mem_fibrewiseImage_of_generation (hr : IsCoCartesianFibration r)
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    (hqA : IsCoCartesianFibration qA) (hqB : IsCoCartesianFibration qB)
    (hcolA : colA ≫ r = qA ≫ nerveMap PlainOperator.colours)
    (hcolB : colB ≫ r = qB ≫ nerveMap PlainOperator.colours)
    (hccA : ∀ e, IsCoCartesianEdge qA e → IsCoCartesianEdge r (colA.app _ e))
    (hccB : ∀ e, IsCoCartesianEdge qB e → IsCoCartesianEdge r (colB.app _ e))
    (hidA : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre qA (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre qA (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor qA (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcolA _) F))
    (hidB : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre qB (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre qB (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor qB (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcolB _) F))
    (hYA : ∀ e, IsCoCartesianEdge qA e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge qB e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    {o X : PlainOperator.{w}} {l : o ⟶ PlainOperator.moduleObject X.size}
    {α : X ⟶ PlainOperator.moduleObject X.size}
    (hgen : GeneratesUnderColimits (fun K : SSet.{w} => ∀ n, Small.{v} (K.obj n))
      (actionOrbit qA l X.toModule α))
    (hcol : IsClosedUnderSmallColimits.{v}
      (fibre qA (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w})
      {x | YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map})
    (h : ∀ x : (fibre qA (nerveEquiv.symm o) : SSet.{w}) _⦋0⦌,
      YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map)
    (x : (fibre qA (nerveEquiv.symm (PlainOperator.moduleObject X.size)) : SSet.{w}) _⦋0⦌) :
    YA.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
  have := hqA.1
  have := hqB.1
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject X.size)
  have := quasicategory_fibre qA (nerveEquiv.symm (PlainOperator.moduleObject X.size))
  have hP : IsPushforwardClosed (SectionFamily.proj _ _)
      (fibrewiseImage (SectionFamily.proj _ _) YB.map) :=
    isPushforwardClosed_fibrewiseImage (SectionFamily.isCoCartesianFibration_proj
      (.of_isPullback (IsPullback.of_hasPullback _ _) hr)) hqB hYB
  have push {e : A _⦋1⦌} (he : IsCoCartesianEdge qA e)
      (h : YA.map.app _ (A.δ 1 e) ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map) :
      YA.map.app _ (A.δ 0 e) ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map := by
    rw [δ_naturality_apply] at h ⊢
    exact hP _ (hYA e he) h
  refine hgen.mem_smallColimitClosure x _ ?_ (fun e he ha => ?_) hcol
  · rintro x ⟨m, y, z, hm, hz, hx⟩
    obtain ⟨e₁, he₁, -, h₁, h₁'⟩ := hm.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨e₂, he₂, hqe, h₂, h₂'⟩ := hz.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨e₃, he₃, -, h₃, h₃'⟩ := hx.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    have hy := push he₁ (by rw [h₁]; exact h _)
    have hz := map_mem_fibrewiseImage_of_module hr hR YA YB hqA hqB hcolA hcolB hccA hccB hidA hidB
      he₂ hqe (by rwa [h₂', ← h₁'])
    have hx := push he₃ (by rwa [h₃, ← h₂])
    rw [h₃', SSet.const_app_vertex] at hx
    exact hx
  · obtain ⟨y, f, hf⟩ := (map_mem_fibrewiseImage_iff hr _).1 ha
    exact (map_mem_fibrewiseImage_iff hr _).2 ⟨y, exists_invertible_composite_edge hf
      (he.map (InfinityCat.fibreMap YA.map YA.map_proj _))⟩

end ColourEmbedding

end SatakeTheory

end
