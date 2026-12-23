/-
Composites of sheaves on correspondences from a comparison on the composite.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.FunctorValue
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelComposite
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PointData

/-!
# Composites of sheaves on correspondences from a comparison on the composite

Let two correspondences be Tor-independent, with a composite on which the middle chain is
determined.  A comparison, on the triples related by both, of the product of bundles on the two
with a bundle of the outer factors makes the convolution of the two sheaves a twist of that bundle
on the outer correspondence.  The comparison may be a natural map of coordinates in either
direction.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_twist_restrictToComposite_iso`: comparisons at the
  composable triples.
* `KernelCalculus.CautisKamnitzer.nonempty_twist_kernelComp_iso_of_comparison`
-/

noncomputable section

open KernelCalculus.StatementNotions CategoryTheory MonoidalCategory AlgebraicGeometry
  GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  {Rel₁ : ChainRelation N a N b} {Rel₂ : ChainRelation N b N c} {Rel₃ : ChainRelation N a N c}
  {σ τ κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]

/-- The bundles on two correspondences, multiplied on the triples. -/
@[reducible]
def tripleProduct (A : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient σ)
    (B : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Subquotient τ) :
    ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).Subquotient (σ × τ) :=
  letI := wordOrder b
  (A.pullbackSpan (Map.proj₁₂ _ _ _)).tensorSpan (B.pullbackSpan (Map.proj₂₃ _ _ _))

/-- Restriction keeps the ideal of the composable triples. -/
theorem res_mem_compositeLocusIdeal {U V : ChartSet b × ChartSet a × ChartSet c} (h : U ≤ V) :
    ∀ x ∈ compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U,
      ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w))).res h x ∈
        compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ V :=
  res_mem_compositeIdeal (X := chartDiagram ha d w) (Y := chartDiagram hb d w)
    (Z := chartDiagram hc d w) (fun h x hx => res_mem_locusIdeal ha hb Rel₁ h x hx)
    (fun h x hx => res_mem_locusIdeal hb hc Rel₂ h x hx) h

variable (Rel₁ Rel₂) in
/-- Data on the triples restricted to those related by both relations. -/
@[reducible] def restrictToComposite
    (S : ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).Subquotient κ) :
    ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).Subquotient κ :=
  S.restrictTo (compositeLocusIdeal ha hb hc d w Rel₁ Rel₂) fun h x hx =>
    res_mem_compositeLocusIdeal ha hb hc d w h x hx

/-- **A natural map of coordinates comparing bundles at all composable triples** identifies their
restrictions to the composite, one twisted by its weight. -/
theorem nonempty_twist_restrictToComposite_iso {μ : Type} [Fintype μ]
    (hex₁ : IsClosedRelation Rel₁) (hex₂ : IsClosedRelation Rel₂)
    (hc₁ : ∀ U, HasComponents (X := (chartDiagram ha d w).prod (chartDiagram hb d w))
      (locusIdeal ha hb Rel₁ U))
    (hc₂ : ∀ U, HasComponents (X := (chartDiagram hb d w).prod (chartDiagram hc d w))
      (locusIdeal hb hc Rel₂ U))
    (A : ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).Subquotient μ)
    (W : ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).Subquotient κ) (m : ℤ)
    (f : ∀ (C : Type) [CommRing C], (μ → C) →ₗ[C] (κ → C))
    (hf : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : μ → C),
      g ∘ f C v = f C' (g ∘ v))
    (hweight : ∀ (U : ChartSet b × ChartSet a × ChartSet c) (v : μ → ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring U) (k : ℤ),
      (∀ i, v i ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k - A.exp i)) →
      ∀ j, f _ v j ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k + m - W.exp j))
    (hpts : ∀ U : ChartSet b × ChartSet a × ChartSet c, ∃ g φ η g' φ' η',
      A.IsTrivialisedBy U g φ η ∧ W.IsTrivialisedBy U g' φ' η' ∧
      ∀ (C : Type) [CommRing C] (θ : ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).ring U →+* C),
        Rel₁ C ((chartChain ha U.2.1).map (firstPoint d w ha hb hc θ))
          ((chartChain hb U.1).map (midPoint d w ha hb hc θ)) →
        Rel₂ C ((chartChain hb U.1).map (midPoint d w ha hb hc θ))
          ((chartChain hc U.2.2).map (lastPoint d w ha hb hc θ)) →
        ∃ num den num' den', A.IsSeenAs U θ num den ∧ W.IsSeenAs U θ num' den' ∧
          num ≤ num'.comap (f C) ∧ den ≤ den'.comap (f C) ∧
          IsUnit ((θ ∘ φ') ⬝ᵥ f C (θ ∘ g))) :
    Nonempty ((((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).twist m).obj
      (restrictToComposite ha hb hc d w Rel₁ Rel₂ A).toModule ≅
      (restrictToComposite ha hb hc d w Rel₁ Rel₂ W).toModule) := by
  refine Subquotient.nonempty_twist_restrictTo_iso A W _
    (fun h x hx => res_mem_compositeLocusIdeal ha hb hc d w h x hx)
    (hasComponents_compositeIdeal (X := chartDiagram ha d w) (Y := chartDiagram hb d w)
      (Z := chartDiagram hc d w) hc₁ hc₂) m f hf hweight fun U => ?_
  obtain ⟨g, φ, η, g', φ', η', hA, hW, h⟩ := hpts U
  obtain ⟨h₁, h₂⟩ := rel_compositeLocusIdeal_mk ha hb hc d w hex₁ hex₂ U
  obtain ⟨num, den, num', den', hs, hs', hn, hd, hu⟩ :=
    h _ (compositePoint ha hb hc d w (Rel₁ := Rel₁) (Rel₂ := Rel₂) U) h₁ h₂
  exact ⟨g, φ, η, g', φ', η', num, den, num', den', hA, hW, hs, hs', hn, hd, hu⟩

variable (A : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient σ)
  (B : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Subquotient τ)
  (W : ((chartDiagram ha d w).prod (chartDiagram hc d w)).Subquotient κ)

/-- **The convolution of the sheaves of two correspondences with bundles**, whose composite has a
determined middle chain, is a twist of the bundle to which their product is compared there. -/
theorem nonempty_twist_kernelComp_iso_of_comparison (m : ℤ) (hex₁ : IsClosedRelation Rel₁)
    (hex₂ : IsClosedRelation Rel₂) (hex₃ : IsClosedRelation Rel₃) (hnat₁ : Rel₁.IsNatural)
    (hnat₂ : Rel₂.IsNatural)
    (hcomp : ∀ (R : Type) [CommRing R] (M : Chain R N a) (K : Chain R N b) (L : Chain R N c),
      Rel₁ R M K → Rel₂ R K L → Rel₃ R M L)
    (huniq : ∀ (R : Type) [CommRing R] (M : Chain R N a) (K K' : Chain R N b) (L : Chain R N c),
      Rel₁ R M K → Rel₂ R K L → Rel₁ R M K' → Rel₂ R K' L → K = K')
    (hlift : ∀ (R : Type) [CommRing R] (M : Chain R N a) (L : Chain R N c) (v v' : ℕ → Fin 2),
      M.IsFramedBy (stackFrame v ha) → L.IsFramedBy (stackFrame v' hc) →
        Rel₃ R M L → ∃ K : Chain R N b, Rel₁ R M K ∧ Rel₂ R K L ∧ ∃ s, K.IsFramedBy s)
    (hc₁ : ∀ U, HasComponents (X := (chartDiagram ha d w).prod (chartDiagram hb d w))
      (locusIdeal ha hb Rel₁ U))
    (hc₂ : ∀ U, HasComponents (X := (chartDiagram hb d w).prod (chartDiagram hc d w))
      (locusIdeal hb hc Rel₂ U))
    (hc₃ : ∀ U, HasComponents (X := (chartDiagram ha d w).prod (chartDiagram hc d w))
      (locusIdeal ha hc Rel₃ U))
    (hTor : ∀ U : ChartSet b × ChartSet a × ChartSet c,
      let T := ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w)))
      ∃ (F : CochainComplex (ModuleCat.{0} (T.ring U)) ℤ) (_ : F.IsStrictlyLE 0)
        (_ : ∀ p, Module.Flat (T.ring U) (F.X p))
        (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of (T.ring U) (T.ring U ⧸ (locusIdeal ha hb Rel₁ (U.2.1, U.1)).map
            ((Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w)
              (chartDiagram hc d w)).app U).toRingHom))),
        QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
          (((tensorRight (ModuleCat.of (T.ring U) (T.ring U ⧸
            (locusIdeal hb hc Rel₂ (U.1, U.2.2)).map
              ((Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w)
                (chartDiagram hc d w)).app U).toRingHom))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj F).ExactAt n)
    (hA : ∀ U, ∃ g φ η, A.IsTrivialisedBy U g φ η) (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η)
    (hW : ∀ V, ∃ g φ η, W.IsTrivialisedBy V g φ η)
    (he : Nonempty ((((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).twist m).obj
      (restrictToComposite ha hb hc d w Rel₁ Rel₂ (tripleProduct ha hb hc d w A B)).toModule ≅
      (restrictToComposite ha hb hc d w Rel₁ Rel₂
        (W.pullbackSpan (Map.snd _ _))).toModule)) :
    Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
            (restrictToLocus d w hb hc Rel₂ B).toModule)
          ((DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w ha hb Rel₁ A).toModule)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w ha hc Rel₃ W).toModule) := by
  let := wordOrder b
  let X := chartDiagram ha d w
  let Y := chartDiagram hb d w
  let Z := chartDiagram hc d w
  have hres₁ {U V} (h : U ≤ V) : ∀ x ∈ locusIdeal ha hb Rel₁ U,
      (X.prod Y).res h x ∈ locusIdeal ha hb Rel₁ V := res_mem_locusIdeal ha hb Rel₁ h
  have hres₂ {U V} (h : U ≤ V) : ∀ x ∈ locusIdeal hb hc Rel₂ U,
      (Y.prod Z).res h x ∈ locusIdeal hb hc Rel₂ V := res_mem_locusIdeal hb hc Rel₂ h
  choose g hspan hg using exists_compositeCover ha hb hc d w hex₁ hex₂ hex₃ hnat₁ hnat₂ hcomp
    huniq (fun R _ M L v v' hM hL h => hlift R M L _ _ hM hL h)
  rw [kernelComp_eq]
  simp only [← functorValue_eq]
  refine Eq.mp ?_ <| Subquotient.nonempty_twist_convolution_iso (X := X) (Y := Y) (Z := Z) (m := m)
    (restrictToLocus d w ha hb Rel₁ A) (restrictToLocus d w hb hc Rel₂ B)
    (restrictToLocus d w ha hc Rel₃ W)
    (K := compositeLocusIdeal ha hb hc d w Rel₁ Rel₂)
    (hK := fun h x hx => res_mem_compositeIdeal (X := X) (Y := Y) (Z := Z) hres₁ hres₂ h x hx)
    (Subquotient.nonempty_convolution_iso_pushforward _ _ fun U => ?_) ?_
    (hasComponents_compositeIdeal hc₁ hc₂) fun V => ?_
  · simp only [← functorValue_eq]
    rfl
  · obtain ⟨g₁, φ₁, η₁, h₁⟩ := hA ((Map.proj₁₂ X Y Z).base U)
    obtain ⟨g₂, φ₂, η₂, h₂⟩ := hB ((Map.proj₂₃ X Y Z).base U)
    exact ⟨_, _, _, _, h₁.isCyclicBy_restrictTo _ hres₁ (hc₁ _), _, _, _, _,
      h₂.isCyclicBy_restrictTo _ hres₂ (hc₂ _), hTor U⟩
  · refine he.map fun e => ?_ ≪≫ e ≪≫ ?_
    · exact ((Y.prod (X.prod Z)).twist m).mapIso (eqToIso (congrArg Subquotient.toModule
        (Subquotient.tensor_pullback_restrictTo (X := X) (Y := Y) (V := Z) A B hres₁ hres₂)))
    · refine eqToIso (congrArg Subquotient.toModule ?_)
      refine Eq.trans ?_ (congrArg (fun S => Subquotient.restrictTo S _ _)
        (Subquotient.restrictTo_pullback (Map.snd Y (X.prod Z)) W _ _)).symm
      rw [Subquotient.restrictTo_restrictTo]
      exact fun U => Ideal.map_le_iff_le_comap.2 (hg U.2 U.1).1
  · obtain ⟨g', φ', η', h'⟩ := hW V
    refine ⟨_, _, _, _, h'.isCyclicBy_restrictTo _
      (fun h x hx => res_mem_locusIdeal ha hc Rel₃ h x hx) (hc₃ V), g V, hspan V, fun s hs => ?_⟩
    rw [GradedRingDiagram.chartPos_of_nonempty hs]
    exact hg V ⟨s, hs⟩

end KernelCalculus.CautisKamnitzer

end
