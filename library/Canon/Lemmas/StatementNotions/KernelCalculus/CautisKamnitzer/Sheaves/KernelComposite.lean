/-
Composites of sheaves of two line bundles on correspondences.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CompositeLocus
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeTransferTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionCyclic

/-!
# Composites of sheaves of two bundles on correspondences

Let two correspondences be Tor-independent, with a composite on which the middle chain is
determined, and let natural maps of coordinates move a bundle on each to bundles of the outer
factors.  Then the convolution of the two sheaves is, up to the weights of the maps, the product of
the latter bundles on the outer correspondence.

## Main results

* `KernelCalculus.CautisKamnitzer.rel_compositeLocusIdeal_mk`: the chains at the generic point of
  the composite.
* `KernelCalculus.CautisKamnitzer.nonempty_twist_kernelComp_iso`
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

variable {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  {Rel₁ : ChainRelation N a N b} {Rel₂ : ChainRelation N b N c} {Rel₃ : ChainRelation N a N c}

/-- The functions on a chart of the triples modulo the ideal of the composite. -/
@[reducible] def compositePoint (U : ChartSet b × ChartSet a × ChartSet c) :
    ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring U →+*
      ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring U ⧸
        compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U :=
  Ideal.Quotient.mk _

/-- **The chains of the three factors at the generic point of the composite** are related. -/
theorem rel_compositeLocusIdeal_mk (hex₁ : IsClosedRelation Rel₁) (hex₂ : IsClosedRelation Rel₂)
    (U : ChartSet b × ChartSet a × ChartSet c) :
    let θ := compositePoint ha hb hc d w (Rel₁ := Rel₁) (Rel₂ := Rel₂) U
    let ρa := (θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).app U).toRingHom).comp
        ((Map.fst (chartDiagram ha d w) (chartDiagram hc d w)).app U.2).toRingHom
    let ρb := θ.comp ((Map.fst (chartDiagram hb d w) ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).app U).toRingHom
    let ρc := (θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
      (chartDiagram hc d w))).app U).toRingHom).comp
        ((Map.snd (chartDiagram ha d w) (chartDiagram hc d w)).app U.2).toRingHom
    Rel₁ _ ((chartChain ha U.2.1).map ρa) ((chartChain hb U.1).map ρb) ∧
      Rel₂ _ ((chartChain hb U.1).map ρb) ((chartChain hc U.2.2).map ρc) := by
  let Z := (chartDiagram hb d w).prod ((chartDiagram ha d w).prod (chartDiagram hc d w))
  let K : Ideal (Z.ring U) := compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U
  exact (forall_mem_tripleIdeal_iff (M₀ := chartChain ha U.2.1) (K₀ := chartChain hb U.1)
    (L₀ := chartChain hc U.2.2) (fun A _ _ φ => forall_mem_locusIdeal_iff hex₁ (U.2.1, U.1) φ)
    (fun A _ _ φ => forall_mem_locusIdeal_iff hex₂ (U.1, U.2.2) φ)
    (IsScalarTower.toAlgHom ℂ (Z.ring U) (Z.ring U ⧸ K))).1
      fun x hx => (Ideal.Quotient.eq_zero_iff_mem (I := K)).2 hx

variable {σ τ κ μ : Type} [Fintype σ] [Fintype τ] [Fintype κ] [Fintype μ]
  (A : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient σ)
  (B : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Subquotient τ)
  (W₁ : ((chartDiagram ha d w).prod (chartDiagram hc d w)).Subquotient κ)
  (W₂ : ((chartDiagram ha d w).prod (chartDiagram hc d w)).Subquotient μ)

/-- **The convolution of the sheaves of two correspondences with bundles** whose composite has a
determined middle chain is a twist of the product of the bundles moved to the outer factors. -/
theorem nonempty_twist_kernelComp_iso (m₁ m₂ : ℤ) (hex₁ : IsClosedRelation Rel₁)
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
    (f₁ : ∀ (C : Type) [CommRing C], (σ → C) →ₗ[C] (κ → C))
    (f₂ : ∀ (C : Type) [CommRing C], (τ → C) →ₗ[C] (μ → C))
    (hf₁ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : σ → C),
      g ∘ f₁ C v = f₁ C' (g ∘ v))
    (hf₂ : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : τ → C),
      g ∘ f₂ C v = f₂ C' (g ∘ v))
    (hw₁ : ∀ (U : ChartSet b × ChartSet a × ChartSet c) (v : σ → ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring U) (k : ℤ),
      (∀ s, v s ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k - A.exp s)) →
      ∀ i, f₁ _ v i ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k + m₁ - W₁.exp i))
    (hw₂ : ∀ (U : ChartSet b × ChartSet a × ChartSet c) (v : τ → ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).ring U) (k : ℤ),
      (∀ s, v s ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k - B.exp s)) →
      ∀ i, f₂ _ v i ∈ ((chartDiagram hb d w).prod
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).piece U (k + m₂ - W₂.exp i))
    (hA : ∀ (U : ChartSet b × ChartSet a × ChartSet c),
      let C := ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).ring U ⧸ compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U
      let θ := compositePoint ha hb hc d w (Rel₁ := Rel₁) (Rel₂ := Rel₂) U
      let χ₁ := θ.comp ((Map.proj₁₂ (chartDiagram ha d w) (chartDiagram hb d w)
        (chartDiagram hc d w)).app U).toRingHom
      let χ₃ := θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).app U).toRingHom
      let V := (Map.snd (chartDiagram hb d w)
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).base U
      (∀ x ∈ A.num _, f₁ _ (χ₁ ∘ x) ∈ Submodule.span C ((χ₃ ∘ ·) '' (W₁.num V : Set _))) ∧
        (∀ x ∈ A.den _, f₁ _ (χ₁ ∘ x) ∈ Submodule.span C ((χ₃ ∘ ·) '' (W₁.den V : Set _))) ∧
        ∃ g φ η g' φ' η', A.IsTrivialisedBy _ g φ η ∧ W₁.IsTrivialisedBy U.2 g' φ' η' ∧
          IsUnit ((χ₃ ∘ φ') ⬝ᵥ f₁ _ (χ₁ ∘ g)))
    (hB : ∀ (U : ChartSet b × ChartSet a × ChartSet c),
      let C := ((chartDiagram hb d w).prod ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).ring U ⧸ compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U
      let θ := compositePoint ha hb hc d w (Rel₁ := Rel₁) (Rel₂ := Rel₂) U
      let χ₂ := θ.comp ((Map.proj₂₃ (chartDiagram ha d w) (chartDiagram hb d w)
        (chartDiagram hc d w)).app U).toRingHom
      let χ₃ := θ.comp ((Map.snd (chartDiagram hb d w) ((chartDiagram ha d w).prod
        (chartDiagram hc d w))).app U).toRingHom
      let V := (Map.snd (chartDiagram hb d w)
        ((chartDiagram ha d w).prod (chartDiagram hc d w))).base U
      (∀ x ∈ B.num _, f₂ _ (χ₂ ∘ x) ∈ Submodule.span C ((χ₃ ∘ ·) '' (W₂.num V : Set _))) ∧
        (∀ x ∈ B.den _, f₂ _ (χ₂ ∘ x) ∈ Submodule.span C ((χ₃ ∘ ·) '' (W₂.den V : Set _))) ∧
        ∃ g φ η g' φ' η', B.IsTrivialisedBy _ g φ η ∧ W₂.IsTrivialisedBy U.2 g' φ' η' ∧
          IsUnit ((χ₃ ∘ φ') ⬝ᵥ f₂ _ (χ₂ ∘ g))) :
    Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist (m₁ + m₂)).obj
        (kernelComp
          ((DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w hb hc Rel₂ B).toModule)
          ((DerivedCategory.singleFunctor _ 0).obj (restrictToLocus d w ha hb Rel₁ A).toModule)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (restrictToLocus d w ha hc Rel₃ (W₁.tensorSpan W₂)).toModule) := by
  let _ := wordOrder b
  choose g hspan hg using exists_compositeCover ha hb hc d w hex₁ hex₂ hex₃ hnat₁ hnat₂ hcomp
    huniq (fun R _ M L v v' hM hL h => hlift R M L _ _ hM hL h)
  refine Subquotient.nonempty_twist_convolution_iso (X := chartDiagram ha d w)
    (Y := chartDiagram hb d w) (Z := chartDiagram hc d w)
    (restrictToLocus d w ha hb Rel₁ A) (restrictToLocus d w hb hc Rel₂ B)
    (restrictToLocus d w ha hc Rel₃ (W₁.tensorSpan W₂))
    (nonempty_iso_of_eq ?_ ?_ (Subquotient.nonempty_convolution_iso_pushforward
      (restrictToLocus d w ha hb Rel₁ A) (restrictToLocus d w hb hc Rel₂ B) fun U => ?_))
    (Subquotient.nonempty_twist_transfer_tensor_iso A B W₁ W₂
      (fun h x hx => res_mem_locusIdeal ha hb Rel₁ h x hx)
      (fun h x hx => res_mem_locusIdeal hb hc Rel₂ h x hx)
      (fun h x hx => res_mem_locusIdeal ha hc Rel₃ h x hx) m₁ m₂ f₁ f₂ hf₁ hf₂ hw₁ hw₂ hc₁ hc₂
      hc₃ (fun U => (hg U.2 U.1).1) fun U => ⟨hA U, hB U⟩)
    (hasComponents_compositeIdeal hc₁ hc₂) fun V => ?_
  · exact (kernelComp_eq _ _).trans
      (congr (congrArg (fun G => Functor.obj G) (congr rfl (congr rfl rfl))) (congr rfl rfl))
  · exact congr rfl (congr rfl rfl)
  · obtain ⟨-, -, g₁, φ₁, η₁, -, -, -, h₁, -, -⟩ := hA U
    obtain ⟨-, -, g₂, φ₂, η₂, -, -, -, h₂, -, -⟩ := hB U
    exact ⟨_, _, _, _, h₁.isCyclicBy_restrictTo _
      (fun h x hx => res_mem_locusIdeal ha hb Rel₁ h x hx) (hc₁ _), _, _, _, _,
      h₂.isCyclicBy_restrictTo _ (fun h x hx => res_mem_locusIdeal hb hc Rel₂ h x hx) (hc₂ _),
      hTor U⟩
  · obtain ⟨u, -⟩ : ∃ u : ChartSet b, True :=
      ⟨⟨Finset.univ, Finset.univ_nonempty⟩, trivial⟩
    obtain ⟨-, -, g₁, φ₁, η₁, g₁', φ₁', η₁', -, h₁, -⟩ := hA (u, V)
    obtain ⟨-, -, g₂, φ₂, η₂, g₂', φ₂', η₂', -, h₂, -⟩ := hB (u, V)
    refine ⟨_, _, _, _, (h₁.tensor h₂).isCyclicBy_restrictTo _
      (fun h x hx => res_mem_locusIdeal ha hc Rel₃ h x hx) (hc₃ V), g V, hspan V, fun s hs => ?_⟩
    rw [GradedRingDiagram.chartPos_of_nonempty hs]
    exact hg V ⟨s, hs⟩

/-- A twisted composite of two sheaves, each replaced by an equal one. -/
theorem nonempty_twist_kernelComp_congr
    {K K' : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules}
    {L L' : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules}
    {P : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hc d w)).Modules} {m m' : ℤ}
    (hK : K' = K) (hL : L' = L) (hm : m' = m)
    (h : Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
      (kernelComp K L) ≅ P)) :
    Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m').obj
      (kernelComp K' L') ≅ P) := by
  subst hK hL hm
  exact h

end KernelCalculus.CautisKamnitzer

end
