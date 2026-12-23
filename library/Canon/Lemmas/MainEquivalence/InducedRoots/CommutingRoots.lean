import Canon.Lemmas.MainEquivalence.Isogeny.RootedCrossChains

/-!
# Squares of maps of chains with roots

A map from a chain with roots on the curve to one on discs and one between chains to which they map
commute when the maps of chains do and the roots of corresponding ratios correspond.

## Main results

* `MainEquivalence.root_eq_of_postcomp_eq`, `MainEquivalence.postcomp_eq_precomp_of_root`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace MainEquivalence

section Transfer

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [Module.Invertible R M] [Module.Invertible S N] {φ : M →ₛₗ[σ] N}

/-- Additive maps that agree on corresponding maps agree when they do on generators. -/
theorem map_eq_map_of_closure (hφ : Submodule.span S (Set.range φ) = ⊤) (φ' : M' →ₛₗ[σ] N')
    {K : Type*} [AddCommMonoid K] {α : (M →ₗ[R] M') →+ K} {β : (N →ₗ[S] N') →+ K}
    {p : Set (M →ₗ[R] M')} (hp : AddSubmonoid.closure p = ⊤)
    (h : ∀ u ∈ p, ∀ v : N →ₗ[S] N', (∀ x, v (φ x) = φ' (u x)) → α u = β v) {u : M →ₗ[R] M'}
    {v : N →ₗ[S] N'} (huv : ∀ x, v (φ x) = φ' (u x)) : α u = β v := by
  have e : α = β.comp (transfer hφ φ').toAddMonoidHom :=
    AddMonoidHom.eq_of_eqOn_denseM hp fun u hu ↦ h u hu _ (transfer_apply hφ φ' u)
  rw [e, ← transfer_eq hφ φ' huv]
  rfl

end Transfer

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)
  {A A' : RootedGlobalChain.{u, w} L} {B B' : RootedColourChain.{u, w} k H X} {a : A ⟶ A'}
  {l : B ⟶ B'} {y : RootedCrossChain χ A B} {y' : RootedCrossChain χ A' B'}

/-- The roots of corresponding ratios correspond. -/
theorem root_eq_of_postcomp_eq (h : y.postcomp hχ l = y'.precomp a hχ)
    {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D D')
    (eb : y.chain.cutBefore D = (y'.chain.cutBefore D').lift a.chain.operation)
    (ea : y.chain.cutAfter D = (y'.chain.cutAfter D').lift a.chain.operation)
    {u : y.chain.RootRatio D} {u' : y'.chain.RootRatio D'}
    (hu : ∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x)) :
    RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD (y.root D u) =
      y'.root D' u' := by
  have eb' := y.chain.cutBefore_postcomp (RootedColourChain.Hom.colourChain l) hD
  have ea' := y.chain.cutAfter_postcomp (RootedColourChain.Hom.colourChain l) hD
  let v : (y.postcomp hχ l).chain.RootRatio D' := A.rootCast ea' ∘ₗ u ∘ₗ A.rootCast eb'.symm
  have h₁ := root_eq_of_eq_postcomp hχ (f₁ := y.postcomp hχ l) rfl hD eb' ea'.symm v
  have h₂ := root_eq_of_eq_precomp hχ h (eb'.symm.trans eb) (ea'.symm.trans ea) v
  have e₁ : A.rootCast ea'.symm ∘ₗ v ∘ₗ A.rootCast eb' = u := LinearMap.ext fun x ↦ by
    simp [v, RootedGlobalChain.rootCast_rootCast]
  have e₂ : transfer (a.span_range_rootMap (eb'.symm.trans eb))
      (a.rootMap (ea'.symm.trans ea)) v = u' := transfer_eq _ _ fun x ↦ by
    have h₃ := a.rootMap_rootCast eb'.symm rfl (eb'.symm.trans eb) eb x
    have h₄ := a.rootMap_rootCast ea' rfl ea (ea'.symm.trans ea) (u (A.rootCast eb'.symm x))
    exact (congrArg u' h₃).trans ((hu _).trans h₄)
  rw [e₁] at h₁
  exact h₁.symm.trans (h₂.trans (congrArg _ e₂))

/-- **A square of maps of chains with roots** commutes when the one of chains does and the roots of
corresponding ratios correspond. -/
theorem postcomp_eq_precomp_of_root
    (hc : y.chain.postcomp (RootedColourChain.Hom.colourChain l) = y'.chain.precomp a.chain)
    (H : ∀ {D : RootSet B.colourChain.chain.operation}
      {D' : RootSet B'.colourChain.chain.operation} (hD : RootSet.IsComap
        (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D D')
      (eb : y.chain.cutBefore D = (y'.chain.cutBefore D').lift a.chain.operation)
      (ea : y.chain.cutAfter D = (y'.chain.cutAfter D').lift a.chain.operation)
      (u : y.chain.RootRatio D) (u' : y'.chain.RootRatio D'),
      (∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x)) →
        RootedChainPoint.Hom.root (RootedColourChain.Hom.point l) hD (y.root D u) =
          y'.root D' u') : y.postcomp hχ l = y'.precomp a hχ := by
  refine RootedCrossChain.ext' hc fun D' v v' hv ↦ ?_
  have hD := RootSet.isComap_comap
    (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain l).chain) D'
  have eb₀ := y.chain.cutBefore_postcomp (RootedColourChain.Hom.colourChain l) hD
  have ea₀ := y.chain.cutAfter_postcomp (RootedColourChain.Hom.colourChain l) hD
  have eb₁ := congrArg (fun c ↦ CrossChain.cutBefore c D') hc
  have ea₁ := congrArg (fun c ↦ CrossChain.cutAfter c D') hc
  have eb₂ := y'.chain.cutBefore_precomp a D'
  have ea₂ := y'.chain.cutAfter_precomp a D'
  refine (y.postcomp_root hχ l hD v).trans (H hD (eb₀.trans (eb₁.trans eb₂))
    (ea₀.trans (ea₁.trans ea₂)) _ (y'.chain.transferRatio a D' v') fun x ↦ ?_)
  have h₁ := a.rootMap_rootCast (eb₀.trans eb₁) rfl (eb₀.trans (eb₁.trans eb₂)) eb₂ x
  have h₂ := y'.chain.transferRatio_apply a D' v' (A.rootCast (eb₀.trans eb₁) x)
  have h₃ := hv eb₁ ea₁ (A.rootCast eb₀ x)
  have h₄ := a.rootMap_rootCast ea₁ rfl (ea₁.trans ea₂) ea₂ (v (A.rootCast eb₀ x))
  have h₅ := a.rootMap_rootCast ea₀.symm rfl (ea₁.trans ea₂) (ea₀.trans (ea₁.trans ea₂))
    (v (A.rootCast eb₀ x))
  rw [RootedGlobalChain.rootCast_rootCast] at h₃
  exact (congrArg (y'.chain.transferRatio a D' v') h₁).trans (h₂.trans
    ((congrArg (a.rootMap ea₂) h₃).trans (h₄.symm.trans h₅)))

end MainEquivalence
