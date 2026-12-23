import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.LocalRoots
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.SeparateSteps
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices

/-!
# Chains at disjoint labels come smooth locally from chains with a step for each label

Let steps in different clusters be merged.  A chain over the merged step has points that are
disjoint, so it can be modified at one label after the other: it is the image of a chain over the
steps.  The roots for the single steps exist smooth locally.

## Main results

* `SatakeTheory.exists_smooth_transport`: images of chains with roots from those of chains.
* `SatakeTheory.holdsSmoothLocally_toOutputPart`: every chain is smooth locally an image.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke
open SatakeTheory.OneLabel (exists_smooth_map chainsOver HoldsSmoothLocally)
open SatakeTheory.LocalHecke (localFibre localTransport)

namespace SatakeTheory

/-- Identifications around a map cancel. -/
theorem eqToHom_cancel {C : Type*} [Category* C] {a a' b b' : C} (f : a ⟶ b) (e : a = a')
    (e' : b = b') : eqToHom e ≫ (eqToHom e.symm ≫ f ≫ eqToHom rfl) ≫ eqToHom e' =
      f ≫ eqToHom e' := by
  subst e
  simp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

include hH in
/-- **A chain with roots to which a chain maps** is smooth locally the image of one with roots. -/
theorem exists_smooth_transport {o : ρ ⟶ σ} (hρ : ∀ a b, ¬ Precedes ρ a b)
    [hσ : Subsingleton (RootSet σ)] [hσ' : Nonempty (RootSet σ)] (y : (localFibre hL σ).obj)
    (b : (chainsOver k H X ρ).obj) {c : b.1 ⟶ y.1.chain} (hc : IsMapOver (chainBase k H X) o c)
    (p : PrimeSpectrum ((localFibre hL σ).p.obj y)) :
    ∃ (z : (localFibre hL σ).obj) (m : y ⟶ z), (∃ x, Nonempty ((localTransport hL o).obj x ⟶ z)) ∧
      ((localFibre hL σ).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL σ).p.map m).hom.toRingHom) := by
  obtain ⟨_, _, e, hc₀⟩ := hc
  obtain ⟨b', m, ⟨w, hw⟩, hm, hp⟩ := holdsSmoothLocally_hasRoots hH hρ b
    (PrimeSpectrum.comap (eqToHom e).hom.toRingHom p)
  obtain ⟨hs, q, rfl⟩ := smooth_eqToHom_comp e.symm rfl hm hp
  obtain ⟨z, n, e', hn, hs', hq⟩ := exists_smooth_map y _ hs q
  have hfac : (chainBase k H X).map m.1 ≫ (Prod.mkHom (eqToHom b'.2 ≫ o ≫ eqToHom z.2.symm)
      (eqToHom e') : (chainBase k H X).obj b'.1 ⟶ (chainBase k H X).obj z.1.chain) =
      (chainBase k H X).map (c ≫ (RootedChainPoint.toChain k H X).map n.1) := by
    have h₁ := fiber_map_fst (chainBase k H X) m
    have h₂ := fiber_map_fst (RootedChainPoint.toBase k H X) n
    have h₃ : ((RootedChainPoint.toBase k H X).map n.1).2 = _ := hn
    refine Eq.trans (Prod.ext ?_ ?_) (CategoryTheory.Functor.map_comp (chainBase k H X) c _).symm
    · exact (congrArg (· ≫ _) h₁).trans ((SatakeTheory.eqToHom_conj_comp o _ _ _ _ _ _).symm.trans
        (congrArg₂ (Prod.fst · ≫ ·) hc₀ h₂).symm)
    · exact (eqToHom_cancel _ e e').symm.trans (congrArg₂ (Prod.snd · ≫ ·) hc₀ h₃).symm
  obtain ⟨f₀, ⟨hf₀, -⟩, -⟩ := chainBase_existsUnique_factor m.1 _ _ hfac
  obtain ⟨b', hb'⟩ := b'
  dsimp only at hw
  subst hw
  let x : (localFibre hL ρ).obj := ⟨w, hb'⟩
  have hR := exists_isHomLift_of_leftFibrations hL
  obtain ⟨f₁, ⟨⟨_, _, _, hf₁⟩, -⟩, -⟩ := IsMapOver.existsUnique_factor chainBase_existsUnique_factor
    (m := rootedTransportChain hR o x) (l := f₀) (isMapOver_transportHom hR o x)
      (IsMapOver.congr (Category.comp_id o).symm ⟨hb', z.2, e', hf₀⟩)
  obtain ⟨r, hr⟩ := hq
  have hs₀ (v : (localFibre hL σ).obj) : Subsingleton (RootSet v.1.chain.operation) :=
    (congrArg RootSet v.2.symm).rec hσ
  have hn₀ (v : (localFibre hL σ).obj) : Nonempty (RootSet v.1.chain.operation) :=
    (congrArg RootSet v.2.symm).rec hσ'
  obtain ⟨z', m', l, hl, hm', r', rfl⟩ := exists_smooth_rootMap hH (Q := localFibre hL σ)
    Functor.Fiber.fiberInclusion (Iso.refl _) hn₀ hs₀ z r
      (hA := hs₀ ((localTransport hL o).obj x)) f₁
  refine ⟨z', n ≫ m', ⟨x, ⟨⟨l, ?_⟩⟩⟩, ?_, r', ?_⟩
  · refine IsHomLift.of_fac' _ _ _ ((localTransport hL o).obj x).2 z'.2 ?_
    refine (congrArg (fun c => ((chainBase k H X).map c).1) hl).trans ((congrArg Prod.fst
      (CategoryTheory.Functor.map_comp (chainBase k H X) f₁ _)).trans ?_)
    exact (congrArg₂ (Prod.fst · ≫ ·) hf₁ (fiber_map_fst (RootedChainPoint.toBase k H X) m')).trans
      (Hecke.eqToHom_conj_comp _ _ _ _ _ _)
  · rw [(localFibre hL σ).p.map_comp]
    exact hs'.comp hm'
  · rw [(localFibre hL σ).p.map_comp]
    exact hr

include hH in
/-- **Chains at disjoint labels** are smooth locally images of chains with a step for each. -/
theorem holdsSmoothLocally_toOutputPart (hk : (colour ρ).isHecke = true)
    (h : ∀ {i a b}, FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i a →
      FactorisationOperad.Meets ρ.hom.index ρ.hom.label ρ.root i b → a = b) :
    HoldsSmoothLocally fun z : (localFibre hL (outputPart ρ)).obj =>
      ∃ x, Nonempty ((localTransport hL (toOutputPart ρ)).obj x ⟶ z) := fun y p => by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := subsingleton_rootSet_of_hom_eq_id ρ.tgt ρ.root
  have := nonempty_rootSet_of_hom_eq_id ρ.tgt ρ.root hk
  have hρ (a b) (hab : Precedes ρ a b) : False := by
    obtain ⟨j, hj⟩ := hab
    obtain ⟨ha, hb⟩ := ρ.hom.meets_of_before _ j a b hj
    obtain rfl := h ha hb
    exact ρ.hom.acyclic a (.single ⟨ρ.root, j, hj⟩)
  have hl {τ : FactorisationOperation.{u + 1}} (e : outputPart ρ = τ) :
      Function.Injective (labelMap (toOutputPart ρ ≫ eqToHom e)) ∧ ∀ {i j}, (colour τ).cluster i j →
        (colour ρ).cluster (labelMap (toOutputPart ρ ≫ eqToHom e) i)
          (labelMap (toOutputPart ρ ≫ eqToHom e) j) := by
    subst e
    rw [eqToHom_refl, Category.comp_id]
    exact ⟨fun _ _ => id, id⟩
  obtain ⟨P, eP, eA, c, hc, hm⟩ := ((joinsApart_toOutputPart h).of_eq rfl y.2.symm
    (Category.id_comp (toOutputPart ρ ≫ eqToHom y.2.symm)).symm).exists_chain (Y := y.1.chain)
      (fun i j hij => congrArg _ ((hl y.2.symm).1 hij))
      fun i j hij => y.1.chain.disjoint i j fun h' => hij ((hl y.2.symm).2 h')
  exact exists_smooth_transport hH hL hρ y ⟨P, eP⟩ (c := c) ⟨eP, y.2, eA, Prod.ext hc hm⟩ p

end SatakeTheory

end
