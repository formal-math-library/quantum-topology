/-
Linking with a basis of the first homology of a Seifert surface identifies the first homology of
the complement of the surface with the dual lattice.
-/
import Canon.Lemmas.Alexander.Blanchfield.OrientedPresentation
import Canon.Lemmas.Knot.Blanchfield.SurfaceData
import Canon.Lemmas.Knot.SeifertLinkingPairing
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Alexander duality for an oriented Seifert surface

Let `F` be an oriented Seifert surface of a knot `L` of `ℝ³` with a basis `a j` of its first
homology and `U` the part of the complement of the knot off `F`.  The linking numbers with the
`a j` give an isomorphism `H₁(U; ℤ) ≅ ℤʳ`, and every class is that of a smooth closed curve.

## Main results

* `StandardForms.Blanchfield.exists_linkingEquiv_cutOpen`: the isomorphism.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup Set Filter Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace StandardForms.Blanchfield

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Alexander duality.**  The part `U` of the complement of the knot off an oriented Seifert
surface is path connected; there is an isomorphism of `H₁(U; ℤ)` with `ℤʳ` that takes the class
of every smooth closed curve to its linking numbers with the basis of the surface, in either
order; and every class is that of a smooth closed curve. -/
theorem exists_linkingEquiv_cutOpen (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F)
    {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : _root_.Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S) :
    IsPathConnected (cutOpen F L.carrier) ∧
    ∃ lk : ↥((singularChainComplexB ℤ ↥(cutOpen F L.carrier)).homology 1) ≃+ (Fin r → ℤ),
      (∀ e : C(Circle, ↥(cutOpen F L.carrier)),
        ContDiff ℝ ∞ (fun t : ℝ =>
          ((e (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) →
        ∀ j,
          lk (cycleClass ℤ (singularChainComplexB ℤ ↥(cutOpen F L.carrier)) 1
            ((singularChainLinearEquivFinsupp ℤ ↥(cutOpen F L.carrier) 1).symm (loopChain e))) j =
            curveLinkingNumber
              (fun t => ((e (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))
              (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
          curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (fun t => ((e (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) =
            curveLinkingNumber
              (fun t => ((e (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)))
              (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ ξ, ∃ e : C(Circle, ↥(cutOpen F L.carrier)),
        ContDiff ℝ ∞ (fun t : ℝ =>
          ((e (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) ∧
        cycleClass ℤ (singularChainComplexB ℤ ↥(cutOpen F L.carrier)) 1
          ((singularChainLinearEquivFinsupp ℤ ↥(cutOpen F L.carrier) 1).symm (loopChain e)) = ξ := by
  have h' := h
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hK : IsClosed L.carrier := L.isClosed_carrier
  have hKne : L.carrier.Nonempty := ⟨L 0 0, mem_iUnion.2 ⟨0, mem_range_self _⟩⟩
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hB : IsPathConnected (F \ L.carrier) :=
    isPathConnected_diff_of_isSurfaceWithEdgeAt
      (isConnected_iff_connectedSpace.2 hType.connectedSpace) hint hedge
  have hU : IsPathConnected (cutOpen F L.carrier) :=
    isPathConnected_cutOpen hFc hint hedge hKne hB.isConnected.isPreconnected
  refine ⟨hU, ?_⟩
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  have hdet : (S - S.transpose).det = 1 :=
    (det_seifertMatrix_sub_transpose hK hFc hint hedge hν hunit ho' hType hplanar
      a hsm b hb S hS).2
  choose γ hγrep hγb using hb
  obtain ⟨u, hu⟩ := hU.nonempty
  have hUpc : PathConnectedSpace ↥(cutOpen F L.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 hU
  have := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, hℓp, hℓm, hℓlk, hpush, -⟩ :=
    h'.exists_pushOff_homs hU x₀ ⟨u, hu⟩ a hsm γ hγrep S hS
  obtain ⟨qm, η, m, hm, hqm, hη, hmC, hcore, hret, hlink⟩ := h'.exists_crossing_meridian 0
  let m' : C(Circle, ↥(L.carrier)ᶜ) := ⟨fun z => ⟨m z, hmC z⟩, m.continuous.subtype_mk _⟩
  obtain ⟨φ, hφ, hφU, κ, hφm, hκ, hrel, huniv⟩ :=
    exists_module_of_pushOff_homs_of_crossing.{0} hK hFc hint hedge hν hunit ho' hType
      hB hU x₀ ⟨u, hu⟩ hε₀ Ip Im hpush hqm hη m' hcore hret
  have := isCyclic_abelianization_complement_knot L (⟨u, hu⟩ : ↥(cutOpen F L.carrier))
  have hker := MonoidHom.ker_eq_commutator_of_isCyclic_abelianization φ hφ
  have hp : ∀ i j, ℓ (Ip (b j)) i = S i j := fun i j => by rw [hγb j]; exact hℓp i j
  have hm' : ∀ i j, ℓ (Im (b j)) i = S j i := fun i j => by rw [hγb j]; exact hℓm i j
  have hℓbij := Alexander.bijective_of_det_sub_transpose_eq_one b Ip Im ℓ S hp hm' hdet
    (Alexander.surjective_sub_of_forall_linearMap_eq_zero κ Ip Im huniv fun M _ _ hM G =>
      Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator φ hφ hker hM G)
  -- through the Hurewicz isomorphism
  let hz := Hurewicz.hurewiczAddEquiv (X := ↥(cutOpen F L.carrier)) (coeffEquiv.{0} ℤ) ⟨u, hu⟩
  let lk : ↥((singularChainComplexB ℤ ↥(cutOpen F L.carrier)).homology 1) ≃+ (Fin r → ℤ) :=
    hz.symm.trans (AddEquiv.ofBijective ℓ hℓbij)
  have hclass : ∀ (e : C(Circle, ↥(cutOpen F L.carrier)))
      (w : FundamentalGroup ↥(cutOpen F L.carrier) ⟨u, hu⟩), RepresentsLoop w e →
      lk (cycleClass ℤ (singularChainComplexB ℤ ↥(cutOpen F L.carrier)) 1
        ((singularChainLinearEquivFinsupp ℤ ↥(cutOpen F L.carrier) 1).symm (loopChain e))) =
        ℓ (Additive.ofMul (Abelianization.of w)) := fun e w hw => by
    rw [cycleClass_loopChain hw, ← Hurewicz.hurewiczAddEquiv_apply]
    exact congrArg ℓ (hz.symm_apply_apply _)
  refine ⟨lk, fun e he j => ?_, fun ξ => ?_⟩
  · obtain ⟨w, hw⟩ := FundamentalGroup.exists_representsLoop
      (⟨u, hu⟩ : ↥(cutOpen F L.carrier)) e
    have hper : Function.Periodic (fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (2 * Real.pi) := fun t => by simp only [Circle.periodic_exp t]
    refine ⟨?_, ?_⟩
    · rw [hclass e w hw, curveLinkingNumber_eq_toAdd_linkingHom (a j) e he w hw
        ((hsm j).of_le (by simp)) hper fun t => (a j _).2]
      exact hℓlk j _ _ _ w
    · rw [curveLinkingNumber, curveLinkingNumber,
        linkingIntegral_symm (he.of_le (by simp)) ((hsm j).of_le (by simp)) fun s t hst =>
          (e (Circle.exp s)).2 (show _ ∈ F from hst ▸ (a j (Circle.exp t)).2)]
  · obtain ⟨p, hp'⟩ := Hurewicz.loopClass_surjective (X := ↥(cutOpen F L.carrier))
      (coeffEquiv.{0} ℤ) ⟨u, hu⟩ ξ
    obtain ⟨e, he, hesm⟩ := exists_smooth_representsLoop hFc hCF p.toMul
    exact ⟨e, hesm, (cycleClass_loopChain he).trans hp'⟩

end StandardForms.Blanchfield
