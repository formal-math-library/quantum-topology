import Canon.Lemmas.Soergel.Yified.Obstruction
import Canon.Lemmas.Soergel.Yified.Operator
import Canon.Lemmas.Soergel.YifiedOperators

/-!
# The homology of curved differentials on Hochschild cohomology

The strict differential `d + ∑ i, y (lab i) ξ i` of a twisted action is a differential `d + O(y)`
of the standard curvature, and a homotopy equivalence of complexes induces an isomorphism of the
homologies of two such differentials which commutes with all the natural operators.

## Main definitions

* `Soergel.TwistedAction.strictLift`: the strict differential, with its map on cohomology.
* `Soergel.BimoduleComplex.yHomologyPiece`: the tridegrees of the homology.

## Main results

* `Soergel.BimoduleComplex.exists_yHomologyEquiv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type}

namespace TwistedAction

open BimoduleComplex

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The strict differential `d + ∑ i, y (lab i) ξ i`, with the map it induces on cohomology. -/
def strictLift (T : TwistedAction M σ) (S : Finset (Fin n)) (lab : Fin n → ι) :
    YPair S ι M M :=
  (extensionDifferential lab M.d T.ξ,
    extensionDifferential lab (M.hochschildDifferential S) (T.hochschildXi S))

theorem strictLift_eq_sum (T : TwistedAction M σ) (S : Finset (Fin n)) (lab : Fin n → ι) :
    T.strictLift S lab = yPair S 0 ⟨M.d, (IsBimodHom.d M).mem_biHom⟩ +
      ∑ i, yPair S (Finsupp.single (lab i) 1)
        ⟨T.ξ i, mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i)⟩ := by
  refine Prod.ext ?_ ?_
  · simp [strictLift, extensionDifferential, yPair_apply, Prod.fst_sum, yTerm_zero_eq_scalarEnd,
      yTerm_single_eq]
  · simp [strictLift, extensionDifferential, yPair_apply, Prod.snd_sum, yTerm_zero_eq_scalarEnd,
      yTerm_single_eq, ← hochschildHom_eq_hochschildEnd, hochschildDifferential, hochschildXi]

theorem isYLift_strictLift [DecidableEq ι] (T : TwistedAction M σ) (S : Finset (Fin n))
    (lab : Fin n → ι) : IsYLift S lab σ (T.strictLift S lab) where
  mem := by
    rw [strictLift_eq_sum]
    refine add_mem (yPair_mem_yMaps ((IsBimodHom.d M).congr_deg (by simp) (by simp)) le_rfl)
      (sum_mem fun i _ => yPair_mem_yMaps
        ⟨fun j m => LinearMap.congr_fun (T.isTwistedAction.x_ξ j i).eq.symm m,
          fun j m => LinearMap.congr_fun (T.isTwistedAction.y_ξ j i).eq.symm m,
          fun a b m hm => ?_⟩ (Nat.zero_le _))
    have h := T.hasBidegree_ξ i a b m hm
    simpa using h
  coeff_zero := by
    rw [strictLift_eq_sum]
    simp [Prod.fst_sum, map_sum, yPair_apply, yCoeff_yTerm]
  curvature := extensionDifferential_mul_self T.isTwistedAction lab

end TwistedAction

namespace BimoduleComplex

variable {M N : BimoduleComplex k n} {S : Finset (Fin n)} {lab : Fin n → ι}
  {σ : Equiv.Perm (Fin n)}

/-- The classes of the cycles of one tridegree. -/
def yHomologyPiece (D : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal S)) (a j b : ℤ) :
    Submodule k (OperatorHomology D) :=
  ((extensionPiece (fun a b => M.hochschildPiece S a j b) a b).submoduleOf (LinearMap.ker D)).map
    ((LinearMap.range D).submoduleOf (LinearMap.ker D)).mkQ

theorem yHomologyPiece_map_le {D : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal S)}
    {E : Module.End k (MvPolynomial ι k ⊗[k] N.HochschildTotal S)} {F : YPair S ι M N}
    (hF : F ∈ yMaps S ι M N 0 0 0) (h : E ∘ₗ F.2 = F.2 ∘ₗ D) (a j b : ℤ) :
    (yHomologyPiece D a j b).map (OperatorHomology.map F.2 h) ≤ yHomologyPiece E a j b := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨⟨F.2 v.1, ?_⟩, ?_, rfl⟩
  · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.comp_apply,
      LinearMap.mem_ker.mp v.2, map_zero]
  · change F.2 v.1 ∈ extensionPiece (fun a b => N.hochschildPiece S a j b) a b
    simpa using yMaps_snd_mem_extensionPiece hF hv

variable [Fintype ι] [DecidableEq ι]

/-- A homotopy equivalence of complexes induces an isomorphism of the homologies of two curved
differentials of equal curvature; it preserves the tridegrees and commutes with the variables `y`
and with all natural operators on Hochschild cohomology. -/
theorem exists_yHomologyEquiv (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hMN : NegHomTrivial M N) (hNM : NegHomTrivial N M) (hMM : NegHomTrivial M M)
    (hNN : NegHomTrivial N N) (he : HtpyEquiv M N) {D : YPair S ι M M} {E : YPair S ι N N}
    (hD : IsYLift S lab σ D) (hE : IsYLift S lab σ E) :
    ∃ e : OperatorHomology D.2 ≃ₗ[k] OperatorHomology E.2,
      (∀ a j b : ℤ, (yHomologyPiece D.2 a j b).map e.toLinearMap =
        yHomologyPiece E.2 a j b) ∧
      (∀ c (hc : Commute D.2 (coeffMulX (M.HochschildTotal S) c))
        (hc' : Commute E.2 (coeffMulX (N.HochschildTotal S) c)),
        e.toLinearMap ∘ₗ OperatorHomology.act _ hc =
          OperatorHomology.act _ hc' ∘ₗ e.toLinearMap) ∧
      ∀ (φ : Module.End k (M.HochschildTotal S)) (ψ : Module.End k (N.HochschildTotal S)),
        (∀ f : biHom M N, hochschildHom S M N f ∘ₗ φ = ψ ∘ₗ hochschildHom S M N f) →
        ∀ (hφ : Commute D.2 (scalarEnd ι φ)) (hψ : Commute E.2 (scalarEnd ι ψ)),
          e.toLinearMap ∘ₗ OperatorHomology.act _ hφ =
            OperatorHomology.act _ hψ ∘ₗ e.toLinearMap := by
  obtain ⟨d⟩ := he
  obtain ⟨F, hF, G, hG, H, hH, H', hH', -, hFD, hGE, hGF, hFG⟩ :=
    exists_yHtpyEquiv hM hN hMN hNM hMM hNN d hD hE
  have h : E.2 ∘ₗ F.2 = F.2 ∘ₗ D.2 := congrArg Prod.snd hFD
  have h' : D.2 ∘ₗ G.2 = G.2 ∘ₗ E.2 := congrArg Prod.snd hGE
  have hGF' : G.2 ∘ₗ F.2 - LinearMap.id = D.2 ∘ₗ H.2 + H.2 ∘ₗ D.2 := congrArg Prod.snd hGF
  have hFG' : F.2 ∘ₗ G.2 - LinearMap.id = E.2 ∘ₗ H'.2 + H'.2 ∘ₗ E.2 := congrArg Prod.snd hFG
  let e := OperatorHomology.mapEquiv F.2 G.2 h h' H.2 H.2 hGF' H'.2 H'.2 hFG'
  refine ⟨e, fun a j b => le_antisymm (yHomologyPiece_map_le hF h a j b) fun z hz => ?_,
    fun c hc hc' => (OperatorHomology.map_comp_act F.2 h hc hc'
      (yMaps_commute_coeffMulX hF c).2.symm).symm,
    fun φ ψ hn hφ hψ => (OperatorHomology.map_comp_act F.2 h hφ hψ
      (yMaps_snd_natural hF φ ψ hn).symm).symm⟩
  exact ⟨OperatorHomology.map G.2 h' z,
    yHomologyPiece_map_le hG h' a j b ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩

end BimoduleComplex

end Soergel
