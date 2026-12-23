import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyOrders
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Manifold.Torsion.Turaev
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter

/-!
# Turaev torsion under a change of base point

A path between two points conjugates the abelianised fundamental groups. A maximal abelian
covering at the first point is one at the second for the action through this isomorphism, and
the torsions for characters that agree through it are the same.

## Main results

* `Canon.IsTuraevTorsion.changeBasePoint`: torsion transported along a path.
* `Canon.IsTuraevTorsion.phaseCharacter_changeBasePoint`: for a character factoring through the
  Hurewicz map the torsion does not depend on the base point.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

variable {X : Type} [TopologicalSpace X] {x y : X}

/-- Conjugation by a path, on abelianised fundamental groups. -/
def abelianizedConjEquiv (γ : Path x y) :
    Abelianization (FundamentalGroup X x) ≃* Abelianization (FundamentalGroup X y) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr

/-- The inverse of conjugation by a path, on the class of a loop at its end. -/
theorem abelianizedConjEquiv_symm_of (γ : Path x y) (δ : FundamentalGroup X y) :
    (abelianizedConjEquiv γ).symm (Abelianization.of δ) = Abelianization.of
      (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk γ).trans
        ((FundamentalGroup.toPath δ).trans (Path.Homotopic.Quotient.mk γ).symm))) := by
  refine ((abelianizedConjEquiv γ).symm_apply_eq).2 ?_
  rw [abelianizedConjEquiv, abelianizationCongr_of]
  congr 1
  change _ = ((Path.Homotopic.Quotient.mk γ).symm).trans
    (((Path.Homotopic.Quotient.mk γ).trans
      ((FundamentalGroup.toPath δ).trans (Path.Homotopic.Quotient.mk γ).symm)).trans
        (Path.Homotopic.Quotient.mk γ))
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Conjugation by a path does not change the Hurewicz image. -/
theorem hurewiczHom_abelianizedConjEquiv (γ : Path x y)
    (g : Abelianization (FundamentalGroup X x)) :
    hurewiczHom y (Additive.ofMul (abelianizedConjEquiv γ g)) =
      hurewiczHom x (Additive.ofMul g) := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective g
  refine EulerChain.homologyClassHom_injective ?_
  rw [EulerSpider.homologyClassHom_hurewiczHom, EulerSpider.homologyClassHom_hurewiczHom]
  refine (Hurewicz.toOpcycles_abelianizedClass y
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ δ)).trans
    (Eq.trans ?_ (Hurewicz.toOpcycles_abelianizedClass x δ).symm)
  change Hurewicz.quotientClass (((Path.Homotopic.Quotient.mk γ).symm).trans
    ((FundamentalGroup.toPath δ).trans (Path.Homotopic.Quotient.mk γ))) =
      Hurewicz.quotientClass (FundamentalGroup.toPath δ)
  rw [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm]
  abel

namespace MaximalAbelianCover

/-- A maximal abelian covering at the start of a path is one at its end, with the action through
conjugation by the path. -/
@[reducible]
def changeBasePoint (P : MaximalAbelianCover X x) (γ : Path x y) : MaximalAbelianCover X y where
  Total := P.Total
  topology := P.topology
  action := MulAction.compHom P.Total (abelianizedConjEquiv γ).symm.toMonoidHom
  proj := P.proj
  isQuotientCoveringMap :=
    letI := MulAction.compHom P.Total (abelianizedConjEquiv γ).symm.toMonoidHom
    { toIsQuotientMap := P.isQuotientCoveringMap.toIsQuotientMap
      continuous_const_smul := fun _ =>
        P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul _
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.trans
        ⟨fun ⟨g, hg⟩ => ⟨abelianizedConjEquiv γ g, by
            simpa only [MulAction.compHom_smul_def, MonoidHom.coe_coe, MulEquiv.toMonoidHom_eq_coe,
              MulEquiv.symm_apply_apply] using hg⟩,
          fun ⟨g, hg⟩ => ⟨_, hg⟩⟩
      disjoint := fun e => by
        obtain ⟨U, hU, h⟩ := P.isQuotientCoveringMap.disjoint e
        exact ⟨U, hU, fun g hg => (abelianizedConjEquiv γ).symm.injective
          ((h _ hg).trans (map_one _).symm)⟩ }
  pathConnected := P.pathConnected
  monodromy_eq δ e := by
    obtain ⟨e₀, he⟩ :=
      (P.isQuotientCoveringMap.isCoveringMap.monodromy_bijective
        (Path.Homotopic.Quotient.mk γ)).2 e
    subst he
    change (P.isQuotientCoveringMap.isCoveringMap.monodromy (FundamentalGroup.toPath δ) _ :
      P.Total) = (abelianizedConjEquiv γ).symm (Abelianization.of δ) • _
    rw [abelianizedConjEquiv_symm_of]
    set d : FundamentalGroup X x := FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk γ).trans
        ((FundamentalGroup.toPath δ).trans (Path.Homotopic.Quotient.mk γ).symm)) with hd
    have h : (Path.Homotopic.Quotient.mk γ).trans (FundamentalGroup.toPath δ) =
        (FundamentalGroup.toPath d).trans (Path.Homotopic.Quotient.mk γ) := by
      simp [hd, Path.Homotopic.Quotient.trans_assoc]
    have hd' : P.isQuotientCoveringMap.isCoveringMap.monodromy (FundamentalGroup.toPath d) e₀ =
        P.isQuotientCoveringMap.toPermFiber x (Abelianization.of d) e₀ :=
      Subtype.ext (P.monodromy_eq d e₀)
    rw [← IsCoveringMap.monodromy_trans_apply, h, IsCoveringMap.monodromy_trans_apply, hd',
      IsQuotientCoveringMap.monodromy_toPermFiber]
    rfl

variable [CWComplex (Set.univ : Set X)] (P : MaximalAbelianCover X x) (γ : Path x y)

/-- A lift of a cell, for the covering at the other base point. -/
def changeBasePointLift {n : ℕ} {a : Cell X n} (L : CellLift P n a) :
    CellLift (P.changeBasePoint γ) n a :=
  ⟨L.map, L.proj_map⟩

/-- The combination of translates of a lifted cell is the same at the other base point. -/
theorem cellChain_changeBasePoint {n : ℕ} {a : Cell X n} (L : CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    (P.changeBasePoint γ).cellChain (P.changeBasePointLift γ L)
        (MonoidAlgebra.mapDomainRingHom ℤ (abelianizedConjEquiv γ).toMonoidHom c) =
      P.cellChain L c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, cellChain_zero, cellChain_zero]
  | add c d hc hd => rw [map_add, cellChain_add, cellChain_add, hc, hd]
  | single g m =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      cellChain_single, cellChain_single]
    congr 2
    ext t
    exact congrArg (fun h : Abelianization (FundamentalGroup X x) => h • L.simplex t)
      ((abelianizedConjEquiv γ).symm_apply_apply g)

end MaximalAbelianCover

variable [T2Space X] [CWComplex (Set.univ : Set X)]

namespace CellularChainComplex

/-- The cellular chain complex at the other base point: the same lifted cells, with the
coefficients conjugated by the path. -/
@[reducible]
def changeBasePoint {P : MaximalAbelianCover X x} (K : CellularChainComplex P) (γ : Path x y) :
    CellularChainComplex (P.changeBasePoint γ) where
  complex := K.complex.baseChange
    (MonoidAlgebra.mapDomainRingHom ℤ (abelianizedConjEquiv γ).toMonoidHom)
  order := K.order
  orientation := K.orientation
  lift i j := P.changeBasePointLift γ (K.lift i j)
  differential_spec i j := by
    obtain ⟨w, hw, h⟩ := K.differential_spec i j
    refine ⟨w, hw, ?_⟩
    have hk : ∀ k, (P.changeBasePoint γ).cellChain (P.changeBasePointLift γ (K.lift i k))
        (MonoidAlgebra.mapDomainRingHom ℤ (abelianizedConjEquiv γ).toMonoidHom
          (K.complex.differential i k j)) =
        P.cellChain (K.lift i k) (K.complex.differential i k j) := fun k =>
      P.cellChain_changeBasePoint γ (K.lift i k) _
    refine Eq.mpr (congrArg (· ∈ chainsSupportedIn ℤ i (P.skeletonPreimage i)) ?_) h
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl
      (Finset.sum_congr rfl fun k _ => congrArg ((K.orientation i k : ℤ) • ·) (hk k))) rfl

end CellularChainComplex

variable [RelCWComplex.Finite (Set.univ : Set X)] [ConnectedSpace X]

/-- A torsion at the start of a path is one at its end, for the character composed with
conjugation. -/
theorem IsTuraevTorsion.changeBasePoint {F : Type*} [Field F] (γ : Path x y)
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)) →+* F}
    (hφ : φ'.comp (MonoidAlgebra.mapDomainRingHom ℤ (abelianizedConjEquiv γ).toMonoidHom) = φ)
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F} (h : IsTuraevTorsion φ e ω t) :
    IsTuraevTorsion φ' e ω t := by
  subst hφ
  obtain ⟨P, x₀, s, K, hs, hc, ht⟩ := h
  let s' : EulerSpider X y :=
    ⟨fun a => (Path.Homotopic.Quotient.mk γ).symm.trans (s.arc a), s.sum_neg_one_pow⟩
  refine ⟨P.changeBasePoint γ,
    P.isQuotientCoveringMap.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) x₀, s',
    K.changeBasePoint γ, ?_, fun i j => ?_, ?_⟩
  · rw [← hs]
    refine EulerStructure.eq_of_quotient_eq_zero (EulerChain.homologyClassHom_injective ?_)
    have := Fintype.ofFinite (Σ n, Cell X n)
    rw [EulerSpider.eulerStructure, EulerSpider.eulerStructure, EulerStructure.quotient_mk,
      EulerChain.homologyClassHom_quotient, map_zero, EulerSpider.chainClass_toEulerChain,
      EulerSpider.chainClass_toEulerChain]
    refine (congrArg₂ (· + ·) rfl (finsum_eq_zero_of_forall_eq_zero fun a => (congrArg _
      (EulerChain.pathClass_cellSegment_self (cellCenter_mem_openCell a))).trans
        (zsmul_zero _))).trans ((add_zero _).trans ?_)
    have h0 := s.sum_neg_one_pow
    simp only [finsum_eq_sum_of_fintype] at h0 ⊢
    simp only [s', Hurewicz.quotientClass_trans, zsmul_add, Finset.sum_add_distrib,
      add_sub_cancel_right]
    exact ((map_sum (zmultiplesHom _
      (Hurewicz.quotientClass (Path.Homotopic.Quotient.mk γ).symm)) _ _).symm.trans
        (congrArg _ h0)).trans (map_zero _)
  · refine (hc i j).trans (congrArg Subtype.val ?_)
    change _ = P.isQuotientCoveringMap.isCoveringMap.monodromy
      ((Path.Homotopic.Quotient.mk γ).symm.trans (s.arc _)) _
    rw [← IsCoveringMap.monodromy_trans_apply, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  · rcases ht with ⟨hna, ht⟩ | ⟨hac, hb, hpos, ht⟩
    · exact Or.inl ⟨by rwa [BasedChainComplex.baseChange_baseChange], ht⟩
    · have hac' : ((K.changeBasePoint γ).complex.baseChange φ').IsAcyclic := hac
      refine Or.inr ⟨hac', ?_⟩
      have main : ∀ (f : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℝ),
          (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom = f →
          ∃ hb' : (K.complex.baseChange f).HomologyBasis,
            (∃ (hN : ∑ i : Fin ((K.complex.baseChange f).length + 1),
                (K.complex.baseChange f).betti i = Module.finrank ℝ (TotalRealHomology X))
              (b : Module.Basis (Fin (Module.finrank ℝ (TotalRealHomology X))) ℝ
                (TotalRealHomology X)),
              b.orientation = ω ∧
              ∀ (i : Fin ((K.complex.baseChange f).length + 1))
                (j : Fin ((K.complex.baseChange f).betti i)),
                ∃ (z : (K.complex.baseChange f).cycles i)
                  (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
                    (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)),
                  (K.complex.baseChange f).homologyMk i z = hb' i j ∧
                  K.Represents i (z : (K.complex.baseChange f).Chains i) c ∧
                  b (finCongr hN (finSigmaFinEquiv ⟨i, j⟩)) =
                    DirectSum.of (fun n => (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
                      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X))) i c) ∧
            t = ((SignType.sign ((K.complex.baseChange f).signRefinedTorsion hb') : ℤ) : F) *
              hac.torsion := by
        rintro f rfl
        exact ⟨hb, hpos, ht⟩
      obtain ⟨hb', hpos', ht'⟩ := main
        ((MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X y)) 1).toRingHom.comp
          (MonoidAlgebra.mapDomainRingHom ℤ (abelianizedConjEquiv γ).toMonoidHom))
        (RingHom.ext fun a => by
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | single g m => simp)
      exact ⟨hb', hpos', ht'⟩

/-- The torsion at a character that factors through the Hurewicz map does not depend on the base
point. -/
theorem IsTuraevTorsion.phaseCharacter_changeBasePoint
    (c : singularHomology 1 X →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : ℂ}
    (h : IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e ω t) (y : X) :
    IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom y))) e ω t := by
  obtain ⟨P, -⟩ := id h
  have := P.pathConnected
  have : PathConnectedSpace X :=
    P.isQuotientCoveringMap.surjective.pathConnectedSpace P.isQuotientCoveringMap.continuous
  refine h.changeBasePoint (PathConnectedSpace.somePath x y) (RingHom.ext fun a => ?_)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g m =>
    rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    simp only [phaseCharacter, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.lift_single]
    exact congrArg (fun u => m • (Additive.toMul (phase (c u)) : ℂˣ).val)
      (hurewiczHom_abelianizedConjEquiv _ g)

end Canon

end
