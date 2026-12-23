/-
Dual classes of an H₁-bordism in a tower of coverings with commutative groups.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature
import Canon.Lemmas.Supplements.CassonGordon.InteriorLift
import Canon.Lemmas.Knot.Solvable.LagrangianTower

/-!
# Dual classes in a tower

Let the interior of an `H₁`-bordism `W` lie openly in an oriented space `W₁`, let `W` have dual
classes of the levels `a ≥ 2` and `b ≥ 1`, and let `X → E → W₁` be coverings with commutative
groups.  The classes of level `b` lift to `E` and those of level `a` to `X`.  The lifts to `X` have
dual cocycles with compact support that vanish on all of them, and the transfers of these cocycles
to `E` take the values of an identity matrix on the translates of the lifts to `E`, up to signs.

## Main results

* `Supplements.exists_towerClasses`: the cycles and the cocycles.
-/

open AlgebraicTopology CassonGordon CategoryTheory Set SingularHomology TopManifold Topology
open FarTopology.CG MixedLemmas MixedLemmas.HalfSolvable
open Finsupp (linearCombination)

noncomputable section

namespace Supplements

/-- A covering map is a covering of its image. -/
theorem isQuotientCoveringMap_rangeFactorization {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : C(E, X)} (hp : IsQuotientCoveringMap p G) :
    IsQuotientCoveringMap (rangeFactorization p) G where
  toIsQuotientMap := (hp.isCoveringMap.isLocalHomeomorph.isOpenMap.subtype_mk
    mem_range_self).isQuotientMap (p.continuous.subtype_mk _) rangeFactorization_surjective
  continuous_const_smul := hp.continuous_const_smul
  apply_eq_iff_mem_orbit := Subtype.ext_iff.trans hp.apply_eq_iff_mem_orbit
  disjoint := hp.disjoint

/-- **Dual classes in a tower.** -/
theorem exists_towerClasses {M W W₁ E X D C : Type} [TopologicalSpace M] [TopologicalSpace W]
    [TopologicalSpace W₁] [TopologicalSpace E] [TopologicalSpace X] [CommGroup D] [DecidableEq D]
    [MulAction D E] [CommGroup C] [MulAction C X] [ConnectedSpace M] [CompactSpace M] {i : C(M, W)}
    (hi : IsH1Bordism i) {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (h : HasDualClasses a b W)
    [T2Space W₁] {O : singularChain W₁ 4 → W₁ → Prop} (hO : IsOrientation O)
    {f : C(↥(manifoldInterior 4 W), W₁)} (hf : IsOpenEmbedding f) {q : C(E, W₁)}
    (hq : IsQuotientCoveringMap q D) {π : C(X, E)} (hπ : IsQuotientCoveringMap π C) :
    letI := hq.toContinuousConstSMul
    letI := hπ.toContinuousConstSMul
    ∃ (k : ℕ) (K : Fin k × D → Set X) (ψ : Fin k × D → singularCochain X ℤ 2)
      (a : Fin k × D → singularChain X 2) (d : Fin k → singularChain E 2)
      (Ψ : Fin k × D → singularCochain E ℤ 2),
      Module.finrank ℤ (integralH2 W) = 2 * k ∧
      (∀ s, IsDualPair (K s) (ψ s) (a s)) ∧
      (∀ (g : C(X, X)), (q.comp π).comp g = q.comp π →
        ∀ s t, linearCombination ℤ (ψ s) (singularChainPush 2 g (a t)) = 0) ∧
      (∀ j, singularChainBoundary E 2 (d j) = 0) ∧
      (∀ s w, singularChainBoundary X 2 w = 0 →
        linearCombination ℤ (Ψ s) (singularChainPush 2 π w) =
          ∑ᶠ c : C, linearCombination ℤ (ψ s) (translate c 2 w)) ∧
      ∀ s, ∃ u : ℤˣ, ∀ j (δ : D),
        linearCombination ℤ (Ψ s) (translate δ 2 (d j)) = if (j, δ) = s then (u : ℤ) else 0 := by
  classical
  have := hq.toContinuousConstSMul
  have := hπ.toContinuousConstSMul
  have hW := hi.1.1
  have := hi.1.2.1
  have := hi.2.1
  have : T2Space E := hq.isCoveringMap.t2Space
  have : T2Space X := hπ.isCoveringMap.t2Space
  obtain ⟨oW⟩ := hi.1.2.2.1
  have := FarTopology.Rho.pathConnectedSpace_manifoldInterior hi
  obtain ⟨w⟩ := (inferInstance : Nonempty ↥(manifoldInterior 4 W))
  -- the classes in the coverings of the derived subgroups
  obtain ⟨E₂, E₁, _, _, r, p, e, o₂, o₁, he, _, _, hpr, hps, hp, hN₂, hN₁, -, -⟩ :=
    exists_tower hW oW one_le_two w.1
  obtain ⟨k, l, d, hll, hld, -, -, hk⟩ := h.exists_piece (V := W) hW hW (f := .id W)
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ ha))
    (fun v => (map_derivedSeries_le_derivedSeries _ _).trans (derivedSeries_antitone _ hb))
    hpr hps hp
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hpr.isCoveringMap hN₂ g)
    (fun T _ _ _ g s e' => exists_lift_of_range_eq_derivedSeries hp.isCoveringMap hN₁ g) o₂ o₁
  have hpl := hp.isCoveringMap.isLocalHomeomorph
  have hprl := hpr.isCoveringMap.isLocalHomeomorph
  have hrl : IsLocalHomeomorph r := .of_comp (g := p) hprl hpl r.continuous
  have hE₂ : IsTopologicalManifold (2 + 2) E₂ :=
    isTopologicalManifold_of_isCoveringMap hW hpr.isCoveringMap
  have hE₁ : IsTopologicalManifold (2 + 2) E₁ :=
    isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := pathConnectedSpace_manifoldInterior hE₂
  have := pathConnectedSpace_manifoldInterior hE₁
  choose a' ha' hal using fun s => exists_interior_chainClass_eq hE₂ (l s)
  choose c hc hcd using fun s => exists_interior_chainClass_eq hE₁ (d s)
  let ε : ↥(manifoldInterior 4 E₂) := ⟨e, (manifoldInterior_eq_preimage (n := 4) hprl).ge
    (show p (r e) ∈ manifoldInterior 4 W from he ▸ w.2)⟩
  let rI : C(↥(manifoldInterior 4 E₂), ↥(manifoldInterior 4 E₁)) := onInterior hrl
  -- the lift of the covering of the commutator subgroup
  obtain ⟨t, ht⟩ := hq.surjective (f (onInterior hpl (rI ε)))
  obtain ⟨J₁, hJ₁t, hJ₁, -⟩ := exists_interior_lift hi hp.isCoveringMap (e := rI ε) hN₁ f hq ht
  have hJδ : ∀ δ : D, q.comp (((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)).comp J₁) =
      f.comp (onInterior hpl) := fun δ => by
    rw [← hJ₁]
    exact ContinuousMap.ext fun x => hq.map_smul δ
  -- the lifts of the second derived covering
  have hJ₂ : ∀ δ : D, ∃ J₂ : C(↥(manifoldInterior 4 E₂), X),
      π.comp J₂ = (((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)).comp J₁).comp rI := fun δ => by
    obtain ⟨J, hJe, hJ, hN⟩ := exists_interior_lift hi hpr.isCoveringMap (e := ε) hN₂ f hq
      (t := δ • J₁ (rI ε)) ((DFunLike.congr_fun (hJδ δ) (rI ε)))
    have := hE₂.locallyPathConnectedSpace
    have := hE₂.isOpen_manifoldInterior.locallyPathConnectedSpace
    obtain ⟨x, hx⟩ := hπ.surjective (J ε)
    obtain ⟨J₂, -, hJ₂, -⟩ := exists_lift_of_range_le_derivedSeries hπ J (n := 0) hx hN
    refine ⟨J₂, hJ₂.trans (eq_of_comp_eq hq.isCoveringMap.isLocalHomeomorph (hJ.trans ?_) hJe)⟩
    rw [← ContinuousMap.comp_assoc, hJδ]
    rfl
  choose J₂ hJ₂ using hJ₂
  have hqJ₂ : ∀ δ, (q.comp π).comp (J₂ δ) = f.comp (onInterior hprl) := fun δ => by
    rw [ContinuousMap.comp_assoc, hJ₂, ← ContinuousMap.comp_assoc, hJδ]
    rfl
  have hqπ : IsLocalHomeomorph (q.comp π) :=
    hq.isCoveringMap.isLocalHomeomorph.comp hπ.isCoveringMap.isLocalHomeomorph
  choose ψ K hK hψ hψv using fun s : Fin k × D =>
    exists_liftCocycle hW hpr o₂ hf hqπ (hqJ₂ s.2) (ha' s.1)
  -- the transfers to the first covering
  have hπr := isQuotientCoveringMap_rangeFactorization hπ
  have hπo : IsOpen (range π) := hπ.isCoveringMap.isLocalHomeomorph.isOpenMap.isOpen_range
  choose Ψ hΨ using fun s => exists_isTransfer hπr hπo (hψ s).isCompact (hψ s).isVanishingOn
    (hψ s).singularCoboundary_eq_zero
  have ha'r : ∀ j, singularChainBoundary _ 2 (singularChainPush 2 rI (a' j)) = 0 := fun j => by
    rw [singularChainBoundary_singularChainPush, ha', map_zero]
  choose Θ L hL hΘ hΘv using fun s : Fin k × D =>
    exists_liftCocycle hW hp o₁ hf hq.isCoveringMap.isLocalHomeomorph (hJδ s.2) (ha'r s.1)
  refine ⟨k, K, ψ, fun s => singularChainPush 2 (J₂ s.2) (a' s.1),
    fun j => singularChainPush 2 J₁ (c j), Ψ, Module.finrank_eq_of_rank_eq (by exact_mod_cast hk),
    hψ, fun g hg s t => ?_, fun j => ?_, fun s w hw => ?_, fun s => ?_⟩
  · rw [← singularChainPush_comp, hψv s (g.comp (J₂ t.2)) ?_ _ (ha' t.1) 0 fun τ => ?_, ite_self]
    · rw [← ContinuousMap.comp_assoc, hg, hqJ₂]
    · rw [ite_self, interiorClass, hal, interiorClass, hal]
      exact hll s.1 t.1 τ
  · rw [singularChainBoundary_singularChainPush, hc, map_zero]
  · exact ((hΨ s).linearCombination_push hπr hπo (hψ s).isCompact (hψ s).isVanishingOn
      (hψ s).singularCoboundary_eq_zero hw).2
  · have hdual := (hψ s).transfer hπr hπo (hΨ s)
    rw [← singularChainPush_comp, hJ₂, singularChainPush_comp] at hdual
    obtain ⟨u, hu⟩ := exists_linearCombination_eq_of_isDualPair hdual (hΘ s)
      (hO.pullback hq.isCoveringMap.isLocalHomeomorph)
    refine ⟨u, fun j δ => ?_⟩
    rw [FarTopology.CG.translate, ← singularChainPush_comp, hu _ (by
      rw [singularChainBoundary_singularChainPush, hc, map_zero]),
      hΘv s _ (hJδ δ) _ (hc j) (if s.1 = j then 1 else 0) fun τ => ?_]
    · have hδ : ((Homeomorph.smul δ : E ≃ₜ E) : C(E, E)).comp J₁ =
          ((Homeomorph.smul s.2 : E ≃ₜ E) : C(E, E)).comp J₁ ↔ δ = s.2 :=
        ⟨fun h => have := hq.isCancelSMul
          IsCancelSMul.right_cancel _ _ _ (DFunLike.congr_fun h (rI ε)), fun h => by rw [h]⟩
      simp only [hδ, Prod.ext_iff, ite_and, eq_comm (a := j), mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    · have hr : integralH2Map r (l s.1) = interiorClass (singularChainPush 2 rI (a' s.1)) := by
        rw [← hal, integralH2Map, map_chainClass _ (by
          rw [singularChainBoundary_singularChainPush, ha', map_zero]), interiorClass,
          ← singularChainPush_comp, ← singularChainPush_comp]
        rfl
      rw [← hr, interiorClass, hcd, ← ite_and, if_congr and_comm rfl rfl]
      exact hld s.1 j τ

end Supplements
