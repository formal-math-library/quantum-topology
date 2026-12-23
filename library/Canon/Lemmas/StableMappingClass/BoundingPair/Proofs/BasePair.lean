/-
A bounding pair map of genus one read as the model bounding pair map.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.BoundingPair.PairBasis
import Canon.Lemmas.StableMappingClass.BoundingPair.PairCurves
import Canon.Lemmas.StableMappingClass.BoundingPair.PairMap
import Canon.Lemmas.StableMappingClass.BoundingPair.PairModel
import Canon.Lemmas.StableMappingClass.BoundingPair.Proofs.Torelli
import Canon.Lemmas.StableMappingClass.SeparatingCurve.TwistConjugation
import Canon.Lemmas.StableMappingClass.Torelli.Lantern
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue

/-!
# One bounding pair map in a marking

On a surface with one boundary circle of genus at least two there is a bounding pair whose map is
read, in any marking that makes the boundary the surface relator, as a conjugate in the stabiliser
of the model map `bpMap 0 1` or of its inverse.

## Main results

* `StableMappingClass.exists_boundingPair_markedAction_eq`: the bounding pair.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface (IsBoundingPair IsPositiveDehnTwist IsDehnTwist IsOfType Mod diffeoGroup
  surfaceRelator)
open FundamentalGroup

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- A group homomorphism which kills all but the two generators of the handle `k` and not the
word of the second curve. -/
private theorem exists_hom_pairWord_ne_one (k : ℕ) :
    ∃ Ψ : FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)) →* Equiv.Perm (Fin 3),
      Ψ (lastHandles k 2 (FreeGroup.of (Sum.inr 1))) = 1 ∧ Ψ (pairWord k) ≠ 1 := by
  let v : Equiv.Perm (Fin 3) → Fin (k + 2) → Equiv.Perm (Fin 3) := fun σ =>
    Fin.addCases (fun _ => 1) ![σ, 1]
  refine ⟨FreeGroup.lift (Sum.elim (v (Equiv.swap 0 1)) (v (Equiv.swap 1 2))), ?_, ?_⟩
  · simp [lastHandles, v]
  · simp only [pairWord, lastHandles, map_mul, map_inv, FreeGroup.map.of, Sum.map_inl,
      Sum.map_inr, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, v, Fin.addCases_right]
    decide

/-- A loop of a set which a map fixes pointwise is fixed by the map, read through a change of base
point along a path which it fixes. -/
private theorem mapOfEq_symm_equivOfPath {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x y : X}
    (hx : f x = x) (hy : f y = y) (P : Path x y) (hP : ∀ t, f (P t) = P t)
    (z : FundamentalGroup X y) :
    mapOfEq f hx ((fundamentalGroupMulEquivOfPath P).symm z) =
      (fundamentalGroupMulEquivOfPath P).symm (mapOfEq f hy z) := by
  rw [MulEquiv.eq_symm_apply, ← mapOfEq_mulEquivOfPath_self f hx hy P hP,
    MulEquiv.apply_symm_apply]

/-- **A bounding pair in a marking.**  On a surface of type `(k + 2, 1, 0)` marked so that the
boundary circle is the surface relator some bounding pair map acts as a conjugate in the
stabiliser of `bpMap 0 1` or of its inverse. -/
theorem exists_boundingPair_markedAction_eq {k : ℕ} (hS : IsOfType S (k + 2) 1 0) (c : C(Circle, S))
    (hci : Injective c) (hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))
    (hμ : μ (circleClass c) = surfaceRelator (k + 2)) :
    ∃ (a b : Set S) (Ta Tb : Mod o (∅ : Set S))
      (α : MulAut (FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))),
      IsBoundingPair a b ∧ Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ a Ta ∧ IsPositiveDehnTwist o ∅ b Tb ∧
        α ∈ Surface.Johnson.wordStabilizer (k + 2) ∧
        (markedAction (hcb 1) μ (Ta * Tb⁻¹) =
            α * ((Torelli.bpMap 0 1 (by omega) : Surface.Johnson.wordStabilizer (k + 2)) :
              MulAut (FreeGroup (Fin (k + 2) ⊕ Fin (k + 2)))) * α⁻¹ ∨
          markedAction (hcb 1) μ (Ta * Tb⁻¹) =
            α * ((Torelli.bpMap 0 1 (by omega) : Surface.Johnson.wordStabilizer (k + 2)) :
              MulAut (FreeGroup (Fin (k + 2) ⊕ Fin (k + 2))))⁻¹ * α⁻¹) := by
  have := hS.pathConnectedSpace
  obtain ⟨e, C, D, he, hdisj, hC, hD, hcov, hcap, hCt, hDt, hpC, hpD, hrim⟩ :=
    exists_pair_sides o hS
  simp only [forall_and] at he
  obtain ⟨hemb, hsm, hor, hside, hopen⟩ := he
  have hside' : ∀ i p, ((e i p ∈ C ↔ (p.2 : ℝ) ≤ 1 / 2) ∧ (e i p ∈ D ↔ 1 / 2 ≤ (p.2 : ℝ))) :=
    fun i p => ⟨hside.1 i p, hside.2 i p⟩
  have hbij := fun i p => Surface.AnnulusExtension.bijective_mfderiv_of_preserves (hor i) p
  let γ : Bool → C(Circle, S) := fun i => ⟨fun z => e i (z, ⟨1 / 2, by norm_num, by norm_num⟩),
    (hsm i).continuous.comp (by fun_prop)⟩
  have hγC : ∀ i z, γ i z ∈ C ∧ γ i z ∈ D := fun i z =>
    ⟨(hside' i _).1.2 le_rfl, (hside' i _).2.2 le_rfl⟩
  have hcC : ∀ z, c z ∉ C := fun z => hrim _ (hcb z)
  obtain ⟨E, i, P, ε, δ, hEc, hPD, hEu, ⟨pB, hEB⟩, ⟨pQ, hEQ⟩, hEC, hEβ, y, hy, hEy⟩ :=
    exists_mulEquiv_pair hemb hopen hside' hdisj hC hD hcov hcap hCt hDt hpC c hci hcC
      (fun x hx => hpD x (hx.imp id fun ⟨z, hz⟩ => hz ▸ hcb z)) γ (fun _ _ => rfl) μ hμ
      (x := ⟨c 1, ((eq_univ_iff_forall.1 hcov) _).resolve_left (hcC 1)⟩) rfl
  -- the curves
  let M : Set (Circle × Icc (0 : ℝ) 1) := {p | (p.2 : ℝ) = 1 / 2}
  have hrange : ∀ j, range (γ j) = e j '' M := fun j => by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg (e j) (Prod.ext rfl (Subtype.ext hp.symm))⟩
  have hiso : ¬ Surface.IsotopicWithCompactSupport (e (!i) '' M) (e i '' M) := by
    obtain ⟨Ψ, hΨB, hΨQ⟩ := exists_hom_pairWord_ne_one k
    have hinj : ∀ j, Injective (γ j) := fun j z z' h => congrArg Prod.fst ((hemb j).injective h)
    rw [← hrange, ← hrange]
    refine not_isotopicWithCompactSupport_of_hom (Ψ.comp E.toMonoidHom) (hinj _) (hinj _) hy
      (⟨P, MulEquiv.apply_symm_apply _ _⟩ : RepresentsLoop
        ((fundamentalGroupMulEquivOfPath P).symm (circleClass (γ i))) (γ i)) ?_ ?_
    · simp [hEy, hΨB]
    · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [hEβ, hΨQ]
  have hpair : IsBoundingPair (e (!i) '' M) (e i '' M) := by
    have h := isBoundingPair_of_sides hemb hopen hside' hdisj hC hD hcov hcap
      (isPreconnected_iff_preconnectedSpace.2 hCt.connectedSpace.toPreconnectedSpace)
      (isPreconnected_iff_preconnectedSpace.2 hDt.connectedSpace.toPreconnectedSpace) (!i)
      (by rwa [Bool.not_not])
    rwa [Bool.not_not] at h
  have hbd : Disjoint (e (!i) '' M ∪ e i '' M) ((𝓡∂ 2).boundary S) := by
    refine disjoint_left.2 fun x hx hxb => hrim x hxb ?_
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact (hside' _ p).1.2 (le_of_eq hp)
  -- the twists
  have htw := fun j => Surface.AnnulusExtension.exists_twist o (hemb j).injective (hsm j) (hbij j)
    (disjoint_empty (range (e j)))
  choose f hfe hfo using htw
  have hopen' : ∀ j, IsClosed (Subtype.val ⁻¹'
      (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥C) := by
    intro j
    have : (Subtype.val ⁻¹' (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥C) =
        Subtype.val ⁻¹' (e j '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ := by
      ext x
      refine not_congr ⟨?_, ?_⟩
      · exact fun ⟨p, hp, hpx⟩ => ⟨p, ⟨hp.1, by linarith [hp.2]⟩, hpx⟩
      · exact fun ⟨p, hp, hpx⟩ => ⟨p, ⟨hp.1, (hside' j p).1.1 (hpx ▸ x.2)⟩, hpx⟩
    rw [this]
    exact (hopen j).isClosed_compl.preimage continuous_subtype_val
  choose f' hf' hfix hconj hoff using fun j => exists_twist_rep_lower (o := o) (hemb j).injective
    (hsm j) (hbij j) (disjoint_empty _) (hfe j) (hfo j) (A := C) (B := D)
    (fun p hp => (hside' j p).1.2 hp) (fun p hp => (hside' j p).2.1 hp) (hopen' j) (γ j)
    fun z => rfl
  have htwist : ∀ j, IsPositiveDehnTwist o ∅ (e j '' M) (QuotientGroup.mk (f j))⁻¹ := fun j => by
    rw [IsPositiveDehnTwist, inv_inv]
    exact ⟨e j, f j, hemb j, hsm j, hor j, disjoint_empty _, rfl, hfe j, hfo j, rfl⟩
  let Φ : Mod o (∅ : Set S) := (QuotientGroup.mk (f (!i)))⁻¹ * ((QuotientGroup.mk (f i))⁻¹)⁻¹
  have hΦ : Φ = QuotientGroup.mk ((f' (!i))⁻¹ * f' i) := by
    simp only [Φ, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf']
  have hTor : Φ ∈ Surface.torelliGroup o :=
    mul_inv_mem_torelliGroup hS hpair hbd (htwist _) (htwist _)
  have hz : ∀ φ : Mod o (∅ : Set S), markedAction (hcb 1) E φ ∈
      Surface.Johnson.wordStabilizer (k + 2) := fun φ =>
    markedAction_mem_stabilizer (hcb 1) E (γ := circleLoop c) (fun t => hcb _) hEc φ
  -- the action
  let F : C(S, S) := (((f' (!i))⁻¹ * f' i : diffeoGroup o (∅ : Set S)) : S ≃ₜ S)
  have hfixD : ∀ x ∈ D, F x = x := fun x hx => by
    show ((f' (!i) : S ≃ₜ S)).symm ((f' i : S ≃ₜ S) x) = x
    rw [hfix i x hx, Homeomorph.symm_apply_eq]
    exact (hfix (!i) x hx).symm
  have hFx : F (c 1) = c 1 := hfixD _ (((eq_univ_iff_forall.1 hcov) _).resolve_left (hcC 1))
  let β : MulAut (FreeGroup (Fin (k + 2) ⊕ Fin (k + 2))) := markedAction (hcb 1) E Φ
  have hβapply : ∀ z, β (E z) = E (mapOfEq F hFx z) := fun z => by
    show markedAction (hcb 1) E Φ (E z) = _
    rw [hΦ]
    exact markedAction_mk_apply _ _ _ _
  have hcD : c 1 ∈ D := ((eq_univ_iff_forall.1 hcov) _).resolve_left (hcC 1)
  let iD : FundamentalGroup ↥D (⟨c 1, hcD⟩ : ↥D) →* FundamentalGroup S (c 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  have hβD : ∀ p, β (E (iD p)) = E (iD p) := fun p => by
    rw [hβapply]
    exact congrArg E (mapOfEq_subtype_eq_self rfl F hFx hfixD p)
  have hlow : ∀ u, β (firstHandles k 2 u) = firstHandles k 2 u := fun u => by
    obtain ⟨p, hp⟩ := hEu u
    rw [← hp, hβD]
  have hconjC : ∀ j, β (lastHandles k 2 (FreeGroup.of (Sum.map (fun _ => 0) (fun _ => 0) j))) =
      pairWord k ^ (ε : ℤ) *
          lastHandles k 2 (FreeGroup.of (Sum.map (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) j)) *
        (pairWord k ^ (ε : ℤ))⁻¹ := by
    intro j
    obtain ⟨b, hb, p, hp⟩ := hEC j
    have hFb : F (γ i 1) = γ i 1 := hfixD _ (hγC i 1).2
    rw [← hp, hβapply, mapOfEq_symm_equivOfPath F hFx hFb P (fun t => hfixD _ (hPD t))]
    have hA : ∀ z, mapOfEq F hFb z = mapOfEq
        ((((f' (!i))⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S))
        ((Homeomorph.symm_apply_eq _).2 (hfix (!i) _ (hγC i 1).2).symm)
        (mapOfEq ((f' i : S ≃ₜ S) : C(S, S)) (hfix i _ (hγC i 1).2) z) := fun z =>
      (DFunLike.congr_fun (mapOfEq_comp ((f' i : S ≃ₜ S) : C(S, S))
        ((((f' (!i))⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S))
        (hfix i _ (hγC i 1).2) ((Homeomorph.symm_apply_eq _).2 (hfix (!i) _ (hγC i 1).2).symm)
        hFb) z).symm
    have hcancel : ∀ z, mapOfEq ((f' (!i) : S ≃ₜ S) : C(S, S)) (hfix (!i) _ (hγC i 1).2) z = z →
        mapOfEq ((((f' (!i))⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S))
          ((Homeomorph.symm_apply_eq _).2 (hfix (!i) _ (hγC i 1).2).symm) z = z := fun z hz => by
      conv_lhs => rw [← hz]
      rw [← MonoidHom.comp_apply, mapOfEq_comp ((f' (!i) : S ≃ₜ S) : C(S, S))
        ((((f' (!i))⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)) _ _
        (show (f' (!i) : S ≃ₜ S).symm ((f' (!i) : S ≃ₜ S) (γ i 1)) = γ i 1 by simp)]
      simp only [show ((((f' (!i))⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)).comp
        ((f' (!i) : S ≃ₜ S) : C(S, S)) = ContinuousMap.id S from
          ContinuousMap.ext (f' (!i) : S ≃ₜ S).symm_apply_apply]
      exact Surface.MapOfEq.mapOfEq_id z
    have hnot : γ i 1 ∉ e (!i) '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2} := by
      rintro ⟨q, -, hq⟩
      have h : ∀ j, Disjoint (range (e j)) (range (e !j)) := by
        rintro (_ | _)
        exacts [hdisj, hdisj.symm]
      exact disjoint_left.1 (h i) ⟨_, rfl⟩ ⟨q, hq⟩
    let γC : C(Circle, ↥C) := ⟨fun z => ⟨γ i z, (hγC i z).1⟩, by fun_prop⟩
    have hcore : mapOfEq ((f' (!i) : S ≃ₜ S) : C(S, S)) (hfix (!i) _ (hγC i 1).2)
        (circleClass (γ i)) = circleClass (γ i) := by
      have h := hoff (!i) (γC 1) _ rfl (hfix (!i) _ (hγC i 1).2) hnot (circleClass γC)
      rw [show mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, S))
        (rfl : (γC 1 : S) = γ i 1) (circleClass γC) =
          circleClass (γ i) by
        rw [mapOfEq_apply]
        simp only [circleClass, FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))] at h
      exact h
    rw [hA, hconj i b hb]
    simp only [map_mul, map_inv]
    rw [hcancel _ hcore, hcancel _ (hoff (!i) b _ hb _ hnot p), hEβ]
  obtain ⟨ea, eb⟩ := lastHandles_of k 0
  obtain ⟨-, eB⟩ := lastHandles_of k 1
  simp only [Fin.val_zero, add_zero, Fin.val_one] at ea eb eB
  have hstd := eq_bpMap_zpow β ε
    (fun j hj => by
      obtain ⟨e₁, e₂⟩ := firstHandles_of k ⟨j, hj⟩
      rw [← e₁, ← e₂, hlow, hlow]
      exact ⟨rfl, rfl⟩)
    (by rw [← eB, ← hEB, hβD])
    (by rw [← pairWord_eq_pivotWord, ← hEQ, hβD])
    (fun x hx => by
      rcases List.mem_pair.1 hx with rfl | rfl
      · have := hconjC (Sum.inl 0)
        rwa [Sum.map_inl, ea, pairWord_eq_pivotWord] at this
      · have := hconjC (Sum.inr 0)
        rwa [Sum.map_inr, eb, pairWord_eq_pivotWord] at this)
    ((Johnson.mem_wordTorelli_iff.1
      ((Johnson.mem_torelliGroup_iff (hcb 1) hz Φ).1 hTor)).2 _)
  -- the change of marking and the exchange of the handles
  let ν₀ : MulAut (FreeGroup (Fin (k + 2) ⊕ Fin (k + 2))) := E.symm.trans μ
  have hν : ν₀ ∈ Surface.Johnson.wordStabilizer (k + 2) := by
    show μ (E.symm (surfaceRelator (k + 2))) = surfaceRelator (k + 2)
    conv_lhs => rw [← hEc]
    rw [MulEquiv.symm_apply_apply, hμ]
  let R : Surface.Johnson.wordStabilizer (k + 2) := Torelli.rot 0 2 k (by omega)
  have hR : Torelli.bpMap k (k + 1) (Nat.lt_succ_self (k + 1)) =
      R * Torelli.bpMap 0 1 (by omega) * R⁻¹ := by
    rw [Torelli.rot_mul_bpMap (g := k + 2) (j := k) (by omega), mul_inv_cancel_right]
  have hval : markedAction (hcb 1) μ Φ = ν₀ * β * ν₀⁻¹ := MulEquiv.ext fun z => by
    show μ (boundaryAction (hcb 1) Φ (μ.symm z)) =
      μ (E.symm (E (boundaryAction (hcb 1) Φ (E.symm (E (μ.symm z))))))
    simp only [MulEquiv.symm_apply_apply]
  refine ⟨_, _, _, _, ν₀ * R, hpair, hbd, htwist _, htwist _, mul_mem hν R.2, ?_⟩
  rw [hval, hstd, hR]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    simp [mul_assoc]
  · right
    simp [mul_assoc]

end StableMappingClass
