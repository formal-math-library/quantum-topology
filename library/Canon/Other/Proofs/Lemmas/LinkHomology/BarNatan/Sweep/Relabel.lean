import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Cylinders
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Tubes
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition

/-!
# Twin relabellings

Relabellings of twin diagrams that commute with the correspondence of their crossings and points
have twin maps. The reorderings of the `1`-smoothed crossings and the gauges differ by the
reordering of the switched crossings alone, which is one sign for all states.

## Main results

* `LinkHomology.Twin.isTwinMap_relabel`, `LinkHomology.carriesPair_relabel`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

variable (k : Type*) [CommRing k] {D D' E E' : LinkDiagram}
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The gauge sees the parity of places on the arc alone. -/
theorem switchGauge_congr {n n' : ℕ} (π : Fin n → Fin n') (arc : Finset (Fin n))
    {odd odd' : Fin n → Bool} (h : ∀ x ∈ arc, odd x = odd' x) (B : Finset (Fin n)) :
    switchGauge π arc odd B = switchGauge π arc odd' B :=
  congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by
    by_cases hx : x ∈ arc
    · rw [h x hx]
    · simp [hx])

/-- Relabellings carry every pair of points along. -/
theorem carriesPair_relabel {hE : (ofLinkDiagram E).IsPlanar} (M : D.Relabelling E)
    (p q : MarkedPoint D.toUnorientedDiagram) :
    CarriesPair (MovieStep.relabelEntry k hD hE M : allStates k hD ⟶ allStates k hE) p q
      (M.point p) (M.point q) := by
  refine carriesPair_of_entries fun (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin E.numCrossings)) => ?_
  suffices ∀ a b, tubeEnd k hD B a b ≫ MovieStep.relabelEntry k hD hE M B C =
      MovieStep.relabelEntry k hD hE M B C ≫ tubeEnd k hE C (M.point a) (M.point b) from
    ⟨this p p, this p q, this q q⟩
  intro a b
  by_cases h : C = B.image M.crossing
  swap
  · simp only [show MovieStep.relabelEntry k hD hE M B C = 0 from if_neg h, Limits.comp_zero,
      Limits.zero_comp]
  simp only [show MovieStep.relabelEntry k hD hE M B C = _ from if_pos h, Linear.comp_smul,
    Linear.smul_comp]
  rw [tubeEnd_comp_pointSurface (R := fun x y => y = M.point x) ⟨a, M.point a, rfl, rfl, rfl⟩
    ⟨b, M.point b, rfl, rfl, rfl⟩]

namespace Twin

variable {k hD hD'} {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}

/-- Relabellings that commute with twins have twin maps. -/
theorem isTwinMap_relabel (τ : Twin D D') (τ' : Twin E E') (M : D.Relabelling E)
    (M' : D'.Relabelling E') (hc : ∀ c, τ'.crossing (M.crossing c) = M'.crossing (τ.crossing c))
    (harc : τ'.arc = τ.arc.map M.crossing.toEmbedding)
    (hodd : ∀ c ∈ τ.arc, τ'.odd (M.crossing c) = τ.odd c)
    (hp : ∀ p, τ'.point (M.point p) = M'.point (τ.point p)) :
    IsTwinMap τ τ' k (MovieStep.relabelEntry k hD hE M : allStates k hD ⟶ allStates k hE)
      (MovieStep.relabelEntry k hD' hE' M') := by
  classical
  have hrest : ∀ B, restHeight τ'.arc (B.image M.crossing) = restHeight τ.arc B := fun B => by
    rw [restHeight, restHeight, harc, Finset.map_eq_image]
    exact (congrArg card (image_sdiff B τ.arc M.crossing.injective).symm).trans
      (card_image_of_injective _ M.crossing.injective)
  have hstate : ∀ B, τ'.state (B.image M.crossing) = (τ.state B).image M'.crossing := fun B => by
    simp only [state_apply, harc, Finset.map_eq_image, Equiv.coe_toEmbedding,
      ← image_symmDiff _ _ M.crossing.injective, Finset.image_image]
    exact Finset.image_congr fun c _ => hc c
  have hbal : ∀ B, τ'.IsBalanced (B.image M.crossing) ↔ τ.IsBalanced B := fun B => by
    rw [IsBalanced, IsBalanced, harc, Finset.map_eq_image, Finset.filter_image]
    simp only [Equiv.coe_toEmbedding, M.isPositive_eq]
    rw [← Finset.image_inter _ _ M.crossing.injective,
      card_image_of_injective _ M.crossing.injective,
      card_image_of_injective _ M.crossing.injective]
  refine ⟨fun B C h => ?_, fun B C h => ?_, fun B C hB he hC => ?_,
    (-1) ^ (inversionsOn M.crossing τ.arc), fun B C hB he => ?_⟩
  · exact if_neg fun (e : C = B.image M.crossing) => lt_irrefl _ (hrest B ▸ e ▸ h)
  · obtain ⟨B, rfl⟩ := τ.state.surjective B
    refine if_neg fun e => ?_
    rw [e, ← hstate, restHeight_state, restHeight_state, hrest] at h
    exact lt_irrefl _ h
  · exact if_neg fun (e : C = B.image M.crossing) => hC (e.symm ▸ (hbal B).2 hB)
  by_cases hCB : C = B.image M.crossing
  swap
  · rw [show MovieStep.relabelEntry k hD' hE' M' (τ.state B) (τ'.state C) = 0 from
        if_neg fun e => hCB (τ'.state.injective (e.trans (hstate B).symm)),
      show MovieStep.relabelEntry k hD hE M B C = 0 from if_neg hCB]
    simp
  subst hCB
  rw [show MovieStep.relabelEntry k hD' hE' M' (τ.state B) (τ'.state (B.image M.crossing)) = _
      from if_pos (hstate B),
    show MovieStep.relabelEntry k hD hE M B (B.image M.crossing) = _ from if_pos rfl]
  rw [Linear.comp_smul, Linear.smul_comp, smul_smul]
  have hcyl : (τ.cylinder k B ≫ pointSurface k hD' hE' (τ.state B) (τ'.state (B.image M.crossing))
        (fun p q => q = M'.point p) : StateHom k hD hE' B _) =
      pointSurface k hD hE B (B.image M.crossing) (fun p q => q = M.point p) ≫
        τ'.cylinder k (B.image M.crossing) := by
    have hτ : CirclesAgree τ.point B (τ.state B) := τ.markedCircle_point B
    have hτ' : CirclesAgree τ'.point (B.image M.crossing) (τ'.state (B.image M.crossing)) :=
      τ'.markedCircle_point _
    refine pointSurface_comp_eq_comp k hD hD' hE hE' hτ τ.point.surjective hτ'
      τ'.point.surjective (fun p q e => ⟨τ.point p, _, rfl, rfl, ?_⟩)
      fun p q e => ⟨τ.point.symm p, _, rfl, by rw [Equiv.apply_symm_apply], ?_⟩
    · rw [e, hp]
    · rw [e, hp, Equiv.apply_symm_apply]
  rw [hcyl]
  congr 1
  have key := inversionsOn_add_switchGauge τ.crossing τ.arc τ.odd M.crossing M'.crossing
    τ'.crossing τ.crossing.injective M'.crossing.injective hc B
  rw [← harc, switchGauge_congr τ'.crossing τ'.arc (odd' := τ'.odd) (fun x hx => by
    rw [harc, Finset.mem_map] at hx
    obtain ⟨c, hc', rfl⟩ := hx
    simp [hodd c hc']), Finset.map_eq_image, Equiv.coe_toEmbedding] at key
  have hU : (symmDiff B τ.arc).image τ.crossing = τ.state B := by
    rw [state_apply, Finset.map_eq_image]; rfl
  rw [hU] at key
  push_cast
  rw [sign, ← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two]
  refine Eq.trans ?_ (neg_one_pow_eq_pow_mod_two _).symm
  congr 1
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).1 ?_
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [gauge, gauge]
  linear_combination key - h2 (switchGauge τ.crossing τ.arc τ.odd B +
    switchGauge τ'.crossing τ'.arc τ'.odd (B.image M.crossing)) -
    h2 (inversionsOn M.crossing B : ZMod 2)

end Twin

end Canon.LinkHomology

end
