import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Gauge

/-!
# Twin diagrams and twin maps

Let two diagrams have one shadow and differ by switching the crossings of a set, say those of an
arc that lies over everything in the one and under everything in the other. A state of the one
stands for the state of the other with the same smoothings, complementary on that set. Two maps
between such pairs are twins if neither lowers the height of a state off the switched crossings
and, where that height is kept, they agree up to one sign and a gauge of each state. Twins
compose, and twins between diagrams with no crossing switched are equal up to sign. This is the
filtration argument of Morrison, Walker and Wedrich for moving an arc round a tangle.

## Main definitions

* `LinkHomology.Twin`, `LinkHomology.Twin.IsTwinMap`.

## Main results

* `LinkHomology.Twin.IsTwinMap.comp`;
* `LinkHomology.Twin.IsTwinMap.exists_sign`, `LinkHomology.Twin.IsTwinMap.eq_or_eq_neg`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

/-- A correspondence of the crossings and points of two diagrams with one shadow, one of which
has the crossings of `arc` switched. -/
structure Twin (D D' : LinkDiagram) where
  /-- The crossings, by place. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The switched crossings. -/
  arc : Finset (Fin D.numCrossings)
  /-- Which switched crossings lie at odd places of the arc. -/
  odd : Fin D.numCrossings → Bool
  /-- The marked points, by place. -/
  point : MarkedPoint D.toUnorientedDiagram ≃ MarkedPoint D'.toUnorientedDiagram
  /-- A switched crossing changes its sign, any other keeps it. -/
  isPositive_crossing : ∀ c,
    D'.isPositive (crossing c) = if c ∈ arc then !D.isPositive c else D.isPositive c
  /-- The smoothings are the same, with complementary states at the switched crossings. -/
  markedCircle_point : ∀ (B : Finset (Fin D.numCrossings)) p q,
    markedCircle (point p) ((symmDiff B arc).map crossing.toEmbedding) =
        markedCircle (point q) ((symmDiff B arc).map crossing.toEmbedding) ↔
      markedCircle p B = markedCircle q B

/-- The number of `1`-smoothed crossings of a state outside a set. -/
def restHeight {n : ℕ} (arc B : Finset (Fin n)) : ℕ :=
  (B \ arc).card

namespace Twin

/-- No crossing switched. -/
def refl (D : LinkDiagram) : Twin D D where
  crossing := Equiv.refl _
  arc := ∅
  odd _ := false
  point := Equiv.refl _
  isPositive_crossing c := by simp
  markedCircle_point B p q := by
    rw [show (symmDiff B ∅).map (Equiv.refl _).toEmbedding = B by
      ext c; simp [Finset.mem_symmDiff]]
    rfl

variable {D D' E E' H H' : LinkDiagram} (τ : Twin D D') (τ' : Twin E E') (τ'' : Twin H H')

/-- The switched crossings in the twin diagram. -/
def arc' : Finset (Fin D'.numCrossings) :=
  τ.arc.map τ.crossing.toEmbedding

/-- The state of the twin with the same smoothings. -/
def state : Finset (Fin D.numCrossings) ≃ Finset (Fin D'.numCrossings) :=
  (symmDiff_left_involutive τ.arc).toPerm.trans τ.crossing.finsetCongr

theorem state_apply (B : Finset (Fin D.numCrossings)) :
    τ.state B = (symmDiff B τ.arc).map τ.crossing.toEmbedding :=
  rfl

@[simp]
theorem restHeight_state (B : Finset (Fin D.numCrossings)) :
    restHeight τ.arc' (τ.state B) = restHeight τ.arc B := by
  rw [restHeight, restHeight, state_apply, arc', ← Finset.map_sdiff, Finset.card_map]
  congr 1
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
  tauto

/-- As many switched crossings are `1`-smoothed as the switched set has negative crossings: these
states have the height that maps from and to diagrams without switched crossings see. -/
def IsBalanced (B : Finset (Fin D.numCrossings)) : Prop :=
  (B ∩ τ.arc).card = (τ.arc.filter fun c => D.isPositive c = false).card

/-- The parity of the sign of a state in comparing twins. -/
def gauge (B : Finset (Fin D.numCrossings)) : ZMod 2 :=
  switchGauge τ.crossing τ.arc τ.odd B

variable (k : Type*) [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}
  {hH' : (ofLinkDiagram H').IsPlanar}

/-- The cylinders from a state to the one with the same smoothings. -/
def cylinder (B : Finset (Fin D.numCrossings)) : StateHom k hD hD' B (τ.state B) :=
  pointSurface k hD hD' B (τ.state B) fun p q => q = τ.point p

/-- The sign of a pair of states. -/
def sign (B : Finset (Fin D.numCrossings)) (C : Finset (Fin E.numCrossings)) : k :=
  (-1) ^ (τ.gauge B + τ'.gauge C).val

/-- Matrices `F` and `F'` between the states of two pairs of twins are twins: neither lowers the
height off the switched crossings, and from a balanced state to states of equal such height `F`
reaches balanced ones only, and `F'` is `F` up to one sign and the gauges. -/
structure IsTwinMap (F : allStates k hD ⟶ allStates k hE) (F' : allStates k hD' ⟶ allStates k hE') :
    Prop where
  /-- The first map does not lower the height. -/
  eq_zero : ∀ B C, restHeight τ'.arc C < restHeight τ.arc B → F B C = 0
  /-- Nor does the second. -/
  eq_zero' : ∀ B C, restHeight τ'.arc' C < restHeight τ.arc' B → F' B C = 0
  /-- Balanced states go to balanced ones. -/
  balanced : ∀ B C, τ.IsBalanced B → restHeight τ'.arc C = restHeight τ.arc B →
    ¬τ'.IsBalanced C → F B C = 0
  /-- Where the height is kept the maps agree up to sign and gauge. -/
  agrees : ∃ ε : ℤˣ, ∀ B C, τ.IsBalanced B → restHeight τ'.arc C = restHeight τ.arc B →
    (τ.cylinder k (hD := hD) (hD' := hD') B ≫ F' (τ.state B) (τ'.state C) :
        StateHom k hD hE' B (τ'.state C)) =
      (((ε : ℤ) : k) * τ.sign τ' k B C) •
        (F B C ≫ τ'.cylinder k (hD := hE) (hD' := hE') C : StateHom k hD hE' B (τ'.state C))

variable {τ τ' τ''} {k}

theorem neg_one_pow_val_mul (x y : ZMod 2) :
    (-1 : k) ^ x.val * (-1) ^ y.val = (-1) ^ (x + y).val := by
  have h : ∀ x y : ZMod 2, (x + y).val % 2 = (x.val + y.val) % 2 := by decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, ← h, ← neg_one_pow_eq_pow_mod_two]

theorem sign_mul_sign (B : Finset (Fin D.numCrossings)) (A : Finset (Fin E.numCrossings))
    (C : Finset (Fin H.numCrossings)) :
    τ.sign τ' k B A * τ'.sign τ'' k A C = τ.sign τ'' k B C := by
  have h : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
  rw [sign, sign, sign, neg_one_pow_val_mul, h]

/-- The sign is constant where the gauges differ by a constant. -/
theorem sign_eq (B : Finset (Fin D.numCrossings)) (C : Finset (Fin E.numCrossings)) {d : ZMod 2}
    (h : τ.gauge B + τ'.gauge C = d) : τ.sign τ' k B C = (-1) ^ d.val := by
  rw [sign, h]

/-- Twins compose. -/
theorem IsTwinMap.comp {F : allStates k hD ⟶ allStates k hE}
    {F' : allStates k hD' ⟶ allStates k hE'} {G : allStates k hE ⟶ allStates k hH}
    {G' : allStates k hE' ⟶ allStates k hH'} (hF : IsTwinMap τ τ' k F F')
    (hG : IsTwinMap τ' τ'' k G G') : IsTwinMap τ τ'' k (F ≫ G) (F' ≫ G') := by
  classical
  obtain ⟨ε, hε⟩ := hF.agrees
  obtain ⟨η, hη⟩ := hG.agrees
  refine ⟨fun B C h => ?_, fun B C h => ?_, fun B C hB he hC => ?_,
    ε * η, fun B C hB he => ?_⟩
  · refine (Mat_.comp_apply F G B C).trans (Finset.sum_eq_zero fun A _ => ?_)
    by_cases hA : restHeight τ'.arc A < restHeight τ.arc B
    · rw [hF.eq_zero B A hA]; exact Limits.zero_comp
    · rw [hG.eq_zero A C (by omega)]; exact Limits.comp_zero
  · refine (Mat_.comp_apply F' G' B C).trans (Finset.sum_eq_zero fun A _ => ?_)
    by_cases hA : restHeight τ'.arc' A < restHeight τ.arc' B
    · rw [hF.eq_zero' B A hA]; exact Limits.zero_comp
    · rw [hG.eq_zero' A C (by omega)]; exact Limits.comp_zero
  · refine (Mat_.comp_apply F G B C).trans (Finset.sum_eq_zero fun A _ => ?_)
    rcases lt_trichotomy (restHeight τ'.arc A) (restHeight τ.arc B) with hA | hA | hA
    · rw [hF.eq_zero B A hA]; exact Limits.zero_comp
    · by_cases hb : τ'.IsBalanced A
      · rw [hG.balanced A C hb (he.trans hA.symm) hC]; exact Limits.comp_zero
      · rw [hF.balanced B A hB hA hb]; exact Limits.zero_comp
    · rw [hG.eq_zero A C (by omega)]; exact Limits.comp_zero
  have e : (F ≫ G) B C = (∑ A : Finset (Fin E.numCrossings),
      (F B A ≫ G A C : StateHom k hD hH B C)) := Mat_.comp_apply F G B C
  have e' : (F' ≫ G') (τ.state B) (τ''.state C) = (∑ A : Finset (Fin E'.numCrossings),
      (F' (τ.state B) A ≫ G' A (τ''.state C) :
        StateHom k hD' hH' (τ.state B) (τ''.state C))) := Mat_.comp_apply F' G' _ _
  rw [e, e', ← Equiv.sum_comp τ'.state, Preadditive.comp_sum, Preadditive.sum_comp,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rcases lt_trichotomy (restHeight τ'.arc A) (restHeight τ.arc B) with hA | hA | hA
  · rw [hF.eq_zero' (τ.state B) (τ'.state A) (by simpa using hA), hF.eq_zero B A hA]
    simp
  · rw [← Category.assoc, hε B A hB hA, Linear.smul_comp, Category.assoc]
    by_cases hb : τ'.IsBalanced A
    · rw [hη A C hb (he.trans hA.symm), Linear.comp_smul, smul_smul, Category.assoc,
        ← sign_mul_sign B A C]
      congr 1
      push_cast
      ring
    · rw [hF.balanced B A hB hA hb]
      simp
  · rw [hG.eq_zero' (τ'.state A) (τ''.state C) (by simp; omega), hG.eq_zero A C (by omega)]
    simp

/-- The identity is a twin of the identity. -/
theorem IsTwinMap.id : IsTwinMap τ τ k (𝟙 (allStates k hD)) (𝟙 (allStates k hD')) := by
  refine ⟨fun B C h => ?_, fun B C h => ?_, fun B C hB _ hC => ?_, 1, fun B C _ _ => ?_⟩
  · exact Mat_.id_apply_of_ne _ _ _ fun e => by subst e; exact lt_irrefl _ h
  · exact Mat_.id_apply_of_ne _ _ _ fun e => by subst e; exact lt_irrefl _ h
  · exact Mat_.id_apply_of_ne _ _ _ fun e => hC (e ▸ hB)
  · have hd : (τ.sign τ k B B : k) = 1 := by
      have h : ∀ x : ZMod 2, (x + x).val = 0 := by decide
      rw [sign, h, pow_zero]
    by_cases e : B = C
    · subst e
      have h₁ : (𝟙 (allStates k hD')) (τ.state B) (τ.state B) =
          (𝟙 _ : StateHom k hD' hD' (τ.state B) (τ.state B)) := Mat_.id_apply_self _ _
      have h₂ : (𝟙 (allStates k hD)) B B = (𝟙 _ : StateHom k hD hD B B) := Mat_.id_apply_self _ _
      rw [h₁, h₂, hd]
      simp
    · have h₁ : (𝟙 (allStates k hD')) (τ.state B) (τ.state C) =
          (0 : StateHom k hD' hD' (τ.state B) (τ.state C)) :=
        Mat_.id_apply_of_ne _ _ _ fun h => e (τ.state.injective h)
      have h₂ : (𝟙 (allStates k hD)) B C = (0 : StateHom k hD hD B C) :=
        Mat_.id_apply_of_ne _ _ _ e
      rw [h₁, h₂]
      simp

theorem cylinder_refl (B : Finset (Fin D.numCrossings)) :
    (Twin.refl D).cylinder k (hD := hD) (hD' := hD) B =
      pointSurface k hD hD B ((Twin.refl D).state B) Eq := by
  show pointSurface k hD hD B _ (fun p q => q = p) = _
  simp only [eq_comm]

theorem state_refl (B : Finset (Fin D.numCrossings)) : (Twin.refl D).state B = B := by
  rw [state_apply]
  ext c
  simp [Twin.refl, Finset.mem_symmDiff]

/-- With no crossing switched the gauge is even. -/
theorem gauge_refl (B : Finset (Fin D.numCrossings)) : (Twin.refl D).gauge B = 0 := by
  have h : ∀ x y, pairTerm (Twin.refl D).crossing (Twin.refl D).arc B x y = 0 := fun x y => by
    by_cases hxy : x < y
    · by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
        simp [pairTerm, pairGauge, bit, Twin.refl, hx, hy, hxy, hxy.not_gt]
    · simp [pairTerm, hxy]
  rw [gauge, switchGauge, Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => h x y]
  simp [Twin.refl, bit]

/-- Twins between diagrams without switched crossings agree up to one sign where the height is
kept. -/
theorem IsTwinMap.exists_sign {F F' : allStates k hD ⟶ allStates k hE}
    (h : IsTwinMap (Twin.refl D) (Twin.refl E) k F F') :
    ∃ ε : ℤˣ, ∀ (B : Finset (Fin D.numCrossings)) (C : Finset (Fin E.numCrossings)),
      C.card = B.card → F' B C = ((ε : ℤ) : k) • F B C := by
  classical
  obtain ⟨ε, hε⟩ := h.agrees
  refine ⟨ε, fun B C hBC => ?_⟩
  have hB : (Twin.refl D).IsBalanced B := by simp [IsBalanced, Twin.refl, Finset.inter_empty]
  have key := hε B C hB (by simpa [restHeight, Twin.refl, Finset.sdiff_empty] using hBC)
  have hs : (Twin.refl D).sign (Twin.refl E) k B C = 1 := by simp [sign, gauge_refl]
  have aux : ∀ (B' : Finset (Fin D.numCrossings)) (C' : Finset (Fin E.numCrossings)),
      B' = B → C' = C →
      (pointSurface k hD hD B B' Eq ≫ F' B' C' : StateHom k hD hE B C') =
        (((ε : ℤ) : k) * (Twin.refl D).sign (Twin.refl E) k B C) •
          (F B C ≫ pointSurface k hE hE C C' Eq : StateHom k hD hE B C') →
      F' B C = ((ε : ℤ) : k) • F B C := by
    rintro _ _ rfl rfl e
    rwa [pointSurface_eq_id, pointSurface_eq_id, Category.id_comp, Category.comp_id, hs,
      mul_one] at e
  refine aux _ _ (state_refl B) (state_refl C) ?_
  rw [← cylinder_refl, ← cylinder_refl]
  exact key

/-- Chain maps with twin entries between diagrams without switched crossings are equal up to
sign. -/
theorem IsTwinMap.eq_or_eq_neg {F F' : allStates k hD ⟶ allStates k hE}
    (h : IsTwinMap (Twin.refl D) (Twin.refl E) k F F')
    (hn : (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative)
    {φ φ' : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram E).bracket k hE}
    (hφ : ∀ r B C, chainEntry k hD hE φ r B C = F (layerState B) (layerState C))
    (hφ' : ∀ r B C, chainEntry k hD hE φ' r B C = F' (layerState B) (layerState C)) :
    φ' = φ ∨ φ' = -φ := by
  obtain ⟨ε, hε⟩ := h.exists_sign
  have key : ∀ r B C, chainEntry k hD hE φ' r B C =
      ((ε : ℤ) : k) • chainEntry k hD hE φ r B C := fun r B C => by
    rw [hφ, hφ']
    refine hε (layerState B) (layerState C) ?_
    have hB := B.2
    have hC := C.2
    simp only [hn] at hB hC
    show C.1.card = B.1.card
    omega
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact .inl (HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B C =>
      (key r B C).trans (by rw [Units.val_one, Int.cast_one, one_smul]; rfl))
  · exact .inr (HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B C =>
      (key r B C).trans (by
        rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]; rfl))

end Twin

end Canon.LinkHomology
