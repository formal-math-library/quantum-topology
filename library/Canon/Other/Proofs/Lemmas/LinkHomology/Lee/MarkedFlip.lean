import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Operators
import Canon.Other.Proofs.Lemmas.LinkHomology.PartTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry

/-!
# Exchanging the label at a marked point

In Lee's algebra multiplication by `x` exchanges `1` and `x`, so on chains it is the reindexing by
the involution that exchanges the label of the circle through the marked point. A map of brackets
intertwines two marked points when it commutes with these reindexings; the maps of which the
Reidemeister isomorphisms are built do so at points away from the move.
-/

open Finset Matrix

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' D'' : UnorientedDiagram}

/-- The generator with the other label on the circle through a marked point. -/
def flipAt (p : MarkedPoint D) (g : KhovanovGenerator D) : KhovanovGenerator D :=
  ⟨g.state, Function.update g.label (markedCircle p g.state)
    (exchangeLabel (g.label (markedCircle p g.state)))⟩

/-- The exchange does not change the state. -/
@[simp] lemma flipAt_state (p : MarkedPoint D) (g : KhovanovGenerator D) :
    (flipAt p g).state = g.state := rfl

/-- The labels after the exchange. -/
lemma flipAt_label (p q : MarkedPoint D) (g : KhovanovGenerator D) :
    (flipAt p g).label (markedCircle q (flipAt p g).state) =
      if markedCircle q g.state = markedCircle p g.state then
        exchangeLabel (g.label (markedCircle q g.state))
      else g.label (markedCircle q g.state) := by
  show Function.update g.label _ _ (markedCircle q g.state) = _
  split_ifs with h
  · rw [h, Function.update_self]
  · rw [Function.update_of_ne h]

/-- The exchange is an involution. -/
@[simp] lemma flipAt_flipAt (p : MarkedPoint D) (g : KhovanovGenerator D) :
    flipAt p (flipAt p g) = g := by
  refine generator_ext rfl fun q => ?_
  rw [flipAt_label, flipAt_label]
  simp only [flipAt_state]
  split_ifs
  · exact Equiv.swap_apply_self _ _ _
  · rfl

/-- The exchanges at two points of one circle agree. -/
lemma flipAt_congr {p q : MarkedPoint D} {g : KhovanovGenerator D}
    (h : markedCircle p g.state = markedCircle q g.state) : flipAt p g = flipAt q g := by
  rw [flipAt, flipAt, h]

/-- A map of brackets commutes with the exchanges at `p` and `q`. -/
def Intertwines (f : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (p : MarkedPoint D) (q : MarkedPoint D') : Prop :=
  ∀ v, f (v ∘ flipAt p) = f v ∘ flipAt q

namespace Intertwines

variable {f f' : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)}
  {p : MarkedPoint D} {q : MarkedPoint D'}

/-- The identity intertwines a point with itself. -/
lemma id (p : MarkedPoint D) :
    Intertwines (LinearMap.id : (KhovanovGenerator D → R) →ₗ[R] _) p p := fun _ => rfl

/-- Composites of intertwining maps intertwine. -/
lemma comp {g : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D'' → R)}
    {r : MarkedPoint D''} (hg : Intertwines g q r) (hf : Intertwines f p q) :
    Intertwines (g ∘ₗ f) p r := fun v => by
  rw [LinearMap.comp_apply, hf v, hg (f v)]
  rfl

/-- Sums of intertwining maps intertwine. -/
lemma add (h : Intertwines f p q) (h' : Intertwines f' p q) : Intertwines (f + f') p q :=
  fun v => by rw [LinearMap.add_apply, h v, h' v]; rfl

/-- Differences of intertwining maps intertwine. -/
lemma sub (h : Intertwines f p q) (h' : Intertwines f' p q) : Intertwines (f - f') p q :=
  fun v => by rw [LinearMap.sub_apply, h v, h' v]; rfl

/-- Multiples of intertwining maps intertwine. -/
lemma smul (a : R) (h : Intertwines f p q) : Intertwines (a • f) p q :=
  fun v => by rw [LinearMap.smul_apply, h v]; rfl

/-- A reindexed basis chain is the basis chain of the exchanged generator. -/
lemma single_comp_flipAt (p : MarkedPoint D) (g : KhovanovGenerator D) :
    (Pi.single g (1 : R) : KhovanovGenerator D → R) ∘ flipAt p = Pi.single (flipAt p g) 1 := by
  funext k
  by_cases h : k = flipAt p g
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (show flipAt p k ≠ g from
      fun e => h (e ▸ (flipAt_flipAt p k).symm))]

/-- It is enough to check that the matrix is invariant under the two exchanges. -/
lemma of_single
    (h : ∀ g g', f (Pi.single (flipAt p g) 1) (flipAt q g') = f (Pi.single g 1) g') :
    Intertwines f p q := by
  intro v
  refine LinearMap.congr_fun (f := f ∘ₗ LinearMap.funLeft R R (flipAt p))
    (g := LinearMap.funLeft R R (flipAt q) ∘ₗ f) ?_ v
  refine LinearMap.pi_ext' fun g => LinearMap.ext_ring (funext fun g' => ?_)
  show f ((Pi.single g 1 : KhovanovGenerator D → R) ∘ flipAt p) g' =
    f (Pi.single g 1) (flipAt q g')
  rw [single_comp_flipAt]
  have := h g (flipAt q g')
  rwa [flipAt_flipAt] at this

/-- The matrix of an intertwining map is invariant under the two exchanges. -/
lemma apply_single (h : Intertwines f p q) (g : KhovanovGenerator D) (g' : KhovanovGenerator D') :
    f (Pi.single (flipAt p g) 1) (flipAt q g') = f (Pi.single g 1) g' := by
  rw [← single_comp_flipAt, h, Function.comp_apply, flipAt_flipAt]

/-- A matrix given by a condition that the exchanges keep intertwines. -/
lemma mulVecLin_ite {P : KhovanovGenerator D' → KhovanovGenerator D → Prop}
    [∀ g' g, Decidable (P g' g)] (h : ∀ g' g, P g' g → P (flipAt q g') (flipAt p g)) :
    Intertwines (Matrix.mulVecLin (Matrix.of fun g' g => if P g' g then (1 : R) else 0)) p q :=
  of_single fun g g' => by
    rw [mulVecLin_single, mulVecLin_single]
    refine if_congr ⟨fun H => ?_, h g' g⟩ rfl rfl
    have := h _ _ H
    rwa [flipAt_flipAt, flipAt_flipAt] at this

/-- The transpose of an intertwining map intertwines the points the other way round. -/
lemma transpose (h : Intertwines f p q) : Intertwines (transposeMap f) q p :=
  of_single fun g g' => by
    rw [transposeMap_single, transposeMap_single, h.apply_single]

/-- The inverse of an intertwining isomorphism intertwines the points the other way round. -/
lemma symm {e : (KhovanovGenerator D → R) ≃ₗ[R] (KhovanovGenerator D' → R)}
    (h : Intertwines e.toLinearMap p q) : Intertwines e.symm.toLinearMap q p := fun w => by
  obtain ⟨v, rfl⟩ := e.surjective w
  refine e.injective ?_
  show e (e.symm (e v ∘ flipAt q)) = e (e.symm (e v) ∘ flipAt p)
  rw [e.apply_symm_apply, e.symm_apply_apply]
  exact (h v).symm

end Intertwines

/-- The projection to a set of states intertwines two points that share a circle there. -/
theorem intertwines_supportProjection {P : KhovanovGenerator D → Prop} [DecidablePred P]
    {p q : MarkedPoint D} (hP : ∀ g, P (flipAt q g) ↔ P g)
    (hpq : ∀ g, P g → markedCircle p g.state = markedCircle q g.state) :
    Intertwines (supportProjection R D P) p q := fun v => funext fun g => by
  rw [Function.comp_apply, supportProjection_apply, supportProjection_apply]
  by_cases h : P g
  · rw [if_pos h, if_pos ((hP g).2 h), Function.comp_apply, flipAt_congr (hpq g h)]
  · rw [if_neg h, if_neg (mt (hP g).1 h)]

/-- A transfer of parts intertwines a point with one whose circles correspond in those parts. -/
theorem intertwines_transferChains {S E : Finset (Fin D.numCrossings)}
    {S' F : Finset (Fin D'.numCrossings)} {e : Fin D.numCrossings → Fin D'.numCrossings}
    {φ : MarkedPoint D → MarkedPoint D'} {p : MarkedPoint D} {q : MarkedPoint D'}
    (h : ∀ B B', B ∩ S = E → B' ∩ S' = F → B' \ S' = (B \ S).image e → ∀ x,
      (markedCircle (φ x) B' = markedCircle q B' ↔ markedCircle x B = markedCircle p B)) :
    Intertwines (transferChains R S E S' F e φ) p q := by
  refine Intertwines.mulVecLin_ite fun g' g ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, fun x => ?_⟩
  rw [flipAt_label, flipAt_label, h₄]
  simp only [h g.state g'.state h₁ h₂ h₃ x]

/-- Tensoring with a label on an added circle intertwines a point off that circle with itself,
where the other circles through it are the same. -/
theorem intertwines_adjoinCircle {S E F : Finset (Fin D.numCrossings)} {p₀ q : MarkedPoint D}
    {ℓ : KhovanovLabel}
    (h : ∀ B B', B ∩ S = E → B' ∩ S = F → B' \ S = B \ S →
      markedCircle q B' ≠ markedCircle p₀ B' ∧ ∀ x, markedCircle x B' ≠ markedCircle p₀ B' →
        (markedCircle x B' = markedCircle q B' ↔ markedCircle x B = markedCircle q B)) :
    Intertwines (adjoinCircle R D S E F p₀ ℓ) q q := by
  refine Intertwines.mulVecLin_ite fun g' g ⟨h₁, h₂, h₃, h₄, h₅⟩ => ?_
  obtain ⟨hq, hx⟩ := h g.state g'.state h₁ h₂ h₃
  refine ⟨h₁, h₂, h₃, ?_, fun x hxs => ?_⟩
  · rw [flipAt_label, if_neg (Ne.symm hq), h₄]
  · simp only [flipAt_state] at hxs
    rw [flipAt_label, flipAt_label, h₅ x hxs]
    simp only [hx x hxs]

/-- Reindexing along a matching of slots intertwines matching points. -/
theorem SlotMatch.intertwines_signedReindex (M : SlotMatch D D') {τ : Equiv.Perm KhovanovLabel}
    (hτ : ∀ l, τ (exchangeLabel l) = exchangeLabel (τ l))
    {w : Finset (Fin D.numCrossings) → ℕ} (p : MarkedPoint D) :
    Intertwines (signedReindex R (M.generatorEquiv τ) fun g => w g.state).toLinearMap
      p (M.point p) := by
  intro v
  funext g'
  obtain ⟨g, rfl⟩ := (M.generatorEquiv τ).surjective g'
  have hflip : flipAt (M.point p) (M.generatorEquiv τ g) = M.generatorEquiv τ (flipAt p g) := by
    refine generator_ext rfl fun x' => ?_
    obtain ⟨x, rfl⟩ := M.point.surjective x'
    rw [flipAt_label]
    refine Eq.trans ?_ (M.generatorEquiv_label τ (flipAt p g) x).symm
    have hl := M.generatorEquiv_label τ g x
    have hf := flipAt_label p x g
    have hiff := M.circleOf_point_iff g.state x p
    show (if D'.circleOf _ (M.point x) = D'.circleOf _ (M.point p) then _ else _) = τ _
    refine Eq.trans ?_ (congrArg τ hf.symm)
    rw [apply_ite τ, hτ]
    exact if_congr hiff (congrArg exchangeLabel hl) hl
  simp only [LinearEquiv.coe_coe, Function.comp_apply, hflip, signedReindex_apply, flipAt_state]

/-- The matrix of the marked multiplication exchanges the label at the marked point. -/
theorem vecMul_markedMulMatrix (p : MarkedPoint D) (v : KhovanovGenerator D → ℚ) :
    v ᵥ* markedMulMatrix D p = v ∘ flipAt p := by
  classical
  funext g'
  rw [vecMul, dotProduct, Finset.sum_eq_single (flipAt p g')]
  · rw [Function.comp_apply]
    refine (congrArg (v (flipAt p g') * ·) ?_).trans (mul_one _)
    obtain ⟨B, l⟩ := g'
    show markedMulMatrix D p
      ⟨B, Function.update l (D.circleOf B p) (exchangeLabel (l (D.circleOf B p)))⟩ ⟨B, l⟩ = 1
    rw [markedMulMatrix_mk, if_pos fun C hC => Function.update_of_ne hC _ _, Function.update_self]
    cases l (D.circleOf B p) <;> simp [exchangeLabel, frobeniusMul]
  · rintro ⟨B, l⟩ - hne
    obtain ⟨B', l'⟩ := g'
    refine mul_eq_zero_of_right _ ?_
    by_cases hB : B = B'
    swap
    · simp [markedMulMatrix, hB]
    subst hB
    rw [markedMulMatrix_mk]
    split_ifs with hagree
    swap
    · rfl
    by_contra hc
    refine hne ?_
    congr 1
    funext C
    show l C = Function.update l' (D.circleOf B p) (exchangeLabel (l' (D.circleOf B p))) C
    by_cases hC : C = D.circleOf B p
    · subst hC
      rw [Function.update_self]
      revert hc
      cases l (D.circleOf B p) <;> cases l' (D.circleOf B p) <;>
        simp [exchangeLabel, frobeniusMul]
    · rw [Function.update_of_ne hC, hagree C hC]
  · simp

/-- Lee's differential commutes with the exchange at every point. -/
theorem intertwines_bracketDifferential (hD : D.IsPlanar) (p : MarkedPoint D) :
    Intertwines (bracketDifferential ℚ D 0 1) p p := by
  intro v
  have h : ∀ w : KhovanovGenerator D → ℚ,
      bracketDifferential ℚ D 0 1 w = w ᵥ* D.leeGeneratorMatrix := fun w => by
    funext g'
    simp only [bracketDifferential, Matrix.mulVecLin_apply, mulVec, dotProduct, vecMul, of_apply]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [h, h, ← vecMul_markedMulMatrix, ← vecMul_markedMulMatrix, vecMul_vecMul, vecMul_vecMul,
    leeGeneratorMatrix_mul_markedMulMatrix hD.hasSaddles p]

/-- The marked multiplication exchanges the label at the marked point. -/
theorem markedMul_eq {D : LinkDiagram} (p : MarkedPoint D.toUnorientedDiagram)
    (v : KhovanovGenerator D.toUnorientedDiagram → ℚ) : markedMul D p v = v ∘ flipAt p :=
  vecMul_markedMulMatrix p v

end Canon.LinkHomology
