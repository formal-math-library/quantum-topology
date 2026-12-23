/-
The plat closure of the braid of the hump is the closure of the zigzag.
-/
import Canon.Lemmas.StrandChord.PlatClosure
import Canon.Lemmas.StrandChord.ClosuresTurn
import Canon.Lemmas.StrandChord.PlatRegularise
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.StrandChord.AssociatorIdentities
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Lemmas.Braid.Perm

/-!
# The plat closure of the braid of the hump

The unknot with two maxima and two minima is the plat closure of the braid
`σ₁ * σ₀ * σ₁⁻¹` on four strands: caps join the top places `0, 1` and `2, 3`, cups join the
bottom places `0, 1` and `2, 3`.  For an associator `Φ`, the image of this braid in the braid
representation of `Φ`, closed in this way, is the closure of the zigzag of `Φ`, degree by degree
and in the space of unframed chord diagrams.

With the strands named by their top places and `Φ^{i,j,k}` for `Φ` placed on the strands
`i, j, k`, each of which may be a cable, the proof runs as follows.

* The hexagon relation gives the image of the braid as `R^{(01),2} * R_{01}⁻¹ * Φ^{2,1,0}`
  (`StrandChord.left_braidRep_hump`).
* The first factor is cabled along the cap of the strands `0, 1` and disappears; the second
  factor is the exponential of a multiple of the chord of this cap, which the closure kills in
  the space of unframed chord diagrams.
* The closure of `Φ^{2,1,0}` is the closure of the zigzag read against the orientation of the
  circle.  The pentagon relation, the two caps and the cup of the strands `1, 2` turn it into the
  closure of `Φ^{1,2,3}` (`StrandChord.map_component_pull_flip`), and this is the closure of the
  zigzag (`StrandChord.ChordAlgebra.closures_glue_pull_eq_closure_zigzag`).

## Main results

* `StrandChord.ChordAlgebra.closures_eq_closure`: the closure to several circles, for one circle,
  is the closure to a circle.
* `StrandChord.Plat.humpWord`, `StrandChord.Plat.isBase_humpWord`: the braid word of the hump and
  its one closed curve.
* `StrandChord.Plat.kappa_component_left_braidRep_humpWord`, `StrandChord.Plat.comb_humpWord`: the
  plat closure of the braid of the hump is the closure of the zigzag.
-/

namespace StrandChord

open ChordDiagram

attribute [local instance] decidableEqPlace

section OneCircle

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- On one circle, the class of the closure of a diagram to several circles is the class of its
Gauss word. -/
theorem Diagram.closuresClass_eq_ofWords {comp : ι → Fin 1} {o : Fin 1 → List ι}
    (ho : ∀ s, s ∈ o 0) (D : Diagram ι) :
    D.closuresClass R comp o = Space.ofWords R fun _ : Fin 1 => D.closureWord (o 0) := by
  unfold Diagram.closuresClass Space.ofLines Diagram.closureWord
  congr 1
  funext i
  have h1 : linesWord walksCirc (D.chords.image (Sym2.map (walksKey comp o))) i =
      lineWord (D.chords.image (Sym2.map (walksKey comp o))) := by
    unfold linesWord linesLetters lineWord firstPlaces lineLetters
    rw [Finset.filter_true_of_mem fun z _ => Subsingleton.elim _ _]
  rw [h1]
  refine lineWord_image_congr D.chords (walkKey (o 0)) (walksKey comp o) Set.univ
    (fun _ _ _ _ => Set.mem_univ _) (walkKey_injective ho).injOn fun x _ y _ h => ?_
  have hc : ∀ s : ι, comp s = 0 := fun s => Subsingleton.elim _ _
  rw [walksKey_lt_walksKey ((hc x.1).trans (hc y.1).symm), hc]
  exact walkKey_lt_walkKey.mp h

/-- For one circle, the closure to several circles is the closure to a circle. -/
theorem ChordAlgebra.closures_eq_closure {comp : ι → Fin 1} {o : Fin 1 → List ι}
    (ho : ∀ s, s ∈ o 0) : ChordAlgebra.closures R comp o = ChordAlgebra.closure R (o 0) := by
  have ho' : ∀ s, s ∈ o (comp s) := fun s => by
    rw [Subsingleton.elim (comp s) 0]
    exact ho s
  refine LinearMap.ext_on (ChordAlgebra.span_range_of R) ?_
  rintro _ ⟨D, rfl⟩
  rw [ChordAlgebra.closures_of R ho', ChordAlgebra.closure_of_eq_ofWords R ho,
    Diagram.closuresClass_eq_ofWords R ho]

end OneCircle

section Algebra

open CompletedChordAlgebra Braid BraidGroup SemidirectProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The image of the braid `σ₁ * σ₀ * σ₁⁻¹` on four strands in the braid representation of an
associator `Φ`: by the hexagon relation it is `R^{(01),2} * R_{01}⁻¹ * Φ^{2,1,0}`. -/
theorem left_braidRep_hump (h : IsAssociator R Φ) :
    (braidRep h 4 (σ 1 * σ 0 * (σ 1)⁻¹)).left =
      pullU R ![some 1, some 1, some 0, none] (rMatrix R (0 : Fin 2) 1) *
        (pullU R ![some 0, some 1, none, none] (rMatrix R (0 : Fin 2) 1))⁻¹ *
        pullU R ![some 2, some 1, some 0, none] h.unit := by
  have hc1 : pullU R (BraidRep.cab 4 (1 : Fin (4 - 1)).val) h.unit =
      pullU R ![some 0, some 1, some 2, none] h.unit :=
    congrArg (fun f => pullU R f h.unit) (by decide)
  have hc0 : pullU R (BraidRep.cab 4 (0 : Fin (4 - 1)).val) h.unit = 1 :=
    h.pullU_eq_one _ 0 (by decide)
  have hp1 : pullU R (BraidRep.pair 4 (1 : Fin (4 - 1)).val) (rMatrix R (0 : Fin 2) 1) =
      pullU R ![none, some 0, some 1, none] (rMatrix R (0 : Fin 2) 1) :=
    congrArg (fun f => pullU R f (rMatrix R (0 : Fin 2) 1)) (by decide)
  have hp0 : pullU R (BraidRep.pair 4 (0 : Fin (4 - 1)).val) (rMatrix R (0 : Fin 2) 1) =
      pullU R ![some 0, some 1, none, none] (rMatrix R (0 : Fin 2) 1) :=
    congrArg (fun f => pullU R f (rMatrix R (0 : Fin 2) 1)) (by decide)
  have hex := h.isBraidingPair.hexagon_of_place ![some 1, some 2, some 0, none]
    ![some 0, some 1, some 2, none] ![some 0, some 2, some 1, none]
    ![some 1, some 1, some 0, none] ![none, some 1, some 0, none] ![some 1, none, some 0, none]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h.isBraidingPair.pullU_swap ![none, some 0, some 1, none] ![none, some 1, some 0, none]
      (by decide),
    h.isBraidingPair.pullU_swap ![some 0, none, some 1, none] ![some 1, none, some 0, none]
      (by decide)] at hex
  unfold braidRep
  rw [map_mul, map_mul, map_inv, braidRepOfPair_σ, braidRepOfPair_σ,
    BraidRep.gen_inv_eq h.unit 4 h.isBraidingPair.symm 1, BraidRep.gen_eq h.unit _ 4 1,
    BraidRep.gen_eq h.unit _ 4 0, hc1, hc0, hp1, hp0]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inl, SemidirectProduct.right_inr, SemidirectProduct.mul_right,
    map_one, mul_one, one_mul, inv_one]
  simp only [map_mul, map_inv]
  rw [← map_mul (permAut R (Fin 4)) (adjSwap 4 1) (adjSwap 4 0),
    permAut_pullU_eq R (adjSwap 4 1) ![some 0, some 1, some 2, none]
      ![some 0, some 2, some 1, none] (by decide),
    permAut_pullU_eq R (adjSwap 4 1) ![some 0, some 1, none, none]
      ![some 0, none, some 1, none] (by decide),
    permAut_pullU_eq R (adjSwap 4 1 * adjSwap 4 0) ![some 0, some 1, some 2, none]
      ![some 1, some 2, some 0, none] (by decide),
    permAut_pullU_eq R (adjSwap 4 1 * adjSwap 4 0) ![none, some 0, some 1, none]
      ![some 0, some 1, none, none] (by decide),
    permAut_pullU_eq R (adjSwap 4 1 * adjSwap 4 0) ![some 0, some 2, some 1, none]
      ![some 2, some 1, some 0, none] (by decide)]
  generalize pullU R ![some 0, some 1, some 2, none] h.unit = A at hex ⊢
  generalize pullU R ![some 1, some 2, some 0, none] h.unit = B at hex ⊢
  generalize pullU R ![none, some 0, some 1, none] (rMatrix R (0 : Fin 2) 1) = P at hex ⊢
  generalize pullU R ![some 0, some 2, some 1, none] h.unit = Q at hex ⊢
  generalize pullU R ![some 0, none, some 1, none] (rMatrix R (0 : Fin 2) 1) = S at hex ⊢
  generalize pullU R ![some 1, some 1, some 0, none] (rMatrix R (0 : Fin 2) 1) = E at hex ⊢
  generalize pullU R ![some 0, some 1, none, none] (rMatrix R (0 : Fin 2) 1) = T
  generalize pullU R ![some 2, some 1, some 0, none] h.unit = U
  calc A⁻¹ * P * Q * S * (B⁻¹ * T⁻¹ * U) = A⁻¹ * (P * Q * S) * (B⁻¹ * T⁻¹ * U) := by group
    _ = E * T⁻¹ * U := by rw [← hex]; group

end Algebra

section Rules

open CompletedChordAlgebra Braid BraidGroup

variable {R : Type*} [CommRing R] {ι ι₀ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι₀]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- A linear map that takes the same values on the products with an upper factor cabled along
`f` and along `f'` takes, degree by degree, the same values on such products of formal sums. -/
theorem map_component_pull_mul_congr (K : ChordAlgebra R ι →ₗ[R] V) {f f' : ι → Option ι₀}
    (hK : ∀ (C : ChordAlgebra R ι₀) (X : ChordAlgebra R ι),
      K (ChordAlgebra.pull R f C * X) = K (ChordAlgebra.pull R f' C * X))
    (C : CompletedChordAlgebra R ι₀) (X : CompletedChordAlgebra R ι) (d : ℕ) :
    K (GradedCompletion.component (ChordAlgebra.degreePart R ι) d (pull R f C * X)) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R ι) d (pull R f' C * X)) := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_pull, component_pull]
  exact hK _ _

/-- A linear map that takes the same values on the products with a lower factor cabled along
`f` and along `f'` takes, degree by degree, the same values on such products of formal sums. -/
theorem map_component_mul_pull_congr (K : ChordAlgebra R ι →ₗ[R] V) {f f' : ι → Option ι₀}
    (hK : ∀ (X : ChordAlgebra R ι) (C : ChordAlgebra R ι₀),
      K (X * ChordAlgebra.pull R f C) = K (X * ChordAlgebra.pull R f' C))
    (X : CompletedChordAlgebra R ι) (C : CompletedChordAlgebra R ι₀) (d : ℕ) :
    K (GradedCompletion.component (ChordAlgebra.degreePart R ι) d (X * pull R f C)) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R ι) d (X * pull R f' C)) := by
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_pull, component_pull]
  exact hK _ _

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Let `K` be a linear map on the chord diagrams on four strands that has caps on the strands
`0, 1` and `2, 3` and a cup on the strands `1, 2`: an upper factor cabled along the two strands
of a cap, and a lower factor cabled along the two strands of the cup, may lose these two
strands.  Then, degree by degree, `K` takes the same value on an associator placed on the
strands `2, 1, 0` and on the associator placed on the strands `1, 2, 3`.  This is the pentagon
relation: `Φ^{1,2,3} * Φ^{0,(12),3} = Φ^{0,1,(23)} * Φ^{(01),2,3} * Φ^{2,1,0}`. -/
theorem map_component_pull_flip (K : ChordAlgebra R (Fin 4) →ₗ[R] V)
    (hcap01 : ∀ f : Fin 4 → Option (Fin 3), f 0 = f 1 →
      ∀ (C : ChordAlgebra R (Fin 3)) (X : ChordAlgebra R (Fin 4)),
        K (ChordAlgebra.pull R f C * X) =
          K (ChordAlgebra.pull R (fun a => if a = 0 ∨ a = 1 then none else f a) C * X))
    (hcap23 : ∀ f : Fin 4 → Option (Fin 3), f 2 = f 3 →
      ∀ (C : ChordAlgebra R (Fin 3)) (X : ChordAlgebra R (Fin 4)),
        K (ChordAlgebra.pull R f C * X) =
          K (ChordAlgebra.pull R (fun a => if a = 2 ∨ a = 3 then none else f a) C * X))
    (hcup : ∀ f : Fin 4 → Option (Fin 3), f 2 = f 1 →
      ∀ (X : ChordAlgebra R (Fin 4)) (C : ChordAlgebra R (Fin 3)),
        K (X * ChordAlgebra.pull R f C) =
          K (X * ChordAlgebra.pull R (fun a => if a = 2 ∨ a = 1 then none else f a) C))
    (h : IsAssociator R Φ) (d : ℕ) :
    K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        (pull R ![some 2, some 1, some 0, none] Φ)) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        (pull R ![none, some 0, some 1, some 2] Φ)) := by
  have pent := h.isBraidingPair.pentagon
  have hskew : pullU R ![some 2, some 1, some 0, none] h.unit =
      (pullU R ![some 0, some 1, some 2, none] h.unit)⁻¹ :=
    h.pullU_skew ![some 0, some 1, some 2, none] ![some 2, some 1, some 0, none] (by decide)
  have e : pullU R ![none, some 0, some 1, some 2] h.unit *
        pullU R ![some 0, some 1, some 1, some 2] h.unit =
      pullU R ![some 0, some 1, some 2, some 2] h.unit *
        (pullU R ![some 0, some 0, some 1, some 2] h.unit *
          pullU R ![some 2, some 1, some 0, none] h.unit) := by
    rw [hskew, ← mul_assoc, ← pent]
    group
  have e' : pull R ![none, some 0, some 1, some 2] Φ * pull R ![some 0, some 1, some 1, some 2] Φ =
      pull R ![some 0, some 1, some 2, some 2] Φ *
        (pull R ![some 0, some 0, some 1, some 2] Φ * pull R ![some 2, some 1, some 0, none] Φ) :=
    congrArg Units.val e
  have h1 : K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
      (pull R ![none, some 0, some 1, some 2] Φ * pull R ![some 0, some 1, some 1, some 2] Φ)) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        (pull R ![none, some 0, some 1, some 2] Φ)) := by
    have e1 : pull R (fun a : Fin 4 => if a = 2 ∨ a = 1 then none
        else (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) a) Φ = 1 :=
      congrArg Units.val (h.pullU_eq_one _ 1 (by decide))
    rw [map_component_mul_pull_congr K (hcup ![some 0, some 1, some 1, some 2] rfl), e1,
      mul_one]
  have h2 : K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
      (pull R ![some 0, some 1, some 2, some 2] Φ *
        (pull R ![some 0, some 0, some 1, some 2] Φ *
          pull R ![some 2, some 1, some 0, none] Φ))) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        (pull R ![some 2, some 1, some 0, none] Φ)) := by
    have e1 : pull R (fun a : Fin 4 => if a = 2 ∨ a = 3 then none
        else (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) a) Φ = 1 :=
      congrArg Units.val (h.pullU_eq_one _ 2 (by decide))
    have e2 : pull R (fun a : Fin 4 => if a = 0 ∨ a = 1 then none
        else (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) a) Φ = 1 :=
      congrArg Units.val (h.pullU_eq_one _ 0 (by decide))
    rw [map_component_pull_mul_congr K (hcap23 ![some 0, some 1, some 2, some 2] rfl), e1,
      one_mul, map_component_pull_mul_congr K (hcap01 ![some 0, some 0, some 1, some 2] rfl), e2,
      one_mul]
  rw [← h2, ← e', h1]

/-- Let `K` be a linear map on the chord diagrams on four strands that has caps on the strands
`0, 1` and `2, 3` and a cup on the strands `1, 2`, and that kills the products whose upper
factor is the chord between the strands `0` and `1`.  Then, degree by degree, `K` takes the same
value on the image of the braid `σ₁ * σ₀ * σ₁⁻¹` in the braid representation of an associator
`Φ` and on `Φ` placed on the strands `1, 2, 3`. -/
theorem map_component_left_braidRep_hump (K : ChordAlgebra R (Fin 4) →ₗ[R] V)
    (hcap01 : ∀ f : Fin 4 → Option (Fin 3), f 0 = f 1 →
      ∀ (C : ChordAlgebra R (Fin 3)) (X : ChordAlgebra R (Fin 4)),
        K (ChordAlgebra.pull R f C * X) =
          K (ChordAlgebra.pull R (fun a => if a = 0 ∨ a = 1 then none else f a) C * X))
    (hcap01' : ∀ f : Fin 4 → Option (Fin 2), f 0 = f 1 →
      ∀ (C : ChordAlgebra R (Fin 2)) (X : ChordAlgebra R (Fin 4)),
        K (ChordAlgebra.pull R f C * X) =
          K (ChordAlgebra.pull R (fun a => if a = 0 ∨ a = 1 then none else f a) C * X))
    (hcap23 : ∀ f : Fin 4 → Option (Fin 3), f 2 = f 3 →
      ∀ (C : ChordAlgebra R (Fin 3)) (X : ChordAlgebra R (Fin 4)),
        K (ChordAlgebra.pull R f C * X) =
          K (ChordAlgebra.pull R (fun a => if a = 2 ∨ a = 3 then none else f a) C * X))
    (hcup : ∀ f : Fin 4 → Option (Fin 3), f 2 = f 1 →
      ∀ (X : ChordAlgebra R (Fin 4)) (C : ChordAlgebra R (Fin 3)),
        K (X * ChordAlgebra.pull R f C) =
          K (X * ChordAlgebra.pull R (fun a => if a = 2 ∨ a = 1 then none else f a) C))
    (hchord : ∀ X : ChordAlgebra R (Fin 4),
      K (ChordAlgebra.of R (Fin 4) (Diagram.chord 0 1) * X) = 0)
    (h : IsAssociator R Φ) (d : ℕ) :
    K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        ((braidRep h 4 (σ 1 * σ 0 * (σ 1)⁻¹)).left : CompletedChordAlgebra R (Fin 4))) =
      K (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) d
        (pull R ![none, some 0, some 1, some 2] Φ)) := by
  have e2 : pullU R ![some 0, some 1, none, none] (rMatrix R (0 : Fin 2) 1) =
      rMatrix R (0 : Fin 4) 1 :=
    pullU_rMatrix_of_filter R _ (by decide) (by decide) (by decide)
  have hX : ((braidRep h 4 (σ 1 * σ 0 * (σ 1)⁻¹)).left : CompletedChordAlgebra R (Fin 4)) =
      pull R ![some 1, some 1, some 0, none] (rMatrix R (0 : Fin 2) 1).val *
        (GradedCompletion.exp (-halfChord R (0 : Fin 4) 1) *
          pull R ![some 2, some 1, some 0, none] Φ) := by
    rw [left_braidRep_hump h, e2, mul_assoc]
    rfl
  have e1 : pull R (fun a : Fin 4 => if a = 0 ∨ a = 1 then none
      else (![some 1, some 1, some 0, none] : Fin 4 → Option (Fin 2)) a)
      (rMatrix R (0 : Fin 2) 1).val = 1 :=
    congrArg Units.val (pullU_rMatrix_eq_one R _ (Or.inr (by decide)))
  rw [hX, map_component_pull_mul_congr K (hcap01' ![some 1, some 1, some 0, none] rfl), e1,
    one_mul, GradedCompletion.map_component_exp_mul K ?hy0 ?hy,
    map_component_pull_flip K hcap01 hcap23 hcup h d]
  case hy0 => rw [map_neg, component_zero_halfChord, neg_zero]
  case hy =>
    refine GradedCompletion.map_component_mul_eq_zero_of_left K (fun d hd => ?_) (fun a => ?_)
    · rw [map_neg, component_halfChord, if_neg hd, neg_zero]
    · rw [map_neg, component_halfChord, if_pos rfl, neg_mul, smul_mul_assoc, map_neg, map_smul,
        hchord, smul_zero, neg_zero]

end Rules

section Closing

variable (R : Type*) [CommRing R]

/-- An element on three strands, placed on the strands `1, 2, 3` of four strands of one circle
whose curve runs through the strands `0, 1, 2, 3` in this order, the strand `2` being turned
upside down: its closure is the closure of the element glued as a zigzag. -/
theorem ChordAlgebra.closures_glue_pull_eq_closure_zigzag {comp : Fin 4 → Fin 1}
    {o : Fin 1 → List (Fin 4)} (ho : o 0 ~r [0, 1, 2, 3]) {r : Fin 4 → Bool} (h1 : r 1 = false)
    (h2 : r 2 = true) (h3 : r 3 = false) (x : ChordAlgebra R (Fin 3)) :
    ChordAlgebra.closures R comp o (ChordAlgebra.glue R (fun s => (s, 0)) r
        (ChordAlgebra.pull R ![none, some 0, some 1, some 2] x)) =
      ChordAlgebra.closure R [0]
        (ChordAlgebra.glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false] x) := by
  set o₂ : Fin 1 → List (Fin 4) := fun _ => [0, 1, 2, 3] with ho₂
  have hmem : ∀ s i, s ∈ o₂ i ↔ comp s = i := fun s i =>
    ⟨fun _ => Subsingleton.elim _ _, fun _ => by fin_cases s <;> simp [ho₂]⟩
  have hnd : ∀ i, (o₂ i).Nodup := fun i => by decide
  have hrot : ∀ i, o₂ i ~r o i := fun i => by
    rw [Subsingleton.elim i 0]
    exact ho.symm
  have hp : Function.Injective
      (![((0 : Fin 1), 3), (0, 2), (0, 1), (0, 0)] : Fin 4 → Fin 1 × ℕ) := by decide
  have ho' : ∀ s : Fin 1, s ∈ (fun _ : Fin 1 => [(0 : Fin 1)]) ((fun _ => 0) s) := fun s => by
    simp [Subsingleton.elim s 0]
  rw [ChordAlgebra.closures_of_isRotated R hmem hnd hrot,
    ← ChordAlgebra.closures_glue_turn R hp (comp := comp) (o := o₂)
      (comp' := fun _ : Fin 1 => (0 : Fin 1)) (o' := fun _ => [0])
      (fun s => (hmem s _).mpr rfl) ho' (fun s => Subsingleton.elim _ _) ?_ r]
  · have e1 : (fun s : Fin 3 =>
        (![((0 : Fin 1), 3), (0, 2), (0, 1), (0, 0)] : Fin 4 → Fin 1 × ℕ) s.succ) =
        ![((0 : Fin 1), 2), (0, 1), (0, 0)] := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 3 => r s.succ) = ![false, true, false] := by
      funext s
      fin_cases s
      exacts [h1, h2, h3]
    rw [ChordAlgebra.closures_eq_closure R (o := fun _ : Fin 1 => [(0 : Fin 1)])
        (fun s => by simp [Subsingleton.elim s 0]),
      ChordAlgebra.glue_pull_of_injective (e := Fin.succ) (by decide) hp, e1, e2]
  · intro a b _ hab
    refine Or.inr ⟨Subsingleton.elim _ _, ?_⟩
    revert hab
    fin_cases a <;> fin_cases b <;> simp [ho₂]

end Closing

namespace Plat

open CompletedChordAlgebra Braid BraidGroup

/-- The braid word `σ₁ σ₀ σ₁⁻¹` on four strands: the plat word of the generator of the braid
group on two strands.  Its plat closure is the unknot with two maxima and two minima. -/
def humpWord : List (Fin (2 * 2 - 1) × Bool) := [(1, true), (0, true), (1, false)]

/-- The braid of the word of the hump. -/
theorem mk_humpWord : mk (2 * 2) (FreeGroup.mk humpWord) = σ 1 * σ 0 * (σ 1)⁻¹ := by
  have e : (FreeGroup.mk humpWord : FreeGroup (Fin (2 * 2 - 1))) =
      FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv]
  rfl

/-- The permutation of the braid of the hump exchanges the places `0` and `2`. -/
theorem toPerm_humpWord :
    toPerm (2 * 2) (mk (2 * 2) (FreeGroup.mk humpWord)) = Equiv.swap 0 2 := by
  rw [mk_humpWord, map_mul, map_mul, toPerm_σ, toPerm_σ, toPerm_σ_inv]
  decide

/-- The closed curve of the plat of the hump runs through the four strands: it is one circle. -/
theorem isBase_humpWord :
    IsBase (toPerm (2 * 2) (mk (2 * 2) (FreeGroup.mk humpWord))) (![0] : Fin 1 → Fin 2) := by
  rw [toPerm_humpWord]
  refine ⟨by decide, fun j => ⟨0, ?_, fun i _ => Subsingleton.elim _ _⟩⟩
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩

/-- The closed curve of the plat of the hump runs through the strands `2, 3, 0, 1`, named by
their top places, in this order. -/
theorem order_humpWord :
    order (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0 = [2, 3, 0, 1] := by
  have hp : period (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0 = 2 := by
    unfold period
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · show (rho _)^[2] _ = _
      decide
    · show ¬ (rho _ _ = _)
      decide
  unfold order edgeOrder
  rw [hp]
  decide

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The plat closure of the braid of the hump is the closure of the zigzag**, degree by
degree.  Let `Φ` be an associator.  In each degree, the closing map of the plat of the braid
`σ₁ σ₀ σ₁⁻¹` on four strands sends the image of the braid in the braid representation of `Φ`
to the class, in the space of unframed chord diagrams on one circle, of the closure of the
zigzag of `Φ`. -/
theorem kappa_component_left_braidRep_humpWord (hΦ : IsAssociator R Φ) (d : ℕ) :
    kappa R (toPerm (2 * 2) (mk (2 * 2) (FreeGroup.mk humpWord))) (![0] : Fin 1 → Fin 2)
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (2 * 2))) d
          ((braidRep hΦ (2 * 2) (mk (2 * 2) (FreeGroup.mk humpWord))).left :
            CompletedChordAlgebra R (Fin (2 * 2)))) =
      Space.toReduced R 1 (ChordAlgebra.closure R [0]
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) d (zigzag R Φ))) := by
  have hf := isBase_humpWord
  have hτ := toPerm_humpWord
  generalize toPerm (2 * 2) (mk (2 * 2) (FreeGroup.mk humpWord)) = τ at hf hτ ⊢
  subst hτ
  rw [mk_humpWord]
  have et0 : Equiv.swap (0 : Fin (2 * 2)) 2 (even 0) = 2 := by decide
  have et1 : Equiv.swap (0 : Fin (2 * 2)) 2 (odd 0) = 1 := by decide
  have h := map_component_left_braidRep_hump
    (kappa R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2))
    (fun g hg C X => kappa_cap R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0
      (g := g) hg C X)
    (fun g hg C X => kappa_cap R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0
      (g := g) hg C X)
    (fun g hg C X => kappa_cap R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 1
      (g := g) hg C X)
    (fun g hg X C => by
      have h' := kappa_cup R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0 (g := g)
        (by rw [et0, et1]; exact hg) X C
      rwa [et0, et1] at h')
    (fun X => kappa_chord_top R (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0 X)
    hΦ d
  have ho : order (Equiv.swap (0 : Fin (2 * 2)) 2) (![0] : Fin 1 → Fin 2) 0 ~r [0, 1, 2, 3] := by
    rw [order_humpWord]
    exact ⟨2, rfl⟩
  refine h.trans ?_
  rw [kappa_of_isBase R hf, component_pull,
    ChordAlgebra.closures_glue_pull_eq_closure_zigzag R ho (isUp_odd 0) (isUp_even 1)
      (isUp_odd 1)]
  unfold zigzag
  rw [component_glue]

/-- **The plat closure of the braid of the hump is the closure of the zigzag.**  For an
associator `Φ`, the plat closure of the braid word `σ₁ σ₀ σ₁⁻¹` on four strands is the image, in
the completed space of unframed chord diagrams on one circle, of the closure of the zigzag of
`Φ`. -/
theorem comb_humpWord (hΦ : IsAssociator R Φ) :
    comb hΦ humpWord (![0] : Fin 1 → Fin 2) =
      Space.Completed.toReduced R 1 (circleClosure R (zigzag R Φ)) := by
  funext d
  apply Subtype.ext
  unfold comb
  rw [kappaC_apply, Space.Completed.toReduced_apply, circleClosure_apply]
  exact kappa_component_left_braidRep_humpWord hΦ d

end Plat

end StrandChord
