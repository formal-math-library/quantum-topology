import Canon.Other.Proofs.Lemmas.LinkHomology.Reflection
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorUnique
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# The left pair of the ladybug matching

Turning a diagram over exchanges left and right and changes nothing else, so the Khovanov
functors of the left pair are those of the right pair of the diagram turned over.
-/

noncomputable section

namespace Canon

namespace LinkHomology

variable (D : LinkDiagram)

theorem reflectSlots_mem_ladybugSlots_not (P : Bool) (i : Fin D.numCrossings)
    (s : Fin D.numCrossings × Fin 4) :
    D.reflectSlots D.isPositive s ∈ ladybugSlots (!P) i ↔ s ∈ ladybugSlots P i := by
  obtain ⟨c, s⟩ := s
  rw [UnorientedDiagram.reflectSlots_apply]
  cases P <;> cases hp : D.isPositive c <;> by_cases hc : c = i <;>
    simp [ladybugSlots, hc] <;> revert s <;> decide

variable {D}

theorem quantumDegree_reflectGenerator (g : KhovanovGenerator D.toUnorientedDiagram) :
    KhovanovGenerator.quantumDegree (D := D.turnedOver)
      (reflectGenerator D.toUnorientedDiagram D.isPositive g) = g.quantumDegree :=
  congrArg (fun q : ℤ => q + D.numPositive - 2 * D.numNegative)
    (bracketDegree_reflectGenerator D.toUnorientedDiagram D.isPositive g)

theorem khovanovDifferential_reflectGenerator (hD : D.IsPlanar)
    (g k : KhovanovGenerator D.toUnorientedDiagram) :
    khovanovDifferential ℤ D.turnedOver
        (Pi.single (reflectGenerator D.toUnorientedDiagram D.isPositive g) 1)
        (reflectGenerator D.toUnorientedDiagram D.isPositive k) =
      khovanovDifferential ℤ D (Pi.single g 1) k := by
  exact (bracketDifferential_single (0 : ℤ) 0 _ _).trans
    ((differentialCoeff_reflectGenerator D.toUnorientedDiagram D.isPositive (0 : ℤ) 0 hD g k).trans
      (bracketDifferential_single (0 : ℤ) 0 g k).symm)

theorem isLadybug_turnedOver_iff (B : Finset (Fin D.numCrossings)) (i i' : Fin D.numCrossings) :
    IsLadybug D.turnedOver.toUnorientedDiagram B i i' ↔ IsLadybug D.toUnorientedDiagram B i i' := by
  let U := D.toUnorientedDiagram
  let σ := U.reflectSlots D.isPositive
  let T : ∀ B : Finset (Fin D.numCrossings), Fin D.numCrossings × Fin 4 →
      (U.turnedOver D.isPositive).Circle B :=
    fun B x => (U.turnedOver D.isPositive).circleThrough B x
  let S : ∀ B : Finset (Fin D.numCrossings), Fin D.numCrossings × Fin 4 → U.Circle B :=
    fun B x => U.circleThrough B x
  have hσ : ∀ B x y, T B (σ x) = T B (σ y) ↔ S B x = S B y :=
    circleThrough_turnedOver_eq_iff U D.isPositive
  -- at a crossing with the `0`-smoothing the two arcs pass through slots `0` and `2`
  have hpair : ∀ (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings), c ∉ B →
      ((T B (c, 0) = T B (σ (c, 0)) ∧ T B (c, 2) = T B (σ (c, 2))) ∨
      (T B (c, 0) = T B (σ (c, 2)) ∧ T B (c, 2) = T B (σ (c, 0)))) := by
    intro B c _
    exact turnedOver_marked_pair U D.isPositive c B
  show i ≠ i' ∧ i ∉ B ∧ i' ∉ B ∧
      T B (i, 2) = T B (i, 0) ∧ T B (i', 0) = T B (i, 0) ∧ T B (i', 2) = T B (i, 0) ∧
      T (insert i B) (i', 0) ≠ T (insert i B) (i', 2) ↔
    i ≠ i' ∧ i ∉ B ∧ i' ∉ B ∧
      S B (i, 2) = S B (i, 0) ∧ S B (i', 0) = S B (i, 0) ∧ S B (i', 2) = S B (i, 0) ∧
      S (insert i B) (i', 0) ≠ S (insert i B) (i', 2)
  refine and_congr_right fun hne => and_congr_right fun hi => and_congr_right fun hi' => ?_
  have hi'' : i' ∉ insert i B := by simp [hne.symm, hi']
  rcases hpair B i hi with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases hpair B i' hi' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
    rcases hpair (insert i B) i' hi'' with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩ <;>
    rw [a₁, a₂, b₁, b₂, c₁, c₂, hσ, hσ, hσ, Ne, hσ, Ne] <;>
    generalize S B (i, 0) = x₀ <;> generalize S B (i, 2) = x₂ <;>
    generalize S B (i', 0) = y₀ <;> generalize S B (i', 2) = y₂ <;>
    generalize S (insert i B) (i', 0) = z₀ <;> generalize S (insert i B) (i', 2) = z₂ <;>
    grind

/-- The Khovanov functors of a pair on the diagram turned over are those of the other pair. -/
theorem isKhovanovFunctor_turnedOver_iff (hD : D.IsPlanar) {J : Set ℤ}
    {F : BurnsideCubeFunctor D.numCrossings} {P : Bool} :
    IsKhovanovFunctor D.turnedOver J F P ↔ IsKhovanovFunctor D J F (!P) := by
  let U := D.toUnorientedDiagram
  let G := reflectGenerator U D.isPositive
  have hsub : ∀ (v : CubeVertex D.numCrossings) (g : KhovanovGenerator U),
      g.state = vertexState v ∧ KhovanovGenerator.quantumDegree (D := D) g ∈ J ↔
        (G g).state = vertexState v ∧ KhovanovGenerator.quantumDegree (D := D.turnedOver) (G g) ∈ J
            :=
    fun v g => by rw [quantumDegree_reflectGenerator]; rfl
  let E : ∀ v : CubeVertex D.numCrossings, {g : KhovanovGenerator U //
        g.state = vertexState v ∧ KhovanovGenerator.quantumDegree (D := D) g ∈ J} ≃
      {g : KhovanovGenerator D.turnedOver.toUnorientedDiagram //
        g.state = vertexState v ∧ KhovanovGenerator.quantumDegree (D := D.turnedOver) g ∈ J} :=
    fun v => G.subtypeEquiv (hsub v)
  have hlabel : ∀ (g : KhovanovGenerator U) (s : Fin D.numCrossings × Fin 4),
      (G g).label (D.turnedOver.circleThrough (G g).state (U.reflectSlots D.isPositive s)) =
        g.label (U.circleThrough g.state s) :=
    fun g s => reflectGenerator_label U D.isPositive g s
  have hback : ∀ v z, G ((E v).symm z).1 = z.1 := fun v z =>
    congrArg Subtype.val ((E v).apply_symm_apply z)
  constructor
  · rintro ⟨gen, hedge, hface⟩
    refine ⟨fun v => (gen v).trans (E v).symm, fun u v h hc x y => ?_, ?_⟩
    · refine (hedge u v h hc x y).trans (if_congr (Iff.of_eq (congrArg (· ≠ 0) ?_)) rfl rfl)
      have key := khovanovDifferential_reflectGenerator hD ((E v).symm (gen v y)).1
        ((E u).symm (gen u x)).1
      exact (congrArg₂ (fun a b => khovanovDifferential ℤ D.turnedOver (Pi.single a 1) b)
        (hback v (gen v y)) (hback u (gen u x))).symm.trans key
    · intro u v v' w huv hvw huv' hv'w i i' hv hv' hu hlad p q hpq s hs
      have hs' : U.reflectSlots D.isPositive s ∈ ladybugSlots P i := by
        rwa [← reflectSlots_mem_ladybugSlots_not D (!P) i s,
          Bool.not_not] at hs
      have key := hface u v v' w huv hvw huv' hv'w i i' hv hv' hu
        ((isLadybug_turnedOver_iff _ i i').2 hlad) p q hpq _ hs'
      have hL : ∀ (v : CubeVertex D.numCrossings) (x : F.obj v),
          ((E v).symm (gen v x)).1.label (U.circleThrough ((E v).symm (gen v x)).1.state s) =
            (gen v x).1.label (D.turnedOver.circleThrough (gen v x).1.state
              (U.reflectSlots D.isPositive s)) := fun v x =>
        (hlabel _ s).symm.trans
            (congrArg (fun z : KhovanovGenerator D.turnedOver.toUnorientedDiagram =>
          z.label (D.turnedOver.circleThrough z.state (U.reflectSlots D.isPositive s)))
            (hback v (gen v x)))
      exact (hL _ _).trans (key.trans (hL _ _).symm)
  · rintro ⟨gen, hedge, hface⟩
    refine ⟨fun v => (gen v).trans (E v), fun u v h hc x y => ?_, ?_⟩
    · exact (hedge u v h hc x y).trans (if_congr (Iff.of_eq (congrArg (· ≠ 0)
        (khovanovDifferential_reflectGenerator hD (gen v y).1 (gen u x).1).symm)) rfl rfl)
    · intro u v v' w huv hvw huv' hv'w i i' hv hv' hu hlad p q hpq s hs
      obtain ⟨s, rfl⟩ := (U.reflectSlots D.isPositive).surjective s
      have hs' : s ∈ ladybugSlots (!P) i := by
        have := reflectSlots_mem_ladybugSlots_not D (!P) i s
        rw [Bool.not_not] at this
        exact this.1 hs
      have key := hface u v v' w huv hvw huv' hv'w i i' hv hv' hu
        ((isLadybug_turnedOver_iff (D := D) _ i i').1 hlad) p q hpq _ hs'
      exact (hlabel _ s).trans (key.trans (hlabel _ s).symm)

/-- Every planar diagram has a Khovanov functor of either pair on each set of quantum degrees. -/
theorem exists_isKhovanovFunctor_pair (hD : D.IsPlanar) (J : Set ℤ) :
    ∀ P, ∃ F : BurnsideCubeFunctor D.numCrossings, IsKhovanovFunctor D J F P
  | false => exists_isKhovanovFunctor hD J
  | true =>
    let ⟨F, hF⟩ := exists_isKhovanovFunctor (D := D.turnedOver)
      (hD.turnedOver D.toUnorientedDiagram D.isPositive) J
    ⟨F, (isKhovanovFunctor_turnedOver_iff hD).1 hF⟩

/-- Any two Khovanov functors of a planar diagram on the same degrees and for the same pair are
isomorphic. -/
theorem nonempty_iso_of_isKhovanovFunctor_pair (hD : D.IsPlanar) {J : Set ℤ}
    {F F' : BurnsideCubeFunctor D.numCrossings} : ∀ {P}, IsKhovanovFunctor D J F P →
      IsKhovanovFunctor D J F' P → Nonempty (BurnsideCubeFunctor.Iso F F')
  | false => nonempty_iso_of_isKhovanovFunctor hD
  | true => fun hF hF' => nonempty_iso_of_isKhovanovFunctor (D := D.turnedOver)
      (hD.turnedOver D.toUnorientedDiagram D.isPositive)
      ((isKhovanovFunctor_turnedOver_iff hD).2 hF) ((isKhovanovFunctor_turnedOver_iff hD).2 hF')

end LinkHomology

end Canon

end
