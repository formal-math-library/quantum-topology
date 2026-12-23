/-
Resolution moduli spaces made with the left pair, and their Khovanov spectra.
-/
import Canon.Lemmas.StatementNotions.ResolutionFlow.Exists
import Canon.Lemmas.StatementNotions.ResolutionFlow.SpectrumLeft

/-!
# Resolution moduli spaces made with the left pair

Lipshitz and Sarkar also make the moduli spaces of resolution configurations with the left pair in
the ladybug matching.  Seen from the other side of the plane they are the spaces made with the right
pair.  The Khovanov spectra made with the left pair belong to the flow category made of them.

## Main definitions

* `StatementNotions.ResolutionSpaces.IsModuliLeft M`: moduli spaces made with the left pair.

## Main results

* `StatementNotions.exists_isModuliLeft`: every link diagram has such spaces.
* `StatementNotions.exists_isFlowSpectrumLeft_iff_moduli`: their Khovanov spectra.
-/

open CategoryTheory Topology Diagram KhovanovB Finset

namespace StatementNotions

variable {D : PD} {o : D.Orientation} {J : Set ℤ}

section TurnOver

/-- The circles of a configuration, as circles of the diagram turned over. -/
def cutCircleTurnOver (v u w : D.State) : CutCircle D v u w ≃ CutCircle D.turnOver v u w :=
  (D.turnOverCircle w).subtypeEquiv fun Z => by
    constructor
    · rintro ⟨c, i, hc, rfl⟩
      exact ⟨c, -i, hc, (D.turnOverCircle_dartCircle w (c, i)).symm⟩
    · rintro ⟨c, i, hc, h⟩
      refine ⟨c, -i, hc, (D.turnOverCircle w).injective ?_⟩
      rw [D.turnOverCircle_dartCircle, ← h]
      simp [PD.turnOverDart]

/-- Turning a diagram over keeps the order of labelled resolution configurations. -/
theorem Precedes.turnOver {y x : EnhancedState D} (h : Precedes y x) :
    Precedes y.turnOver x.turnOver :=
  Relation.ReflTransGen.lift EnhancedState.turnOver
    (fun y x h => (differentialCoeff_turnOver D x y).trans_ne h) _ _ h

/-- The order is that of the diagram turned over. -/
theorem Precedes.turnBack {y x : EnhancedState D.turnOver} (h : Precedes y x) :
    Precedes ((turnOverState D).symm y) ((turnOverState D).symm x) :=
  Relation.ReflTransGen.lift (turnOverState D).symm (fun y x h => by
    have e := differentialCoeff_turnOver D ((turnOverState D).symm x) ((turnOverState D).symm y)
    have h' (x : EnhancedState D.turnOver) : ((turnOverState D).symm x).turnOver = x :=
      (turnOverState D).apply_symm_apply x
    rw [h', h'] at e
    exact e.symm.trans_ne h) _ _ h

namespace DecoratedConfiguration

/-- A decorated resolution configuration, as one of the diagram turned over. -/
def turnOver (K : DecoratedConfiguration D) : DecoratedConfiguration D.turnOver where
  bottom := K.bottom
  top := K.top
  y Z := K.y ((cutCircleTurnOver _ _ _).symm Z)
  x Z := K.x ((cutCircleTurnOver _ _ _).symm Z)
  exists_precedes := by
    obtain ⟨Y, X, hY, hX, h⟩ := K.exists_precedes
    exact ⟨_, _, funext fun Z => congrFun hY ((cutCircleTurnOver _ _ _).symm Z),
      funext fun Z => congrFun hX ((cutCircleTurnOver _ _ _).symm Z), h.turnOver⟩

/-- A labelled resolution configuration between the ends, for the diagram turned over. -/
def Between.turnOver {K : DecoratedConfiguration D} (E : K.Between) : K.turnOver.Between where
  state := E.state
  z Z := E.z ((cutCircleTurnOver _ _ _).symm Z)
  exists_precedes := by
    obtain ⟨Y, Z, X, hY, hZ, hX, h₁, h₂⟩ := E.exists_precedes
    exact ⟨_, _, _, funext fun C => congrFun hY ((cutCircleTurnOver _ _ _).symm C),
      funext fun C => congrFun hZ ((cutCircleTurnOver _ _ _).symm C),
        funext fun C => congrFun hX ((cutCircleTurnOver _ _ _).symm C), h₁.turnOver, h₂.turnOver⟩

/-- The labelled resolution configurations between the ends are those of the diagram turned over. -/
theorem Between.turnOver_bijective (K : DecoratedConfiguration D) :
    Function.Bijective (Between.turnOver (K := K)) := by
  constructor
  · rintro ⟨s, z, hz⟩ ⟨s', z', hz'⟩ e
    obtain ⟨rfl, e⟩ := Between.mk.inj e
    obtain rfl : z = z' :=
      (cutCircleTurnOver K.bottom K.top s).symm.surjective.injective_comp_right (eq_of_heq e)
    rfl
  · rintro ⟨s, z, Y, Z, X, hY, hZ, hX, h₁, h₂⟩
    have h {w : D.State} {L : D.turnOver.Circle w → Bool} {l : CutCircle D K.bottom K.top w → Bool}
        (h : ∀ C : CutCircle D.turnOver K.bottom K.top w,
          L C.1 = l ((cutCircleTurnOver _ _ _).symm C))
        (C : CutCircle D K.bottom K.top w) : (turnOverLabel D w).symm L C.1 = l C :=
      (h (cutCircleTurnOver _ _ _ C)).trans (congrArg l (Equiv.symm_apply_apply _ C))
    refine ⟨⟨s, fun C => z (cutCircleTurnOver _ _ _ C), (turnOverLabel D _).symm Y,
      (turnOverLabel D _).symm Z, (turnOverLabel D _).symm X, funext (h (congrFun hY)),
        funext fun C => congrFun hZ (cutCircleTurnOver _ _ _ C), funext (h (congrFun hX)),
          h₁.turnBack, h₂.turnBack⟩, ?_⟩
    have e : (fun C => z (cutCircleTurnOver K.bottom K.top s
        ((cutCircleTurnOver K.bottom K.top s).symm C))) = z :=
      funext fun C => congrArg z (Equiv.apply_symm_apply _ C)
    simp only [Between.turnOver]
    congr 1

end DecoratedConfiguration

end TurnOver

namespace ResolutionSpaces

/-- The spaces are **resolution moduli spaces made with the left pair**: the conditions are those on
resolution moduli spaces, with the left pair in the ladybug matching. -/
structure IsModuliLeft (M : ResolutionSpaces D) : Prop extends M.IsCubical where
  /-- Over a ladybug configuration, two composites that are the ends of one interval have equal
  labels on every two circles that the left pair matches. -/
  label_eq {s : D.State} {a b : D.Crossing} (hs : IsLadybug D s a b) {w : D.Circle s → Bool}
    {l : D.Circle (Function.update s a true) → Bool}
    {l' : D.Circle (Function.update s b true) → Bool}
    {m : D.Circle (Function.update (Function.update s a true) b true) → Bool}
    (h₁ : Precedes ⟨s, w⟩ ⟨_, l⟩) (h₂ : Precedes ⟨_, l⟩ ⟨_, m⟩) (h₁' : Precedes ⟨s, w⟩ ⟨_, l'⟩)
    (h₂' : Precedes ⟨_, l'⟩ ⟨_, m⟩) (f : M.Space h₂.configuration) (g : M.Space h₁.configuration)
    (f' : M.Space h₂'.configuration) (g' : M.Space h₁'.configuration)
    (h : connectedComponent (M.comp (h₁.between h₂) f g) =
      connectedComponent (M.comp (h₁'.between h₂') f' g'))
    {Z : D.Circle (Function.update s a true)} {Z' : D.Circle (Function.update s b true)}
    (hZ : LadybugMatchedLeft D s a b Z Z') : l Z = l' Z'

/-- The spaces of the diagram turned over, as spaces of the diagram. -/
def turnBack (M : ResolutionSpaces D.turnOver) : ResolutionSpaces D where
  Space K := M.Space K.turnOver
  topologicalSpace K := M.topologicalSpace K.turnOver
  toCube f := M.toCube f
  comp E := M.comp E.turnOver
  toCube_comp E := M.toCube_comp E.turnOver
  id h := M.id h.turnOver
  id_comp h h' := M.id_comp h.turnOver h'.turnOver
  comp_id h h' := M.comp_id h.turnOver h'.turnOver
  assoc h₁ h₂ h₃ := M.assoc h₁.turnOver h₂.turnOver h₃.turnOver

/-- The moduli spaces of the diagram turned over are those made with the left pair. -/
theorem IsModuli.turnBack {M : ResolutionSpaces D.turnOver} (hM : M.IsModuli) :
    M.turnBack.IsModuliLeft where
  compactSpace K := hM.compactSpace K.turnOver
  continuous_comp E := hM.continuous_comp E.turnOver
  existsUnique_comp {K} f w g h e := by
    have hb := DecoratedConfiguration.Between.turnOver_bijective K
    obtain ⟨⟨E, p⟩, hp, hu⟩ := hM.existsUnique_comp (K := K.turnOver) f g h e
    obtain ⟨E, rfl⟩ := hb.2 E
    refine ⟨⟨E, p⟩, hp, ?_⟩
    rintro ⟨E', p'⟩ hp'
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (hu ⟨E'.turnOver, p'⟩ hp')
    obtain rfl := hb.1 h₁
    obtain rfl := eq_of_heq h₂
    rfl
  isCoveringMap K := hM.isCoveringMap K.turnOver
  card_space {K} hK := hM.card_space (K := K.turnOver) hK
  label_eq {s a b} hs {w l l' m} h₁ h₂ h₁' h₂' f g f' g' h {Z Z'} hZ := by
    have key := (hM.isFlowInterval hs.1 hs.2.1 hs.2.2.1 h₁.turnOver h₂.turnOver h₁'.turnOver
      h₂'.turnOver f g f' g' h).2.2.2 ((isLadybug_turnOver_iff D s a b).2 hs) _ _
        ((ladybugMatched_turnOver_iff D s a b Z Z').2 hZ)
    rwa [turnOverLabel_turnOverCircle, turnOverLabel_turnOverCircle] at key

/-- The flow category made of moduli spaces with the left pair is a Khovanov flow category of the
diagram turned over. -/
theorem IsModuliLeft.isKhovanovFlowCategory {M : ResolutionSpaces D} (hM : M.IsModuliLeft) :
    IsKhovanovFlowCategory D.turnOver o.turnOver J (M.toCubeFunctor o J)
      ((Equiv.refl _).trans (turnOverGenerator D o J)) := by
  refine hM.isCubicalFlowCategory.isKhovanovFlowCategory_turnOver (fun _ => rfl)
    (fun x y c => hM.hom_edge) fun s a b hs x z z' y l l' f g f' g' hx hz hz' hy h Z Z' hZ => ?_
  have hc : f' ≫ g' ∈ connectedComponent (f ≫ g) := h.symm ▸ mem_connectedComponent
  have key := connectedComponent_eq
    ((homHomeomorph (f ≫ g).1.down).continuous.mapsTo_connectedComponent (f ≫ g) hc)
  obtain ⟨⟨sx, m⟩, hxJ⟩ := x
  obtain ⟨z, hzJ⟩ := z
  obtain ⟨z', hzJ'⟩ := z'
  obtain ⟨⟨sy, w⟩, hyJ⟩ := y
  obtain rfl : sy = s := hy
  obtain rfl : sx = _ := hx
  obtain rfl : z = _ := hz
  obtain rfl : z' = _ := hz'
  exact hM.label_eq hs g.1.down f.1.down g'.1.down f'.1.down f.2 g.2 f'.2 g'.2 key hZ

end ResolutionSpaces

/-- **Resolution moduli spaces made with the left pair exist.** -/
theorem exists_isModuliLeft (D : PD) (o : D.Orientation) :
    ∃ M : ResolutionSpaces D, M.IsModuliLeft := by
  obtain ⟨M, hM⟩ := exists_isModuli D.turnOver o.turnOver
  exact ⟨M.turnBack, hM.turnBack⟩

/-- **The Khovanov spectra made with the left pair are those that Lipshitz and Sarkar make from
resolution moduli spaces.** Let `M` be resolution moduli spaces made with the left pair, and let
`C_K` be the flow category that is made of them. The flow category of every Khovanov functor made
with the left pair is isomorphic to `C_K` over the cube flow category. A formal suspension is stably
equivalent to a Khovanov spectrum made with the left pair if and only if it is stably equivalent to
a framed realisation of `C_K`, desuspended once for every negative crossing. -/
theorem exists_isFlowSpectrumLeft_iff_moduli {M : ResolutionSpaces D} (hM : M.IsModuliLeft) :
    (∀ F, IsBurnsideFunctorLeft D o J F → ∃ G : FlowCategory F ⥤ M.FlowCategory o J,
      Function.Bijective G.obj ∧ (∀ x y, IsHomeomorph fun f : x ⟶ y => G.map f) ∧
        G ⋙ M.toCubeFunctor o J = FlowCategory.toCube F) ∧
      ∀ X : FormalSuspension.{0}, (∃ Y, IsFlowSpectrumLeft D o J Y ∧ X.StablyEquivalent Y) ↔
        ∃ Y, IsCoverRealization (M.toCubeFunctor o J) Y ∧
          X.StablyEquivalent (Y.suspend (-(univ.filter fun c => D.sign o c = -1).card)) := by
  have h := hM.isKhovanovFlowCategory (o := o) (J := J)
  refine ⟨fun F hF => ?_, fun X => ?_⟩
  · obtain ⟨e, h'⟩ := exists_isKhovanovFlowCategory_toCube
      ((isBurnsideFunctorLeft_iff_turnOver D o J F).1 hF)
    exact h'.exists_bijective h
  · simpa only [isFlowSpectrumLeft_iff_turnOver, PD.turnOver_sign] using
      h.exists_isFlowSpectrum_iff X

end StatementNotions
