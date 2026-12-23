import Canon.Lemmas.SatakeTheory.Existence.Joins.PairPositions
import Canon.Lemmas.SatakeTheory.Existence.Joins.PairStrata
import Canon.Lemmas.SatakeTheory.Existence.Joins.StratifiedMembers

/-!
# The exchange of two steps among others

The two orders in which two steps join to a step with two labels are different operations.  For a
commutative algebra over one label there is one universal image for both, with the same restriction
to disjoint labels.  Then two of any number of steps can be exchanged before they are joined.

## Main definitions and results

* `SatakeTheory.PairExchange P K`: the universal image of the value at two steps in both orders.
* `SatakeTheory.PairExchange.exists_isMap`: two of several steps are exchanged.
-/

universe w v u

open CategoryTheory LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})
  (K : SeparateTuple.{w} ⥤ 𝒳)

/-- The two orders of a join of two steps have one universal image of the value at the two steps.
Its restrictions to disjoint labels and to one label are the values of the composites. -/
structure PairExchange where
  /-- The universal image. -/
  obj : 𝒳
  /-- The join in the given order. -/
  join : K.obj (separateSteps 2) ⟶ obj
  isStronglyCocartesian_join : P.IsStronglyCocartesian (joinSteps 1 (Equiv.refl _)) join
  /-- The join in the other order. -/
  exchange : K.obj (separateSteps 2) ⟶ obj
  isHomLift_exchange : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1)) exchange
  exchange_separate (κ : obj ⟶ K.obj ⟨single ⟨1, ⊥, true⟩, fun _ => rfl⟩)
    [P.IsHomLift (separateLabels 1) κ]
    (h : join ≫ κ = K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ separateLabels 1))) :
    exchange ≫ κ = join ≫ κ
  exchange_merge (κ : obj ⟶ K.obj (separateSteps 1)) [P.IsHomLift (mergeLabels 1) κ]
    (h : join ≫ κ = K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ mergeLabels 1))) :
    exchange ≫ κ = K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1))

namespace PairExchange

variable {P K} (E : PairExchange P K)

/-- **The restrictions of the exchanged join** are the values of the composites. -/
theorem exchange_comp (hK : IsExteriorFunctor P K) {U : SeparateTuple.{w}}
    (s : single (FactorisationColour.whole 1 true) ⟶ U.obj) (κ : E.obj ⟶ K.obj U)
    [P.IsHomLift s κ] (h : E.join ≫ κ =
      K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ s))) :
    E.exchange ≫ κ = K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.swap 0 1) ≫ s)) := by
  have := E.isStronglyCocartesian_join
  have key : ∀ {V : SeparateTuple.{w}}
      (r : single (FactorisationColour.whole 1 true) ⟶ V.obj) (g : V ⟶ U), r ≫ g.hom = s →
      (∀ κ' : E.obj ⟶ K.obj V, P.IsHomLift r κ' → E.join ≫ κ' =
        K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ r)) → E.exchange ≫ κ' =
          K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.swap 0 1) ≫ r))) →
      E.exchange ≫ κ = K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.swap 0 1) ≫ s)) := by
    rintro V r g rfl hr
    let ν : separateSteps 2 ⟶ V := ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ r)
    have : P.IsHomLift (joinSteps 1 (Equiv.refl _) ≫ r) (K.map ν) := hK.isHomLift_map ν
    have := hK.isHomLift_map g
    obtain ⟨κ', ⟨hκ', e⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P
      (joinSteps 1 (Equiv.refl _)) E.join r _ rfl (K.map ν)
    obtain rfl : κ = κ' ≫ K.map g := by
      refine Functor.IsStronglyCocartesian.ext P (joinSteps 1 (Equiv.refl _)) E.join (r ≫ g.hom) ?_
      rw [h, reassoc_of% e, ← K.map_comp]
      exact congrArg K.map (ObjectProperty.hom_ext _ (Category.assoc _ _ _).symm)
    rw [← Category.assoc, hr κ' hκ' e, ← K.map_comp]
    exact congrArg K.map (ObjectProperty.hom_ext _ (Category.assoc _ _ _))
  obtain ⟨g, hg⟩ | ⟨g, hg⟩ := exists_separate_or_merge U.property s
  · refine key (V := ⟨single ⟨1, ⊥, true⟩, fun _ => rfl⟩) (separateLabels 1)
      (ObjectProperty.homMk g) hg fun κ' _ h' => (E.exchange_separate κ' h').trans (h'.trans ?_)
    rw [joinSteps_separateLabels (Equiv.refl _) (Equiv.swap 0 1)]
  · exact key (V := separateSteps 1) (mergeLabels 1) (ObjectProperty.homMk g) hg
      fun κ' _ h' => E.exchange_merge κ' h'

open StratifiedObject in
/-- **Two of some steps are exchanged** in a join of the two with the others as spectators. -/
theorem exists_isMap (E : PairExchange P K) (hP : HasMembers P) (hK : IsExteriorFunctor P K)
    (himg : HasImages P)
    {m : ℕ} {p q : Fin m} (hne : p ≠ q) {T : StratifiedObject P K (pairJoined p q)}
    {u : K.obj (separateSteps m) ⟶ T.obj}
    (hu : IsMap (ofSeparate hK.isHomLift_map (separateSteps m)) T (pairJoin hne (Equiv.refl _)) u)
    (hu' : P.IsStronglyCocartesian (pairJoin hne (Equiv.refl _)) u) :
    ∃ u', IsMap (ofSeparate hK.isHomLift_map (separateSteps m)) T
      (pairJoin hne (Equiv.swap 0 1)) u' := by
  have hT : P.obj T.obj = pairJoined p q :=
    IsHomLift.codomain_eq P (pairJoin hne (Equiv.refl _)) u
  have hS : P.obj (K.obj (separateSteps m)) = steps m :=
    IsHomLift.domain_eq P (pairJoin hne (Equiv.refl _)) u
  choose F μ hμ using fun b => himg (positionMap (pairJoined p q) b) T.obj hT
  let ε := pairEmbedding hne
  let σ : K.obj (separateSteps m) ⟶ K.obj (separateSteps 2) :=
    K.map (ObjectProperty.homMk (selectSteps ε))
  have hσ : P.IsStronglyCocartesian (selectSteps ε) σ := hK.isStronglyCocartesian_select ε
  have hj := E.isStronglyCocartesian_join
  have hσj : P.IsStronglyCocartesian (selectSteps ε ≫ joinSteps 1 (Equiv.refl _)) (σ ≫ E.join) :=
    inferInstance
  have h₀ : P.IsHomLift ((selectSteps ε ≫ joinSteps 1 (Equiv.refl _)) ≫ 𝟙 _)
      (u ≫ μ (0 : Fin (m + 1))) := by
    rw [Category.comp_id, ← pairJoin_positionMap_zero hne]
    exact comp_isHomLift hu'.toIsHomLift (hμ (0 : Fin (m + 1))).toIsHomLift
  obtain ⟨τ, hτ, e⟩ := exists_factor hσj h₀
  refine exists_isMap_of_members hP hK hS hT hμ (φ := fun b : Fin (m + 1) =>
    Fin.cases (motive := fun b => K.obj (separateSteps m) ⟶ F b) (σ ≫ E.exchange ≫ τ)
      (fun b => u ≫ μ (b.succ : Fin (m + 1))) b) (fun (b : Fin (m + 1)) => ?_)
    fun (b : Fin (m + 1)) U s κ hκ e' => ?_
  · cases b using Fin.cases with
    | zero =>
      rw [pairJoin_positionMap_zero hne, ← Category.comp_id (joinSteps 1 (Equiv.swap 0 1))]
      exact comp_isHomLift hσ.toIsHomLift (comp_isHomLift E.isHomLift_exchange hτ)
    | succ b =>
      rw [pairJoin_positionMap hne (Equiv.swap 0 1) (Equiv.refl _) (Fin.succ_ne_zero b)]
      exact comp_isHomLift hu'.toIsHomLift (hμ (b.succ : Fin (m + 1))).toIsHomLift
  · cases b using Fin.cases with
    | zero =>
      change single (FactorisationColour.whole 1 true) ⟶ U.obj at s
      have hτκ : P.IsHomLift s (τ ≫ κ) := Category.id_comp s ▸ comp_isHomLift hτ hκ
      have h := (congrArg (u ≫ ·) e').trans
        (hu.comp_restrict (positionMap (pairJoined p q) (0 : Fin (m + 1)) ≫ s))
      have hr : ∀ o, σ ≫ K.map (ObjectProperty.homMk (joinSteps 1 o ≫ s)) =
          K.map (ObjectProperty.homMk
            (pairJoin hne o ≫ positionMap (pairJoined p q) (0 : Fin (m + 1)) ≫ s)) := fun o =>
        (K.map_comp _ _).symm.trans (congrArg K.map (ObjectProperty.hom_ext _
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s)
            (pairJoin_positionMap_zero hne o).symm).trans (Category.assoc _ _ _)))))
      have hj' : E.join ≫ τ ≫ κ =
          K.map (ObjectProperty.homMk (joinSteps 1 (Equiv.refl _) ≫ s)) := by
        refine eq_of_factor hσ (comp_isHomLift hj.toIsHomLift hτκ) (hK.isHomLift_map _) ?_
        refine Eq.trans ?_ (h.trans (hr _).symm)
        exact (Category.assoc σ E.join (τ ≫ κ)).symm.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) e).trans (Category.assoc _ _ _)))
      have h' := E.exchange_comp hK s (τ ≫ κ) hj'
      refine Eq.trans ?_ (hr (Equiv.swap 0 1))
      exact ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (Category.assoc _ _ _))).trans
        (congrArg (σ ≫ ·) h')
    | succ b =>
      have h := hu.comp_restrict (positionMap (pairJoined p q) (b.succ : Fin (m + 1)) ≫ s)
      refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) e').trans (h.trans ?_))
      refine congrArg (fun r => K.map (ObjectProperty.homMk r)) ?_
      rw [← Category.assoc, pairJoin_positionMap hne _ (Equiv.swap 0 1) (Fin.succ_ne_zero b),
        Category.assoc]

end PairExchange

end SatakeTheory
