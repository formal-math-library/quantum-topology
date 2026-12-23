import Canon.Lemmas.SatakeTheory.Existence.OneLabelTriples
import Canon.Lemmas.SatakeTheory.Existence.Representations.PairTensor
import Canon.Lemmas.SatakeTheory.Existence.Representations.OverSteps

/-!
# The monoidal functor of tuples of representations

A functor over the operators from tuples of complexes of representations over steps, that keeps
universal maps, gives a monoidal functor from representations to the objects over one label.

## Main definition

* `SatakeTheory.StepTuple.oneLabelFunctor`
-/

universe v w u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad MonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple
open scoped TensorProduct
open LanglandsTheory.UnitAssociative (steps stepsMap stepsMap_comp all surjective_all joinFirst
  joinLast surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

namespace StepTuple

/-- The position of a single step. -/
theorem map_singleStep {p : ℕ} (i : Fin p) :
    FactorisationOperad.toFinPtd.map (singleStep.{w} i) = FinPtd.rho.{w} p i := by
  refine funext fun a => Option.ext fun b => (index_selectSteps.{w} _).trans ?_
  change Fin p at a
  change Fin 1 at b
  change i = a ↔ (if a = i then some 0 else none) = some b
  split_ifs with h
  · exact iff_of_true h.symm (congrArg some (Subsingleton.elim _ _))
  · exact iff_of_false (fun e => h e.symm) fun e => nomatch e

/-- A representation over one step. -/
abbrev ofRep (V : FDComod.{u, u} k H) : StepTuple k H := ⟨vectorTuple fun _ : Fin 1 => V⟩

/-- Several representations over steps. -/
abbrev ofReps {p : ℕ} (V : Fin p → FDComod.{u, u} k H) : StepTuple k H := ⟨vectorTuple V⟩

/-- A member of several representations. -/
def member {p : ℕ} (V : Fin p → FDComod.{u, u} k H) (i : Fin p) : ofReps V ⟶ ofRep (V i) where
  operation := singleStep i
  map := projHom (fun a => degreeZero (V a)) i
  index_eq := map_singleStep.{u + 1} i

/-- The first member of a pair. -/
abbrev first (V W : FDComod.{u, u} k H) : ofReps ![V, W] ⟶ ofRep V := member ![V, W] 0

/-- The second member of a pair. -/
abbrev second (V W : FDComod.{u, u} k H) : ofReps ![V, W] ⟶ ofRep W := member ![V, W] 1

/-- A map of representations over one step. -/
@[simps]
def mapRep {V W : FDComod.{u, u} k H} (f : V ⟶ W) : ofRep V ⟶ ofRep W where
  operation := 𝟙 _
  map := mapVectors f
  index_eq := rfl

/-- The tensor product of a pair of representations. -/
@[simps]
def mul (V W : FDComod.{u, u} k H) : ofReps ![V, W] ⟶ ofRep (V ⊗ W) where
  operation := convolveSteps 1
  map := multiply V W
  index_eq := funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The positions of a member of a map. -/
theorem indexHom_of_operation {T : StepTuple k H} {V : FDComod.{u, u} k H} {p : ℕ}
    {g : steps.{u + 1} T.tuple.index.card ⟶ steps p} {x : T ⟶ ofRep V} {i : Fin p}
    (hx : x.operation = g ≫ singleStep i) : x.map.1.indexHom =
      (g.index : T.tuple.index ⟶ FinPtd.of.{u} p) ≫ FinPtd.rho.{u} p i := by
  have h := x.index_eq.symm.trans ((congrArg FactorisationOperad.toFinPtd.map hx).trans
    ((FactorisationOperad.toFinPtd.map_comp _ _).trans
      (congrArg (FactorisationOperad.toFinPtd.map g ≫ ·) (map_singleStep.{u + 1} i))))
  exact h

/-- **A map to a pair** is given by its members. -/
theorem exists_toPair {T : StepTuple k H} {V W : FDComod.{u, u} k H}
    (g : steps.{u + 1} T.tuple.index.card ⟶ steps 2) (x : T ⟶ ofRep V) (y : T ⟶ ofRep W)
    (hx : x.operation = g ≫ singleStep 0) (hy : y.operation = g ≫ singleStep 1) :
    ∃ h : T ⟶ ofReps ![V, W], h.operation = g ∧ h ≫ first V W = x ∧ h ≫ second V W = y := by
  obtain ⟨h, ⟨hI, hm⟩, -⟩ := existsUnique_comp_projHom (b := T.tuple)
    (fun a => degreeZero (![V, W] a)) g.index (Fin.cons x.map (Fin.cons y.map finZeroElim))
    (Fin.forall_fin_two.2 ⟨indexHom_of_operation hx, indexHom_of_operation hy⟩)
  exact ⟨⟨g, h, hI.symm⟩, rfl, Hom.ext hx.symm (hm 0), Hom.ext hy.symm (hm 1)⟩

/-- The vector that a map to a representation gives. -/
def value {p : ℕ} {V : Fin p → FDComod.{u, u} k H} {W : FDComod.{u, u} k H} (x : ofReps V ⟶ ofRep W)
    (v : ∀ a, (V a).carrier) : W.carrier :=
  onVectors x.map v 0

variable {p : ℕ} {U : Fin p → FDComod.{u, u} k H} {V V' W W' : FDComod.{u, u} k H}

/-- Maps to a representation agree if their operations and their values do. -/
theorem hom_ext_value {x y : ofReps U ⟶ ofRep V} (h : x.operation = y.operation)
    (h' : ∀ u, value x u = value y u) : x = y :=
  Hom.ext h (vectorTuple_hom_ext (x.index_eq.symm.trans ((congrArg _ h).trans y.index_eq))
    fun u => funext fun j => (Subsingleton.elim 0 j) ▸ h' u)

theorem value_comp_mapRep (x : ofReps U ⟶ ofRep V) (f : V ⟶ W) (u : ∀ a, (U a).carrier) :
    value (x ≫ mapRep f) u = FDComod.Hom.toLinearMap f (value x u) :=
  congrFun (onVectors_comp x.map (mapVectors f) u) 0

theorem value_comp_mul (h : ofReps U ⟶ ofReps ![V, W]) (u : ∀ a, (U a).carrier) :
    value (h ≫ mul V W) u = value (h ≫ first V W) u ⊗ₜ[k] value (h ≫ second V W) u := by
  have h₀ : value (h ≫ first V W) u = onVectors h.map u 0 :=
    congrFun (onVectors_comp h.map (projHom (fun a => degreeZero (![V, W] a)) 0) u) 0
  have h₁ : value (h ≫ second V W) u = onVectors h.map u 1 :=
    congrFun (onVectors_comp h.map (projHom (fun a => degreeZero (![V, W] a)) 1) u) 0
  rw [h₀, h₁]
  exact congrFun (onVectors_comp h.map (multiply V W) u) 0

/-- The tensor product of a pair is natural. -/
theorem exists_map_pair (f : V ⟶ V') (g : W ⟶ W') :
    ∃ h : ofReps ![V, W] ⟶ ofReps ![V', W'], h.operation = 𝟙 _ ∧
      h ≫ first V' W' = first V W ≫ mapRep f ∧ h ≫ second V' W' = second V W ≫ mapRep g ∧
        h ≫ mul V' W' = mul V W ≫ mapRep (f ⊗ₘ g) := by
  obtain ⟨h, ho, h₁, h₂⟩ := exists_toPair (𝟙 _) (first V W ≫ mapRep f) (second V W ≫ mapRep g)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨h, ho, h₁, h₂, hom_ext_value ?_ fun v => ?_⟩
  · exact (congrArg (· ≫ convolveSteps 1) ho).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · rw [value_comp_mul, h₁, h₂, value_comp_mapRep, value_comp_mapRep, value_comp_mapRep]
    rfl

/-- The tensor product of a triple is associative. -/
theorem exists_triple (U V W : FDComod.{u, u} k H) :
    ∃ (a : ofReps ![U, V, W] ⟶ ofReps ![U, V]) (b : ofReps ![U, V, W] ⟶ ofReps ![V, W])
      (l : ofReps ![U, V, W] ⟶ ofReps ![U ⊗ V, W]) (r : ofReps ![U, V, W] ⟶ ofReps ![U, V ⊗ W]),
      (a.operation = firstSteps 2 ∧ b.operation = lastSteps 2 ∧
        l.operation = stepsMap joinFirst surjective_joinFirst ∧
        r.operation = stepsMap joinLast surjective_joinLast) ∧
      (a ≫ first U V = member _ 0 ∧ a ≫ second U V = member _ 1 ∧ b ≫ first V W = member _ 1 ∧
        b ≫ second V W = member _ 2) ∧
      (l ≫ first (U ⊗ V) W = a ≫ mul U V ∧ l ≫ second (U ⊗ V) W = b ≫ second V W ∧
        r ≫ first U (V ⊗ W) = a ≫ first U V ∧ r ≫ second U (V ⊗ W) = b ≫ mul V W) ∧
      l ≫ mul (U ⊗ V) W ≫ mapRep (α_ U V W).hom = r ≫ mul U (V ⊗ W) := by
  let m₀ : ofReps ![U, V, W] ⟶ ofRep U := member _ 0
  let m₁ : ofReps ![U, V, W] ⟶ ofRep V := member _ 1
  let m₂ : ofReps ![U, V, W] ⟶ ofRep W := member _ 2
  have e₀ : m₀.operation = firstSteps 2 ≫ singleStep 0 :=
    (selectSteps_singleStep Fin.castSuccEmb 0).symm
  have e₁ : m₁.operation = firstSteps 2 ≫ singleStep 1 :=
    (selectSteps_singleStep Fin.castSuccEmb 1).symm
  have e₁' : m₁.operation = lastSteps 2 ≫ singleStep 0 :=
    (selectSteps_singleStep (Fin.succEmb 2) 0).symm
  have e₂ : m₂.operation = lastSteps 2 ≫ singleStep 1 :=
    (selectSteps_singleStep (Fin.succEmb 2) 1).symm
  obtain ⟨a, ha, a₁, a₂⟩ := exists_toPair _ m₀ m₁ e₀ e₁
  obtain ⟨b, hb, b₁, b₂⟩ := exists_toPair _ m₁ m₂ e₁' e₂
  have l₁ : (a ≫ mul U V).operation = stepsMap joinFirst surjective_joinFirst ≫ singleStep 0 :=
    (congrArg (· ≫ convolveSteps 1) ha).trans joinFirst_singleStep_zero.symm
  have l₂ : (b ≫ second V W).operation =
      stepsMap joinFirst surjective_joinFirst ≫ singleStep 1 :=
    (congrArg Hom.operation b₂).trans joinFirst_singleStep_one.symm
  have r₁ : (a ≫ first U V).operation = stepsMap joinLast surjective_joinLast ≫ singleStep 0 :=
    (congrArg Hom.operation a₁).trans joinLast_singleStep_zero.symm
  have r₂ : (b ≫ mul V W).operation = stepsMap joinLast surjective_joinLast ≫ singleStep 1 :=
    (congrArg (· ≫ convolveSteps 1) hb).trans joinLast_singleStep_one.symm
  obtain ⟨l, hl, l₁, l₂⟩ := exists_toPair _ _ _ l₁ l₂
  obtain ⟨r, hr, r₁, r₂⟩ := exists_toPair _ _ _ r₁ r₂
  refine ⟨a, b, l, r, ⟨ha, hb, hl, hr⟩, ⟨a₁, a₂, b₁, b₂⟩, ⟨l₁, l₂, r₁, r₂⟩, hom_ext_value ?_
    fun v => ?_⟩
  · have e := (stepsMap_comp joinFirst surjective_joinFirst (all 2) (surjective_all 1)).trans
      (stepsMap_comp joinLast surjective_joinLast (all 2) (surjective_all 1)).symm
    exact (congrArg (fun f => f ≫ convolveSteps 1 ≫ 𝟙 _) hl).trans (Eq.trans
      (by rw [Category.comp_id, e]) (congrArg (fun f => f ≫ convolveSteps 1) hr).symm)
  · rw [← Category.assoc, value_comp_mapRep, value_comp_mul, value_comp_mul, l₁, l₂, r₁, r₂,
      value_comp_mul, value_comp_mul, a₁, a₂, b₁, b₂]
    rfl

/-- Representations over one step. -/
@[simps]
def ofRepFunctor : FDComod.{u, u} k H ⥤ StepTuple k H where
  obj := ofRep
  map := mapRep
  map_id V := hom_ext_value (U := fun _ : Fin 1 => V) rfl fun _ => rfl
  map_comp {V _ _} f g := hom_ext_value (U := fun _ : Fin 1 => V) (Category.comp_id _).symm
    fun u => (value_comp_mapRep (U := fun _ : Fin 1 => V) (mapRep f) g u).symm

theorem isStronglyCocartesian_member {p : ℕ} (V : Fin p → FDComod.{u, u} k H) (i : Fin p) :
    (toFinPtd k H).IsStronglyCocartesian ((toFinPtd k H).map (member V i).map) (member V i).map :=
  isStronglyCocartesian_projHom (fun a => degreeZero (V a)) i

variable {𝒳 : Type w} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (hP : HasStepTuples P) (Φ : StepTuple k H ⥤ 𝒳)
  (hΦ : ∀ {X Y : StepTuple k H} (f : X ⟶ Y), P.IsHomLift f.operation (Φ.map f))
  (hΦc : ∀ {X Y : StepTuple k H} (f : X ⟶ Y), (toFinPtd k H).IsStronglyCocartesian
    ((toFinPtd k H).map f.map) f.map → P.IsStronglyCocartesian f.operation (Φ.map f))

include hΦc in
theorem isStronglyCocartesian_first (V W : FDComod.{u, u} k H) :
    P.IsStronglyCocartesian (firstSteps 1) (Φ.map (first V W)) :=
  firstSteps_one ▸ hΦc _ (isStronglyCocartesian_member _ 0)

include hΦc in
theorem isStronglyCocartesian_second (V W : FDComod.{u, u} k H) :
    P.IsStronglyCocartesian (lastSteps 1) (Φ.map (second V W)) :=
  lastSteps_one ▸ hΦc _ (isStronglyCocartesian_member _ 1)

include hP hΦ hΦc in
/-- A choice of two members is universal. -/
theorem isStronglyCocartesian_toPair {h : ofReps U ⟶ ofReps ![V, W]}
    {g : steps.{u + 1} p ⟶ steps 2} (ho : h.operation = g)
    (h₁ : (toFinPtd k H).IsStronglyCocartesian ((toFinPtd k H).map (h ≫ first V W).map)
      (h ≫ first V W).map)
    (h₂ : (toFinPtd k H).IsStronglyCocartesian ((toFinPtd k H).map (h ≫ second V W).map)
      (h ≫ second V W).map) : P.IsStronglyCocartesian g (Φ.map h) := by
  subst ho
  have := isStronglyCocartesian_first Φ hΦc V W
  have := isStronglyCocartesian_second Φ hΦc V W
  have := hΦ h
  have e₁ : P.IsStronglyCocartesian (h.operation ≫ firstSteps 1) (Φ.map h ≫ Φ.map (first V W)) := by
    rw [← Φ.map_comp, firstSteps_one]
    exact hΦc _ h₁
  have e₂ : P.IsStronglyCocartesian (h.operation ≫ lastSteps 1) (Φ.map h ≫ Φ.map (second V W)) := by
    rw [← Φ.map_comp, lastSteps_one]
    exact hΦc _ h₂
  exact hP.isStronglyCocartesian_pair (Φ.map (first V W)) (Φ.map (second V W)) h.operation _

/-- **The monoidal functor of tuples of representations.** -/
def oneLabelFunctor : OneLabelFunctor (FDComod.{u, u} k H) P :=
  hP.oneLabelFunctor (ofRepFunctor ⋙ Φ) (fun f => hΦ (mapRep f)) (fun V W => Φ.obj (ofReps ![V, W]))
    (fun V W => Φ.map (first V W)) (fun V W => Φ.map (second V W))
    (isStronglyCocartesian_first Φ hΦc) (isStronglyCocartesian_second Φ hΦc)
    (fun V W => Φ.map (mul V W)) (fun V W => hΦc (mul V W) (isStronglyCocartesian_multiply V W))
    (fun f g => by
      obtain ⟨h, ho, h₁, h₂, h₃⟩ := exists_map_pair f g
      refine ⟨Φ.map h, ho ▸ hΦ h, ?_, ?_, ?_⟩
      · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₁).trans (Φ.map_comp _ _))
      · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₂).trans (Φ.map_comp _ _))
      · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₃).trans (Φ.map_comp _ _)))
    fun U V W => by
      obtain ⟨a, b, l, r, ⟨ha, hb, hl, hr⟩, ⟨a₁, a₂, b₁, b₂⟩, ⟨l₁, l₂, r₁, r₂⟩, h⟩ :=
        exists_triple U V W
      have key : ∀ {X Y Y' Z : StepTuple k H} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z},
          f ≫ g = f' ≫ g' → Φ.map f ≫ Φ.map g = Φ.map f' ≫ Φ.map g' := fun h => by
        rw [← Φ.map_comp, h, Φ.map_comp]
      refine ⟨Φ.obj (ofReps ![U, V, W]), Φ.map a, Φ.map b, Φ.map l, Φ.map r,
        isStronglyCocartesian_toPair hP Φ hΦ hΦc ha
          (a₁ ▸ isStronglyCocartesian_member _ 0) (a₂ ▸ isStronglyCocartesian_member _ 1),
        isStronglyCocartesian_toPair hP Φ hΦ hΦc hb
          (b₁ ▸ isStronglyCocartesian_member _ 1) (b₂ ▸ isStronglyCocartesian_member _ 2),
        hl ▸ hΦ l, hr ▸ hΦ r, key (a₂.trans b₁.symm), key l₁, key l₂, key r₁, key r₂, ?_⟩
      exact (congrArg (Φ.map l ≫ ·) (Φ.map_comp _ _).symm).trans (key h)

end StepTuple

end SatakeTheory
