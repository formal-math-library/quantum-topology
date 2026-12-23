import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowClasses

/-!
# Classes of sheaves at test points

A sheaf over a tuple of colours has classes at its positions at test points, which move along maps
of test points.  Arrows of sheaves take classes to classes and respect these maps.

## Main definitions

* `SatakeTheory.MovesTo`: moving a class of a sheaf along a map of test points.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

/-- The image of an identity may be left out. -/
theorem CategoryTheory.Functor.map_id_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {c : C} {d : D} (g : F.obj c ⟶ d) : F.map (𝟙 c) ≫ g = g := by
  rw [F.map_id, Category.id_comp]

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {R S U : O}
  {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))
  (A B C : SheafHo ω β)

/-- Moving a class of a sheaf at a position along a map of test points. -/
def MovesTo {a : Fin (π.obj R).card} {z z' : T} (u : z ⟶ z') {g : o.obj z ⟶ operationAt (𝟙 R) a}
    {g' : o.obj z' ⟶ operationAt (𝟙 R) a} (w : o.map u ≫ g' = g) (ξ ξ' : ClassTuple k) : Prop :=
  ∃ (s : partPoints ω (ComposableArrows.mk₀ R) ⟶ moduleFamily k)
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₀ R) s),
    (A.as.as : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) =
      ⟨ComposableArrows.mk₀ R, s, hs⟩ ∧
      Takes (testEdge hG s (pointMap (x := levelPart (ComposableArrows.mk₀ R) 0 a) u w)) ξ ξ'

/-- A class of a sheaf at a position at a test point. -/
def IsClassAt {a : Fin (π.obj R).card} {z : T} (g : o.obj z ⟶ operationAt (𝟙 R) a)
    (ξ : ClassTuple k) : Prop :=
  ∃ (s : partPoints ω (ComposableArrows.mk₀ R) ⟶ moduleFamily k)
    (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₀ R) s),
    (A.as.as : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) =
      ⟨ComposableArrows.mk₀ R, s, hs⟩ ∧
      ξ.vertex = s.app _ (testPart hG ⟨z, levelPart (ComposableArrows.mk₀ R) 0 a, g⟩).point

variable {A B C}

/-- The identity of a test point keeps classes. -/
theorem takes_pointMap_id {n : ℕ} {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ moduleFamily k}
    {z : T} {x : SubOperation π σ} {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x}
    (w : o.map (𝟙 z) ≫ g = g) {ξ : ClassTuple k}
    (h : ξ.vertex = s.app _ (testPart hG ⟨z, x, g⟩).point) :
    Takes (testEdge hG s (pointMap (𝟙 z) w)) ξ ξ := by
  refine (takes_congr ?_).1 (takes_id h)
  let c : PartTest o σ := ⟨z, x, g⟩
  refine (SSet.σ_naturality_apply (testPoints hG _ ≫ s) 0 (nerveEquiv.symm c)).symm.trans ?_
  exact congrArg ((testPoints hG _ ≫ s).app _) (nerve.σ₀_mk₀_eq c)

section Moves

variable {a : Fin (π.obj R).card} {z z' z'' : T} {u : z ⟶ z'} {v : z' ⟶ z''}
  {g : o.obj z ⟶ operationAt (𝟙 R) a} {g' : o.obj z' ⟶ operationAt (𝟙 R) a}
  {g'' : o.obj z'' ⟶ operationAt (𝟙 R) a} {w : o.map u ≫ g' = g} {w' : o.map v ≫ g'' = g'}
  {ξ ξ' η η' θ : ClassTuple k}

variable {hG}

theorem MovesTo.source (h : MovesTo hG A u w ξ η) : IsClassAt hG A g ξ := by
  obtain ⟨s, hs, hA, h⟩ := h
  exact ⟨s, hs, hA, h.source⟩

theorem MovesTo.target (h : MovesTo hG A u w ξ η) : IsClassAt hG A g' η := by
  obtain ⟨s, hs, hA, h⟩ := h
  exact ⟨s, hs, hA, h.target⟩

/-- The map to the position may be replaced by an equal one. -/
theorem MovesTo.of_eq (h : MovesTo hG A u w ξ η) {g₁ : o.obj z ⟶ operationAt (𝟙 R) a}
    (w₁ : o.map u ≫ g' = g₁) : MovesTo hG A u w₁ ξ η := by
  subst w w₁
  exact h

/-- All classes move along maps of test points. -/
theorem IsClassAt.exists_movesTo (h : IsClassAt hG A g ξ) (u : z ⟶ z') (w : o.map u ≫ g' = g) :
    ∃ η, MovesTo hG A u w ξ η := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨η, hη⟩ := exists_takes (testEdge hG s
    (pointMap (x := levelPart (ComposableArrows.mk₀ R) 0 a) u w)) h
  exact ⟨η, s, hs, hA, hη⟩

/-- A class moves to one class. -/
theorem MovesTo.unique (h : MovesTo hG A u w ξ η) (h' : MovesTo hG A u w ξ η') : η = η' := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨s', hs', hA', h'⟩ := h'
  have := hA.symm.trans hA'
  cases this
  exact h.unique h'

/-- The identity keeps classes. -/
theorem IsClassAt.movesTo_id (h : IsClassAt hG A g ξ) {g₁ : o.obj z ⟶ operationAt (𝟙 R) a}
    (w : o.map (𝟙 z) ≫ g₁ = g) : MovesTo hG A (𝟙 z) w ξ ξ := by
  obtain rfl := (o.map_id_comp g₁).symm.trans w
  obtain ⟨s, hs, hA, h⟩ := h
  exact ⟨s, hs, hA, takes_pointMap_id hG w h⟩

variable [Algebra ℚ k]

/-- Classes move along composites. -/
theorem MovesTo.comp (h : MovesTo hG A u w ξ η) (h' : MovesTo hG A v w' η θ)
    (w'' : o.map (u ≫ v) ≫ g'' = g) : MovesTo hG A (u ≫ v) w'' ξ θ := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨s', hs', hA', h'⟩ := h'
  have := hA.symm.trans hA'
  cases this
  let x := levelPart (ComposableArrows.mk₀ R) 0 a
  have key := takes_testEdge_comp hG hs (f := pointMap (x := x) u w) (g := pointMap (x := x) v w')
    (Or.inl rfl) h h'
  rw [show pointMap u w ≫ pointMap v w' = pointMap (x := x) (u ≫ v) w'' from
    CommaMorphism.ext rfl (Category.comp_id _)] at key
  exact ⟨s, hs, hA, key⟩

/-- Where a class moves to along the second of two maps is seen along the composite. -/
theorem MovesTo.of_comp (h : MovesTo hG A u w ξ η) {x : z ⟶ z''} {wx : o.map x ≫ g'' = g}
    (h' : MovesTo hG A x wx ξ θ) (e : u ≫ v = x) (w' : o.map v ≫ g'' = g') :
    MovesTo hG A v w' η θ := by
  obtain ⟨θ', hθ⟩ := h.target.exists_movesTo v w'
  subst e
  rwa [(h.comp hθ wx).unique h'] at hθ

omit [Algebra ℚ k] in
/-- Signs of classes move. -/
theorem MovesTo.smul (h : MovesTo hG A u w ξ η) (n : ℤ) :
    MovesTo hG A u w (ξ.smul n.negOnePow) (η.smul n.negOnePow) := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨x, rfl, -⟩ := id h
  refine ⟨s, hs, hA, h.signs (fun _ => n) fun q => ?_⟩
  obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs (f := pointMap (x := levelPart
    (ComposableArrows.mk₀ R) 0 a) u w) rfl q
  rw [hp, Finset.sum_singleton]

omit [Algebra ℚ k] in
/-- Classes keep their degrees when they move. -/
theorem MovesTo.degree_iff (h : MovesTo hG A u w ξ η) {m : ℤ} :
    (∀ q, (η.cls q).1 = m) ↔ ∀ p, (ξ.cls p).1 = m := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨x, rfl, -⟩ := id h
  let f : (⟨z, levelPart (ComposableArrows.mk₀ R) 0 a, g⟩ : PartTest o (ComposableArrows.mk₀ R)) ⟶
    ⟨z', levelPart (ComposableArrows.mk₀ R) 0 a, g'⟩ := pointMap u w
  refine ⟨fun hm p => ?_, fun hm => h.degree fun q => ?_⟩
  · obtain ⟨q, hq⟩ := exists_indexHom_testEdge_eq hG hs (f := f) (valuePosition_mem hG hs _ p)
      (positionMap_le_refl _)
    exact degree_eq_of_takes hG hs (f := f) rfl h hm hq
  · obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs (f := f) rfl q
    rw [hp, Finset.sum_singleton]
    exact hm p

/-- **Where the algebra stays the same** every class comes from one class. -/
theorem IsClassAt.existsUnique_movesTo {α : nerve T ⟶ DGAlgebra k}
    (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α) (hu : KeepsAlgebra α u)
    (h : IsClassAt hG A g' η) (w : o.map u ≫ g' = g) : ∃! ξ, MovesTo hG A u w ξ η := by
  obtain ⟨s, hs, hA, h⟩ := h
  obtain ⟨ξ, hξ, hξ'⟩ := existsUnique_takes hG hs hα (f := pointMap (x := levelPart
    (ComposableArrows.mk₀ R) 0 a) u w) rfl hu (fun p => exists_indexHom_testEdge_eq hG hs
      (valuePosition_mem hG hs _ p) (positionMap_le_refl _)) h
  refine ⟨ξ, ⟨s, hs, hA, hξ⟩, fun ξ' ⟨s', hs', hA', h'⟩ => ?_⟩
  have := hA.symm.trans hA'
  cases this
  exact hξ' _ h'

end Moves

/-- Values of objects of the family only depend on the object. -/
theorem takes_pointMap_congr {σ σ' : ComposableArrows O 0} {s : partPoints ω σ ⟶ moduleFamily k}
    {s' : partPoints ω σ' ⟶ moduleFamily k} {hs hs'}
    (h : (⟨σ, s, hs⟩ : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) = ⟨σ', s', hs'⟩)
    {a : Fin (π.obj (σ.obj 0)).card} {a' : Fin (π.obj (σ'.obj 0)).card} (ha : a ≍ a') {z z' : T}
    (u : z ⟶ z') {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (levelPart σ 0 a)}
    {g₁ : o.obj z' ⟶ (SubOperation.toOperation σ).obj (levelPart σ 0 a)} {w : o.map u ≫ g₁ = g}
    {g' : o.obj z ⟶ (SubOperation.toOperation σ').obj (levelPart σ' 0 a')}
    {g₁' : o.obj z' ⟶ (SubOperation.toOperation σ').obj (levelPart σ' 0 a')}
    {w' : o.map u ≫ g₁' = g'} (hg : g₁ ≍ g₁') {ξ ξ' : ClassTuple k} :
    Takes (testEdge hG s (pointMap u w)) ξ ξ' ↔ Takes (testEdge hG s' (pointMap u w')) ξ ξ' := by
  cases h
  cases ha
  cases hg
  subst w w'
  rfl

/-- Sheaves over a tuple are sections over it. -/
theorem exists_vertexSection
    (hA : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj A = R) :
    ∃ (s : partPoints ω (ComposableArrows.mk₀ R) ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) (ComposableArrows.mk₀ R) s),
      (A.as.as : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌) =
        ⟨ComposableArrows.mk₀ R, s, hs⟩ := by
  obtain ⟨x, rfl⟩ : ∃ x, HomotopyCategory.mk x = A := ⟨A.as.as, rfl⟩
  obtain ⟨σ₀, s₀, hs₀⟩ := x
  obtain ⟨R', rfl⟩ := σ₀.mk₀_surjective
  obtain rfl : R' = R := hA
  exact ⟨s₀, hs₀, rfl⟩

/-- An arrow represented by an edge is over its operator. -/
theorem IsRepresentedBy.obj_source {f : R ⟶ S} {φ : A ⟶ B} {s hs}
    (h : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩) :
    (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj A = R := by
  obtain ⟨e, he, -⟩ := h
  exact congrArg (fun x : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌ => x.1.obj 0)
    (e.src_eq.symm.trans (congrArg _ he))

theorem IsRepresentedBy.obj_target {f : R ⟶ S} {φ : A ⟶ B} {s hs}
    (h : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩) :
    (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj B = S := by
  obtain ⟨e, he, -⟩ := h
  exact congrArg (fun x : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌ => x.1.obj 0)
    (e.tgt_eq.symm.trans (congrArg _ he))

/-- Moving a class at an input of an arrow. -/
theorem movesTo_source_iff {f : R ⟶ S} {φ : A ⟶ B} {s hs}
    (h : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩) {a : Fin (π.obj R).card} {z z' : T}
    (u : z ⟶ z') {g : o.obj z ⟶ operationAt (𝟙 R) a} {g' : o.obj z' ⟶ operationAt (𝟙 R) a}
    (w : o.map u ≫ g' = g) {ξ ξ' : ClassTuple k} :
    MovesTo hG A u w ξ ξ' ↔ Takes (testEdge hG s
      (pointMap (x := levelPart (ComposableArrows.mk₁ f) 0 a) u w)) ξ ξ' := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_vertexSection h.obj_source
  obtain ⟨e, he, -⟩ := h
  have hA : (correspondenceFamily ω β (moduleFamilyProj k)).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩ =
    A.as.as := (congrArg _ he.symm).trans e.src_eq
  refine Iff.trans ?_
    (takes_testEdge_restrict hG s (SimplexCategory.δ (n := 0) 1).toOrderHom (pointMap
      (x := levelPart ((ComposableArrows.mk₁ f).whiskerLeft
        (SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor) 0 a) u w))
  exact ⟨fun ⟨_, _, h₁, h⟩ =>
      (takes_pointMap_congr hG (h₁.symm.trans hA.symm) HEq.rfl u HEq.rfl).1 h,
    fun h => ⟨s₀, hs₀, h₀, (takes_pointMap_congr hG (h₀.symm.trans hA.symm) HEq.rfl u HEq.rfl).2 h⟩⟩

/-- Moving a class at an output of an arrow. -/
theorem movesTo_target_iff {f : R ⟶ S} {φ : A ⟶ B} {s hs}
    (h : IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩) {b : Fin (π.obj S).card} {z z' : T}
    (u : z ⟶ z') {g : o.obj z ⟶ operationAt (𝟙 S) b} {g' : o.obj z' ⟶ operationAt (𝟙 S) b}
    (w : o.map u ≫ g' = g) {ξ ξ' : ClassTuple k} :
    MovesTo hG B u w ξ ξ' ↔ Takes (testEdge hG s
      (pointMap (x := levelPart (ComposableArrows.mk₁ f) 1 b) u w)) ξ ξ' := by
  obtain ⟨s₀, hs₀, h₀⟩ := exists_vertexSection h.obj_target
  obtain ⟨e, he, -⟩ := h
  have hB : (correspondenceFamily ω β (moduleFamilyProj k)).δ 0 ⟨ComposableArrows.mk₁ f, s, hs⟩ =
    B.as.as := (congrArg _ he.symm).trans e.tgt_eq
  refine Iff.trans ?_
    (takes_testEdge_restrict hG s (SimplexCategory.δ (n := 0) 0).toOrderHom (pointMap
      (x := levelPart ((ComposableArrows.mk₁ f).whiskerLeft
        (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor) 0 b) u w))
  exact ⟨fun ⟨_, _, h₁, h⟩ =>
      (takes_pointMap_congr hG (h₁.symm.trans hB.symm) HEq.rfl u HEq.rfl).1 h,
    fun h => ⟨s₀, hs₀, h₀, (takes_pointMap_congr hG (h₀.symm.trans hB.symm) HEq.rfl u HEq.rfl).2 h⟩⟩

section Arrows

variable {hG} {f : R ⟶ S} {φ : A ⟶ B} {b : Fin (π.obj S).card} {z z' : T}
  {g : o.obj z ⟶ operationAt f b} {ξ ξ' : Fin (π.obj R).card → ClassTuple k} {η η' : ClassTuple k}

/-- Values of arrows are taken at classes. -/
theorem ArrowValue.isClassAt_input (h : ArrowValue hG f φ b g ξ η) {a : Fin (π.obj R).card}
    (ha : positionMap π f a = some b) : IsClassAt hG A (g ≫ toInputAt ha) (ξ a) := by
  obtain ⟨s, hs, hφ, ζ, hin, -⟩ := h
  exact ((movesTo_source_iff hG hφ (𝟙 z) (o.map_id_comp _)).2
    (takes_pointMap_id hG (o.map_id_comp _) (hin a ha).target)).source

/-- Values of arrows are classes. -/
theorem ArrowValue.isClassAt_output (h : ArrowValue hG f φ b g ξ η) :
    IsClassAt hG B (g ≫ toOutput f b) η := by
  obtain ⟨s, hs, hφ, ζ, -, hout⟩ := h
  exact ((movesTo_target_iff hG hφ (𝟙 z) (o.map_id_comp _)).2
    (takes_pointMap_id hG (o.map_id_comp _) hout.target)).source

variable [Algebra ℚ k]

/-- **Values of arrows move along maps of test points.** -/
theorem ArrowValue.map (h : ArrowValue hG f φ b g ξ η) {g' : o.obj z' ⟶ operationAt f b}
    (u : z ⟶ z') (w : o.map u ≫ g' = g)
    (hξ : ∀ a (ha : positionMap π f a = some b), MovesTo hG A u (g := g ≫ toInputAt ha)
      (g' := g' ≫ toInputAt ha) (by rw [← Category.assoc, w]) (ξ a) (ξ' a))
    (hη : MovesTo hG B u (g := g ≫ toOutput f b) (g' := g' ≫ toOutput f b)
      (by rw [← Category.assoc, w]) η η') : ArrowValue hG f φ b g' ξ' η' := by
  obtain ⟨s, hs, hφ, h⟩ := h
  exact ⟨s, hs, hφ, h.map hG (Fin.zero_le 1) hs u w
    (fun a ha => (movesTo_source_iff hG hφ u _).1 (hξ a ha)) ((movesTo_target_iff hG hφ u _).1 hη)⟩

omit [Algebra ℚ k] in
/-- **Signs of the classes at the inputs** come out of the value. -/
theorem ArrowValue.signs (h : ArrowValue hG f φ b g ξ η) (e : Fin (π.obj R).card → ℤ) :
    ArrowValue hG f φ b g (fun a => (ξ a).smul (e a).negOnePow)
      (η.smul (∑ a with positionMap π f a = some b, e a).negOnePow) := by
  obtain ⟨s, hs, hφ, h⟩ := h
  exact ⟨s, hs, hφ, h.signs hG hs (Fin.zero_le 1) e⟩

omit [Algebra ℚ k] in
/-- The sign of the class at a single input is that of the value. -/
theorem ArrowValue.smul (h : ArrowValue hG f φ b g ξ η) {a₀ : Fin (π.obj R).card}
    (ha : ∀ a, positionMap π f a = some b ↔ a = a₀) (n : ℤ) :
    ArrowValue hG f φ b g (fun a => (ξ a).smul n.negOnePow) (η.smul n.negOnePow) := by
  have := h.signs fun _ => n
  rwa [show ({a | positionMap π f a = some b} : Finset _) = {a₀} by ext a; simp [ha],
    Finset.sum_singleton] at this

omit [Algebra ℚ k] in
/-- **The degree of a value** is the sum of the degrees at the inputs. -/
theorem ArrowValue.degree (h : ArrowValue hG f φ b g ξ η) {e : Fin (π.obj R).card → ℤ}
    (he : ∀ a, positionMap π f a = some b → ∀ p, ((ξ a).cls p).1 = e a) (q) :
    (η.cls q).1 = ∑ a with positionMap π f a = some b, e a := by
  obtain ⟨s, hs, hφ, h⟩ := h
  exact h.degree hG hs (Fin.zero_le 1) he q

omit [Algebra ℚ k] in
/-- Values of arrows only depend on the classes at the inputs. -/
theorem ArrowValue.congr (h : ArrowValue hG f φ b g ξ η)
    (hξ : ∀ a, positionMap π f a = some b → ξ a = ξ' a) : ArrowValue hG f φ b g ξ' η := by
  obtain ⟨s, hs, hφ, ζ, hin, hout⟩ := h
  exact ⟨s, hs, hφ, ζ, fun a ha => hξ a ha ▸ hin a ha, hout⟩

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] {α : nerve T ⟶ DGAlgebra k}
  (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α)

include hα

/-- **Arrows have values** at all classes. -/
theorem exists_arrowValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    (hξ : ∀ a (ha : positionMap π f a = some b), IsClassAt hG A (g ≫ toInputAt ha) (ξ a)) :
    ∃ η, ArrowValue hG f φ b g ξ η := by
  obtain ⟨s, hs, hφ⟩ := exists_isRepresentedBy (f := f) φ
  obtain ⟨η, hη, -⟩ := existsUnique_isValue hG hs hα (i := 0) (j := 1) (Fin.zero_le 1) (b := b)
    (g := g) (ξ := ξ) fun a ha => ((movesTo_source_iff hG hφ (𝟙 z) (o.map_id_comp _)).1
      ((hξ a ha).movesTo_id (o.map_id_comp _))).source
  exact ⟨η, s, hs, hφ, hη⟩

/-- **Values of values are values of composites**, with the sign of regrouping. -/
theorem ArrowValue.comp {f' : S ⟶ U} {f'' : R ⟶ U} (w : f ≫ f' = f'') {ψ : B ⟶ C}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f' ψ]
    {c : Fin (π.obj U).card} {g : o.obj z ⟶ operationAt f'' c}
    {η : Fin (π.obj S).card → ClassTuple k} {θ : ClassTuple k}
    (hη : ∀ b (hb : positionMap π f' b = some c),
      ArrowValue hG f φ b (g ≫ toFirst w hb) ξ (η b))
    (hθ : ArrowValue hG f' ψ c (g ≫ toSecond w c) η θ) {e : Fin (π.obj R).card → ℤ}
    (he : ∀ a, positionMap π f'' a = some c → ∀ p, ((ξ a).cls p).1 = e a) :
    ArrowValue hG f'' (φ ≫ ψ) c g ξ (θ.smul (crossing (positionMap π f)
      ({a | positionMap π f'' a = some c} : Finset _) e).negOnePow) := by
  subst w
  obtain ⟨θ', h⟩ := exists_arrowValue (f := f ≫ f') (φ := φ ≫ ψ) (g := g) (ξ := ξ) hα fun a ha => by
    obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 ((positionMap_comp π f f' a).symm.trans ha)
    rw [← toFirst_toInputAt rfl hb hb' ha, ← Category.assoc]
    exact (hη b hb').isClassAt_input hb
  obtain ⟨η', hη', h'⟩ := h.exists_comp hG rfl he
  have := (h'.congr fun b hb => (hη' b hb).unique hG hα (hη b hb)).unique hG hα hθ
  rw [← this, ClassTuple.smul_smul, Int.units_mul_self, ClassTuple.smul_one]
  exact h

end Arrows

end SatakeTheory
