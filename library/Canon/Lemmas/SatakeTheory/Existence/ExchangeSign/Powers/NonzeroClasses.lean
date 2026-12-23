import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotInjective
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.SpanValues

/-!
# Values of operators on non-zero classes

If the move of the level at a test point is slot injective in the degrees of one total, an operator
takes non-zero classes of these degrees at the inputs to a non-zero class at the output.

## Main definitions and results

* `SatakeTheory.ClassTuple.IsNonzero`: classes that are zero at no position.
* `SatakeTheory.IsValue.isNonzero`: values of operators on non-zero classes.
* `SatakeTheory.MovesTo.isNonzero`: non-zero classes of sheaves along maps of test points.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

section Edges

variable {k : Type u} [CommRing k] {a b : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b}
  {ξ η : ClassTuple k}

/-- Classes that are zero at no position. -/
def ClassTuple.IsNonzero (ξ : ClassTuple k) : Prop :=
  ∀ p, (ξ.cls p).2 ≠ 0

/-- An edge that is slot injective in the degrees of one total keeps non-zero classes of these
degrees non-zero. -/
theorem Takes.isNonzero_of_isSlotInjective {N : ℤ}
    (H : ∀ i e, ∑ c, e c = N → IsSlotInjective (levelEdgeMap f) i e) (h : Takes f ξ η)
    (hN : ∑ p, (ξ.cls p).1 = N) (hξ : ξ.IsNonzero) : η.IsNonzero := by
  obtain ⟨x, rfl, rfl⟩ := h
  choose e y hy using fun c => (x c).exists_eq_mk
  obtain rfl := funext hy
  intro q hq
  replace hq : (degreeValue (levelEdgeMap f) q fun c => DegreeClass.mk (y c)).2 = 0 := hq
  rw [degreeValue_mk] at hq
  obtain ⟨c, -, hc⟩ := H q e hN y
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hq))
  exact hξ c ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hc))

/-- An edge has the value zero at the image of a zero. -/
theorem Takes.exists_eq_zero {x : ∀ p, VertexClass a p} (h : Takes f ⟨a, x⟩ η) {p q}
    (hq : (levelEdgeMap f).indexHom p = some q) (hp : (x p).2 = 0) : ∃ q, (η.cls q).2 = 0 := by
  obtain ⟨_, h₁, rfl⟩ := h
  cases h₁
  exact ⟨q, classValue_eq_zero _ _ (mem_fibre.2 hq) hp⟩

/-- Signs keep non-zero classes. -/
theorem ClassTuple.isNonzero_smul {s : ℤˣ} : (ξ.smul s).IsNonzero ↔ ξ.IsNonzero :=
  ⟨fun h p hp => h p ((smul_eq_zero_iff_eq s).2 hp),
    fun h p hp => h p ((smul_eq_zero_iff_eq s).1 hp)⟩

end Edges

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {σ : ComposableArrows O n} {k : Type u} [CommRing k]
  {s : partPoints ω σ ⟶ moduleFamily k} {β : W ⟶ DGAlgebra k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {i j : Fin (n + 1)} (hij : i ≤ j)
  {b : Fin (π.obj (σ.obj j)).card} {z : T}
  {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
  {ξ : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η ζ : ClassTuple k}

include hs in
/-- Classes with non-zero values are not zero, if no position gets lost. -/
theorem Takes.isNonzero_source {c c' : PartTest o σ} {f : c ⟶ c'}
    (h : Takes (testEdge hG s f) ζ η) (hη : η.IsNonzero)
    (hf : ∀ a ∈ c.right.leaves, ∃ b ∈ c'.right.leaves,
      positionMap π (σ.map (homOfLE f.right.level_le)) a = some b) : ζ.IsNonzero := by
  obtain ⟨x, rfl, -⟩ := id h
  intro p hp
  obtain ⟨b, hb, e⟩ := hf _ (valuePosition_mem hG hs _ p)
  obtain ⟨q, hq⟩ := exists_indexHom_testEdge_eq hG hs hb e
  obtain ⟨q', hq'⟩ := h.exists_eq_zero hq hp
  exact hη q' hq'

include hs in
/-- Classes at the whole of an operation that are non-zero at all inputs are non-zero. -/
theorem isNonzero_of_inputs
    (hζ : ζ.vertex = s.app _ (testPart hG ⟨z, intervalPart σ hij b, g⟩).point)
    (hin : ∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b),
      Takes (testEdge hG s (shrink (g := g) (atInput hij ha) rfl)) ζ (ξ a))
    (hξ : ∀ a, positionMap π (σ.map (homOfLE hij)) a = some b → (ξ a).IsNonzero) :
    ζ.IsNonzero := by
  obtain ⟨_, x⟩ := ζ
  subst hζ
  intro p hp
  have ha := SubOperation.mem_leaves.1 (valuePosition_mem hG hs _ p)
  let f := shrink (g := g) (atInput hij ha) rfl
  obtain ⟨q, hq⟩ := exists_indexHom_testEdge_eq hG hs (f := f)
    (SubOperation.mem_leaves.2 (positionMap_le_refl _)) (positionMap_le_refl _)
  obtain ⟨q', hq'⟩ := (hin _ ha).exists_eq_zero hq hp
  exact hξ _ ha q' hq'

variable [Algebra ℚ k] {R : nerve T ⟶ DGAlgebra k}
  (hR : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ R)

include hs hR in
/-- Where the level and the algebra stay the same non-zero classes have non-zero values. -/
theorem isNonzero_of_level {c c' : PartTest o σ} {f : c ⟶ c'}
    (hl : c.right.level = c'.right.level) (hf : KeepsAlgebra R f.left)
    (h : Takes (testEdge hG s f) ζ η) (hζ : ζ.IsNonzero) : η.IsNonzero := by
  obtain ⟨x, rfl, rfl⟩ := h
  intro q hq
  obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs hl q
  replace hq : (degreeValue (levelEdgeMap (testEdge hG s f)) q x).2 = 0 := hq
  rw [degreeValue_of_fibre_eq _ _ hp] at hq
  exact hζ p ((bijective_unaryClass_of_isQuasiIsoAt _ hp
    (isQuasiIsoAt_testEdge hG hs hR hl hf hp) _).1 (hq.trans (map_zero _).symm))

include hs hR in
/-- **Values of operators on non-zero classes** are non-zero if the move of the level at the point
of the whole is slot injective in the degrees of their total. -/
theorem IsValue.isNonzero (h : IsValue hG s hij b g ξ η) {e : Fin (π.obj (σ.obj i)).card → ℤ}
    (he : ∀ a, positionMap π (σ.map (homOfLE hij)) a = some b → ∀ p, ((ξ a).cls p).1 = e a)
    (hξ : ∀ a, positionMap π (σ.map (homOfLE hij)) a = some b → (ξ a).IsNonzero) {c : W _⦋0⦌}
    (hcG : G.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨z, _, g⟩) = c)
    (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (le_refl i) (hij.trans (le_refl j)) b)))
    (H : ∀ r e', ∑ p, e' p = ∑ a ∈ (intervalPart σ hij b).leaves, e a → IsSlotInjective
      (levelEdgeMap ((moveEdge (le_refl i) hij (le_refl j) b c hc).map s)) r e') :
    η.IsNonzero := by
  obtain ⟨ζ, hin, hout⟩ := h
  have hζ := isNonzero_of_inputs hG hs hij hout.source hin hξ
  let f := moveHom σ (le_refl i) hij (le_refl j) b
  let g₁ : o.obj z ⟶ (SubOperation.toOperation σ).obj
    (partAtLevel π σ ((le_refl i).trans hij) (le_refl j) b) := g
  have w : g ≫ (SubOperation.toOperation σ).map f = g₁ :=
    (congrArg (g ≫ ·) (toOperation_moveHom σ (le_refl i) hij (le_refl j) b)).trans
      (Category.comp_id g)
  obtain ⟨θ, hθ⟩ := exists_takes (testEdge hG s (shrink f w)) hout.source
  have hN : ∑ p, (ζ.cls p).1 = ∑ a ∈ (intervalPart σ hij b).leaves, e a := by
    obtain ⟨x, rfl, -⟩ := id hout
    have hdeg := degree_eq_of_forall_takes hG hs (e := e) (x := x) fun a ha =>
      ⟨_, shrink (atInput hij (SubOperation.mem_leaves.1 ha)) rfl, _, rfl,
        hin a (SubOperation.mem_leaves.1 ha), he a (SubOperation.mem_leaves.1 ha), a,
        SubOperation.mem_leaves.2 (positionMap_le_refl a), positionMap_le_refl a⟩
    rw [← map_valuePosition hG hs ⟨z, intervalPart σ hij b, g⟩, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ => hdeg p
  have hmove : (testPath hG (shrink f w)).edge =
      (moveEdge (le_refl i) hij (le_refl j) b c hc).edge := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
      ((fst_testPath hG _).trans (fst_moveEdge ..).symm) (Eq.trans ?_ (snd_moveEdge ..).symm)
    subst hcG
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_snd hG σ) (op ⦋1⦌))
      (ComposableArrows.mk₁ (shrink f w))).trans ?_
    refine (congrArg (G.app (op ⦋1⦌)) (Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm)).trans
      (SSet.σ_naturality_apply G 0 _)
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact CommaMorphism.ext rfl (toOperation_moveHom σ (le_refl i) hij (le_refl j) b)
  have hθ' : Takes ((moveEdge (le_refl i) hij (le_refl j) b c hc).map s) ζ θ :=
    (takes_congr (f := testEdge hG s (shrink f w))
      (f' := (moveEdge (le_refl i) hij (le_refl j) b c hc).map s) (congrArg (s.app _) hmove)).1 hθ
  let f' : partAtLevel π σ ((le_refl i).trans hij) (le_refl j) b ⟶ levelPart σ j b :=
    ⟨hij, le_rfl, le_rfl, positionMap_le_refl b⟩
  exact isNonzero_of_level hG hs hR (f := shrink (g := g₁) f' rfl) rfl (keepsAlgebra_id R z)
    (takes_shrink_of_comp hG hs w rfl rfl (Or.inr rfl) hθ hout)
    (hθ'.isNonzero_of_isSlotInjective H hN hζ)

include hs hR in
/-- The inputs of non-zero values are not zero. -/
theorem IsValue.isNonzero_input (h : IsValue hG s hij b g ξ η) (hη : η.IsNonzero)
    {a : Fin (π.obj (σ.obj i)).card} (ha : positionMap π (σ.map (homOfLE hij)) a = some b) :
    (ξ a).IsNonzero := by
  obtain ⟨ζ, hin, hout⟩ := h
  refine isNonzero_of_level hG hs hR (f := shrink (g := g) (atInput hij ha) rfl) rfl
    (keepsAlgebra_id R z) (hin a ha) (hout.isNonzero_source hG hs hη fun a' ha' => ?_)
  exact ⟨b, SubOperation.mem_leaves.2 (positionMap_le_refl b), SubOperation.mem_leaves.1 ha'⟩

section Moves

variable {S : O} {A : SheafHo ω β} {a : Fin (π.obj S).card} {z z' : T} {u : z ⟶ z'}
  {g : o.obj z ⟶ operationAt (𝟙 S) a} {g' : o.obj z' ⟶ operationAt (𝟙 S) a}
  {w : o.map u ≫ g' = g} {hG} {ξ η : ClassTuple k}

omit [Algebra ℚ k] in
/-- A class that moves to a non-zero class is not zero. -/
theorem MovesTo.isNonzero_source (h : MovesTo hG A u w ξ η) (hη : η.IsNonzero) :
    ξ.IsNonzero := by
  obtain ⟨s, hs, -, h⟩ := h
  exact h.isNonzero_source hG hs hη fun a ha => ⟨a, ha, positionMap_le_refl a⟩

include hR in
/-- Non-zero classes stay non-zero where the algebra stays the same. -/
theorem MovesTo.isNonzero (h : MovesTo hG A u w ξ η) (hu : KeepsAlgebra R u)
    (hξ : ξ.IsNonzero) : η.IsNonzero := by
  obtain ⟨s, hs, -, h⟩ := h
  exact isNonzero_of_level hG hs hR (f := pointMap (x := levelPart (ComposableArrows.mk₀ S) 0 a)
    u w) rfl hu h hξ

include hR in
/-- The inputs of non-zero values along spans are not zero. -/
theorem SpanValue.isNonzero_input {U : O} {B : SheafHo ω β} {f : S ⟶ U} {φ : A ⟶ B}
    {b : Fin (π.obj U).card} {t : T} {y : Fin (π.obj S).card → T} {g : o.obj z ⟶ operationAt f b}
    {gs : ∀ a, o.obj (y a) ⟶ operationAt (𝟙 S) a} {gt : o.obj t ⟶ operationAt (𝟙 U) b}
    {u : ∀ a, positionMap π f a = some b → (z ⟶ y a)} {v : z ⟶ t}
    {ξ : Fin (π.obj S).card → ClassTuple k} (h : SpanValue hG f φ g gs gt u v ξ η)
    (hη : η.IsNonzero) (ha : positionMap π f a = some b) (hu : KeepsAlgebra R (u a ha)) :
    (ξ a).IsNonzero := by
  obtain ⟨ζ, θ, ⟨s, hs, -, hθ⟩, hζ, _, hy⟩ := h
  obtain ⟨_, hζ⟩ := hζ a ha
  exact hζ.isNonzero hR hu (hθ.isNonzero_input hG hs (Fin.zero_le 1) hR (hy.isNonzero_source hη) ha)

end Moves

end SatakeTheory
