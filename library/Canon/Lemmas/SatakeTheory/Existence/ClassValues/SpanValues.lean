import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses

/-!
# Values of arrows of sheaves along spans of test points

A test point of an operation with maps to test points of its inputs and of its output lets an arrow
of sheaves take classes at the former to a class at the latter.  These values are natural, and
those of composites are the values of the values.

## Main definitions

* `SatakeTheory.SpanValue`: the value of an arrow along a span of test points.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {R S U : O}
  {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))
  {A B C : SheafHo ω β}

/-- **The value of an arrow along a span of test points**: classes at test points of the inputs
that come from a test point of the operation go to a class at a test point of the output. -/
def SpanValue (f : R ⟶ S) (φ : A ⟶ B) {b : Fin (π.obj S).card} {j t : T}
    {s : Fin (π.obj R).card → T} (g : o.obj j ⟶ operationAt f b)
    (gs : ∀ a, o.obj (s a) ⟶ operationAt (𝟙 R) a) (gt : o.obj t ⟶ operationAt (𝟙 S) b)
    (u : ∀ a, positionMap π f a = some b → (j ⟶ s a)) (v : j ⟶ t)
    (ξ : Fin (π.obj R).card → ClassTuple k) (y : ClassTuple k) : Prop :=
  ∃ ζ η, ArrowValue hG f φ b g ζ η ∧
    (∀ a ha, ∃ w, MovesTo hG A (u a ha) (g := g ≫ toInputAt ha) (g' := gs a) w (ζ a) (ξ a)) ∧
    ∃ w, MovesTo hG B v (g := g ≫ toOutput f b) (g' := gt) w η y

variable {hG} [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  {α : nerve T ⟶ DGAlgebra k} (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α)

section

variable {f : R ⟶ S} {φ : A ⟶ B} {b : Fin (π.obj S).card} {j t : T}
    {s : Fin (π.obj R).card → T} {g : o.obj j ⟶ operationAt f b}
    {gs : ∀ a, o.obj (s a) ⟶ operationAt (𝟙 R) a} {gt : o.obj t ⟶ operationAt (𝟙 S) b}
    {u : ∀ a, positionMap π f a = some b → (j ⟶ s a)} {v : j ⟶ t}
    {ξ : Fin (π.obj R).card → ClassTuple k} {y y' : ClassTuple k}

omit [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- Inputs of one position are regrouped without a sign. -/
theorem SpanValue.of_crossing {p q : ℕ} {l : Fin p → Option (Fin q)} {I : Finset (Fin p)}
    {c : Fin q} {d : Fin p → ℤ}
    (h : SpanValue hG f φ g gs gt u v ξ (y.smul (crossing l I d).negOnePow))
    (hc : ∀ a ∈ I, l a = some c) : SpanValue hG f φ g gs gt u v ξ y := by
  rwa [crossing_eq_zero_of_forall_eq hc, Int.negOnePow_zero, ClassTuple.smul_one] at h

omit [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- Values along spans are classes. -/
theorem SpanValue.isClassAt (h : SpanValue hG f φ g gs gt u v ξ y) : IsClassAt hG B gt y := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  exact h.target

omit [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- **The degree of a value** is the sum of the degrees at the inputs. -/
theorem SpanValue.degree (h : SpanValue hG f φ g gs gt u v ξ y) {e : Fin (π.obj R).card → ℤ}
    (he : ∀ a, positionMap π f a = some b → ∀ q, ((ξ a).cls q).1 = e a)
    {I : Finset (Fin (π.obj R).card)} (hI : ∀ a, a ∈ I ↔ positionMap π f a = some b) (q) :
    (y.cls q).1 = ∑ a ∈ I, e a := by
  obtain ⟨ζ, η, hη, hζ, w, hy⟩ := h
  rw [show I = ({a | positionMap π f a = some b} : Finset _) by ext a; simp [hI]]
  refine hy.degree_iff.2 (hη.degree fun a ha => ?_) q
  obtain ⟨_, h⟩ := hζ a ha
  exact h.degree_iff.1 (he a ha)

omit [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- The sign of the class at a single input is that of the value. -/
theorem SpanValue.smul (h : SpanValue hG f φ g gs gt u v ξ y) {a₀ : Fin (π.obj R).card}
    (ha : ∀ a, positionMap π f a = some b ↔ a = a₀) (n : ℤ) :
    SpanValue hG f φ g gs gt u v (fun a => (ξ a).smul n.negOnePow) (y.smul n.negOnePow) := by
  obtain ⟨ζ, η, hη, hζ, w, hy⟩ := h
  exact ⟨_, _, hη.smul ha n, fun a ha => ⟨_, (hζ a ha).choose_spec.smul n⟩, w, hy.smul n⟩

omit [Algebra ℚ k] [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- Values at a test point are values along its identities. -/
theorem ArrowValue.spanValue (h : ArrowValue hG f φ b g ξ y)
    {gs : ∀ a, o.obj j ⟶ operationAt (𝟙 R) a} {gt : o.obj j ⟶ operationAt (𝟙 S) b}
    (ws : ∀ a (ha : positionMap π f a = some b), gs a = g ≫ toInputAt ha)
    (wt : gt = g ≫ toOutput f b) :
    SpanValue hG f φ g gs gt (fun _ _ => 𝟙 j) (𝟙 j) ξ y :=
  ⟨ξ, y, h, fun a ha => ⟨_, (h.isClassAt_input ha).movesTo_id
    ((o.map_id_comp _).trans (ws a ha))⟩, _, h.isClassAt_output.movesTo_id
      ((o.map_id_comp _).trans wt)⟩

include hα

/-- **Arrows have values along spans** whose maps to the inputs keep the algebra. -/
theorem exists_spanValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    (hu : ∀ a ha, KeepsAlgebra α (u a ha)) (hξ : ∀ a, IsClassAt hG A (gs a) (ξ a))
    (w : ∀ a ha, o.map (u a ha) ≫ gs a = g ≫ toInputAt ha) (w' : o.map v ≫ gt = g ≫ toOutput f b) :
    ∃ y, SpanValue hG f φ g gs gt u v ξ y := by
  classical
  choose ζ hζ using fun a ha => ((hξ a).existsUnique_movesTo hα (hu a ha) (w a ha)).exists
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : Fin (π.obj R).card → ClassTuple k, ∀ a ha, ζ' a = ζ a ha :=
    ⟨fun a => if ha : positionMap π f a = some b then ζ a ha else ξ a, fun a ha => dif_pos ha⟩
  obtain ⟨η, hη⟩ := exists_arrowValue (f := f) (φ := φ) (g := g) (ξ := ζ') hα fun a ha => by
    rw [hζ' a ha]
    exact (hζ a ha).source
  obtain ⟨y, hy⟩ := hη.isClassAt_output.exists_movesTo v w'
  exact ⟨y, ζ', η, hη, fun a ha => ⟨w a ha, by rw [hζ' a ha]; exact hζ a ha⟩, w', hy⟩

/-- **Values along spans are unique**. -/
theorem SpanValue.unique (hu : ∀ a ha, KeepsAlgebra α (u a ha))
    (h : SpanValue hG f φ g gs gt u v ξ y) (h' : SpanValue hG f φ g gs gt u v ξ y') : y = y' := by
  obtain ⟨ζ, η, hη, hζ, w, hy⟩ := h
  obtain ⟨ζ', η', hη', hζ', w', hy'⟩ := h'
  have key : η = η' := (hη.congr fun a ha => ?_).unique hG hα hη'
  · subst key
    exact hy.unique hy'
  · obtain ⟨w₁, h₁⟩ := hζ a ha
    obtain ⟨w₂, h₂⟩ := hζ' a ha
    exact (h₁.target.existsUnique_movesTo hα (hu a ha) w₁).unique h₁ h₂

omit [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- Classes at an input are seen from the value along a span, if they are seen from the values of
the arrow. -/
theorem SpanValue.input_eq {a : Fin (π.obj R).card} (ha : positionMap π f a = some b)
    (hv : KeepsAlgebra α v)
    (hφ : ∀ {ζ ζ' : Fin (π.obj R).card → ClassTuple k} {η : ClassTuple k},
      ArrowValue hG f φ b g ζ η → ArrowValue hG f φ b g ζ' η → ζ a = ζ' a)
    {ξ' : Fin (π.obj R).card → ClassTuple k} (h : SpanValue hG f φ g gs gt u v ξ y)
    (h' : SpanValue hG f φ g gs gt u v ξ' y) : ξ a = ξ' a := by
  obtain ⟨ζ, η, hη, hζ, w, hy⟩ := h
  obtain ⟨ζ', η', hη', hζ', w', hy'⟩ := h'
  obtain rfl := (hy.target.existsUnique_movesTo hα hv w).unique hy hy'
  obtain ⟨_, h₁⟩ := hζ a ha
  obtain ⟨_, h₂⟩ := hζ' a ha
  exact h₁.unique (hφ hη hη' ▸ h₂)

omit hα [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- **Values along spans are natural.** -/
theorem SpanValue.map (h : SpanValue hG f φ g gs gt u v ξ y) {j' t' : T}
    {s' : Fin (π.obj R).card → T} {g' : o.obj j' ⟶ operationAt f b}
    {gs' : ∀ a, o.obj (s' a) ⟶ operationAt (𝟙 R) a} {gt' : o.obj t' ⟶ operationAt (𝟙 S) b}
    {u' : ∀ a, positionMap π f a = some b → (j' ⟶ s' a)} {v' : j' ⟶ t'}
    {ξ' : Fin (π.obj R).card → ClassTuple k} (p : j ⟶ j') (hp : o.map p ≫ g' = g)
    (wu : ∀ a ha, o.map (u' a ha) ≫ gs' a = g' ≫ toInputAt ha)
    (wv : o.map v' ≫ gt' = g' ≫ toOutput f b)
    (hξ : ∀ a ha, ∃ (pa : s a ⟶ s' a) (w : o.map pa ≫ gs' a = gs a),
      u a ha ≫ pa = p ≫ u' a ha ∧ MovesTo hG A pa w (ξ a) (ξ' a))
    (hy : ∃ (pt : t ⟶ t') (w : o.map pt ≫ gt' = gt), v ≫ pt = p ≫ v' ∧ MovesTo hG B pt w y y') :
    SpanValue hG f φ g' gs' gt' u' v' ξ' y' := by
  classical
  obtain ⟨ζ, η, hη, hζ, w, hv⟩ := h
  obtain ⟨pt, wt, ht, hy⟩ := hy
  have hg {ρ : Operation π} (i : operationAt f b ⟶ ρ) : o.map p ≫ g' ≫ i = g ≫ i := by
    rw [← Category.assoc, hp]
  choose ζ' hζ' using fun a ha => (hζ a ha).choose_spec.source.exists_movesTo p (hg (toInputAt ha))
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : Fin (π.obj R).card → ClassTuple k, ∀ a ha, ζ₁ a = ζ' a ha :=
    ⟨fun a => if ha : positionMap π f a = some b then ζ' a ha else ξ a, fun a ha => dif_pos ha⟩
  obtain ⟨η', hη'⟩ := hv.source.exists_movesTo p (hg (toOutput f b))
  refine ⟨ζ₁, η', hη.map p hp (fun a ha => by rw [hζ₁ a ha]; exact hζ' a ha) hη',
    fun a ha => ⟨wu a ha, ?_⟩, wv, ?_⟩
  · obtain ⟨pa, wa, e, h⟩ := hξ a ha
    obtain ⟨wu', hu⟩ := hζ a ha
    rw [hζ₁ a ha]
    exact (hζ' a ha).of_comp (hu.comp h (by rw [o.map_comp, Category.assoc, wa, wu'])) e.symm _
  · exact hη'.of_comp (hv.comp hy (by rw [o.map_comp, Category.assoc, wt, w])) ht.symm _

include hα in
/-- A map over the identity takes values along a span to values along the span. -/
theorem SpanValue.comp_right {ψ : B ⟶ C}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (𝟙 S) ψ]
    (h : SpanValue hG f φ g gs gt u v ξ y) {z : ClassTuple k}
    (h' : ArrowValue hG (𝟙 S) ψ b gt (fun _ => y) z) {d : Fin (π.obj R).card → ℤ}
    (hd : ∀ a, positionMap π f a = some b → ∀ q, ((ξ a).cls q).1 = d a) :
    SpanValue hG f (φ ≫ ψ) g gs gt u v ξ z := by
  obtain ⟨ζ, η, hη, hζ, w, hy⟩ := h
  have w₁ : f ≫ 𝟙 S = f := Category.comp_id f
  have hb {a} (ha : positionMap π (𝟙 S) a = some b) : b = a := by
    rw [positionMap_id, Option.some_inj] at ha
    exact ha.symm
  have hm {a} (ha : positionMap π (𝟙 S) a = some b) : ∃ w, MovesTo hG B v
      (g := (g ≫ toSecond w₁ b) ≫ toInputAt ha) (g' := gt ≫ toInputAt ha) w η y := by
    obtain rfl := hb ha
    have e {z : T} (g : o.obj z ⟶ operationAt (𝟙 S) b) : g ≫ toInputAt ha = g := Category.comp_id g
    rw [e, e]
    exact ⟨w, hy⟩
  obtain ⟨θ, hθ⟩ := exists_arrowValue (f := 𝟙 S) (φ := ψ) (g := g ≫ toSecond w₁ b)
    (ξ := fun _ => η) hα fun a ha => (hm ha).choose_spec.source
  have e {z : T} (g : o.obj z ⟶ operationAt (𝟙 S) b) : g ≫ toOutput (𝟙 S) b = g :=
    Category.comp_id g
  have hθ' := hθ.isClassAt_output
  rw [e] at hθ'
  obtain ⟨z', hz⟩ := hθ'.exists_movesTo v w
  have hz' : ∃ w, MovesTo hG C v (g := (g ≫ toSecond w₁ b) ≫ toOutput (𝟙 S) b)
      (g' := gt ≫ toOutput (𝟙 S) b) w θ z' := by
    rw [e, e]
    exact ⟨w, hz⟩
  obtain rfl := (hθ.map v w (fun a ha => (hm ha).choose_spec) hz'.choose_spec).unique hG hα h'
  have hc := ArrowValue.comp hα w₁ (φ := φ) (ξ := ζ) (fun b' hb' => ?_) hθ (e := d) fun a ha => ?_
  · rw [crossing_eq_zero_of_forall_eq fun a ha => (Finset.mem_filter.1 ha).2, Int.negOnePow_zero,
      ClassTuple.smul_one] at hc
    exact ⟨ζ, θ, hc, hζ, w, hz⟩
  · obtain rfl := hb hb'
    exact (Category.comp_id g).symm ▸ hη
  · obtain ⟨_, h⟩ := hζ a ha
    exact h.degree_iff.1 (hd a ha)

end

include hα in
/-- **Values along spans compose**, with the sign of regrouping: the test point of the composite has
maps to those of the operations. -/
theorem SpanValue.comp {f : R ⟶ S} {f' : S ⟶ U} {f'' : R ⟶ U} (w : f ≫ f' = f'')
    {φ : A ⟶ B} {ψ : B ⟶ C}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f' ψ]
    {c : Fin (π.obj U).card}
    -- the test points of the first operations, their inputs and outputs
    {j t : Fin (π.obj S).card → T} {s : Fin (π.obj R).card → T}
    {g : ∀ b, o.obj (j b) ⟶ operationAt f b} {gs : ∀ a, o.obj (s a) ⟶ operationAt (𝟙 R) a}
    {gt : ∀ b, o.obj (t b) ⟶ operationAt (𝟙 S) b}
    {u : ∀ b a, positionMap π f a = some b → (j b ⟶ s a)} {v : ∀ b, j b ⟶ t b}
    -- the test points of the second operation and its output
    {j' t' : T} {g' : o.obj j' ⟶ operationAt f' c} {gt' : o.obj t' ⟶ operationAt (𝟙 U) c}
    {u' : ∀ b, positionMap π f' b = some c → (j' ⟶ t b)} {v' : j' ⟶ t'}
    -- the test point of the composite
    {j'' : T} {g'' : o.obj j'' ⟶ operationAt f'' c}
    {u'' : ∀ a, positionMap π f'' a = some c → (j'' ⟶ s a)} {v'' : j'' ⟶ t'}
    {ξ : Fin (π.obj R).card → ClassTuple k} {y : Fin (π.obj S).card → ClassTuple k}
    {z : ClassTuple k}
    (h : ∀ b, positionMap π f' b = some c → SpanValue hG f φ (g b) gs (gt b) (u b) (v b) ξ (y b))
    (h' : SpanValue hG f' ψ g' gt gt' u' v' y z)
    (p : ∀ b, positionMap π f' b = some c → (j'' ⟶ j b)) (p' : j'' ⟶ j')
    (hp : ∀ b hb, KeepsAlgebra α (p b hb)) (hu' : ∀ b hb, KeepsAlgebra α (u' b hb))
    (wp : ∀ b hb, o.map (p b hb) ≫ g b = g'' ≫ toFirst w hb)
    (wp' : o.map p' ≫ g' = g'' ≫ toSecond w c) (e : ∀ b hb, p b hb ≫ v b = p' ≫ u' b hb)
    (hu : ∀ b hb a ha ha', u'' a ha = p b hb ≫ u b a ha') (hv : v'' = p' ≫ v')
    {d : Fin (π.obj R).card → ℤ}
    (hd : ∀ a, positionMap π f'' a = some c → ∀ q, ((ξ a).cls q).1 = d a)
    {I : Finset (Fin (π.obj R).card)} (hI : ∀ a, a ∈ I ↔ positionMap π f'' a = some c) :
    SpanValue hG f'' (φ ≫ ψ) g'' gs gt' u'' v'' ξ
      (z.smul (crossing (positionMap π f) I d).negOnePow) := by
  classical
  obtain rfl : ({a | positionMap π f'' a = some c} : Finset _) = I := by
    ext a
    simp [hI]
  subst w hv
  choose ζ η hη hζ wv hy using h
  choose wu hζ using hζ
  obtain ⟨κ, θ, hθ, hκ, wz, hz⟩ := h'
  choose wu' hκ using hκ
  -- the classes at the inputs of the composite
  have hw {b hb} {ρ : Operation π} (i : operationAt f b ⟶ ρ) :
      o.map (p b hb) ≫ g b ≫ i = (g'' ≫ toFirst rfl hb) ≫ i := by
    rw [← Category.assoc, wp]
  choose ζ₁ hζ₁ using fun b hb a ha =>
    ((hζ b hb a ha).source.existsUnique_movesTo hα (hp b hb) (hw (toInputAt ha))).exists
  obtain ⟨ζ₂, hζ₂⟩ : ∃ ζ₂ : Fin (π.obj R).card → ClassTuple k,
      ∀ b hb a ha, ζ₂ a = ζ₁ b hb a ha := by
    refine ⟨fun a => if h : ∃ b, positionMap π f' b = some c ∧ positionMap π f a = some b then
      ζ₁ h.choose h.choose_spec.1 a h.choose_spec.2 else ξ a, fun b hb a ha => ?_⟩
    have h : ∃ b, positionMap π f' b = some c ∧ positionMap π f a = some b := ⟨b, hb, ha⟩
    obtain rfl : h.choose = b := Option.some_injective _ (h.choose_spec.2.symm.trans ha)
    exact dif_pos h
  -- the values of the first operations
  choose η₁ hη₁ using fun b hb => exists_arrowValue (f := f) (φ := φ) (g := g'' ≫ toFirst rfl hb)
    (ξ := ζ₂) hα fun a ha => by rw [hζ₂ b hb a ha]; exact (hζ₁ b hb a ha).source
  have hη₂ (b hb) : MovesTo hG B (p b hb) (hw (toOutput f b)) (η₁ b hb) (η b hb) := by
    obtain ⟨η₂, h⟩ := (hη₁ b hb).isClassAt_output.exists_movesTo (p b hb) (hw (toOutput f b))
    have := ((hη₁ b hb).map (p b hb) (wp b hb) (ξ' := ζ b hb)
      (fun a ha => by rw [hζ₂ b hb a ha]; exact hζ₁ b hb a ha) h).unique hG hα (hη b hb)
    exact this ▸ h
  obtain ⟨η₃, hη₃⟩ : ∃ η₃ : Fin (π.obj S).card → ClassTuple k, ∀ b hb, η₃ b = η₁ b hb :=
    ⟨fun b => if hb : positionMap π f' b = some c then η₁ b hb else y b, fun b hb => dif_pos hb⟩
  -- the value of the second operation
  have ho (b hb) : (g'' ≫ toFirst rfl hb) ≫ toOutput f b =
      (g'' ≫ toSecond rfl c) ≫ toInputAt hb := by
    rw [Category.assoc, toFirst_toOutput rfl hb, ← Category.assoc]
  obtain ⟨θ₁, hθ₁⟩ := exists_arrowValue (f := f') (φ := ψ) (g := g'' ≫ toSecond rfl c) (ξ := η₃) hα
    fun b hb => by rw [hη₃ b hb, ← ho b hb]; exact (hη₁ b hb).isClassAt_output
  have hw' {ρ : Operation π} (i : operationAt f' c ⟶ ρ) :
      o.map p' ≫ g' ≫ i = (g'' ≫ toSecond rfl c) ≫ i := by
    rw [← Category.assoc, wp']
  have hη₄ (b) (hb : positionMap π f' b = some c) :
      MovesTo hG B p' (hw' (toInputAt hb)) (η₃ b) (κ b) := by
    obtain ⟨κ₁, hκ₁⟩ := (hθ₁.isClassAt_input hb).exists_movesTo p' (hw' (toInputAt hb))
    have wx : o.map (p b hb ≫ v b) ≫ gt b = (g'' ≫ toSecond rfl c) ≫ toInputAt hb := by
      rw [e b hb, o.map_comp, Category.assoc, wu' b hb, hw']
    have h := (hη₂ b hb).comp (hy b hb) (wx.trans (ho b hb).symm)
    rw [← hη₃ b hb] at h
    rwa [((hκ b hb).target.existsUnique_movesTo hα (hu' b hb) (wu' b hb)).unique
      (hκ₁.of_comp (h.of_eq wx) (e b hb).symm _) (hκ b hb)] at hκ₁
  obtain ⟨θ₂, hθ₂⟩ := hθ₁.isClassAt_output.exists_movesTo p' (hw' (toOutput f' c))
  obtain rfl := (hθ₁.map p' wp' hη₄ hθ₂).unique hG hα hθ
  have hin (a) (ha : positionMap π (f ≫ f') a = some c) :
      ∃ w, MovesTo hG A (u'' a ha) (g := g'' ≫ toInputAt ha) (g' := gs a) w (ζ₂ a) (ξ a) := by
    obtain ⟨b, hab, hb⟩ := Option.bind_eq_some_iff.1 ((positionMap_comp π f f' a).symm.trans ha)
    have wx : o.map (p b hb ≫ u b a hab) ≫ gs a = (g'' ≫ toFirst rfl hb) ≫ toInputAt hab := by
      rw [o.map_comp, Category.assoc, wu b hb a hab, hw]
    have h := (hζ₁ b hb a hab).comp (hζ b hb a hab) wx
    rw [hu b hb a ha hab, hζ₂ b hb a hab]
    exact ⟨_, h.of_eq (wx.trans (by rw [Category.assoc, toFirst_toInputAt rfl hab hb ha]))⟩
  have wx : o.map (p' ≫ v') ≫ gt' = (g'' ≫ toSecond rfl c) ≫ toOutput f' c := by
    rw [o.map_comp, Category.assoc, wz, hw']
  refine ⟨ζ₂, θ₁.smul (crossing (positionMap π f)
    ({a | positionMap π (f ≫ f') a = some c} : Finset _) d).negOnePow, ArrowValue.comp hα rfl
      (fun b hb => (hη₃ b hb) ▸ hη₁ b hb) hθ₁ fun a ha => ?_, hin, ?_, ?_⟩
  · obtain ⟨_, h⟩ := hin a ha
    exact h.degree_iff.1 (hd a ha)
  · exact wx.trans (by rw [Category.assoc, toSecond_toOutput])
  · exact ((hθ₂.comp hz wx).smul _).of_eq _

end SatakeTheory
