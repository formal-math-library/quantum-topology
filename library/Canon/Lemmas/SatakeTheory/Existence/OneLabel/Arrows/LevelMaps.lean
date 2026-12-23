import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.Operators.Basic

/-!
# Tuples of values of the parts of a chain

A functor from the parts of a chain of operators to a category of operators, over pointed sets, that
takes maps that keep the level to universal arrows, has a tuple of values at each level.  There is
one arrow from the tuple of a level to that of a later one whose components are values of the
functor, and these arrows compose.

## Main definitions and results

* `SatakeTheory.PartValues`: the functors, with `SatakeTheory.PartValues.restrict`.
* `SatakeTheory.PartValues.IsLevelMap`: the arrows between tuples, with
  `SatakeTheory.PartValues.existsUnique_isLevelMap` and `SatakeTheory.PartValues.IsLevelMap.comp`.
-/

noncomputable section

universe w u v

open CategoryTheory InfinityCat InfinityCat.Operators

namespace SatakeTheory

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {n m : ℕ}
  {E : Type u} [Category.{v} E]

/-- A functor from the parts of a chain to a category over pointed sets that takes maps that keep
the level to universal arrows. -/
structure PartValues (π : J ⥤ FinPtd.{w}) (P : E ⥤ FinPtd.{w}) (σ : ComposableArrows J n) where
  /-- The functor. -/
  functor : SubOperation π σ ⥤ E
  obj_eq x : P.obj (functor.obj x) = (SubOperation.toFinPtd σ).obj x
  isHomLift {x y : SubOperation π σ} (f : x ⟶ y) :
    P.IsHomLift ((SubOperation.toFinPtd σ).map f) (functor.map f)
  isUniversalArrow {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level) :
    IsUniversalArrow P (functor.map f)

namespace PartValues

variable {P : E ⥤ FinPtd.{w}} {σ : ComposableArrows J n} (A : PartValues π P σ)

/-- The values on a restricted chain. -/
def restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    PartValues π P (σ.whiskerLeft τ.monotone.functor) where
  functor := SubOperation.restrict σ τ ⋙ A.functor
  obj_eq x := A.obj_eq ((SubOperation.restrict σ τ).obj x)
  isHomLift f := A.isHomLift ((SubOperation.restrict σ τ).map f)
  isUniversalArrow f h := A.isUniversalArrow ((SubOperation.restrict σ τ).map f) (congrArg τ h)

/-- A position of a level as a part. -/
abbrev position (l : Fin (n + 1)) (b : Fin (π.obj (σ.obj l)).card) : SubOperation π σ :=
  ⟨l, l, l, le_rfl, le_rfl, b⟩

/-- The positions of a level that go to one of a later level. -/
abbrev inputs {l l' : Fin (n + 1)} (h : l ≤ l') (b : Fin (π.obj (σ.obj l')).card) :
    SubOperation π σ :=
  ⟨l, l, l', le_rfl, h, b⟩

/-- The map to one of these positions. -/
def toPosition {l l' : Fin (n + 1)} (h : l ≤ l') {a : Fin (π.obj (σ.obj l)).card}
    {b : Fin (π.obj (σ.obj l')).card} (hab : positionMap π (σ.map (homOfLE h)) a = some b) :
    inputs (π := π) h b ⟶ position l a :=
  ⟨le_rfl, le_rfl, h, hab⟩

/-- The map to the position to which they go. -/
def toOutput {l l' : Fin (n + 1)} (h : l ≤ l') (b : Fin (π.obj (σ.obj l')).card) :
    inputs (π := π) h b ⟶ position l' b :=
  ⟨h, h, le_rfl, by
    rw [show σ.map (homOfLE (le_refl l')) = 𝟙 _ from σ.map_id _, positionMap_id]⟩

/-- Arrows from an object to the values at the positions of a level are its projections. -/
structure IsLevelTuple (l : Fin (n + 1)) {T : E}
    (p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)) : Prop where
  obj_eq : P.obj T = π.obj (σ.obj l)
  isOperatorTuple : IsOperatorTuple P p

/-- An arrow between tuples of two levels whose components are values of the functor. -/
structure IsLevelMap {l l' : Fin (n + 1)} (h : l ≤ l') {T T' : E}
    (p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b))
    (p' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b))
    (f : T ⟶ T') : Prop where
  isHomLift : P.IsHomLift (π.map (σ.map (homOfLE h))) f
  exists_input (b : Fin (π.obj (σ.obj l')).card) : ∃ q : T ⟶ A.functor.obj (inputs h b),
    (∀ a hab, q ≫ A.functor.map (toPosition h hab) = p a) ∧
      f ≫ p' b = q ≫ A.functor.map (toOutput h b)

/-- A map to `{*, 1}` is determined by the positions that go to the base point. -/
theorem isHomLift_of_eq_none_iff {x y : E} {f : x ⟶ y} {R : FinPtd.{w}} {r : ℕ}
    {φ : R ⟶ FinPtd.of r} (hφ : P.IsHomLift φ f) (hr : r = 1) {ψ : R ⟶ FinPtd.of 1}
    (h : ∀ j, φ j = none ↔ ψ j = none) : P.IsHomLift ψ f := by
  subst hr
  suffices φ = ψ from this ▸ hφ
  refine funext fun j => ?_
  rcases hj : φ j with _ | i
  · exact ((h j).1 hj).symm
  · rcases hj' : ψ j with _ | i'
    · rw [(h j).2 hj'] at hj
      exact absurd hj (by simp)
    · exact congrArg some (Subsingleton.elim (α := Fin 1) i i')

/-- The positions that go to the base point under a map followed by `ρ^i`. -/
theorem comp_rho_eq_none_iff {R : FinPtd.{w}} {r : ℕ} (φ : R ⟶ FinPtd.of r) (i : Fin r)
    (j : Fin R.card) : (φ ≫ FinPtd.rho.{w} r i) j = none ↔ φ j ≠ some i := by
  change (φ j).bind (FinPtd.rho r i) = none ↔ _
  rcases φ j with _ | a <;> simp [FinPtd.rho]

/-- A position is left out by a map of parts if it does not go to one of the target. -/
theorem leavesMap_eq_none_iff {x y : SubOperation π σ} (f : x ⟶ y) (i : Fin x.leaves.card) :
    SubOperation.leavesMap f i = none ↔ ∀ b ∈ y.leaves,
      positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i) ≠ some b := by
  rw [SubOperation.leavesMap]
  rcases positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i) with _ | c
  · simp
  · by_cases hc : c ∈ y.leaves <;> simp [hc]

/-- The positions of a position. -/
theorem mem_leaves_position {l : Fin (n + 1)} {a a' : Fin (π.obj (σ.obj l)).card} :
    a' ∈ (position l a : SubOperation π σ).leaves ↔ a' = a := by
  rw [SubOperation.mem_leaves, show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _,
    positionMap_id]
  exact Option.some_inj

/-- A position has one position. -/
theorem card_leaves_position (l : Fin (n + 1)) (a : Fin (π.obj (σ.obj l)).card) :
    (position l a : SubOperation π σ).leaves.card = 1 :=
  Finset.card_eq_one.2 ⟨a, Finset.ext fun _ => mem_leaves_position.trans Finset.mem_singleton.symm⟩

section

variable {l l' : Fin (n + 1)} (h : l ≤ l') (b : Fin (π.obj (σ.obj l')).card)

/-- The positions of a level that go to one of a later level, numbered. -/
abbrev inputAt (i : Fin (inputs (π := π) (σ := σ) h b).leaves.card) : Fin (π.obj (σ.obj l)).card :=
  (inputs h b).leaves.orderEmbOfFin rfl i

theorem map_inputAt (i : Fin (inputs (π := π) (σ := σ) h b).leaves.card) :
    positionMap π (σ.map (homOfLE h)) (inputAt h b i) = some b :=
  SubOperation.mem_leaves.1 ((inputs h b).leaves.orderEmbOfFin_mem rfl i)

theorem exists_inputAt_eq {a : Fin (π.obj (σ.obj l)).card}
    (hab : positionMap π (σ.map (homOfLE h)) a = some b) : ∃ i, inputAt h b i = a := by
  have ha : a ∈ Set.range ((inputs (π := π) h b).leaves.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact SubOperation.mem_leaves.2 hab
  exact ha

/-- The value at the positions that go to one of a later level is their tuple. -/
theorem isOperatorTuple_inputs :
    IsOperatorTuple P fun i => A.functor.map (toPosition h (map_inputAt h b i)) := fun i => by
  have key : P.IsHomLift (FinPtd.rho.{w} _ i) (A.functor.map (toPosition h (map_inputAt h b i))) :=
    isHomLift_of_eq_none_iff (A.isHomLift (toPosition h (map_inputAt h b i)))
      (card_leaves_position _ _) fun (j : Fin (inputs (π := π) h b).leaves.card) => by
        refine (leavesMap_eq_none_iff (toPosition h (map_inputAt h b i)) j).trans ?_
        simpa [FinPtd.rho, positionMap_id] using not_congr (mem_leaves_position.trans
          ((inputs h b).leaves.orderEmbOfFin rfl).injective.eq_iff)
  exact (A.isUniversalArrow (toPosition h (map_inputAt h b i)) rfl).isStronglyCocartesian key

end

variable (hP : IsOperatorCategory P) {A}

include hP

/-- Maps to a value are determined by their components. -/
theorem hom_ext_inputs {l l' : Fin (n + 1)} {h : l ≤ l'} {b : Fin (π.obj (σ.obj l')).card} {T : E}
    {q q' : T ⟶ A.functor.obj (inputs h b)}
    (e : ∀ a hab, q ≫ A.functor.map (toPosition (a := a) h hab) =
      q' ≫ A.functor.map (toPosition h hab)) : q = q' :=
  (A.isOperatorTuple_inputs h b).hom_ext hP (A.obj_eq _) fun i => e _ (map_inputAt h b i)

/-- Components over a map determine an arrow. -/
theorem existsUnique_of_components {r : ℕ} {a : E} {x : Fin r → E} {p : ∀ i, a ⟶ x i}
    (ha : P.obj a = FinPtd.of r) (hp : IsOperatorTuple P p) {T : E} {R : FinPtd.{w}}
    (hT : P.obj T = R) (φ : R ⟶ FinPtd.of r) (f : ∀ i, T ⟶ x i)
    (hf : ∀ i, P.IsHomLift (φ ≫ FinPtd.rho.{w} r i) (f i)) :
    ∃! g : T ⟶ a, P.IsHomLift φ g ∧ ∀ i, g ≫ p i = f i := by
  subst hT
  exact hP.existsUnique_components p ha hp T φ f hf

/-- The tuple of a level has an arrow to each value on it. -/
theorem IsLevelTuple.exists_input {l l' : Fin (n + 1)} (h : l ≤ l') {T : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) (b : Fin (π.obj (σ.obj l')).card) :
    ∃ q : T ⟶ A.functor.obj (inputs h b),
      P.IsHomLift (π.map (σ.map (homOfLE h)) ≫ FinPtd.rho.{w} _ b)
        (q ≫ A.functor.map (toOutput h b)) ∧
      ∀ a hab, q ≫ A.functor.map (toPosition h hab) = p a := by
  let L := (inputs (π := π) (σ := σ) h b).leaves
  let χ : π.obj (σ.obj l) ⟶ FinPtd.of L.card := fun a =>
    if ha : a ∈ L then some ((L.orderIsoOfFin rfl).symm ⟨a, ha⟩) else none
  have hχ (a i) : χ a = some i ↔ a = inputAt h b i := by
    by_cases ha : a ∈ L
    · simp only [χ, dif_pos ha, Option.some_inj, OrderIso.symm_apply_eq, Subtype.ext_iff]
      exact Iff.rfl
    · simp only [χ, dif_neg ha, reduceCtorEq, false_iff]
      exact fun e => ha (e ▸ L.orderEmbOfFin_mem rfl i)
  obtain ⟨q, ⟨hq, hqp⟩, -⟩ := existsUnique_of_components hP (A.obj_eq (inputs h b))
    (A.isOperatorTuple_inputs h b) hp.obj_eq χ (fun i => p (inputAt h b i)) fun i =>
      isHomLift_of_eq_none_iff (hp.isOperatorTuple (inputAt h b i)).toIsHomLift rfl fun j =>
        (show _ ↔ j ≠ inputAt h b i by simp [FinPtd.rho]).trans
          ((comp_rho_eq_none_iff χ i j).trans (hχ j i).not).symm
  refine ⟨q, ?_, fun a hab => ?_⟩
  · let ψ : FinPtd.of L.card ⟶ FinPtd.of (position (π := π) (σ := σ) l' b).leaves.card :=
      SubOperation.leavesMap (toOutput h b)
    have : P.IsHomLift ψ (A.functor.map (toOutput h b)) := A.isHomLift (toOutput h b)
    refine isHomLift_of_eq_none_iff (φ := χ ≫ ψ) inferInstance (card_leaves_position l' b)
      fun j => Iff.trans ?_ (comp_rho_eq_none_iff _ b j).symm
    change (χ j).bind ψ = none ↔ _
    rcases hj : χ j with _ | i
    · refine iff_of_true rfl fun hjb => ?_
      obtain ⟨i, hi⟩ := exists_inputAt_eq h b hjb
      rw [(hχ j i).2 hi.symm] at hj
      exact absurd hj (by simp)
    · refine iff_of_false (fun h₀ => ?_) (not_not.2 ((hχ j i).1 hj ▸ map_inputAt h b i))
      exact (leavesMap_eq_none_iff (toOutput h b) i).1 h₀ b (mem_leaves_position.2 rfl)
        (map_inputAt h b i)
  · obtain ⟨i, rfl⟩ := exists_inputAt_eq h b hab
    exact hqp i

/-- **There is one arrow between the tuples of two levels.** -/
theorem existsUnique_isLevelMap {l l' : Fin (n + 1)} (h : l ≤ l') {T T' : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    {p' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b)}
    (hp : A.IsLevelTuple l p) (hp' : A.IsLevelTuple l' p') :
    ∃! f : T ⟶ T', A.IsLevelMap h p p' f := by
  choose q hq hqp using hp.exists_input hP h
  obtain ⟨f, ⟨hf, hfp⟩, -⟩ := existsUnique_of_components hP hp'.obj_eq hp'.isOperatorTuple hp.obj_eq
    (π.map (σ.map (homOfLE h))) (fun b => q b ≫ A.functor.map (toOutput h b)) hq
  refine ⟨f, ⟨hf, fun b => ⟨q b, hqp b, hfp b⟩⟩, fun g hg => ?_⟩
  refine hp'.isOperatorTuple.hom_ext hP hp'.obj_eq fun b => ?_
  obtain ⟨q', hq', hg'⟩ := hg.exists_input b
  rw [hfp, hg', hom_ext_inputs hP fun a hab => (hq' a hab).trans (hqp b a hab).symm]

/-- **Arrows between the tuples of levels compose.** -/
theorem IsLevelMap.comp {l l' l'' : Fin (n + 1)} {h : l ≤ l'} {h' : l' ≤ l''} {T T' T'' : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    {p' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b)}
    {p'' : ∀ b : Fin (π.obj (σ.obj l'')).card, T'' ⟶ A.functor.obj (position l'' b)}
    (hp : A.IsLevelTuple l p) {f : T ⟶ T'} {g : T' ⟶ T''} (hf : A.IsLevelMap h p p' f)
    (hg : A.IsLevelMap h' p' p'' g) : A.IsLevelMap (h.trans h') p p'' (f ≫ g) := by
  refine ⟨?_, fun c => ?_⟩
  · have := hf.isHomLift
    have := hg.isHomLift
    rw [← SubOperation.map_map h h', π.map_comp]
    infer_instance
  obtain ⟨q, -, hq⟩ := hp.exists_input hP (h.trans h') c
  obtain ⟨r, hr, hgr⟩ := hg.exists_input c
  refine ⟨q, hq, ?_⟩
  let u : inputs (π := π) (σ := σ) (h.trans h') c ⟶ inputs h' c :=
    ⟨h, h, le_rfl, by rw [show σ.map (homOfLE (le_refl l'')) = 𝟙 _ from σ.map_id _, positionMap_id]⟩
  have key : q ≫ A.functor.map u = f ≫ r := hom_ext_inputs hP fun b hbc => by
    obtain ⟨s, hs, hfs⟩ := hf.exists_input b
    let v : inputs (π := π) (σ := σ) (h.trans h') c ⟶ inputs h b := ⟨le_rfl, le_rfl, h', hbc⟩
    have hv : q ≫ A.functor.map v = s := hom_ext_inputs hP fun a hab => by
      rw [Category.assoc, ← A.functor.map_comp, hs]
      exact hq a _
    rw [Category.assoc, Category.assoc, hr, hfs, ← hv, Category.assoc, ← A.functor.map_comp,
      ← A.functor.map_comp]
    rfl
  rw [Category.assoc, hgr, ← Category.assoc, ← key, Category.assoc, ← A.functor.map_comp]
  rfl

end PartValues

end SatakeTheory

end
