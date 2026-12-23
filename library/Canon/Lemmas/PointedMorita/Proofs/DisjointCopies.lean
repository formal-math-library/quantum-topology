import Canon.Lemmas.Checks.Proofs.PointedMorita.Sheets
import Canon.Lemmas.PointedMorita.Proofs.PartitionTransport

/-!
# Prefactorization algebras on a disjoint union

Let the space `X` be the disjoint union of finitely many copies of `Z`.  Every open subset of `X` is
the disjoint union of its parts in the copies, so an algebra on the open subsets of `X` that turns
disjoint unions into tensor products is determined by its restrictions to the copies.

## Main definitions

* `FactorizationHomology.IsCopies`: a space is the disjoint union of copies of another one.
* `FactorizationHomology.KeepsUnions`: families of maps that turn disjoint unions into tensor
  products.

## Main results

* `FactorizationHomology.IsCopies.equivalent_of_images`: such families are determined by their
  restrictions to the copies.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {r : ℕ}

/-- The space `X` *is the disjoint union of copies* `e i` of `Z`.  The open subsets of the copies
are the images `c i U` of open subsets `U` of `Z`, and an open subset `W` of `X` has the traces
`s i W` in the copies. -/
structure IsCopies (e : Fin r → Z → X) (c : Fin r → Opens Z →o Opens X)
    (s : Fin r → Opens X →o Opens Z) : Prop where
  mem_trace : ∀ {i W x}, x ∈ s i W ↔ e i x ∈ W
  mem_image : ∀ {i U y}, y ∈ c i U ↔ ∃ x ∈ U, e i x = y
  injective : ∀ {i j x y}, e i x = e j y → i = j ∧ x = y
  surjective : ∀ y, ∃ i x, e i x = y

namespace IsCopies

variable {e : Fin r → Z → X} {c : Fin r → Opens Z →o Opens X} {s : Fin r → Opens X →o Opens Z}
  (h : IsCopies e c s)

section

include h

theorem disjoint_trace (i : Fin r) (U V : Opens X) (hUV : Disjoint (U : Set X) V) :
    Disjoint (s i U : Set Z) (s i V) :=
  Set.disjoint_left.2 fun _ hx hx' =>
    Set.disjoint_left.1 hUV (h.mem_trace.1 hx) (h.mem_trace.1 hx')

theorem disjoint_image (i : Fin r) (U V : Opens Z) (hUV : Disjoint (U : Set Z) V) :
    Disjoint (c i U : Set X) (c i V) :=
  Set.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨x, hxU, rfl⟩ := h.mem_image.1 hx
    obtain ⟨y, hy, hxy⟩ := h.mem_image.1 hx'
    exact Set.disjoint_left.1 hUV hxU ((h.injective hxy).2 ▸ hy)

theorem trace_image (i : Fin r) : (s i).comp (c i) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun U => by
    ext x
    exact ⟨fun hx => by
      obtain ⟨y, hy, hxy⟩ := h.mem_image.1 (h.mem_trace.1 hx)
      exact (h.injective hxy).2 ▸ hy, fun hx => h.mem_trace.2 (h.mem_image.2 ⟨x, hx, rfl⟩)⟩)

theorem trace_image_of_ne {i j : Fin r} (hij : i ≠ j) (U : Opens Z) : s i (c j U) = ⊥ := by
  ext x
  refine ⟨fun hx => ?_, fun hx => hx.elim⟩
  obtain ⟨y, -, hxy⟩ := h.mem_image.1 (h.mem_trace.1 hx)
  exact (hij (h.injective hxy).1.symm).elim

theorem image_trace_le (i : Fin r) (W : Opens X) : c i (s i W) ≤ W := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := h.mem_image.1 hy
  exact h.mem_trace.1 hx

theorem disjoint_of_ne {i j : Fin r} (hij : i ≠ j) (U V : Opens Z) :
    Disjoint (c i U : Set X) (c j V) :=
  Set.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨x, -, rfl⟩ := h.mem_image.1 hx
    obtain ⟨y, -, hxy⟩ := h.mem_image.1 hx'
    exact hij (h.injective hxy).1.symm

/-- The functor to the families of traces in the copy `i`. -/
def traces (i : Fin r) : OpenFam X ⥤ OpenFam Z :=
  OpenFam.mapOpens (s i) (h.disjoint_trace i)

/-- The functor to the families of images in the copy `i`. -/
def images (i : Fin r) : OpenFam Z ⥤ OpenFam X :=
  OpenFam.mapOpens (c i) (h.disjoint_image i)

omit h in
variable (c s) in
/-- The part of a member of a family in one of the copies. -/
def part (W : OpenFam X) (p : Fin r × Fin W.card) : Opens X :=
  c p.1 (s p.1 (W.mem p.2))

omit h in
theorem part_mono {U W : OpenFam X} {p : Fin r × Fin U.card} {p' : Fin r × Fin W.card}
    (h₁ : p.1 = p'.1) (h₂ : U.mem p.2 ≤ W.mem p'.2) : part c s U p ≤ part c s W p' := by
  rw [part, part, h₁]
  exact (c _).monotone ((s _).monotone h₂)

theorem disjoint_part {U : OpenFam X} {p p' : Fin r × Fin U.card} (hne : p ≠ p')
    (hU : p.2 ≠ p'.2 → Disjoint (U.mem p.2 : Set X) (U.mem p'.2)) :
    Disjoint (part c s U p : Set X) (part c s U p') := by
  by_cases h₁ : p.1 = p'.1
  · rw [part, part, h₁]
    exact h.disjoint_image _ _ _ (h.disjoint_trace _ _ _ (hU fun h₂ => hne (Prod.ext h₁ h₂)))
  · exact h.disjoint_of_ne h₁ _ _

/-- The functor that splits the members of a family into their parts in the copies. -/
def split : OpenFam X ⥤ OpenFam X where
  obj W := ⟨r * W.card, fun p => part c s W (finProdFinEquiv.symm p)⟩
  map {U W} f := ⟨FinPtd.smash.{u}.map (X := (FinPtd.of r, FinPtd.of U.card))
    (Y := (FinPtd.of r, FinPtd.of W.card)) (𝟙 _, f.1), fun p p' hp => by
      obtain ⟨h₁, h₂⟩ := (smash_map_eq_some_iff _ _ _ _).1 hp
      exact part_mono (Option.some_injective _ h₁) (f.2.1 _ _ h₂), fun p p' t hp hp' hne =>
      h.disjoint_part (fun h' => hne (finProdFinEquiv.symm.injective h')) fun h' =>
        f.2.2 _ _ _ ((smash_map_eq_some_iff _ _ _ _).1 hp).2
          ((smash_map_eq_some_iff _ _ _ _).1 hp').2 h'⟩
  map_id W := Subtype.ext (FinPtd.smash.{u}.map_id (FinPtd.of r, FinPtd.of W.card))
  map_comp {U V W} f g := Subtype.ext (FinPtd.smash.{u}.map_comp
    (X := (FinPtd.of r, FinPtd.of U.card)) (Y := (FinPtd.of r, FinPtd.of V.card))
    (Z := (FinPtd.of r, FinPtd.of W.card)) (𝟙 _, f.1) (𝟙 _, g.1))

omit h in
/-- Keeping a copy is natural. -/
theorem smash_map_bind_ite {m n : ℕ} (f : FinPtd.of.{u} m ⟶ FinPtd.of n) (i : Fin r)
    (p : Fin (r * m)) :
    (FinPtd.smash.{u}.map (X := (FinPtd.of r, FinPtd.of m)) (Y := (FinPtd.of r, FinPtd.of n))
        (𝟙 _, f) p).bind (fun p : Fin (r * n) =>
          if (finProdFinEquiv.symm p).1 = i then some (finProdFinEquiv.symm p).2 else none) =
      (if (finProdFinEquiv.symm p).1 = i then some (finProdFinEquiv.symm p).2
        else none).bind f := by
  change ((some (finProdFinEquiv.symm p).1).bind fun x =>
    (f (finProdFinEquiv.symm p).2).map fun y => finProdFinEquiv (x, y)).bind _ = _
  rw [Option.bind_some]
  cases h : f (finProdFinEquiv.symm p).2 with
  | none =>
    split_ifs with h'
    · exact h.symm
    · rfl
  | some y =>
    rw [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]
    split_ifs with h'
    · exact h.symm
    · rfl

omit h in
/-- Folding the copies is natural. -/
theorem smash_map_bind_some {m n : ℕ} (f : FinPtd.of.{u} m ⟶ FinPtd.of n) (p : Fin (r * m)) :
    (FinPtd.smash.{u}.map (X := (FinPtd.of r, FinPtd.of m)) (Y := (FinPtd.of r, FinPtd.of n))
        (𝟙 _, f) p).bind (fun p : Fin (r * n) => some (finProdFinEquiv.symm p).2) =
      (some (finProdFinEquiv.symm p).2).bind f := by
  change ((some (finProdFinEquiv.symm p).1).bind fun x =>
    (f (finProdFinEquiv.symm p).2).map fun y => finProdFinEquiv (x, y)).bind _ = _
  rw [Option.bind_some]
  cases h : f (finProdFinEquiv.symm p).2 with
  | none => exact h.symm
  | some y =>
    rw [Option.map_some, Option.bind_some, Equiv.symm_apply_apply]
    exact h.symm

/-- The parts of the members of a family in the copy `i`. -/
def toPart (i : Fin r) : split h ⟶ traces h i ⋙ images h i where
  app W := ⟨fun p : Fin (r * W.card) =>
      if (finProdFinEquiv.symm p).1 = i then some (finProdFinEquiv.symm p).2 else none,
    fun p (j : Fin W.card) hp => by
      obtain ⟨h₁, h₂⟩ := Option.ite_none_right_eq_some.1 hp
      exact part_mono (W := W) (p' := (i, j)) h₁
        (le_of_eq (congrArg W.mem (Option.some_injective _ h₂))),
    fun p p' j hp hp' hne => by
      obtain ⟨h₁, h₂⟩ := Option.ite_none_right_eq_some.1 hp
      obtain ⟨h₁', h₂'⟩ := Option.ite_none_right_eq_some.1 hp'
      exact (hne (finProdFinEquiv.symm.injective (Prod.ext (h₁.trans h₁'.symm)
        (Option.some_injective _ (h₂.trans h₂'.symm))))).elim⟩
  naturality _ _ f := Subtype.ext (funext fun p => smash_map_bind_ite.{u} f.1 i p)

/-- The members of a family are the unions of their parts. -/
def toWhole : split h ⟶ 𝟭 (OpenFam X) where
  app W := ⟨fun p : Fin (r * W.card) => some (finProdFinEquiv.symm p).2, fun _ _ hp =>
      (h.image_trace_le _ _).trans (le_of_eq (congrArg W.mem (Option.some_injective _ hp))),
    fun _ _ _ hp hp' hne =>
      h.disjoint_part (fun h' => hne (finProdFinEquiv.symm.injective h')) fun h' =>
        (h' (Option.some_injective _ (hp.trans hp'.symm))).elim⟩
  naturality _ _ f := Subtype.ext (funext fun p => smash_map_bind_some.{u} f.1 p)

/-- The copies divide the families of parts. -/
theorem isPartition_toPart :
    IsPartition fun i => Functor.whiskerRight (toPart h i) (OpenFam.index X) where
  isInert i W j := by
    refine ⟨finProdFinEquiv (i, j), ?_, fun (p : Fin (r * W.card)) hp => ?_⟩
    · exact (if_pos (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j)))).trans
        (congrArg (fun q => some q.2) (finProdFinEquiv.symm_apply_apply (i, j)))
    · obtain ⟨h₁, h₂⟩ := Option.ite_none_right_eq_some.1 hp
      exact (Equiv.symm_apply_eq _).1 (Prod.ext h₁ (Option.some_injective _ h₂))
  existsUnique W (p : Fin (r * W.card)) := by
    refine ⟨(finProdFinEquiv.symm p).1, fun hp => ?_, fun i hi => by_contra fun hne => hi ?_⟩
    · exact Option.some_ne_none _ ((if_pos rfl).symm.trans hp)
    · exact if_neg (Ne.symm hne)

end

end IsCopies

variable {K V : SSet.{u}} {q : V ⟶ nerve FinPtd.{u}}

/-- A family of maps from the families of open subsets of `X` to `V` *keeps unions* if it sends each
morphism of families, in which every member of the target is the disjoint union of the members that
go to it, to a coCartesian edge. -/
structure KeepsUnions (q : V ⟶ nerve FinPtd.{u}) (A : nerve (OpenFam X) ⊗ K ⟶ V) : Prop where
  comp_eq : A ≫ q = fst _ K ≫ nerveMap (OpenFam.index X)
  isCoCartesianEdge : ∀ {U W : OpenFam X} (f : U ⟶ W),
    (∀ b, ∀ x ∈ W.mem b, ∃ a, f.1 a = some b ∧ x ∈ U.mem a) → ∀ k,
      IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f, K.σ 0 k))

namespace IsCopies

variable {e : Fin r → Z → X} {c : Fin r → Opens Z →o Opens X} {s : Fin r → Opens X →o Opens Z}
  (h : IsCopies e c s) {A A' : nerve (OpenFam X) ⊗ K ⟶ V}

/-- The parts of a family in a copy are members of the family of all parts. -/
theorem exists_toPart_eq (i : Fin r) (W : OpenFam X) (j : Fin W.card) {x : X}
    (hx : x ∈ c i (s i (W.mem j))) :
    ∃ a, ((toPart h i).app W).1 a = some j ∧ x ∈ ((split h).obj W).mem a := by
  refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
  · exact (if_pos (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j)))).trans
      (congrArg (fun q => some q.2) (finProdFinEquiv.symm_apply_apply (i, j)))
  · change x ∈ part c s W (finProdFinEquiv.symm (finProdFinEquiv (i, j)))
    rwa [Equiv.symm_apply_apply]

/-- The members of a family are the unions of their parts. -/
theorem exists_toWhole_eq (W : OpenFam X) (j : Fin W.card) {x : X} (hx : x ∈ W.mem j) :
    ∃ a, ((toWhole h).app W).1 a = some j ∧ x ∈ ((split h).obj W).mem a := by
  obtain ⟨i, z, rfl⟩ := h.surjective x
  refine ⟨finProdFinEquiv (i, j), congrArg (fun q : Fin r × Fin W.card => some q.2)
    (finProdFinEquiv.symm_apply_apply (i, j)), ?_⟩
  change e i z ∈ part c s W (finProdFinEquiv.symm (finProdFinEquiv (i, j)))
  rw [Equiv.symm_apply_apply]
  exact h.mem_image.2 ⟨z, h.mem_trace.2 hx, rfl⟩

theorem isNaturalTransport_toPart (hA : KeepsUnions q A) (i : Fin r) :
    IsNaturalTransport q (fst (nerve (OpenFam X)) K)
      (Functor.whiskerRight (toPart h i) (OpenFam.index X)) (nerveMap (split h) ▷ K ≫ A)
      (nerveMap (traces h i) ▷ K ≫ nerveMap (images h i) ▷ K ≫ A) := by
  rw [← comp_whiskerRight_assoc]
  exact isNaturalTransport_of_isCoCartesianEdge hA.comp_eq (toPart h i) fun W k =>
    hA.isCoCartesianEdge ((toPart h i).app W) (fun j _ hx => h.exists_toPart_eq i W j hx) k

theorem isNaturalTransport_toWhole (hA : KeepsUnions q A) :
    IsNaturalTransport q (fst (nerve (OpenFam X)) K)
      (Functor.whiskerRight (toWhole h) (OpenFam.index X)) (nerveMap (split h) ▷ K ≫ A) A := by
  have := isNaturalTransport_of_isCoCartesianEdge hA.comp_eq (toWhole h) fun W k =>
    hA.isCoCartesianEdge ((toWhole h).app W) (fun j _ hx => h.exists_toWhole_eq W j hx) k
  rwa [show nerveMap (𝟭 (OpenFam X)) ▷ K ≫ A = A from (congrArg (· ≫ A) (id_whiskerRight _ _)).trans
    (Category.id_comp _)] at this

/-- **A prefactorization algebra on several copies is determined by its restrictions to them.** -/
theorem equivalent_of_images [hq : IsSymmetricMonoidal q] (hA : KeepsUnions q A)
    (hA' : KeepsUnions q A') (hi : ∀ i, AreNaturallyEquivalentOver q (nerveMap (images h i) ▷ K ≫ A)
      (nerveMap (images h i) ▷ K ≫ A')) : AreNaturallyEquivalentOver q A A' := by
  refine (h.isNaturalTransport_toWhole hA).equivalent hq.isCoCartesianFibration
    (h.isNaturalTransport_toWhole hA') ?_
  refine h.isPartition_toPart.equivalent_of_transports (fun i => h.isNaturalTransport_toPart hA i)
    (h.isNaturalTransport_toWhole hA).start_comp (fun i => h.isNaturalTransport_toPart hA' i)
    (h.isNaturalTransport_toWhole hA').start_comp fun i => ?_
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _ (hi i)

end IsCopies

end FactorizationHomology
