import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ActiveSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceHomotopy

/-!
# The discs over one parameter of a tuple

Transports of the members of a tuple along the contraction to a parameter move all discs in the
tuple onto those over that parameter, naturally in rectilinear embeddings. So in the slice over
the tuple the active discs over one parameter are right anodyne in all active discs.

## Main definitions

* `Canon.DiscsAndFamilies.transportHomotopy`
* `Canon.DiscsAndFamilies.activeOver`

## Main results

* `Canon.DiscsAndFamilies.rightAnodyne_activeOver`

See more: Lurie, *Higher algebra*, Section 5.5.2.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open scoped unitInterval

namespace Canon.DiscsAndFamilies

open coherentNerve

variable {n : ℕ} {T : FamilyTuple n} {X : SegalGamma ⊕ FamilyTuple n} {l l' : ℕ}

/-- The discs of a map to a tuple lie over a parameter. -/
def IsOver (p : TopologicalSimplex T.simplex.len) (f : DiscsAndFamiliesHom n X (.inr T) l) :
    Prop :=
  match X, f with
  | _, .embedding d => d.base = ContinuousMap.const _ p
  | _, .families _ => True

theorem IsOver.comap {p : TopologicalSimplex T.simplex.len}
    {f : DiscsAndFamiliesHom n X (.inr T) l} (h : IsOver p f)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : IsOver p (f.comap u) := by
  cases f with
  | embedding d => exact (congrArg (ContinuousMap.comp · u) h).trans rfl
  | families φ => trivial

variable (T) in
/-- The number of coordinates of a transport of a member. -/
noncomputable def transportDim (j : Fin T.index.card) : ℕ :=
  (T.transports j).choose

theorem transportDim_spec (j : Fin T.index.card) :
    ∀ q ∈ (T.member j).carrier, ∀ i, transportDim T j ≤ i → q.1.1 i = 0 :=
  (T.transports j).choose_spec.1

variable (p : TopologicalSimplex T.simplex.len)

/-- A transport of a member along the contraction to a parameter. -/
noncomputable def transport (j : Fin T.index.card) :
    Bordism.FibreTransport (Bordism.inclPoint (transportDim T j) ⁻¹' (T.member j).carrier)
      (TopologicalSimplex.contraction p) :=
  ((T.transports j).choose_spec.2 p).some

/-- A map to a tuple with its discs moved along the transports. -/
noncomputable def moveHom (u : C(TopologicalSimplex l, I))
    (f : DiscsAndFamiliesHom n X (.inr T) l) : DiscsAndFamiliesHom n X (.inr T) l :=
  match X, f with
  | _, .embedding d => .embedding
      (d.move transportDim_spec (transport p) (TopologicalSimplex.contraction_zero p) u)
  | _, .families φ => .families φ

theorem moveHom_comap (u : C(TopologicalSimplex l, I))
    (w : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : DiscsAndFamiliesHom n X (.inr T) l) :
    moveHom p (u.comp w) (f.comap w) = (moveHom p u f).comap w := by
  cases f <;> rfl

theorem indexMap_moveHom (u : C(TopologicalSimplex l, I))
    (f : DiscsAndFamiliesHom n X (.inr T) l) : indexMap (moveHom p u f) = indexMap f := by
  cases f <;> rfl

variable (T) in
/-- Moving the maps to a tuple along transports to a parameter. -/
noncomputable def transportHomotopy : ArrowHomotopy (tupleVertex T) (IsDiscs (n := n)) where
  good B :=
    { obj := fun _ ↦ {f | IsOver (X := B.obj) p f}
      map := fun u _ hf ↦ IsOver.comap hf (TopologicalSimplex.map u.unop) }
  homotopy B :=
    { app := fun L ↦ ↾fun x ↦ moveHom (X := B.obj) p (Bordism.edgeParam x.2) x.1
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        show moveHom (X := B.obj) p (Bordism.edgeParam ((Δ[1] : SSet.{0}).map f x.2))
            (DiscsAndFamiliesHom.comap (TopologicalSimplex.map f.unop) x.1) =
          DiscsAndFamiliesHom.comap (TopologicalSimplex.map f.unop)
            (moveHom (X := B.obj) p (Bordism.edgeParam x.2) x.1)
        rw [Bordism.edgeParam_map]
        exact moveHom_comap p _ _ _ }
  ι₀_homotopy B hB L g := by
    rcases B with X | T'
    · cases g with
      | embedding d =>
        exact congrArg DiscsAndFamiliesHom.embedding (d.move_eq_self _ _ _ _ fun s ↦
          Or.inl (Subtype.ext ((Bordism.edgeParam_const 0 s).trans Nat.cast_zero)))
    · exact absurd hB Bool.false_ne_true
  ι₁_homotopy B hB L g := by
    rcases B with X | T'
    · cases g with
      | embedding d =>
        refine ContinuousMap.ext fun s ↦ ?_
        show TopologicalSimplex.contraction p (d.base s, _) = p
        rw [show Bordism.edgeParam (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const L.unop ⦋1⦌ 1) : (Δ[1] : SSet.{0}).obj L) s = 1 from
            Subtype.ext ((Bordism.edgeParam_const 1 s).trans Nat.cast_one)]
        exact TopologicalSimplex.contraction_one p _
    · exact absurd hB Bool.false_ne_true
  homotopy_mem B hB L g t hg := by
    rcases B with X | T'
    · cases g with
      | embedding d =>
        refine ContinuousMap.ext fun s ↦ ?_
        show TopologicalSimplex.contraction p (d.base s, _) = p
        rw [show d.base s = p from DFunLike.congr_fun (show d.base = _ from hg) s]
        exact TopologicalSimplex.contraction_self p _
    · exact absurd hB Bool.false_ne_true
  homotopy_comp A B hA hB L f g t := by
    rcases A with X | T₁
    · rcases B with Y | T₂
      · cases f with
        | discs f =>
          cases g with
          | embedding d =>
            exact congrArg DiscsAndFamiliesHom.embedding (d.move_precomp _ _ _ f _)
      · exact absurd hB Bool.false_ne_true
    · exact absurd hA Bool.false_ne_true

/-- The active discs over a parameter of a tuple. -/
noncomputable def activeOver : (SSet.overVertex (tupleVertex T)).Subcomplex :=
  activeSlice T ⊓ (transportHomotopy T p).landingPart

theorem activeOver_le : activeOver p ≤ activeSlice T :=
  inf_le_left

theorem inPart_activeSlice {m : SimplexCategoryᵒᵖ} {x : (SSet.overVertex (tupleVertex T)).obj m}
    (hx : x ∈ (activeSlice T).obj m) : ArrowHomotopy.InPart (IsDiscs (n := n)) x := fun z hz ↦ by
  obtain ⟨⟨z⟩⟩ := z
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hz
  exact (((activeRetraction (tupleVertex T)).mem_fixedSlice_iff x).1 hx i).1

theorem indexMap_movedMap {m L : SimplexCategoryᵒᵖ}
    (x : (SSet.overVertex (tupleVertex T)).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (q : (CategoryTheory.nerve (z ⟶ w)).obj L) :
    (toGamma n).map ((transportHomotopy T p).movedMap x θ q) =
      (toGamma n).map ((x.1.map z w).app L q) := by
  have key : ∀ {B : DiscsAndFamilies n} (e : point (tupleVertex T) = B) {A : DiscsAndFamilies n}
      (g : (A ⟶[SSet.{0}] B).obj L) (t : (Δ[1] : SSet.{0}).obj L),
      (toGamma n).map (((transportHomotopy T p).moveAt e).app L (g, t)) = (toGamma n).map g := by
    rintro B rfl A g t
    exact indexMap_moveHom p _ g
  by_cases h : w.as.down = Fin.last _ ∧ z.as.down ≠ Fin.last _
  · exact (congrArg (toGamma n).map
      ((transportHomotopy T p).movedMap_of_arrow x θ h.1 h.2 q)).trans (key _ _ _)
  · exact congrArg (toGamma n).map ((transportHomotopy T p).movedMap_of_not x θ h q)

/-- The active discs over one parameter are right anodyne in all active discs. -/
theorem rightAnodyne_activeOver :
    SSet.rightAnodyne (SSet.Subcomplex.homOfLE (activeOver_le p)) := by
  let R := transportHomotopy T p
  have hstable : ∀ m x (hx : x ∈ (activeSlice T).obj m) (θ : m.unop ⟶ ⦋1⦌),
      (⟨R.moved x (inPart_activeSlice hx) θ, R.moved_last x _ θ⟩ :
        (SSet.overVertex (tupleVertex T)).obj m) ∈ (activeSlice T).obj m := by
    intro m x hx θ
    refine ((activeRetraction (tupleVertex T)).mem_fixedSlice_iff _).2 fun i ↦ ?_
    obtain ⟨hQ, hF⟩ := ((activeRetraction (tupleVertex T)).mem_fixedSlice_iff x).1 hx i
    refine ⟨hQ, ?_⟩
    have e : arrowToPoint (toGamma n) ⟨R.moved x (inPart_activeSlice hx) θ, R.moved_last x _ θ⟩
        ⟨⟨i.castSucc⟩⟩ = arrowToPoint (toGamma n) x ⟨⟨i.castSucc⟩⟩ :=
      congrArg (· ≫ eqToHom _) (indexMap_movedMap p x θ _)
    exact e.symm ▸ hF
  have h := R.rightAnodyne_landingPart (activeSlice T) (fun _ _ hx ↦ inPart_activeSlice hx) hstable
  let e : (activeOver p : SSet) ⟶ (R.landingPart.preimage (activeSlice T).ι : SSet) :=
    { app := fun m ↦ ↾fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso e :=
    ⟨{ app := fun m ↦ ↾fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
       naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  exact (SSet.rightAnodyne.cancel_left_of_respectsIso e _).2 h

end Canon.DiscsAndFamilies
