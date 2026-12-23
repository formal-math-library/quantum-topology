/-
Classes of arcs whose ends slide in the boundary.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected

/-!
# Classes of arcs

Two paths of a space `S` with their ends in a subset `B`, the boundary of a surface for example,
have the same class when one can be moved to the other, the ends sliding in `B`.

## Main definitions

* `StatementNotions.OpenModuli.ArcClass`: the classes of arcs.
* `StatementNotions.OpenModuli.ArcClass.map`, `StatementNotions.OpenModuli.ArcClass.reverse`: the images
  and the reverse of a class.
* `StatementNotions.OpenModuli.constantArcs`: the classes of the constant paths.
-/

open Set
open scoped unitInterval

namespace StatementNotions.OpenModuli

variable {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]

/-- The space of the paths with both ends in `B`. -/
abbrev Arcs (B : Set S) : Type _ := {γ : C(I, S) // γ 0 ∈ B ∧ γ 1 ∈ B}

/-- The classes of the paths with both ends in `B`, where the ends may slide in `B`. -/
abbrev ArcClass (B : Set S) : Type _ := ZerothHomotopy (Arcs B)

/-- The classes of the constant paths. -/
def constantArcs (B : Set S) : Set (ArcClass B) :=
  range fun b : B => .mk ⟨.const I b, b.2, b.2⟩

namespace ArcClass

variable {B : Set S} {B' : Set T} {B'' : Set U}

/-- Two paths have the same class if one can be moved to the other. -/
theorem mk_eq_mk_of_homotopy {γ γ' : Arcs B} (H : C(I × I, S)) (h0 : ∀ s, H (0, s) = γ.1 s)
    (h1 : ∀ s, H (1, s) = γ'.1 s) (hH : ∀ t, H (t, 0) ∈ B ∧ H (t, 1) ∈ B) :
    (.mk γ : ArcClass B) = .mk γ' :=
  ZerothHomotopy.sound
    { toFun := fun t => ⟨H.curry t, hH t⟩
      continuous_toFun := H.curry.continuous.subtype_mk _
      source' := Subtype.ext (ContinuousMap.ext h0)
      target' := Subtype.ext (ContinuousMap.ext h1) }

/-- The image of a class under a map that carries `B` into `B'`. -/
def map (f : C(S, T)) (hf : MapsTo f B B') : ArcClass B → ArcClass B' :=
  ZerothHomotopy.lift (fun γ => .mk ⟨f.comp γ.1, hf γ.2.1, hf γ.2.2⟩) fun _ _ p =>
    ZerothHomotopy.sound (p.map (f := fun γ : Arcs B => (⟨f.comp γ.1, hf γ.2.1, hf γ.2.2⟩ : Arcs B'))
      (((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _))

@[simp]
theorem map_mk (f : C(S, T)) (hf : MapsTo f B B') (γ : Arcs B) :
    map f hf (.mk γ) = .mk ⟨f.comp γ.1, hf γ.2.1, hf γ.2.2⟩ := rfl

theorem map_map (g : C(T, U)) (hg : MapsTo g B' B'') (f : C(S, T)) (hf : MapsTo f B B')
    (c : ArcClass B) : map g hg (map f hf c) = map (g.comp f) (hg.comp hf) c := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

theorem map_id (c : ArcClass B) : map (.id S) (mapsTo_id B) c = c := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

/-- Maps that are homotopic through maps that carry `B` into `B'` have the same effect. -/
theorem map_eq_map_of_homotopy {f g : C(S, T)} {hf : MapsTo f B B'} {hg : MapsTo g B B'}
    (F : C(I × S, T)) (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = g x)
    (hF : ∀ t, ∀ x ∈ B, F (t, x) ∈ B') (c : ArcClass B) : map f hf c = map g hg c := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact mk_eq_mk_of_homotopy (F.comp (.prodMap (.id I) γ.1)) (fun s => h0 _) (fun s => h1 _)
    fun t => ⟨hF t _ γ.2.1, hF t _ γ.2.2⟩

/-- The reversed path. -/
def reversePath (γ : Arcs B) : Arcs B :=
  ⟨γ.1.comp ⟨σ, unitInterval.continuous_symm⟩, by simp [γ.2.2], by simp [γ.2.1]⟩

/-- The class of the reversed paths. -/
def reverse : ArcClass B → ArcClass B :=
  ZerothHomotopy.lift (fun γ => .mk (reversePath γ)) fun _ _ p => ZerothHomotopy.sound (p.map
    (((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _))

theorem reverse_reverse (c : ArcClass B) : reverse (reverse c) = c := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext fun s => by simp [reversePath]))

theorem map_reverse (f : C(S, T)) (hf : MapsTo f B B') (c : ArcClass B) :
    map f hf (reverse c) = reverse (map f hf c) := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

theorem image_constantArcs_subset (f : C(S, T)) (hf : MapsTo f B B') :
    map f hf '' constantArcs B ⊆ constantArcs B' := by
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact ⟨⟨f b, hf b.2⟩, rfl⟩

end ArcClass

end StatementNotions.OpenModuli
