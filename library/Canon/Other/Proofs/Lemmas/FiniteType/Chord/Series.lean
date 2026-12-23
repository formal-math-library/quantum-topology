import Canon.Other.Proofs.FiniteType.ChordAlgebra

/-!
# Series of chord diagrams on strands through their homogeneous parts

A series is determined by its parts; the induced maps of completed algebras act on each part.
-/

noncomputable section

namespace Canon.FiniteType.ChordSeries

open FramedChordSpace

variable {R : Type*} [CommRing R] {m : ℕ}

theorem lof_component (x : ChordSeries R m) (n : ℕ) :
    DirectSum.lof R ℕ _ n (component R m n x) = GradedCompletion.component n x := by
  obtain ⟨a, ha⟩ := GradedCompletion.component_mem n x
  simp [component, ← ha]

@[simp] theorem component_mk (a : ∀ n, FramedChordSpace R (Skeleton.strands m) n) (n : ℕ) :
    component R m n (mk a) = a n := by
  rw [component, mk, LinearMap.comp_apply, GradedCompletion.component_mk]
  exact DirectSum.component.lof_self R (M := FramedChordSpace R (Skeleton.strands m)) n (a n)

@[ext] theorem ext {x y : ChordSeries R m} (h : ∀ n, component R m n x = component R m n y) :
    x = y :=
  GradedCompletion.ext fun n => by rw [← lof_component, ← lof_component, h]

theorem component_zero_one : component R m 0 1 = one := by
  rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_pos rfl]
  exact DirectSum.component.lof_self R (M := FramedChordSpace R (Skeleton.strands m)) 0 one

variable {m' : ℕ}
  (φ : ∀ n, FramedChordSpace R (Skeleton.strands m) n →ₗ[R]
    FramedChordSpace R (Skeleton.strands m') n)
  (map_one : φ 0 one = one)
  (map_stack : ∀ i j (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j),
    φ (i + j) (stack a b) = stack (φ i a) (φ j b))

theorem component_mapHom (x : ChordSeries R m) (n : ℕ) :
    component R m' n (mapHom φ map_one map_stack x) = φ n (component R m n x) := by
  rw [mapHom, component, LinearMap.comp_apply, GradedCompletion.component_map, ← lof_component]
  exact (congrArg (DirectSum.component R ℕ _ n) (DirectSum.toAddMonoid_of (fun n =>
    ((DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) n) ∘ₗ φ n).toAddMonoidHom)
    n (component R m n x))).trans
    (DirectSum.component.lof_self R (M := FramedChordSpace R (Skeleton.strands m')) n _)

end Canon.FiniteType.ChordSeries
