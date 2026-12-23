/-
A regluing with an exact lift develops.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing
import Canon.Lemmas.NormalSurfaces.Haken.Normalise

/-!
# Regluings with exact lifts develop

The points of the layers of a lifted regluing are those of the regluing, one for every element of
the group.  So when a pairing of the lifted layers lies over a pairing and makes the lifted surface
exact, the surface of the pairing develops, and so does a state with these points as crossings.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.develops_of_lift`: the descent.
* `NormalSurfaces.Haken.Naming.Regluing.develops_state`: the state of a regluing develops.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)
  (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- The point of a layer below a point of a lifted layer. -/
def nodeBelow (n : (R.lift hκ).Node) : R.Node :=
  ⟨(n.1.1, flagBelow n.1.2), by
    rw [← flagHeight_comp_flagBelow]
    exact n.2⟩

/-- A point of a layer in one copy. -/
def liftNode (n : R.Node) (h : G) : (R.lift hκ).Node :=
  ⟨(n.1.1, liftFlag n.1.2 h), by
    show R.mem n.1.1 (n.1.2, flagHeight (N.point ∘ flagBelow) (liftFlag n.1.2 h)) = true
    rw [flagHeight_comp_flagBelow]
    exact n.2⟩

/-- A point of a lifted layer is that below in its copy. -/
theorem eq_liftNode (n : (R.lift hκ).Node) :
    n = R.liftNode hκ (R.nodeBelow hκ n) n.1.2.tetrahedron.2 :=
  rfl

/-- **A pairing with an exact lift develops.** -/
theorem develops_of_lift {e : Perm R.Node} {e' : Perm (R.lift hκ).Node}
    (he' : ∀ n, (e' n).1.2.tetrahedron = n.1.2.tetrahedron)
    (hover : ∀ n, R.nodeBelow hκ (e' n) = e (R.nodeBelow hκ n))
    (hE : IsExactSurface e' (R.lift hκ).sidePerm (R.lift hκ).sheetPerm) :
    FlagMove.Develops e R.sidePerm R.sheetPerm
      fun n => κ (n.1.2.tetrahedron, n.1.2.face) := by
  have hend : ∀ n h, e' (R.liftNode hκ n h) = R.liftNode hκ (e n) h := fun n h => by
    rw [R.eq_liftNode hκ (e' (R.liftNode hκ n h)), hover, he']
    rfl
  have hside : ∀ n h, (R.lift hκ).sidePerm (R.liftNode hκ n h) =
      R.liftNode hκ (R.sidePerm n) h := fun n h =>
    Subtype.ext (Prod.ext rfl (sidePerm_liftFlag n.1.2 h))
  have hsheet : ∀ n h, (R.lift hκ).sheetPerm (R.liftNode hκ n h) =
      R.liftNode hκ (R.sheetPerm n) (h * κ (n.1.2.tetrahedron, n.1.2.face)) := fun n h =>
    Subtype.ext (Prod.ext rfl (sheetPerm_liftFlag hκ hx n.1.2 h))
  intro H _ F hF₁ hF₂
  let F' : (R.lift hκ).Node → H := fun n => F (R.nodeBelow hκ n) n.1.2.tetrahedron.2
  have hF' : ∀ n h, F' (R.liftNode hκ n h) = F n h := fun _ _ => rfl
  obtain ⟨P, hP₁, hP₂, hP⟩ := hE H F' (fun n => by
      rw [R.eq_liftNode hκ n, hside, hF', hF', hF₁]) fun n => by
      rw [R.eq_liftNode hκ n, hsheet, hend, hend, hF', hF', hF', hF']
      exact hF₂ _ _
  refine ⟨fun n h => P (R.liftNode hκ n h), fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
  · show P (R.liftNode hκ (R.sidePerm n) h) = _
    rw [← hside, hP₁]
  · show P (R.liftNode hκ (R.sheetPerm n) _) = _
    rw [← hsheet, hP₂]
  · have h' := hP (R.liftNode hκ n h)
    rwa [hend, hF', hF'] at h'

/-- **A state with the points of the layers as crossings develops**, when the lifted pairing is
exact. -/
theorem develops_state {M : ℕ} {Q : State g M} {e : Perm R.Node}
    {e' : Perm (R.lift hκ).Node} (E : R.Node ≃ Q.Crossing)
    (hplace : ∀ n, (E n).tetrahedron = n.1.2.tetrahedron ∧ (E n).face = n.1.2.face)
    (hside : ∀ n, Q.sidePerm (E n) = E (R.sidePerm n))
    (hsheet : ∀ n, Q.sheetPerm (E n) = E (R.sheetPerm n))
    (hend : ∀ n, Q.endPerm (E n) = E (e n))
    (he' : ∀ n, (e' n).1.2.tetrahedron = n.1.2.tetrahedron)
    (hover : ∀ n, R.nodeBelow hκ (e' n) = e (R.nodeBelow hκ n))
    (hE : IsExactSurface e' (R.lift hκ).sidePerm (R.lift hκ).sheetPerm) :
    Q.Develops κ :=
  (R.develops_of_lift hκ he' hover hE).congr E (fun n => (hend n).symm)
    (fun n => (hside n).symm) (fun n => (hsheet n).symm) fun n => by
      rw [(hplace n).1, (hplace n).2]

end NormalSurfaces.Haken.Naming.Regluing
