/-
Path transports on the space of a complex of flags.
-/
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.Links5.Proofs.FlagSpace

/-!
# Path transports on the space of a complex of flags

Elements of a group for the vertices of the simplices of the flags, whose quotients along an edge
are the same in all simplices that share it, give a path transport on the space of the complex.

## Main definitions and results

* `Links5.IsFlatFrame`: the condition on the elements.
* `Links5.exists_pathTransport`: the transport, on paths inside a simplex.
-/

open Set Topology Filter

namespace Links5

variable {X : Type} {n : ℕ} {s : Fin (n + 1) → Equiv.Perm X} {G : Type*} [Group G]

/-- Elements for the vertices of the simplices whose quotients along the edges agree on shared
edges. -/
def IsFlatFrame (s : Fin (n + 1) → Equiv.Perm X) (a : Fin (n + 1) → X → G) : Prop :=
  ∀ i j l, l ≠ i → l ≠ j → ∀ x, (a i (s l x))⁻¹ * a j (s l x) = (a i x)⁻¹ * a j x

/-- A point of a simplex has a coordinate that does not vanish. -/
theorem exists_coord_ne_zero (z : stdSimplex ℝ (Fin (n + 1))) : ∃ i, z.1 i ≠ 0 := by
  by_contra! h
  have := z.2.2
  simp [h] at this

/-- A vertex at which the coordinate of a point does not vanish. -/
noncomputable def leadVertex (z : stdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) :=
  (exists_coord_ne_zero z).choose

/-- The coordinate there does not vanish. -/
theorem coord_leadVertex_ne_zero (z : stdSimplex ℝ (Fin (n + 1))) : z.1 (leadVertex z) ≠ 0 :=
  (exists_coord_ne_zero z).choose_spec

/-- At a vertex it is that vertex. -/
@[simp]
theorem leadVertex_vertex (i : Fin (n + 1)) : leadVertex (stdSimplex.vertex i) = i := by
  by_contra h
  exact coord_leadVertex_ne_zero (stdSimplex.vertex i) (Pi.single_eq_of_ne h 1)

/-- The quotients agree on flags that share the cells of the two dimensions. -/
theorem IsFlatFrame.eq_of_sharesCells {a : Fin (n + 1) → X → G} (ha : IsFlatFrame s a)
    {w : Fin (n + 1) → ℝ} {x y : X} (h : SharesCells s w x y) {i j : Fin (n + 1)} (hi : w i ≠ 0)
    (hj : w j ≠ 0) : (a i x)⁻¹ * a j x = (a i y)⁻¹ * a j y :=
  h.apply_eq (f := fun x => (a i x)⁻¹ * a j x) fun l hl x =>
    ha i j l (fun e => hi (e ▸ hl)) (fun e => hj (e ▸ hl)) x

variable [Finite X]

/-- **The path transport of a flat frame.** Along a path inside a simplex it is the quotient of the
elements at vertices near the ends. -/
theorem exists_pathTransport {a : Fin (n + 1) → X → G} (ha : IsFlatFrame s a) :
    ∃ τ : PathTransport (FlagSpace s) G, ∀ (x : X) {z z' : stdSimplex ℝ (Fin (n + 1))}
      (γ : Path z z'), τ.toFun (γ.map (FlagSpace.continuous_point x)) =
        (a (leadVertex z) x)⁻¹ * a (leadVertex z') x := by
  let u : Fin (n + 1) → FlagSpace s → G := fun i p =>
    (a i (FlagSpace.exists_point p).choose)⁻¹ *
      a (leadVertex p.coord) (FlagSpace.exists_point p).choose
  have hu : ∀ i x (z : stdSimplex ℝ (Fin (n + 1))), z.1 i ≠ 0 →
      u i (FlagSpace.point s x z) = (a i x)⁻¹ * a (leadVertex z) x := fun i x z hi => by
    obtain ⟨z', h⟩ := (FlagSpace.exists_point (FlagSpace.point s x z)).choose_spec
    obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 h
    exact ha.eq_of_sharesCells h hi (coord_leadVertex_ne_zero _)
  have hopen : ∀ i : Fin (n + 1), IsOpen {z : stdSimplex ℝ (Fin (n + 1)) | z.1 i ≠ 0} :=
    fun i => isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn
    (fun i => {p : FlagSpace s | p.coord.1 i ≠ 0})
    (fun i => (hopen i).preimage FlagSpace.continuous_coord)
    (fun p => exists_coord_ne_zero p.coord) u fun i j p hp => by
      obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
      filter_upwards [(FlagSpace.isOpen_star z.1 x).mem_nhds (FlagSpace.point_mem_star x z)]
        with q hq
      obtain ⟨y, z', rfl⟩ := FlagSpace.exists_point q
      obtain ⟨h, hz⟩ := FlagSpace.point_mem_star_iff.1 hq
      rw [hu j y z' (hz j hp.2), hu i y z' (hz i hp.1), hu j x z hp.2, hu i x z hp.1]
      have := ha.eq_of_sharesCells h (i := j) (j := i) hp.2 hp.1
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      exact this.symm
  refine ⟨τ, fun x z z' γ => ?_⟩
  have key : (τ.comap ⟨_, FlagSpace.continuous_point x⟩).IsPotentialOn
      (⋃ i, {z : stdSimplex ℝ (Fin (n + 1)) | z.1 i ≠ 0}) fun z => a (leadVertex z) x := by
    refine PathTransport.IsPotentialOn.iUnion hopen fun i z z' γ hγ => ?_
    have h0 := hγ 0
    have h1 := hγ 1
    rw [γ.source] at h0
    rw [γ.target] at h1
    refine (hτ i (γ.map (FlagSpace.continuous_point x)) fun t => hγ t).trans ?_
    rw [hu i x z h0, hu i x z' h1]
    group
  exact key γ fun t => mem_iUnion.2 (exists_coord_ne_zero (γ t))

end Links5
