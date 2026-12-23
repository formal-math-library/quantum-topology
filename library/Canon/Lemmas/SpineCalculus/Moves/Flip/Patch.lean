/-
The tetrahedra of a bistellar flip in a triangulation.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Weights
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Labels

/-!
# Patches of bistellar flips

In a bistellar flip the old tetrahedra miss one name of `P` each, the new ones one name of `Pᶜ`.
All maps of vertices between two of these tetrahedra, across an inner side or from an outer side
to the side that takes its place, exchange the two missed names and keep the others. A patch in a
triangulation is such a family of old tetrahedra, glued to each other by these maps. A point of the
patch is known by its five weights.

## Main definitions

* `SpineCalculus.Flip.name`, `SpineCalculus.Flip.corr`: names of vertices and maps of vertices.
* `SpineCalculus.Flip.landing`: a map of the patch read on weights.
* `SpineCalculus.Flip.Patch`: the old tetrahedra of a flip in a triangulation.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus.Flip

/-- The name of a vertex of the tetrahedron that misses `p`, its vertices ordered by `π`. -/
def name (p : Fin 5) (π : Perm (Fin 4)) (a : Fin 4) : Fin 5 :=
  p.succAbove (π a)

/-- The vertex with a given name. -/
def place (p : Fin 5) (π : Perm (Fin 4)) (v : Fin 5) : Fin 4 :=
  π.symm (placeBeside p v)

/-- The map of vertices from the tetrahedron that misses `p` to the one that misses `q`. -/
def corr (p q : Fin 5) (π ρ : Perm (Fin 4)) : Perm (Fin 4) :=
  ρ⁻¹ * apexExchange p q * π

/-- A vertex never has the missed name. -/
theorem name_ne (p : Fin 5) (π : Perm (Fin 4)) (a : Fin 4) : name p π a ≠ p :=
  Fin.succAbove_ne _ _

/-- Different vertices have different names. -/
theorem name_injective (p : Fin 5) (π : Perm (Fin 4)) : Function.Injective (name p π) :=
  Fin.succAbove_right_injective.comp π.injective

/-- The vertex with a given name has that name. -/
theorem name_place {p v : Fin 5} (π : Perm (Fin 4)) (h : v ≠ p) : name p π (place p π v) = v := by
  rw [name, place, Equiv.apply_symm_apply, succAbove_placeBeside p v h]

/-- A vertex is the one with its name. -/
theorem place_name (p : Fin 5) (π : Perm (Fin 4)) (a : Fin 4) : place p π (name p π a) = a :=
  name_injective p π (name_place π (name_ne p π a))

/-- The exchange of places exchanges the two missed names. -/
theorem succAbove_apexExchange_eq_swap : ∀ (p q : Fin 5) (i : Fin 4),
    q.succAbove (apexExchange p q i) = Equiv.swap p q (p.succAbove i) := by
  decide +kernel

/-- The map of vertices exchanges the two missed names and keeps the others. -/
theorem name_corr (p q : Fin 5) (π ρ : Perm (Fin 4)) (a : Fin 4) :
    name q ρ (corr p q π ρ a) = Equiv.swap p q (name p π a) := by
  simp [name, corr, succAbove_apexExchange_eq_swap]

/-- The map of vertices back is the inverse one. -/
theorem corr_symm (p q : Fin 5) (π ρ : Perm (Fin 4)) :
    (corr p q π ρ)⁻¹ = corr q p ρ π := by
  refine inv_eq_of_mul_eq_one_left (Equiv.ext fun a => name_injective p π ?_)
  rw [Perm.mul_apply, name_corr, name_corr, Equiv.swap_comm, Equiv.swap_apply_self]
  rfl

/-- The map of vertices carries the vertex named by the other missed name to that one. -/
theorem corr_place {p q : Fin 5} (π ρ : Perm (Fin 4)) (h : p ≠ q) :
    corr p q π ρ (place p π q) = place q ρ p :=
  name_injective q ρ (by rw [name_corr, name_place π h.symm, name_place ρ h,
    Equiv.swap_apply_right])

/-- The five weights of a point of the tetrahedron that misses `p`. -/
def weight (p : Fin 5) (π : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : Fin 5 → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) p 0 fun i => (x : Fin 4 → ℝ) (π.symm i)

/-- The missed name has weight zero. -/
theorem weight_self (p : Fin 5) (π : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    weight p π x p = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _

/-- The weight at the name of a vertex is its coordinate. -/
theorem weight_name (p : Fin 5) (π : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    weight p π x (name p π a) = (x : Fin 4 → ℝ) a := by
  rw [weight, name, Fin.insertNth_apply_succAbove, Equiv.symm_apply_apply]

/-- The weights of a point are a point before the flip. -/
theorem isFlipPoint_weight {P : Finset (Fin 5)} {p : Fin 5} (hp : p ∈ P) (π : Perm (Fin 4))
    (x : stdSimplex ℝ (Fin 4)) : IsFlipPoint P (weight p π x) := by
  refine ⟨⟨fun v => ?_, ?_⟩, p, hp, weight_self p π x⟩
  · obtain rfl | h := eq_or_ne v p
    · rw [weight_self]
    · rw [← name_place π h, weight_name]
      exact x.2.1 _
  · rw [Fin.sum_univ_succAbove _ p, weight_self, zero_add, ← Equiv.sum_comp π]
    exact (Finset.sum_congr rfl fun a _ => weight_name p π x a).trans x.2.2

/-- The weights depend continuously on the point. -/
theorem continuous_weight (p : Fin 5) (π : Perm (Fin 4)) : Continuous (weight p π) :=
  continuous_const.finInsertNth _
    (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val)

variable {P : Finset (Fin 5)}

/-- The point with given weights in the tetrahedron that misses `p`. -/
def piece (p : Fin 5) (π : Perm (Fin 4)) (u : FlipPoint P) (h : u.1 p = 0) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun a => u.1 (name p π a), fun _ => u.2.1.1 _, by
    have hs := u.2.1.2
    rw [Fin.sum_univ_succAbove _ p, h, zero_add, ← Equiv.sum_comp π] at hs
    exact hs⟩

/-- The weights of the point with given weights are those weights. -/
theorem weight_piece (p : Fin 5) (π : Perm (Fin 4)) (u : FlipPoint P) (h : u.1 p = 0) :
    weight p π (piece p π u h) = u.1 := by
  funext v
  obtain rfl | hv := eq_or_ne v p
  · rw [weight_self, h]
  · rw [← name_place π hv, weight_name]
    rfl

/-- A point is the point with its weights. -/
theorem piece_weight {p : Fin 5} (π : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (u : FlipPoint P)
    (hu : u.1 = weight p π x) (h : u.1 p = 0) : piece p π u h = x :=
  Subtype.ext (funext fun a => (congrFun hu _).trans (weight_name p π x a))

/-- A point of a side and the point across it have the same weights. -/
theorem weight_corr {p q : Fin 5} (hpq : p ≠ q) (π ρ : Perm (Fin 4))
    (x y : stdSimplex ℝ (Fin 4)) (hx : (x : Fin 4 → ℝ) (place p π q) = 0)
    (hy : ∀ a, (y : Fin 4 → ℝ) (corr p q π ρ a) = (x : Fin 4 → ℝ) a) :
    weight q ρ y = weight p π x := by
  funext v
  obtain rfl | hvp := eq_or_ne v p
  · rw [weight_self, ← name_place ρ hpq, weight_name, ← corr_place π ρ hpq, hy, hx]
  obtain rfl | hvq := eq_or_ne v q
  · rw [weight_self, ← name_place π hpq.symm, weight_name, hx]
  obtain ⟨a, rfl⟩ : ∃ a, name p π a = v := ⟨_, name_place π hvp⟩
  rw [weight_name, ← hy, ← weight_name q ρ, name_corr, Equiv.swap_apply_of_ne_of_ne hvp hvq]

/-- A map of the tetrahedra of a patch, read on the weights. -/
def landing {Z : Type*} (order : ↥P → Perm (Fin 4)) (e : ↥P → stdSimplex ℝ (Fin 4) → Z)
    (u : FlipPoint P) : Z :=
  e ⟨u.2.2.choose, u.2.2.choose_spec.1⟩
    (piece _ (order ⟨u.2.2.choose, u.2.2.choose_spec.1⟩) u u.2.2.choose_spec.2)

/-- Maps of the tetrahedra agree on the common sides. -/
def Agree {Z : Type*} (order : ↥P → Perm (Fin 4)) (e : ↥P → stdSimplex ℝ (Fin 4) → Z) : Prop :=
  ∀ (p q : ↥P), p ≠ q → ∀ x y : stdSimplex ℝ (Fin 4),
    (x : Fin 4 → ℝ) (place p (order p) q) = 0 →
      (∀ a, (y : Fin 4 → ℝ) (corr p q (order p) (order q) a) = (x : Fin 4 → ℝ) a) → e p x = e q y

/-- Any tetrahedron that contains the weights gives the map read on them. -/
theorem landing_eq {Z : Type*} {order : ↥P → Perm (Fin 4)} {e : ↥P → stdSimplex ℝ (Fin 4) → Z}
    (he : Agree order e) (u : FlipPoint P) (q : ↥P) (h : u.1 q = 0) :
    landing order e u = e q (piece q (order q) u h) := by
  obtain ⟨p, hp, hp0⟩ : ∃ p : ↥P, ∃ hp : u.1 p = 0,
      landing order e u = e p (piece p (order p) u hp) :=
    ⟨⟨u.2.2.choose, u.2.2.choose_spec.1⟩, u.2.2.choose_spec.2, rfl⟩
  rw [hp0]
  obtain rfl | hpq := eq_or_ne p q
  · rfl
  refine he p q hpq _ _ ?_ fun a => ?_
  · show u.1 (name _ _ (place _ _ _)) = 0
    rw [name_place _ (Subtype.coe_injective.ne hpq).symm]
    exact h
  · show u.1 (name _ _ (corr _ _ _ _ a)) = u.1 (name _ _ a)
    rw [name_corr, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · exact absurd h₁ (name_ne _ _ _)
    · rw [h₂]; exact hp.trans h.symm
    · rfl

/-- The map of a point, read on its weights. -/
theorem landing_weight {Z : Type*} {order : ↥P → Perm (Fin 4)}
    {e : ↥P → stdSimplex ℝ (Fin 4) → Z} (he : Agree order e) (u : FlipPoint P) (p : ↥P)
    (x : stdSimplex ℝ (Fin 4)) (hu : u.1 = weight p (order p) x) :
    landing order e u = e p x := by
  have h : u.1 p = 0 := by rw [hu, weight_self]
  rw [landing_eq he u p h, piece_weight (order p) x u hu h]

/-- A map of a patch that is continuous on the tetrahedra is continuous on the weights. -/
theorem continuous_landing {Z : Type*} [TopologicalSpace Z] {order : ↥P → Perm (Fin 4)}
    {e : ↥P → stdSimplex ℝ (Fin 4) → Z} (he : Agree order e) (hc : ∀ p, Continuous (e p)) :
    Continuous (landing order e) := by
  have hu : (Set.univ : Set (FlipPoint P)) = ⋃ p : ↥P, {u | u.1 p = 0} :=
    (Set.eq_univ_of_forall fun u =>
      Set.mem_iUnion.2 ⟨⟨u.2.2.choose, u.2.2.choose_spec.1⟩, u.2.2.choose_spec.2⟩).symm
  rw [← continuousOn_univ, hu]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun p => isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
    fun p => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ?_ fun u => (landing_eq he u.1 p u.2).symm
  have hp : Continuous fun u : {u : FlipPoint P // u.1 p = 0} => piece p (order p) u.1 u.2 := by
    unfold piece
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact ((continuous_apply (name p (order p) a)).comp continuous_subtype_val).comp
      continuous_subtype_val
  exact (hc p).comp hp

variable {M : Type*} [TopologicalSpace M]

/-- A point of a side is the point glued to it. -/
theorem point_neighbourSide (T : GluedTetrahedra M) (hI : ∀ t a, ¬ T.ideal t a) (t : T.Tet)
    (a : Fin 4) (x y : stdSimplex ℝ (Fin 4)) (hx : (x : Fin 4 → ℝ) a = 0)
    (hy : ∀ c, (y : Fin 4 → ℝ) (T.gluingPerm t a c) = (x : Fin 4 → ℝ) c) :
    point T hI t x = point T hI (T.neighbourSide t a).1 y := by
  refine point_eq_of_glued hI (p := ⟨t, x⟩) (q := ⟨_, y⟩) ⟨a, hx, ?_, fun c => ?_⟩
  · rfl
  · obtain ⟨f, b, hz⟩ := T.exists_side_eq (t, a)
    rw [← hy c]
    congr 1
    show (pairedGluing T).vertexMap (t, a) c = T.gluingPerm t a c
    rw [← hz, pairedGluing_vertexMap_side]
    obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [hz]
    cases b
    · rw [gluingPerm_side_false, sideGluing_first]
    · rw [gluingPerm_side_true, sideGluing_second]

/-- The old tetrahedra of a bistellar flip at `P` in a triangulation, glued to each other as
the flip requires. -/
structure Patch (T : GluedTetrahedra M) (P : Finset (Fin 5)) where
  /-- The tetrahedron that misses a name. -/
  tet : ↥P → T.Tet
  tet_injective : Function.Injective tet
  /-- The order of the vertices of each among the names. -/
  order : ↥P → Perm (Fin 4)
  /-- They are glued along their common sides, keeping the names. -/
  glue : ∀ p q : ↥P, p ≠ q →
    T.neighbourSide (tet p) (place p (order p) q) = (tet q, place q (order q) p) ∧
      T.gluingPerm (tet p) (place p (order p) q) = corr p q (order p) (order q)

/-- The maps of the tetrahedra of a patch agree on the common sides. -/
theorem Patch.agree_point {T : GluedTetrahedra M} (X : Patch T P) (hI : ∀ t a, ¬ T.ideal t a) :
    Agree X.order fun p => point T hI (X.tet p) := by
  intro p q hpq x y hx hy
  obtain ⟨h1, h2⟩ := X.glue p q hpq
  dsimp only
  rw [point_neighbourSide T hI _ _ x y hx (by rw [h2]; exact hy), h1]

end SpineCalculus.Flip

end
