/-
The parameter set of a surface with holes: its elements, the action of the sign changes and the
action of the mapping classes.
-/
import Canon.QuantumTeichmuller.ParameterSet
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.FareySet.FlipUnique
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The parameter set of a surface with holes

## Main definitions

* `FareySet.Hole.equivOrbits`: on a surface without boundary arcs the holes are the orbits of the
  fundamental group on the cusps.
* `FareySet.IdealTriangulation.parameter T o`: the element of the parameter set given by an
  ideal triangulation with numbered edges and orientations of the boundaries of the holes.
* The symmetries of the Farey set, the lifts of the mapping classes, permute the holes, and act
  on the parameter set; the group of the changes of sign at the holes acts on it too.

## Main statements

* `FareySet.IdealTriangulation.parameter_eq_iff`: two triangulations with the same number of
  edges give the same element exactly when they differ by the numbering of the edges and the
  orientations are equal.
* `FareySet.ParameterSet.exists_parameter_eq`: every element comes from a triangulation.
* `FareySet.ParameterSet.card_edges_eq`: the elements with a given triangulation are as many as
  the choices of a sign at every hole.
* `FareySet.ParameterSet.smul_smul_eq`: the action of a mapping class and the change of sign
  at some holes commute up to the permutation of the holes by the mapping class.
-/

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-! ### Holes -/

/-- A cusp that is next to another cusp does not lie over a hole: if no cusp lies strictly
between the cusp `c` and another cusp `d`, then `c` does not lie over a hole. -/
theorem not_isHoleCusp_of_forall_not_sbtw {c d : C} (hd : d ≠ c) (h : ∀ e : C, ¬ sbtw c e d) :
    ¬ IsHoleCusp c :=
  fun hc => (hc d hd).1.elim h

/-- On a surface whose ideal triangulation `T` has no boundary edge (every lift of an edge has
cusps on both sides), every cusp lies over a hole. -/
theorem IdealTriangulation.isHoleCusp {ι : Type*} (T : IdealTriangulation G p cusp ι)
    (h : ∀ a b : C, T.IsEdge s(a, b) → ∃ e : C, sbtw a e b) (c : C) : IsHoleCusp c := by
  intro d hd
  by_cases hcd : T.IsEdge s(c, d)
  · exact ⟨h c d hcd, h d c (T.isEdge_comm.mp hcd)⟩
  · obtain ⟨u, v, -, hu, hv⟩ := T.exists_isEdge_crosses (Ne.symm hd) hcd
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- A symmetry of the Farey set maps the cusps over holes to cusps over holes. -/
theorem orderNormalizer.isHoleCusp_apply_iff (φ : orderNormalizer G C) {c : C} :
    IsHoleCusp ((φ : Equiv.Perm C) c) ↔ IsHoleCusp c := by
  have key : ∀ (ψ : orderNormalizer G C) (c : C), IsHoleCusp c →
      IsHoleCusp ((ψ : Equiv.Perm C) c) := by
    intro ψ c hc d hd
    have hd' : (ψ : Equiv.Perm C).symm d ≠ c := fun h => hd (by rw [← h, Equiv.apply_symm_apply])
    obtain ⟨⟨e, he⟩, ⟨e', he'⟩⟩ := hc _ hd'
    refine ⟨⟨(ψ : Equiv.Perm C) e, ?_⟩, ⟨(ψ : Equiv.Perm C) e', ?_⟩⟩
    · have := (orderNormalizer.sbtw_apply_iff ψ).mpr he
      rwa [Equiv.apply_symm_apply] at this
    · have := (orderNormalizer.sbtw_apply_iff ψ).mpr he'
      rwa [Equiv.apply_symm_apply] at this
  refine ⟨fun h => ?_, key φ c⟩
  have h2 := key φ⁻¹ _ h
  rwa [InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h2

namespace Hole

/-- The hole under a cusp all of whose translates by the fundamental group lie over holes. -/
def ofCusp (c : C) (h : ∀ g : G, IsHoleCusp (g • c)) : Hole G C :=
  ⟨Quotient.mk'' c, fun c' hc' => by
    obtain ⟨g, rfl⟩ : c' ∈ MulAction.orbit G c := Quotient.exact' hc'
    exact h g⟩

/-- The hole under a cusp is, as an orbit of the group on the cusps, the orbit of that cusp. -/
theorem ofCusp_val (c : C) (h : ∀ g : G, IsHoleCusp (g • c)) :
    (ofCusp c h : Hole G C).1 = Quotient.mk'' c :=
  rfl

/-- Every hole lies under a cusp. -/
theorem exists_ofCusp_eq (h : Hole G C) :
    ∃ (c : C) (hc : ∀ g : G, IsHoleCusp (g • c)), ofCusp c hc = h := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep h.1
  refine ⟨c, fun g => h.2 _ ?_, Subtype.ext hc⟩
  rw [← hc]
  exact Quotient.sound' ⟨g, rfl⟩

/-- On a surface without boundary arcs, where every cusp lies over a hole, the holes are the
orbits of the fundamental group on the cusps: the punctures of the surface. -/
def equivOrbits (h : ∀ c : C, IsHoleCusp c) : Hole G C ≃ MulAction.orbitRel.Quotient G C :=
  Equiv.subtypeUnivEquiv fun _ c _ => h c

/-- The correspondence between the holes and the orbits sends a hole to its underlying orbit of
cusps. -/
theorem equivOrbits_apply (h : ∀ c : C, IsHoleCusp c) (x : Hole G C) :
    equivOrbits h x = x.1 :=
  rfl

/-- A surface none of whose cusps lies over a hole has no hole. -/
theorem isEmpty (h : ∀ c : C, ¬ IsHoleCusp c) : IsEmpty (Hole G C) :=
  ⟨fun x => by
    obtain ⟨c, hc⟩ := Quotient.exists_rep x.1
    exact h c (x.2 c hc)⟩

/-- The holes are finitely many when the orbits of the group on the cusps are finitely many. -/
instance instFinite [Finite (MulAction.orbitRel.Quotient G C)] : Finite (Hole G C) :=
  Subtype.finite

end Hole

namespace IdealTriangulation

variable {ι : Type*}

/-- Every cusp is an end of an edge. -/
theorem exists_isEdge_mk (T : IdealTriangulation G p cusp ι) (c : C) :
    ∃ d : C, T.IsEdge s(c, d) := by
  obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
  obtain ⟨d, hd⟩ : ∃ d : C, c ≠ d := by
    by_cases h : c = a
    · exact ⟨b, fun hb => hab (h.symm.trans hb)⟩
    · exact ⟨a, h⟩
  by_cases h : T.IsEdge s(c, d)
  · exact ⟨d, h⟩
  · obtain ⟨u, v, -, -, -, hu, -⟩ := T.exists_first_crossed hd h
    exact ⟨u, hu⟩

/-- A surface with an ideal triangulation has finitely many ideal points: the cusps form
finitely many orbits under the fundamental group. -/
theorem finite_orbits (T : IdealTriangulation G p cusp ι) :
    Finite (MulAction.orbitRel.Quotient G C) := by
  have := T.finite_index
  choose s hs using T.exists_label_eq
  have hcover : (Set.univ : Set (MulAction.orbitRel.Quotient G C)) ⊆
      ⋃ i : ι, (Quotient.mk'' : C → MulAction.orbitRel.Quotient G C) '' {c | c ∈ s i} := by
    intro q _
    induction q using Quotient.inductionOn' with
    | _ c =>
      obtain ⟨d, hd⟩ := T.exists_isEdge_mk c
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hd
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hi (hs i)
      refine Set.mem_iUnion.mpr ⟨i, g • c, ?_, Quotient.sound' ⟨g, rfl⟩⟩
      change g • c ∈ s i
      rw [← hg, Sym2.map_mk]
      exact Sym2.mem_mk_left _ _
  have hfin : ∀ t : Sym2 C, ({c | c ∈ t} : Set C).Finite := by
    intro t
    induction t using Sym2.ind with
    | _ a b =>
      refine (Set.toFinite ({a, b} : Set C)).subset fun c hc => ?_
      rcases Sym2.mem_iff.mp hc with h | h
      · exact Or.inl h
      · exact Or.inr h
  exact Set.finite_univ_iff.mp
    ((Set.finite_iUnion fun i => (hfin (s i)).image _).subset hcover)

/-- A surface with an ideal triangulation has finitely many holes. -/
theorem finite_hole (T : IdealTriangulation G p cusp ι) : Finite (Hole G C) :=
  have := T.finite_orbits
  inferInstance

/-- A triangulation all of whose edges are edges of a second triangulation has at most as many
edges: the indices of the first embed in the indices of the second. -/
theorem card_le_of_isEdge_imp {κ : Type*} (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p cusp κ) (h : ∀ s : Sym2 C, T.IsEdge s → T'.IsEdge s) :
    Nat.card ι ≤ Nat.card κ := by
  have := T'.finite_index
  choose s hs using T.exists_label_eq
  have hs' : ∀ i : ι, ∃ j : κ, T'.label (s i) = some j := fun i =>
    T'.isEdge_iff_exists.mp (h _ (T.isEdge_of_label_eq_some (hs i)))
  choose f hf using hs'
  refine Nat.card_le_card_of_injective f fun i i' hii' => ?_
  obtain ⟨g, hg⟩ := T'.exists_smul_eq _ _ (f i) (hf i) (hii' ▸ hf i')
  have h1 := T.label_smul g (s i)
  rw [hg, hs, hs] at h1
  exact (Option.some_injective _ h1).symm

/-- Two triangulations of a surface with the same lifted edges have the same number of edges. -/
theorem card_eq_of_isEdge_iff {κ : Type*} (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p cusp κ) (h : ∀ s : Sym2 C, T.IsEdge s ↔ T'.IsEdge s) :
    Nat.card ι = Nat.card κ :=
  le_antisymm (T.card_le_of_isEdge_imp T' fun s => (h s).mp)
    (T'.card_le_of_isEdge_imp T fun s => (h s).mpr)

end IdealTriangulation

/-! ### Elements of the parameter set -/

/-- An element of the parameter set is determined by its triangulation and its orientations. -/
theorem ParameterSet.ext {x y : ParameterSet G p cusp} (h : x.edges = y.edges)
    (h' : x.orientation = y.orientation) : x = y := by
  cases x
  cases y
  cases h
  cases h'
  rfl

/-- The element of the parameter set given by an ideal triangulation with numbered edges and a
choice of orientations of the boundaries of the holes: the numbering is forgotten. -/
def IdealTriangulation.parameter {n : ℕ} (T : IdealTriangulation G p cusp (Fin n))
    (o : Hole G C → ℤˣ) : ParameterSet G p cusp :=
  ⟨{s | T.IsEdge s}, ⟨n, T, fun _ => Iff.rfl⟩, o⟩

namespace IdealTriangulation

variable {n : ℕ}

/-- A pair of cusps belongs to the edges of the element given by the triangulation `T` exactly when
it is a lifted edge of `T`. -/
theorem mem_parameter_edges (T : IdealTriangulation G p cusp (Fin n))
    (o : Hole G C → ℤˣ) (s : Sym2 C) :
    s ∈ (T.parameter o).edges ↔ T.IsEdge s :=
  Iff.rfl

/-- The orientations of the element given by a triangulation and the orientations `o` of the
boundaries of the holes are `o`. -/
theorem parameter_orientation (T : IdealTriangulation G p cusp (Fin n))
    (o : Hole G C → ℤˣ) : (T.parameter o).orientation = o :=
  rfl

/-- The element of the parameter set does not depend on the numbering of the edges. -/
theorem parameter_reindex (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n))
    (o : Hole G C → ℤˣ) : (T.reindex α).parameter o = T.parameter o := by
  apply ParameterSet.ext
  · ext s
    exact isEdge_reindex_iff T α s
  · rfl

/-- Two triangulations with the same number of edges give the same element of the parameter set
exactly when they differ by the numbering of the edges and the orientations are equal. -/
theorem parameter_eq_iff (T T' : IdealTriangulation G p cusp (Fin n))
    (o o' : Hole G C → ℤˣ) :
    T.parameter o = T'.parameter o' ↔ (∃ α : Equiv.Perm (Fin n), T = T'.reindex α) ∧ o = o' := by
  constructor
  · intro h
    refine ⟨exists_reindex_of_isEdge_iff fun s => ?_, congrArg ParameterSet.orientation h⟩
    have h2 := congrArg ParameterSet.edges h
    exact (Set.ext_iff.mp h2) s
  · rintro ⟨⟨α, rfl⟩, rfl⟩
    exact parameter_reindex T' α o

end IdealTriangulation

namespace ParameterSet

/-- Every element of the parameter set is given by an ideal triangulation with numbered edges
and a choice of orientations. -/
theorem exists_parameter_eq (x : ParameterSet G p cusp) :
    ∃ (n : ℕ) (T : IdealTriangulation G p cusp (Fin n))
      (o : Hole G C → ℤˣ), T.parameter o = x := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  refine ⟨n, T, x.orientation, ?_⟩
  apply ParameterSet.ext
  · ext s
    exact hT s
  · rfl

/-- The elements of the parameter set with a given triangulation correspond to the choices of a
sign at every hole. -/
def edgesEquiv (x₀ : ParameterSet G p cusp) :
    {x : ParameterSet G p cusp // x.edges = x₀.edges} ≃
      (Hole G C → ℤˣ) where
  toFun x := x.1.orientation
  invFun o := ⟨⟨x₀.edges, x₀.exists_isEdge_iff, o⟩, rfl⟩
  left_inv x := Subtype.ext (ParameterSet.ext x.2.symm rfl)
  right_inv _ := rfl

/-- On a surface with `n` holes every ideal triangulation gives `2 ^ n` elements of the
parameter set. -/
theorem card_edges_eq (x₀ : ParameterSet G p cusp) :
    Nat.card {x : ParameterSet G p cusp // x.edges = x₀.edges} = 2 ^ Nat.card (Hole G C) := by
  obtain ⟨n, T, -⟩ := x₀.exists_isEdge_iff
  have := T.finite_hole
  rw [Nat.card_congr (edgesEquiv x₀), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- The changes of sign at the holes act on the parameter set: the orientation of the boundary
of a hole is reversed where the sign is `-1`. -/
instance instMulActionSign :
    MulAction (Hole G C → ℤˣ) (ParameterSet G p cusp) where
  smul ε x := ⟨x.edges, x.exists_isEdge_iff, ε * x.orientation⟩
  one_smul x := ParameterSet.ext rfl (one_mul x.orientation)
  mul_smul ε ε' x := ParameterSet.ext rfl (mul_assoc ε ε' x.orientation)

/-- A change of sign at the holes does not change the edges of an element of the parameter set. -/
theorem sign_smul_edges (ε : Hole G C → ℤˣ) (x : ParameterSet G p cusp) :
    (ε • x).edges = x.edges :=
  rfl

/-- A change of sign at the holes multiplies the orientations of an element of the parameter set by
the signs. -/
theorem sign_smul_orientation (ε : Hole G C → ℤˣ)
    (x : ParameterSet G p cusp) : (ε • x).orientation = ε * x.orientation :=
  rfl

end ParameterSet

namespace orderNormalizer

/-- The symmetries of the Farey set permute the orbits of the group on the cusps: the ideal
points of the surface. -/
instance instMulActionOrbits :
    MulAction (orderNormalizer G C) (MulAction.orbitRel.Quotient G C) where
  smul φ := Quotient.map' (φ : Equiv.Perm C) (by
    rintro a b ⟨g, rfl⟩
    obtain ⟨g', hg'⟩ := φ.2.2.1 g
    exact ⟨g', (hg' b).symm⟩)
  one_smul h := by
    induction h using Quotient.inductionOn' with
    | _ a => rfl
  mul_smul φ ψ h := by
    induction h using Quotient.inductionOn' with
    | _ a => rfl

/-- A symmetry of the Farey set sends the orbit of a cusp to the orbit of the image of the cusp. -/
theorem smul_mk (φ : orderNormalizer G C) (a : C) :
    φ • (Quotient.mk'' a : MulAction.orbitRel.Quotient G C) =
      Quotient.mk'' ((φ : Equiv.Perm C) a) :=
  rfl

/-- The symmetries of the Farey set permute the holes. -/
instance instMulActionHole : MulAction (orderNormalizer G C) (Hole G C) where
  smul φ h := ⟨φ • h.1, fun c hc => by
    have h1 : (Quotient.mk'' (((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) c) :
        MulAction.orbitRel.Quotient G C) = h.1 := by
      rw [← smul_mk, hc, inv_smul_smul]
    have h2 := (isHoleCusp_apply_iff φ).mpr (h.2 _ h1)
    rwa [InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2⟩
  one_smul h := Subtype.ext (one_smul _ h.1)
  mul_smul φ ψ h := Subtype.ext (mul_smul φ ψ h.1)

/-- The orbit underlying the image of a hole under a symmetry of the Farey set is the image of the
orbit underlying the hole. -/
theorem smul_hole_val (φ : orderNormalizer G C) (h : Hole G C) : (φ • h).1 = φ • h.1 :=
  rfl

/-- The image of the hole under a cusp is the hole under the image of the cusp. -/
theorem smul_ofCusp (φ : orderNormalizer G C) (c : C) (hc : ∀ g : G, IsHoleCusp (g • c)) :
    ∃ hc' : ∀ g : G, IsHoleCusp (g • (φ : Equiv.Perm C) c),
      φ • Hole.ofCusp c hc = Hole.ofCusp ((φ : Equiv.Perm C) c) hc' := by
  have hc' : ∀ g : G, IsHoleCusp (g • (φ : Equiv.Perm C) c) := by
    intro g
    obtain ⟨g₀, hg₀⟩ := φ.2.2.2 g
    rw [← hg₀, isHoleCusp_apply_iff]
    exact hc g₀
  exact ⟨hc', Subtype.ext rfl⟩

/-- The elements of the fundamental group fix every hole. -/
theorem smulPerm_smul_hole [IsFareyAction G C] (g : G) (h : Hole G C) :
    (smulPerm g : orderNormalizer G C) • h = h := by
  apply Subtype.ext
  rw [smul_hole_val]
  generalize h.1 = k
  induction k using Quotient.inductionOn' with
  | _ a =>
    rw [smul_mk]
    exact Quotient.sound' ⟨g, rfl⟩

end orderNormalizer

namespace ParameterSet

/-- The symmetries of the Farey set, the lifts of the mapping classes of the surface, act on the
parameter set: the triangulation is carried along, and the orientation of the boundary of a hole
is that of the hole from which it comes. -/
instance instMulActionNormalizer : MulAction (orderNormalizer G C) (ParameterSet G p cusp) where
  smul φ x := ⟨Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) ⁻¹' x.edges, by
    obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
    refine ⟨n, φ • T, fun s => ?_⟩
    rw [Set.mem_preimage, ← hT, ← IdealTriangulation.isEdge_smul_map_iff φ T,
      orderNormalizer.map_map_inv], fun h => x.orientation (φ⁻¹ • h)⟩
  one_smul x := by
    apply ParameterSet.ext
    · ext s
      change Sym2.map (((1 : orderNormalizer G C)⁻¹ : orderNormalizer G C) : Equiv.Perm C) s ∈
        x.edges ↔ _
      rw [inv_one]
      exact iff_of_eq (congrArg (· ∈ x.edges) (congrFun Sym2.map_id s))
    · funext h
      change x.orientation ((1 : orderNormalizer G C)⁻¹ • h) = _
      rw [inv_one, one_smul]
  mul_smul φ ψ x := by
    apply ParameterSet.ext
    · ext s
      change Sym2.map (((φ * ψ)⁻¹ : orderNormalizer G C) : Equiv.Perm C) s ∈ x.edges ↔
        Sym2.map ((ψ⁻¹ : orderNormalizer G C) : Equiv.Perm C)
          (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) ∈ x.edges
      rw [Sym2.map_map, mul_inv_rev]
      rfl
    · funext h
      change x.orientation ((φ * ψ)⁻¹ • h) = x.orientation (ψ⁻¹ • φ⁻¹ • h)
      rw [mul_inv_rev, mul_smul]

/-- A pair of cusps belongs to the edges of the image of an element under a symmetry `φ` exactly
when its image under the inverse of `φ` belongs to the edges of the element. -/
theorem mem_smul_edges (φ : orderNormalizer G C) (x : ParameterSet G p cusp) (s : Sym2 C) :
    s ∈ (φ • x).edges ↔ Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s ∈ x.edges :=
  Iff.rfl

/-- A mapping class carries the lifts of the edges of the triangulation to the lifts of the
edges of the image. -/
theorem map_mem_smul_edges (φ : orderNormalizer G C) (x : ParameterSet G p cusp) (s : Sym2 C) :
    Sym2.map (φ : Equiv.Perm C) s ∈ (φ • x).edges ↔ s ∈ x.edges := by
  rw [mem_smul_edges, orderNormalizer.map_inv_map]

/-- In the image of an element of the parameter set under a symmetry `φ`, a hole has the orientation
that its image under the inverse of `φ` has in the element. -/
theorem smul_orientation (φ : orderNormalizer G C) (x : ParameterSet G p cusp)
    (h : Hole G C) : (φ • x).orientation h = x.orientation (φ⁻¹ • h) :=
  rfl

/-- The image of the hole `h` under a mapping class has, in the image of an element of the
parameter set, the orientation that `h` has in the element. -/
theorem smul_orientation_smul (φ : orderNormalizer G C) (x : ParameterSet G p cusp)
    (h : Hole G C) : (φ • x).orientation (φ • h) = x.orientation h := by
  rw [smul_orientation, inv_smul_smul]

/-- The action of a mapping class on the element given by a triangulation with numbered edges:
the triangulation is carried along with its numbering. -/
theorem smul_parameter {n : ℕ} (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp (Fin n))
    (o : Hole G C → ℤˣ) :
    φ • T.parameter o = (φ • T).parameter fun h => o (φ⁻¹ • h) := by
  apply ParameterSet.ext
  · ext s
    rw [mem_smul_edges, IdealTriangulation.mem_parameter_edges,
      IdealTriangulation.mem_parameter_edges, ← IdealTriangulation.isEdge_smul_map_iff φ T,
      orderNormalizer.map_map_inv]
  · rfl

/-- The elements of the fundamental group act trivially on the parameter set: the action of the
symmetries of the Farey set is an action of the mapping class group. -/
theorem smulPerm_smul [IsFareyAction G C] (g : G) (x : ParameterSet G p cusp) :
    (smulPerm g : orderNormalizer G C) • x = x := by
  obtain ⟨n, T, o, rfl⟩ := x.exists_parameter_eq
  rw [smul_parameter, IdealTriangulation.smulPerm_smul]
  congr 1
  funext h
  have h2 := orderNormalizer.smulPerm_smul_hole g ((smulPerm g : orderNormalizer G C)⁻¹ • h)
  rw [smul_inv_smul] at h2
  rw [← h2]

/-- The action of a mapping class and the changes of sign at the holes: the mapping class moves
the holes, and the signs with them. -/
theorem smul_smul_eq (φ : orderNormalizer G C) (ε : Hole G C → ℤˣ)
    (x : ParameterSet G p cusp) :
    φ • ε • x = (fun h => ε (φ⁻¹ • h)) • φ • x :=
  rfl

/-- The action of a mapping class that maps every hole to itself commutes with the changes of
sign at the holes: these mapping classes and the changes of sign together act as a direct
product. -/
theorem smul_comm_of_forall_smul_eq {φ : orderNormalizer G C}
    (hφ : ∀ h : Hole G C, φ • h = h)
    (ε : Hole G C → ℤˣ) (x : ParameterSet G p cusp) :
    φ • ε • x = ε • φ • x := by
  rw [smul_smul_eq]
  congr 1
  funext h
  have h2 := hφ (φ⁻¹ • h)
  rw [smul_inv_smul] at h2
  rw [← h2]

end ParameterSet

end FareySet
