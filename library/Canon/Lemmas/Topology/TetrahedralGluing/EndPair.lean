/-
Vertices and oriented edges of a gluing of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Mathlib.SetTheory.Cardinal.Finite

/-!
# End pairs

An end pair of a tetrahedron is an ordered pair of its corners, equal ones allowed, and a face that
avoids both carries it to an end pair of the next tetrahedron.  The classes of end pairs are the
vertices, for equal corners, and the oriented edges otherwise.
-/

open Equiv

namespace TetrahedralGluing

variable {τ σ : Type} (K : TetrahedralGluing τ)

/-- Two end pairs are identified across a face. -/
def PairGlued (x y : τ × Fin 4 × Fin 4) : Prop :=
  ∃ a, a ≠ x.2.1 ∧ a ≠ x.2.2 ∧
    ((K.partner (x.1, a)).1, K.vertexMap (x.1, a) x.2.1, K.vertexMap (x.1, a) x.2.2) = y

/-- The classes of end pairs. -/
def EndPair : Type :=
  Quot K.PairGlued

/-- The class of an end pair. -/
def endPair (x : τ × Fin 4 × Fin 4) : K.EndPair :=
  Quot.mk _ x

/-- The two ends coincide. -/
def IsVertexPair (x : τ × Fin 4 × Fin 4) : Prop :=
  x.2.1 = x.2.2

instance : DecidablePred (IsVertexPair (τ := τ)) := fun x =>
  inferInstanceAs (Decidable (x.2.1 = x.2.2))

/-- End pairs identified across a face form one class. -/
theorem endPair_map {t : τ} {a i j : Fin 4} (hi : a ≠ i) (hj : a ≠ j) :
    K.endPair ((K.partner (t, a)).1, K.vertexMap (t, a) i, K.vertexMap (t, a) j) =
      K.endPair (t, i, j) :=
  (Quot.sound (show K.PairGlued (t, i, j) _ from ⟨a, hi, hj, rfl⟩)).symm

/-- Identified end pairs are of one kind. -/
theorem isVertexPair_iff_of_eq {x y : τ × Fin 4 × Fin 4} (h : K.endPair x = K.endPair y) :
    IsVertexPair x ↔ IsVertexPair y := by
  have h' := congrArg (Quot.lift IsVertexPair fun x y hxy => propext (by
    obtain ⟨a, -, -, rfl⟩ := hxy
    exact ((K.vertexMap (x.1, a)).injective.eq_iff).symm)) h
  exact h'.to_iff

/-- The class of the pair in reverse order. -/
def reverse : K.EndPair → K.EndPair :=
  Quot.lift (fun x => K.endPair (x.1, x.2.2, x.2.1)) fun _ _ ⟨_, hi, hj, h⟩ => by
    subst h
    exact (K.endPair_map hj hi).symm

/-- The vertex at the first end. -/
def tail : K.EndPair → K.EndPair :=
  Quot.lift (fun x => K.endPair (x.1, x.2.1, x.2.1)) fun _ _ ⟨_, hi, _, h⟩ => by
    subst h
    exact (K.endPair_map hi hi).symm

/-- The reverse of a class. -/
@[simp]
theorem reverse_endPair (x : τ × Fin 4 × Fin 4) :
    K.reverse (K.endPair x) = K.endPair (x.1, x.2.2, x.2.1) :=
  rfl

/-- The tail of a class. -/
@[simp]
theorem tail_endPair (x : τ × Fin 4 × Fin 4) :
    K.tail (K.endPair x) = K.endPair (x.1, x.2.1, x.2.1) :=
  rfl

/-- Every class has a representative. -/
theorem exists_endPair (v : K.EndPair) : ∃ x, K.endPair x = v :=
  Quot.exists_rep v

instance [Finite τ] : Finite K.EndPair :=
  Finite.of_surjective K.endPair K.exists_endPair

/-- No edge is glued to itself with its ends exchanged. -/
def HasNoReversedEdge : Prop :=
  ∀ t (i j : Fin 4), i ≠ j → K.endPair (t, i, j) ≠ K.endPair (t, j, i)

/-- The corners at a vertex. -/
abbrev CornerAt (v : K.EndPair) : Type :=
  {c : τ × Fin 4 // K.endPair (c.1, c.2, c.2) = v}

/-- The oriented edges that start at a vertex. -/
abbrev EdgeFrom (v : K.EndPair) : Type :=
  {e : K.EndPair // K.tail e = v ∧ e ≠ v}

/-- The link of the vertex has Euler characteristic two: twice the number of edge ends exceeds
the number of corners by four. -/
def IsSphericalVertex (v : K.EndPair) : Prop :=
  2 * Nat.card (K.EdgeFrom v) = Nat.card (K.CornerAt v) + 4

variable {K} {L : TetrahedralGluing σ}

/-- The map of classes given by an isomorphism respects the identifications. -/
theorem endPair_eq_of_iso {e : τ ≃ σ} {π : τ → Perm (Fin 4)}
    (h : ∀ f : τ × Fin 4,
      L.partner (e f.1, π f.1 f.2) = (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
        L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹)
    {x y : τ × Fin 4 × Fin 4} (hxy : K.PairGlued x y) :
    L.endPair (e x.1, π x.1 x.2.1, π x.1 x.2.2) =
      L.endPair (e y.1, π y.1 y.2.1, π y.1 y.2.2) := by
  obtain ⟨a, hi, hj, rfl⟩ := hxy
  obtain ⟨h1, h2⟩ := h (x.1, a)
  rw [← L.endPair_map (t := e x.1) (a := π x.1 a) (i := π x.1 x.2.1) (j := π x.1 x.2.2)
    ((π x.1).injective.ne hi) ((π x.1).injective.ne hj), h1, h2]
  simp

/-- Isomorphic gluings have corresponding classes of end pairs. -/
theorem IsIso.exists_endPairEquiv (h : K.IsIso L) :
    ∃ (e : τ ≃ σ) (π : τ → Perm (Fin 4)) (E : K.EndPair ≃ L.EndPair),
      ∀ x, E (K.endPair x) = L.endPair (e x.1, π x.1 x.2.1, π x.1 x.2.2) := by
  obtain ⟨e, π, h⟩ := h
  refine ⟨e, π, Equiv.ofBijective
    (Quot.lift (fun x => L.endPair (e x.1, π x.1 x.2.1, π x.1 x.2.2))
      fun _ _ hxy => endPair_eq_of_iso h hxy) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro u v huv
    obtain ⟨x, rfl⟩ := K.exists_endPair u
    obtain ⟨y, rfl⟩ := K.exists_endPair v
    have key : ∀ z : σ × Fin 4 × Fin 4, ∀ z', L.PairGlued z z' →
        K.endPair (e.symm z.1, (π (e.symm z.1))⁻¹ z.2.1, (π (e.symm z.1))⁻¹ z.2.2) =
          K.endPair (e.symm z'.1, (π (e.symm z'.1))⁻¹ z'.2.1, (π (e.symm z'.1))⁻¹ z'.2.2) := by
      rintro ⟨t, i, j⟩ z' ⟨a, hi, hj, rfl⟩
      obtain ⟨h1, h2⟩ := h (e.symm t, (π (e.symm t))⁻¹ a)
      simp only [e.apply_symm_apply, Perm.coe_inv, Equiv.apply_symm_apply] at h1 h2
      rw [h1, h2]
      simp only [e.symm_apply_apply, Perm.coe_mul, Function.comp_apply, Perm.coe_inv,
        Equiv.symm_apply_apply]
      exact (K.endPair_map ((π (e.symm t)).symm.injective.ne hi)
        ((π (e.symm t)).symm.injective.ne hj)).symm
    have h' := congrArg (Quot.lift (fun z : σ × Fin 4 × Fin 4 => K.endPair
      (e.symm z.1, (π (e.symm z.1))⁻¹ z.2.1, (π (e.symm z.1))⁻¹ z.2.2)) key) huv
    simpa [endPair] using h'
  · intro v
    obtain ⟨⟨t, i, j⟩, rfl⟩ := L.exists_endPair v
    exact ⟨K.endPair (e.symm t, (π (e.symm t))⁻¹ i, (π (e.symm t))⁻¹ j), by
      simp only [endPair, Perm.coe_inv, Equiv.apply_symm_apply]; rfl⟩

/-- Isomorphic gluings both have or both lack reversed edges. -/
theorem IsIso.hasNoReversedEdge (h : K.IsIso L) (hK : K.HasNoReversedEdge) :
    L.HasNoReversedEdge := by
  obtain ⟨e, π, E, hE⟩ := h.exists_endPairEquiv
  intro t i j hij heq
  obtain ⟨t, rfl⟩ := e.surjective t
  obtain ⟨i, rfl⟩ := (π t).surjective i
  obtain ⟨j, rfl⟩ := (π t).surjective j
  refine hK t i j (fun h => hij (congrArg _ h)) (E.injective ?_)
  rw [hE, hE]
  exact heq

end TetrahedralGluing
