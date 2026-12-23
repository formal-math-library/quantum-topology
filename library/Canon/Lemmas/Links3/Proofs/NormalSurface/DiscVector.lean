/-
Normal surfaces and the vectors of their disc numbers.
-/
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.PeripheralRank
import Canon.Published3.NormalSurface.Component

/-!
# Normal surfaces and the vectors of their disc numbers

The proofs on 1-efficiency speak of vectors of disc numbers, of their Euler characteristics and of
the classes of their numbered discs.  Here these are compared with the closed normal surfaces, their
Euler characteristics and their components, and the truncation triangles at a cusp with the discs of
its vertex link.

## Main definitions and results

* `Published3.Links.DiscVector.surfaceEquiv`: a normal surface is a matched vector with at most one
  type of quadrilateral in each tetrahedron.
* `Published3.Links.DiscVector.eulerTwice_eq`: the Euler characteristics agree.
* `Published3.Links.DiscVector.componentEquiv`: the components are the classes that have a disc.
* `Published3.Links.DiscVector.linkDiscEquiv`: the discs of a vertex link are the truncation
  triangles at its cusp.
-/

open TuraevViro TuraevViro.GluedTetrahedra
open Published3.NormalSurface (Component)

noncomputable section

namespace Published3.Links.DiscVector

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The disc numbers `v` satisfy the matching equations, with at most one type of quadrilateral in
each tetrahedron. -/
def IsAdmissible (v : (T.Tet → Fin 4 → ℕ) × (T.Tet → Fin 3 → ℕ)) : Prop :=
  (IsMatched (fun t a => (v.1 t a : ℤ)) fun t j => (v.2 t j : ℤ)) ∧
    ∀ t, ∃ Q, ∀ j ≠ Q, v.2 t j = 0

variable (T) in
/-- A closed normal surface is a vector of disc numbers that satisfies the matching equations, with
at most one type of quadrilateral in each tetrahedron: `NormalSurface.ofMatched` is a bijection. -/
def surfaceEquiv : {v : (T.Tet → Fin 4 → ℕ) × (T.Tet → Fin 3 → ℕ) // IsAdmissible v} ≃
    T.NormalSurface where
  toFun v := .ofMatched v.1.1 v.1.2 v.2.1 v.2.2
  invFun S := ⟨(S.tri, S.quad), S.isMatched, S.exists_quadType⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : T.NormalSurface)

/-- The function `eulerTwice` of the disc numbers of a normal surface is twice its Euler
characteristic, for every vector of edge weights with the right value on each edge of each
tetrahedron. -/
theorem eulerTwice_eq {y : T.Edge → ℤ} (hy : ∀ t s, y (T.edge t s) =
    discsAtEdge (fun t a => (S.tri t a : ℤ)) (fun t j => (S.quad t j : ℤ)) t s) :
    eulerTwice (fun t a => (S.tri t a : ℤ)) (fun t j => (S.quad t j : ℤ)) y = 2 * S.eulerChar := by
  have h : y = fun e => (S.edgeWeight e : ℤ) :=
    T.weight_unique fun t s => (hy t s).trans (S.edgeWeight_edge t s).symm
  rw [S.two_mul_eulerChar, h]

/-- The disc with a given arc at a corner is a disc of the surface. -/
theorem hasDisc_arcDisc {t : T.Tet} {b u : Fin 4} {p : ℕ}
    (hp : p < S.tri t u + S.quad t (pairIndex u b)) :
    S.HasDisc (arcDisc S.tri S.quad t b u p) := by
  unfold arcDisc NormalSurface.HasDisc
  split_ifs <;> dsimp only <;> omega

/-- Two numbered discs that share an arc are discs of the surface. -/
theorem hasDisc_of_discStep {x y : NormalSurface.Disc T} (h : DiscStep S.tri S.quad x y) :
    S.HasDisc x ∧ S.HasDisc y := by
  obtain ⟨f, u, p, hu, hp, rfl, rfl⟩ := h
  have hA := S.isMatched f u hu
  simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at hA
  exact ⟨hasDisc_arcDisc S hp, hasDisc_arcDisc S (hA ▸ hp)⟩

/-- A class has a disc exactly when it is the class of a disc of the surface. -/
theorem mem_components_iff {κ : DiscClass S.tri S.quad} :
    κ ∈ components S.tri S.quad ↔ ∃ x, S.HasDisc x ∧ discClass S.tri S.quad x = κ := by
  simp only [components, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ⟨a, p, hp, rfl⟩ | ⟨j, p, hp, rfl⟩⟩
    exacts [⟨(t, .inl a, p), hp, rfl⟩, ⟨(t, .inr j, p), hp, rfl⟩]
  · rintro ⟨⟨t, a | j, p⟩, hx, rfl⟩
    exacts [⟨t, .inl ⟨a, p, hx, rfl⟩⟩, ⟨t, .inr ⟨j, p, hx, rfl⟩⟩]

open Classical in
/-- The component of a class of numbered discs, if the class has a disc. -/
def toComponent : DiscClass S.tri S.quad → Option (Component S) :=
  Quot.lift (fun x => if h : S.HasDisc x then some (Quot.mk _ ⟨x, h⟩) else none) fun x y h => by
    have hxy := hasDisc_of_discStep S h
    rw [dif_pos hxy.1, dif_pos hxy.2]
    exact congrArg some (Quot.sound ((S.discLink_iff x y).2 h))

/-- The components of a normal surface are the classes of numbered discs that have a disc. -/
def componentEquiv : Component S ≃ {κ : DiscClass S.tri S.quad // κ ∈ components S.tri S.quad} :=
  .ofBijective
    (Quot.lift (fun x => ⟨discClass S.tri S.quad x.1, (mem_components_iff S).2 ⟨x.1, x.2, rfl⟩⟩)
      fun x y h => Subtype.ext (Quot.sound ((S.discLink_iff x.1 y.1).1 h))) <| by
    refine ⟨fun c d => ?_, fun ⟨κ, hκ⟩ => ?_⟩
    · induction c using Quot.ind with
      | mk x =>
        induction d using Quot.ind with
        | mk y =>
          intro h
          have h' := congrArg (toComponent S) (congrArg Subtype.val h)
          exact Option.some.inj (by simpa [toComponent, x.2, y.2] using h')
    · obtain ⟨x, hx, rfl⟩ := (mem_components_iff S).1 hκ
      exact ⟨Quot.mk _ ⟨x, hx⟩, rfl⟩

/-- The component of a disc is the class of that disc. -/
theorem componentEquiv_mk (x : {x : NormalSurface.Disc T // S.HasDisc x}) :
    (componentEquiv S (Quot.mk _ x) : DiscClass S.tri S.quad) = discClass S.tri S.quad x.1 :=
  rfl

variable (T) in
/-- The truncation triangles at all cusps are the vertices of all tetrahedra, each at the cusp to
which it belongs. -/
def cuspTriangleEquiv : (Σ h : T.Cusp, T.CuspTriangle h) ≃ T.Tet × Fin 4 :=
  Equiv.sigmaFiberEquiv fun x : T.Tet × Fin 4 => T.cuspAt x.1 x.2

/-- Every cusp has a truncation triangle. -/
theorem nonempty_cuspTriangle (h : T.Cusp) : Nonempty (T.CuspTriangle h) :=
  let ⟨x, hx⟩ := Quot.exists_rep h
  ⟨⟨x, hx⟩⟩

/-- The discs of the vertex link of a cusp are one triangle at each vertex there. -/
theorem hasDisc_iff {h : T.Cusp} (hS : S.IsVertexLink h) (x : NormalSurface.Disc T) :
    S.HasDisc x ↔ ∃ a, T.cuspAt x.1 a = h ∧ x.2 = (.inl a, 0) := by
  obtain ⟨t, a | j, p⟩ := x
  · show p < S.tri t a ↔ _
    rw [hS.1]
    split_ifs with ha
    · simp [ha]
    · simp [ha]
  · show p < S.quad t j ↔ _
    simp [hS.2]

/-- The discs of the vertex link of a cusp are the truncation triangles there. -/
def linkDiscEquiv {h : T.Cusp} (hS : S.IsVertexLink h) :
    T.CuspTriangle h ≃ {x : NormalSurface.Disc T // S.HasDisc x} :=
  .ofBijective
    (fun x => ⟨(x.1.1, .inl x.1.2, 0), (hasDisc_iff S hS _).2 ⟨x.1.2, x.2, rfl⟩⟩) <| by
    refine ⟨fun x y e => ?_, fun ⟨⟨t, d⟩, hd⟩ => ?_⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, Sum.inl.injEq, and_true] at e
      exact Subtype.ext (Prod.ext e.1 e.2)
    · obtain ⟨a, ha, rfl⟩ := (hasDisc_iff S hS _).1 hd
      exact ⟨⟨(t, a), ha⟩, rfl⟩

end Published3.Links.DiscVector
