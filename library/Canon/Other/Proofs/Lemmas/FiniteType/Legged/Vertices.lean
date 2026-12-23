import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Family
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Legged graphs with a given number of vertices

AS and IHX keep the number of vertices. Disjoint union adds it, attaching a leg adds one and
joining legs keeps it.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] {A B J L V : Type} [Fintype A] [Fintype B] [Fintype J]
  [Fintype L] [Fintype V]

variable (R L) in
/-- The classes with `N` vertices. -/
def vertexPart (N : ℕ) : Submodule R (LeggedSpace R L) :=
  Submodule.span R (Set.range fun G : LeggedGraph (Fin N) L => cls R G)

/-- A graph is in the part of its number of vertices. -/
theorem cls_mem_vertexPart {N : ℕ} (G : LeggedGraph V L) (h : Fintype.card V = N) :
    cls R G ∈ vertexPart R L N :=
  Submodule.subset_span ⟨G.mapVertices (Fintype.equivFinOfCardEq h), cls_mapVertices _ _⟩

/-- A linear map keeps to a part if it does so on graphs. -/
theorem mem_of_mem_vertexPart {M : Type*} [AddCommGroup M] [Module R M] {N : ℕ}
    {S : Submodule R M} (f : LeggedSpace R L →ₗ[R] M)
    (hf : ∀ G : LeggedGraph (Fin N) L, f (cls R G) ∈ S) {u : LeggedSpace R L}
    (hu : u ∈ vertexPart R L N) : f u ∈ S := by
  have : vertexPart R L N ≤ S.comap f := Submodule.span_le.2 (by rintro _ ⟨G, rfl⟩; exact hf G)
  exact this hu

/-- Renaming legs keeps the number of vertices. -/
theorem mapLegsCls_mem_vertexPart {N : ℕ} (π : A ≃ B) {u : LeggedSpace R A}
    (hu : u ∈ vertexPart R A N) : mapLegsCls R π u ∈ vertexPart R B N :=
  mem_of_mem_vertexPart _ (fun G => by
    rw [mapLegsCls_cls]; exact cls_mem_vertexPart _ (Fintype.card_fin N)) hu

/-- Disjoint union adds the numbers of vertices. -/
theorem unionCls_mem_vertexPart {N M : ℕ} {u : LeggedSpace R A} {v : LeggedSpace R B}
    (hu : u ∈ vertexPart R A N) (hv : v ∈ vertexPart R B M) :
    unionCls R u v ∈ vertexPart R (A ⊕ B) (N + M) := by
  refine mem_of_mem_vertexPart ((unionCls R).flip v) (fun G => ?_) hu
  refine mem_of_mem_vertexPart (unionCls R (cls R G)) (fun Q => ?_) hv
  rw [unionCls_cls]
  exact cls_mem_vertexPart _ (by simp)

/-- Attaching a leg adds one vertex. -/
theorem attachCls_mem_vertexPart [DecidableEq A] {N : ℕ} (a : A) {u : LeggedSpace R A}
    (hu : u ∈ vertexPart R A N) : attachCls R a u ∈ vertexPart R (A ⊕ Fin 1) (N + 1) :=
  mem_of_mem_vertexPart _ (fun G => by
    rw [attachCls_cls, attachValue]; exact cls_mem_vertexPart _ (by simp)) hu

/-- Joining legs keeps the number of vertices. -/
theorem joinLegsCls_mem_vertexPart {N : ℕ} (c : R) {σ : Equiv.Perm J}
    (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j) {u : LeggedSpace R (J ⊕ L)}
    (hu : u ∈ vertexPart R (J ⊕ L) N) : joinLegsCls R c hσ hne u ∈ vertexPart R L N :=
  mem_of_mem_vertexPart _ (fun G => by
    rw [joinLegsCls_cls, joinValue]
    exact Submodule.smul_mem _ _ (cls_mem_vertexPart _ (Fintype.card_fin N))) hu

/-- Pairing adds the numbers of vertices. -/
theorem pairCls_mem_vertexPart {N M : ℕ} (c : R) {u v : LeggedSpace R J}
    (hu : u ∈ vertexPart R J N) (hv : v ∈ vertexPart R J M) :
    pairCls c u v ∈ vertexPart R Empty (N + M) :=
  joinLegsCls_mem_vertexPart c _ _
    (mapLegsCls_mem_vertexPart _ (unionCls_mem_vertexPart hu hv))

/-- A family adds up the numbers of vertices. -/
theorem familyCls_mem_vertexPart : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (f : ∀ i, LeggedSpace R (A i)) (N : Fin k → ℕ), (∀ i, f i ∈ vertexPart R (A i) (N i)) →
      familyCls R A f ∈ vertexPart R (Σ i, A i) (∑ i, N i)
  | 0, A, _, f, N, _ => mapLegsCls_mem_vertexPart _ (cls_mem_vertexPart _ (by simp))
  | k + 1, A, _, f, N, h => by
    rw [Fin.sum_univ_succ, familyCls_succ]
    exact mapLegsCls_mem_vertexPart _ (unionCls_mem_vertexPart (h 0)
      (familyCls_mem_vertexPart _ _ _ fun i => h i.succ))

/-- All graphs without vertices and legs have the class of the empty graph. -/
theorem cls_eq_cls_emptyLegged [IsEmpty V] (G : LeggedGraph V Empty) :
    cls R G = cls R emptyLegged := by
  rw [← cls_mapVertices G (Equiv.equivOfIsEmpty V Empty)]
  refine congrArg _ (eq_of_mate fun p => ?_)
  rcases p with ⟨v, _⟩ | l
  · exact v.elim
  · exact l.elim

end Canon.FiniteType.LeggedGraph
