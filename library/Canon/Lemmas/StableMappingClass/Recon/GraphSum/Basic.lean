/-
Sums over graphs with a given number of edges, by cutting an edge.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Splits

/-!
# Graph sums by recursion on the edges

The push-forward of a family along all gluings of one node is half the sum over the ordered
separating nodes plus half the push-forward from the non-separating one.  The sum over graphs with
`N + 1` edges is `1/(N + 1)` of this push-forward of the sums with `N` edges in all, contracted at
the node with the edge numbers.  A leg or half-edge carries a power of `ψ` and the index of a
basis vector.

## Main definitions

* `StableMappingClass.Recon.pairIntegral M g₁ m₁ g₂ m₂`: integration over a product of two spaces.
* `StableMappingClass.Recon.pushMap f I J`: a linear push-forward, zero if there is none.
* `StableMappingClass.Recon.boundaryPush M g n Y L`: the push-forward from the one-node curves.
* `StableMappingClass.Recon.nodeIndex g n r`: the indices a half-edge can carry.
* `StableMappingClass.Recon.graphCoeff M E c N g n p`: the sum over graphs with `N` edges.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- Integration over the product of two spaces, read from that over the family of two. -/
def pairIntegral (g₁ m₁ g₂ m₂ : ℕ) :
    ComplexCohomology (M.space g₁ m₁ × M.space g₂ m₂) →ₗ[ℂ] ℂ :=
  (M.productIntegral ![g₁, g₂] ![m₁, m₂]).comp
    (ComplexCohomology.pullback
      (⟨fun x => (x 0, x 1), (continuous_apply _).prodMk (continuous_apply _)⟩ :
        C(∀ i : Fin 2, M.space (![g₁, g₂] i) (![m₁, m₂] i),
          M.space g₁ m₁ × M.space g₂ m₂))).toLinearMap

open Classical in
/-- A linear push-forward along `f`; zero if there is none. -/
def pushMap {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (J : ComplexCohomology Y →ₗ[ℂ] ℂ) :
    ComplexCohomology X →ₗ[ℂ] ComplexCohomology Y :=
  if h : ∃ P : ComplexCohomology X →ₗ[ℂ] ComplexCohomology Y, ∀ α, IsPushforward f I J α (P α)
  then h.choose else 0

/-- Where a linear push-forward exists, the chosen one is one. -/
theorem isPushforward_pushMap {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {J : ComplexCohomology Y →ₗ[ℂ] ℂ}
    (h : ∃ P : ComplexCohomology X →ₗ[ℂ] ComplexCohomology Y, ∀ α, IsPushforward f I J α (P α))
    (α : ComplexCohomology X) : IsPushforward f I J α (pushMap f I J α) := by
  rw [pushMap, dif_pos h]
  exact h.choose_spec α

/-- The gluing map of a split. -/
def splitGlue {g n : ℕ} (s : Split g n) :
    C(M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1),
      M.space g n) :=
  s.glue M.toModularGluingData

/-- The push-forward along the gluing map of a split. -/
def splitPush {g n : ℕ} (s : Split g n) :
    ComplexCohomology (M.space s.genusFst (s.legs.card + 1) ×
        M.space s.genusSnd (s.legsᶜ.card + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n) :=
  pushMap (splitGlue M s)
    (pairIntegral M s.genusFst (s.legs.card + 1) s.genusSnd (s.legsᶜ.card + 1)) (M.integral g n)

/-- The push-forward along the non-separating gluing. -/
def loopPush {g n g' : ℕ} (h : g' + 1 = g) :
    ComplexCohomology (M.space g' (n + 2)) →ₗ[ℂ] ComplexCohomology (M.space g n) :=
  pushMap (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n)

/-- The push-forward from the curves with one node: half the sum over the ordered separating
nodes plus half that from the non-separating one. -/
def boundaryPush (g n : ℕ)
    (Y : ∀ s : Split g n, ComplexCohomology
      (M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)))
    (L : ∀ x : {g' : Fin g // (g' : ℕ) + 1 = g}, ComplexCohomology (M.space (x.1 : ℕ) (n + 2))) :
    ComplexCohomology (M.space g n) :=
  (1 / 2 : ℂ) • (∑ s, splitPush M s (Y s) + ∑ x, loopPush M x.2 (L x))

/-- The indices of a half-edge in type `(g, n)`: a power of `ψ` within the dimension and the index
of a basis vector. -/
def nodeIndex (g n r : ℕ) : Finset (ℕ × Fin r) :=
  Finset.range (3 * g + n - 2) ×ˢ Finset.univ

variable {r : ℕ} (E : ℕ × Fin r → ℕ × Fin r → ℂ)
  (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n))

/-- **The sum over graphs with `N` edges**, with `c` on the vertices and `E` on the edges, at the
indices `p` of the legs: cutting one edge gives the recursion. -/
def graphCoeff : ℕ → ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)
  | 0, g, n, p => c g n p
  | N + 1, g, n, p =>
    ((N : ℂ) + 1)⁻¹ • boundaryPush M g n
      (fun s => ∑ a : Fin (N + 1), ∑ x ∈ nodeIndex g n r, ∑ y ∈ nodeIndex g n r, E x y •
        (ComplexCohomology.pullback
            (ContinuousMap.fst : C(M.space s.genusFst (s.legs.card + 1) ×
              M.space s.genusSnd (s.legsᶜ.card + 1), M.space s.genusFst (s.legs.card + 1)))
            (graphCoeff (a : ℕ) s.genusFst (s.legs.card + 1)
              (Fin.snoc (fun i => p (s.label (.inl i))) x)) *
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(M.space s.genusFst (s.legs.card + 1) ×
              M.space s.genusSnd (s.legsᶜ.card + 1), M.space s.genusSnd (s.legsᶜ.card + 1)))
            (graphCoeff (N - a) s.genusSnd (s.legsᶜ.card + 1)
              (Fin.snoc (fun i => p (s.label (.inr i))) y))))
      (fun z => ∑ x ∈ nodeIndex g n r, ∑ y ∈ nodeIndex g n r, E x y •
        graphCoeff N (z.1 : ℕ) (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y))
  termination_by N => N

/-- No edges: the vertex. -/
theorem graphCoeff_zero (g n : ℕ) (p : Fin n → ℕ × Fin r) :
    graphCoeff M E c 0 g n p = c g n p := by
  rw [graphCoeff]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The class of one vertex: the family at basis vectors times the powers of `ψ`. -/
def vertexCoeff (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
    (b : Module.Basis (Fin r) ℂ V) (g n : ℕ) (p : Fin n → ℕ × Fin r) :
    ComplexCohomology (M.space g n) :=
  W g n (fun a => b (p a).2) * psiProduct M fun a => (p a).1

end StableMappingClass.Recon
