import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Grading
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Move
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Frames

/-!
# The map of a negative letter

Let two webs differ in the strand of one index. An open substack of the web in which the index is
split off has maps to both webs. The second one is a bundle of projective spaces up to affine
bundles. So the cohomology of the first web has a map to that of the second one, the inverse image
followed by the direct image. Between the webs of two levels of a negative letter in a coloured
braid, this is the differential.

## Main definitions

* `WebsterWilliamson.Web.Move.toSource`, `WebsterWilliamson.Web.Move.toTarget`: the two maps of
  quotient stacks.
* `WebsterWilliamson.Web.Move.lower`: the map of the cohomology. It lowers the degree.

## Main results

* `WebsterWilliamson.Web.Move.bijective_powerSum`: the powers of the class of the index are a basis.
* `WebsterWilliamson.Web.Move.lower_mem`: the degree of the map.
* `WebsterWilliamson.Web.Move.lower_mul`: products with classes that come from both webs.
-/

open CategoryTheory

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R) {V W : Web N}

/-- If an index merges with a strand, then the powers of its class are a basis. -/
theorem bijective_powerSum_of_isMerge [Finite W.Vertex] [Finite W.Edge] {g : V.Hom W}
    {a : W.Vertex} {q : Fin N} (h : g.IsMerge a q) :
    Function.Bijective (T.powerSum (h.isSmooth (k := k)) h.character
      (Finset.univ.filter fun i ↦ W.edge (W.left a) i = W.edge (W.left a) q).card) := by
  have hs := W.isSplit_fromSplitOff (W.left a) q
  have he := h.isEquivalence_toSplitOff (k := k)
  refine T.bijective_powerSum_of_comp_eq hs.isSmooth hs.character he.isSmooth h.isSmooth
    ((Web.Hom.map_comp ..).trans (congrArg _ h.fromSplitOff_comp_toSplitOff))
    (fun _ _ _ _ ↦ rfl) (T.bijective_pull he.isAffineBundle) ?_
  exact (funext (T.powerSum_apply _ _)) ▸ T.bijective_split hs

end QuotientStack.FlagTheory

namespace Web.Move

variable {W W' : Web N} (m : W.Move W') (k : Type) [Field k]

/-- The map to the web in which the index belongs to its old strand. -/
def toSource : Map (m.pivot.cell k) (W.stack k) :=
  (m.source.map k).comp (m.pivot.entry k).openPart.inclusion

/-- The map to the web in which the index belongs to its new strand. -/
def toTarget : Map (m.pivot.cell k) (W'.stack k) :=
  (m.target.map k).comp (m.pivot.elimination k)

/-- The character of the index on the left edge. -/
def character : Character (m.pivot.cell k) :=
  m.isMerge_target.character.pullback (m.pivot.elimination k)

theorem isSmooth_toSource : (m.toSource k).IsSmooth :=
  (m.source.isSmooth_map k Function.injective_id fun _ _ _ ↦ id).comp
    (m.pivot.entry k).openPart.isSmooth_inclusion

theorem isSmooth_toTarget : (m.toTarget k).IsSmooth :=
  m.isMerge_target.isSmooth.comp (m.pivot.isAffineBundle_elimination k).isSmooth

/-- The size of the new strand on the left edge. -/
def rank : ℕ :=
  (Finset.univ.filter fun i ↦
    W'.edge (W'.left m.center) i = W'.edge (W'.left m.center) m.index).card

theorem rank_pos : 0 < m.rank :=
  Finset.card_pos.2 ⟨m.index, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

variable {k} {R : Type} [CommRing R] (T : FlagTheory.{w} k R) [Finite W'.Vertex] [Finite W'.Edge]

/-- The powers of the class of the index are a basis. -/
theorem bijective_powerSum :
    Function.Bijective (T.powerSum (m.isSmooth_toTarget k) (m.character k) m.rank) :=
  T.bijective_powerSum_of_comp_eq _ _ (m.pivot.isAffineBundle_elimination k).isSmooth _ rfl
    (fun _ _ _ _ ↦ rfl) (T.bijective_pull (m.pivot.isAffineBundle_elimination k))
    (T.bijective_powerSum_of_isMerge m.isMerge_target)

/-- The inverse image to the open substack, and the direct image to the other web: the coefficient
of the highest power of the class of the index. -/
def lower : T.H (W.stack k) →ₗ[R] T.H (W'.stack k) :=
  FlagTheory.coefficient (m.bijective_powerSum T) ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ ∘ₗ
    T.pull (m.isSmooth_toSource k)

theorem lower_apply (x : T.H (W.stack k)) : m.lower T x =
    FlagTheory.coefficient (m.bijective_powerSum T) ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩
      (T.pull (m.isSmooth_toSource k) x) := rfl

theorem lower_mem (G : T.Grading) {p : ℤ} {x : T.H (W.stack k)} (hx : x ∈ G.piece _ p) :
    m.lower T x ∈ G.piece _ (p - 2 * (m.rank - 1 : ℕ)) :=
  G.coefficient_mem (m.bijective_powerSum T) ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩
    (G.pull_mem _ hx)

/-- The map of a negative letter commutes with the product with a class that comes from both
webs. -/
theorem lower_mul {χ : Character (W.stack k)} {χ' : Character (W'.stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (m.pivot.cell k).Group A),
      χ.value A ((m.toSource k).onGroup A g) = χ'.value A ((m.toTarget k).onGroup A g))
    (x : T.H (W.stack k)) : m.lower T (T.mul χ x) = T.mul χ' (m.lower T x) := by
  let ψ := χ.pullback (m.toSource k)
  have h₁ (y) : T.mul ψ (T.pull (m.isSmooth_toTarget k) y) =
      T.pull (m.isSmooth_toTarget k) (T.mul χ' y) :=
    (T.pull_mul _ (fun A _ _ g ↦ (h A g).symm) y).symm
  have h₂ : T.pull (m.isSmooth_toSource k) (T.mul χ x) =
      T.mul ψ (T.pull (m.isSmooth_toSource k) x) := T.pull_mul _ (fun _ _ _ _ ↦ rfl) x
  rw [lower_apply, h₂, lower_apply]
  exact FlagTheory.coefficient_map (m.bijective_powerSum T) (m.bijective_powerSum T)
    (T.mul ψ).toAddMonoidHom (T.mul χ').toAddMonoidHom h₁
    (fun x ↦ LinearMap.congr_fun (T.commute _ _).eq x) _ _

/-- The map of a negative letter commutes with the product with the class of a strand of colour one
that does not change. -/
theorem lower_mul_strandCharacter {x : W'.Edge} {p : Fin N}
    (hp : ∀ q, W.edge (m.edge x) q = W.edge (m.edge x) p → q = p)
    (hp' : ∀ q, W'.edge x q = W'.edge x p → q = p) (y : T.H (W.stack k)) :
    m.lower T (T.mul (W.strandCharacter k (m.edge x) p hp) y) =
      T.mul (W'.strandCharacter k x p hp') (m.lower T y) :=
  m.lower_mul T (fun _ _ _ _ ↦ rfl) y

end Web.Move

end WebsterWilliamson
