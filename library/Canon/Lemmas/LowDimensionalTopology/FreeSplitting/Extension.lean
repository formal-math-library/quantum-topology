/-
Homomorphisms from stabilisers of a splitting with free edges.
-/
import Canon.Lemmas.GroupTheory.TreeAction.FreeEdges
import Canon.Lemmas.GroupTheory.TreeCocycle
import Mathlib.Data.Sym.Sym2

/-!
# Homomorphisms that extend those of the stabilisers

When a group acts on a tree with free edges it is the free product of vertex stabilisers and a free
group, so homomorphisms of the stabilisers into a commutative group that fit together equivariantly
extend to the whole group.  They are given here as a cocycle on the vertices.

## Main results

* `LowDimensionalTopology.exists_hom_eq_on_stabilizers`: the extension.
-/

open MulAction TreeAction

universe u

namespace LowDimensionalTopology

variable {G : Type u} [Group G] {V : Type u} [MulAction G V] {T : SimpleGraph V}

/-- **A cocycle of a splitting with free edges is a homomorphism on the stabilisers.** -/
theorem exists_hom_eq_on_stabilizers (hT : IsFreeOnEdges G T) {H : Type*} [CommGroup H]
    (c : G → V → H) (hc : ∀ w w' x, c (w * w') x = c w (w' • x) * c w' x) :
    ∃ φ : G →* H, ∀ w x, w • x = x → φ w = c w x := by
  let R : Setoid (Sym2 V) :=
    { r := fun e e' => ∃ g : G, Sym2.map (g • ·) e = e'
      iseqv :=
        { refl := fun e => ⟨1, by simp⟩
          symm := fun {e e'} ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, Sym2.map_map]; simp⟩
          trans := fun {e e' e''} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by
            rw [← hg', ← hg, Sym2.map_map]; simp [mul_smul]⟩ } }
  have hex : ∀ e, ∃ a : G, Sym2.map (a • ·) (Quotient.mk R e).out = e := fun e =>
    Quotient.mk_out (s := R) e
  choose a ha using hex
  -- the element carrying the representative of an edge to it is equivariant, the edge being free
  have hequiv : ∀ (w : G) {x y : V}, T.Adj x y → a s(w • x, w • y) = w * a s(x, y) := by
    intro w x y hxy
    have hrep : (Quotient.mk R s(w • x, w • y)).out = (Quotient.mk R s(x, y)).out :=
      congrArg Quotient.out (Quotient.sound (s := R) ⟨w⁻¹, by simp⟩)
    have h1 : Sym2.map ((w * a s(x, y)) • ·) (Quotient.mk R s(x, y)).out = s(w • x, w • y) := by
      rw [show ((w * a s(x, y)) • · : V → V) = (w • ·) ∘ (a s(x, y) • ·) from
        funext fun z => mul_smul w _ z, ← Sym2.map_map, ha]
      rfl
    have h2 := ha s(w • x, w • y)
    rw [hrep] at h2
    have h3 : Sym2.map ((w * a s(x, y) * (a s(w • x, w • y))⁻¹) • ·) s(w • x, w • y) =
        s(w • x, w • y) := by
      refine Eq.trans ?_ h1
      generalize a s(w • x, w • y) = b at h2 ⊢
      rw [← h2, Sym2.map_map]
      exact Sym2.map_congr fun z _ => by simp [mul_smul]
    exact (mul_inv_eq_one.1 (hT.eq_one (hT.adj w hxy) h3)).symm
  let ε : V → V → H := fun x y =>
    c (a s(x, y)) ((a s(x, y))⁻¹ • x) / c (a s(x, y)) ((a s(x, y))⁻¹ • y)
  obtain ⟨x₀⟩ := hT.isTree.connected.nonempty
  obtain ⟨φ, Φ, -, -, hφ⟩ := hT.isTree.exists_hom_of_cocycle (fun w _ _ h => hT.adj w h) c hc ε
    (fun {x y} _ => by simp only [ε, Sym2.eq_swap (a := y), inv_div])
    (fun w {x y} hxy => by
      simp only [ε, hequiv w hxy, mul_inv_rev, mul_smul, inv_smul_smul, hc, smul_inv_smul,
        div_eq_mul_inv]
      simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left])
    x₀
  refine ⟨φ, fun w x hw => ?_⟩
  have h := hφ w x
  rw [hw, mul_comm] at h
  exact mul_left_cancel h

end LowDimensionalTopology
