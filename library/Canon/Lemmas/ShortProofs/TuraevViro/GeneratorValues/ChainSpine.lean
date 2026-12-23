/-
Edges off a spine along two chains of erased vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CircleLeaf
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainBands

/-!
# A spine along two chains

A first chain erases vertices off a set of edges and a second one vertices inside it.  An edge off
the set below both chains is then an edge of the decomposition between the two, and the edges off
the set there are exactly those below.

## Main results

* `VertexChain.flip_apply_of_spine`: the edge between the two chains.
* `VertexChain.mem_spine_iff`: **the set between the two chains.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]
  {D V E F D₀ V₀ E₀ F₀ Dn Vn En Fn : Type t} [Finite D] [Finite D₀] [Finite Dn]
  {M : CombinatorialMapB D V E F} {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {N : CombinatorialMapB Dn Vn En Fn} {o : Orientation M} {o₀ : Orientation M₀}
  {on : Orientation N} {base : F → D} {base₀ : F₀ → D₀} {bn : Fn → Dn}
  {Z : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)} {Zn : Fn → Option (Center C)}
  {κ₀ : D₀ → D} {κn : Dn → D₀} {m : List D} {ln : List D₀}
  {A₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₀ o₀ base₀ Z₀}
  {A : extendedSpace k C M₀ o₀ base₀ Z₀ →ₗ[k] extendedSpace k C N on bn Zn} {Γ : Set E}

/-- An edge off the spine below both chains is an edge between them. -/
theorem VertexChain.flip_apply_of_spine
    (P : VertexChain k M o base Z M₀ o₀ base₀ Z₀ κ₀ m A₀)
    (hm : ∀ v ∈ m, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ)
    (Q : VertexChain k M₀ o₀ base₀ Z₀ N on bn Zn κn ln A)
    (hln : ∀ v ∈ ln, M.edge (κ₀ v) ∈ Γ ∧ M.edge (κ₀ (M₀.rot v)) ∈ Γ) {u : Dn}
    (hu : M.edge (κ₀ (κn u)) ∉ Γ) : κn (N.flip u) = M₀.flip (κn u) := by
  have hΦ := P.apply_flip_iff (Φ := fun x => M.edge x ∉ Γ)
    (fun x => by rw [M.edge_flip_eq]) (fun v hv => iff_of_true (hm v hv).2 (hm v hv).1)
  refine Q.flip_apply fun v hv => ⟨fun e => ?_, fun e => ?_⟩ <;>
    rcases (M₀.edge_eq_iff _ _).1 e with e' | e'
  · exact hu (e' ▸ (hln v hv).1)
  · exact (hΦ (κn u)).2 hu (e' ▸ (hln v hv).1)
  · exact hu (e' ▸ (hln v hv).2)
  · exact (hΦ (κn u)).2 hu (e' ▸ (hln v hv).2)

/-- **The spine between the two chains.** -/
theorem VertexChain.mem_spine_iff
    (Q : VertexChain k M₀ o₀ base₀ Z₀ N on bn Zn κn ln A)
    (hln : ∀ v ∈ ln, M.edge (κ₀ v) ∈ Γ ∧ M.edge (κ₀ (M₀.rot v)) ∈ Γ) {R : Set Dn}
    (hR : ∀ u, M.edge (κ₀ (κn u)) ∈ Γ ↔ u ∉ R) (x : D₀) :
    M.edge (κ₀ x) ∈ Γ ↔ x ∉ κn '' R := by
  by_cases hx : x ∈ Set.range κn
  · obtain ⟨u, rfl⟩ := hx
    rw [hR, (Q.injective k).mem_set_image]
  · refine iff_of_true ?_ fun ⟨u, _, e⟩ => hx ⟨u, e⟩
    rw [Q.mem_range_iff k] at hx
    push Not at hx
    obtain ⟨v, hv, hxv⟩ := hx
    by_cases e : x = v
    · exact e ▸ (hln v hv).1
    · exact hxv e ▸ (hln v hv).2

end ShortProofs.TuraevViroExtended

end
