import Canon.Topology.CubeComplex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Subcomplexes

In a Hausdorff space with finitely many cubes, a set that contains each cube of which it contains
an interior point is itself a cube complex, made of the cubes inside it.
-/

noncomputable section

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The subcomplex on a union `S` of closed cubes. -/
def restrict [T2Space X] [Finite (Σ n, K.cell n)] (S : Set X)
    (hS : ∀ (n : ℕ) (e : K.cell n) (x : Cube n), IsInterior x → K.map e x ∈ S →
      ∀ y, K.map e y ∈ S) : CubeComplex S where
  cell n := {e : K.cell n // ∀ y, K.map e y ∈ S}
  map {n} e := ⟨fun x => ⟨K.map e.1 x, e.2 x⟩, (K.map e.1).continuous.subtype_mk _⟩
  exists_face {n} e i b := by
    obtain ⟨e', σ, h⟩ := K.exists_face e.1 i b
    let z : Cube n := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
    have hz : IsInterior z := fun _ => by constructor <;> norm_num [z]
    have hσ : σ.apply z = z := funext fun j => by
      cases hj : σ.flip j <;> simp [CubeIsometry.apply, hj, z, Subtype.ext_iff]
      norm_num
    refine ⟨⟨e', hS n e' z hz ?_⟩, σ, fun x => Subtype.ext (h x)⟩
    rw [← hσ, ← h z]
    exact e.2 _
  existsUnique_interior p := by
    obtain ⟨⟨n, e, x⟩, ⟨hx, hxp⟩, huniq⟩ := K.existsUnique_interior p.1
    refine ⟨⟨n, ⟨e, hS n e x hx (hxp ▸ p.2)⟩, x⟩, ⟨hx, Subtype.ext hxp⟩, ?_⟩
    rintro ⟨m, f, y⟩ ⟨hy, hyp⟩
    have := huniq ⟨m, f.1, y⟩ ⟨hy, congrArg Subtype.val hyp⟩
    obtain rfl : m = n := congrArg Sigma.fst this
    obtain ⟨rfl, rfl⟩ : f.1 = e ∧ y = x := by simpa using this
    rfl
  isClosed_of_preimage t ht := by
    have hfin : Finite (Σ n, {e : K.cell n // ∀ y, K.map e y ∈ S}) :=
      Finite.of_injective (fun p => (⟨p.1, p.2.1⟩ : Σ n, K.cell n)) fun p q h => by
        obtain ⟨n, e⟩ := p
        obtain ⟨m, f⟩ := q
        obtain rfl : n = m := congrArg Sigma.fst h
        have := eq_of_heq (Sigma.mk.injEq .. ▸ h).2
        exact congrArg _ (Subtype.ext this)
    let g : ∀ p : Σ n, {e : K.cell n // ∀ y, K.map e y ∈ S}, Cube p.1 → S :=
      fun p x => ⟨K.map p.2.1 x, p.2.2 x⟩
    have hcont : ∀ p, Continuous (g p) := fun p => (K.map p.2.1).continuous.subtype_mk _
    have heq : t = ⋃ p, g p '' (g p ⁻¹' t) := by
      refine Set.Subset.antisymm (fun q hq => ?_)
        (Set.iUnion_subset fun p => Set.image_preimage_subset _ _)
      obtain ⟨⟨n, e, x⟩, ⟨hx, hxq⟩, -⟩ := K.existsUnique_interior q.1
      have hgq : g ⟨n, e, hS n e x hx (hxq ▸ q.2)⟩ x = q := Subtype.ext hxq
      exact Set.mem_iUnion.2 ⟨⟨n, e, hS n e x hx (hxq ▸ q.2)⟩, x,
        by rwa [Set.mem_preimage, hgq], hgq⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun p =>
      ((ht p.1 p.2).isCompact.image (hcont p)).isClosed
  finiteDimensional := by
    obtain ⟨N, hN⟩ := K.finiteDimensional
    exact ⟨N, fun n hn => ⟨fun e => (hN n hn).false e.1⟩⟩

end CubeComplex

end
