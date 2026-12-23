import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.MainEquivalence.Covectors.LocalRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Square roots over algebraically closed fields

Two square roots of a line over an algebraically closed field are isomorphic: both have a generator,
and the squares of the generators differ by a number that has a square root.

## Main results

* `SatakeTheory.MainEquivalence.exists_squareRootPoint_hom`: maps of the points underneath lift.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace SatakeTheory.MainEquivalence

/-- **Square roots of a line over an algebraically closed field**: each map of the points underneath
comes from a map of square roots. -/
theorem exists_squareRootPoint_hom {k : Type u} [Field k] {X : ClassicalPrestack k}
    {L : StackLine X} (a b : SquareRootPoint L) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (e : X.p.obj b.point ≅ .of k Ω) (t : a.point ⟶ b.point) : ∃ u : a ⟶ b, u.point = t := by
  obtain ⟨N, hN, sq, hs, m, hm⟩ := LanglandsSpectral.exists_squareRootPoint_push a t
  have : IsLocalRing (X.p.obj b.point) := (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.isLocalRing
  have : Module.Free (X.p.obj b.point) N := Module.free_of_flat_of_isLocalRing
  obtain ⟨g⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  have hg (x : N) : x = g x • g.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, g.symm_apply_apply]
  -- the squares of the generators
  obtain ⟨δ, hδ⟩ := b.exists_span_root_eq_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    (CoarseFunctor.Presentation.span_square_self b hδ ▸ Submodule.mem_top
      (x := sq (g.symm 1) (g.symm 1)))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e.hom.hom r) two_pos
  let s := e.inv.hom z
  have hs2 : s ^ 2 = r := by
    rw [← map_pow, hz]
    exact congr($(e.hom_inv_id).hom r)
  let w : N →ₗ[X.p.obj b.point] b.root := (LinearMap.toSpanSingleton _ _ (s • δ)) ∘ₗ g
  obtain ⟨n, hn, -⟩ := LanglandsSpectral.exists_squareRootPoint_hom
    (P := ⟨b.point, N, hN, sq, hs⟩) (Q := b) (𝟙 b.point) w.toAddMonoidHom
    (fun r x ↦ (w.map_smul r x).trans
      (congrArg (· • w x) congr($((X.p.map_id b.point).symm).hom r))) fun x y ↦ by
      change L.map (𝟙 b.point) (sq x y) = b.square (g x • s • δ) (g y • s • δ)
      rw [L.map_id, hg x, hg y]
      simp only [map_smul, LinearMap.smul_apply, ← hr, smul_smul, ← hs2, smul_eq_mul,
        g.apply_symm_apply]
      ring_nf
  exact ⟨m ≫ n, congr($hm ≫ $hn).trans (Category.comp_id t)⟩

end SatakeTheory.MainEquivalence
