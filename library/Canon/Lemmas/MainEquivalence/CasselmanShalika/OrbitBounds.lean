import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension

/-!
# Translations in the closure of an orbit

The translations `t ^ ν` in the closure of the orbit of `t ^ κ` on the affine Grassmannian, for `κ`
dominant, lie below `κ`, and so do those with `t ^ (-ν)` in the closure of the orbit of `t ^ (-κ)`.

## Main results

* `HopfAlgebra.BorelTorus.dominanceLE_of_mem_closure`,
  `HopfAlgebra.BorelTorus.dominanceLE_of_neg_mem_closure`: the bounds.
* `HopfAlgebra.BorelTorus.mem_closure_of_unipotent_mul`: loops of the unipotent radical.
* `HopfAlgebra.BorelTorus.mem_arcOrbit_of_tpow_eq`: translations that agree up to arcs.
-/

noncomputable section

open AlgebraicGeometry LanglandsSatake
open Multiplicative (ofAdd)

universe u v

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H)

section Radical

variable {ι : Type v} {R : RootDatum ι X (X →+ ℤ)} [Finite ι] [R.IsReduced]

include hH in
/-- The unipotent radical of a Borel subgroup is the one of its positive roots. -/
theorem radical_eq_radicalIdeal (F : RootDecomposition P.torus R) {b : R.Base}
    (hpos : P.positiveRoots = R.root '' {i | b.IsPos i}) : P.radical = F.radicalIdeal b := by
  have := hH.1
  obtain ⟨b', hb'⟩ := F.exists_base_borel_eq (P := P)
  have h : {i | b'.IsPos i} = {i | b.IsPos i} :=
    R.root.injective.image_injective ((F.positiveRoots_eq hb').symm.trans hpos)
  refine (P.isUnipotentRadical.unique (by rw [hb']; exact F.isUnipotentRadical b')).trans ?_
  rw [RootDecomposition.radicalIdeal, h]

end Radical

variable {κ ν m : X →+ ℤ} [ConnectedSpace (PrimeSpectrum H)]

section Dominant

variable (hκ : P.IsDominant κ)

include hH hκ

/-- **Translations in the closure of an orbit** lie below the dominant translation in the orbit. -/
theorem dominanceLE_of_mem_closure (h : P.grassmannianPoint κ ∈ P.arcOrbit m)
    (hν : P.grassmannianPoint ν ∈ closure (P.arcOrbit m)) : P.DominanceLE ν κ := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  rw [← arcOrbit_eq_of_mem P h, P.closure_arcOrbit_eq hH hκ] at hν
  obtain ⟨n, ⟨hn, hle⟩, hν⟩ := Set.mem_iUnion₂.1 hν
  have hn' := (isDominant_iff hev hpos).1 hn
  obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj hn' hν
  refine (dominanceLE_iff hev hbrd hpos).2 ?_
  have := add_mem ((dominanceLE_iff hev hbrd hpos).1 hle) (b.sub_apply_mem_corootCone hn' hf)
  rwa [sub_add_sub_cancel] at this

/-- The same for the inverses of the translations. -/
theorem dominanceLE_of_neg_mem_closure (h : P.grassmannianPoint (-κ) ∈ P.arcOrbit m)
    (hν : P.grassmannianPoint (-ν) ∈ closure (P.arcOrbit m)) : P.DominanceLE ν κ := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨m₀, ⟨hm₀, h₀⟩, -⟩ := P.existsUnique_mem_arcOrbit hH (P.grassmannianPoint m)
  rw [arcOrbit_eq_of_mem P h₀] at h hν
  rw [P.closure_arcOrbit_eq hH hm₀] at hν
  obtain ⟨n, ⟨hn, hle⟩, hν⟩ := Set.mem_iUnion₂.1 hν
  have hn' := (isDominant_iff hev hpos).1 hn
  obtain ⟨f, hf, hfν⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj hn' hν
  obtain ⟨g, hg, hgκ⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((isDominant_iff hev hpos).1 hm₀) h
  obtain ⟨w, hw, hcone, -⟩ := b.exists_longest
  refine (dominanceLE_iff hev hbrd hpos).2 ?_
  have h₁ := b.sub_apply_mem_corootCone ((isDominant_iff hev hpos).1 hκ) (mul_mem hw (inv_mem hg))
  have h₂ := (hcone (w⁻¹ (f n) - n)).2 (by
    rw [neg_sub]
    exact b.sub_apply_mem_corootCone hn' (mul_mem (inv_mem hw) hf))
  have h₃ := (hcone (n - m₀)).2 (by
    rw [neg_sub]
    exact (dominanceLE_iff hev hbrd hpos).1 hle)
  have e₁ : (w * g⁻¹) κ = -w m₀ := by
    rw [← neg_neg κ, ← hgκ, map_neg]
    exact congrArg (fun y => -w y) (g.symm_apply_apply m₀)
  have e₂ : w (w⁻¹ (f n)) = f n := w.apply_symm_apply _
  have := add_mem h₁ (add_mem h₂ h₃)
  rw [e₁, map_sub, map_sub, e₂, hfν] at this
  convert this using 1
  abel

end Dominant

section Translations

variable {ι : Type v} {D : CellDatum k H ι X (X →+ ℤ)}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Translations that agree up to arcs lie in one orbit. -/
theorem mem_arcOrbit_of_tpow_eq (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (htor : D.torus = P.torus) (h : ∃ a c : ArcGroup k H k, D.tpow (ofAdd ν) =
      ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd m) * ArcGroup.toLoopGroup k H k c) :
    P.grassmannianPoint ν ∈ P.arcOrbit m := by
  obtain ⟨a, c, h⟩ := h
  refine ⟨a, loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩⟩
  rw [loopPoint_eq_tpow hev htor, loopPoint_eq_tpow hev htor, h]
  group

end Translations

variable {ι : Type v} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (F : RootDecomposition P.torus D.P) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {u : LoopGroup k H k}
  (hu : u ∈ D.loopUnipotent b)

include hH F hev htor hlpos hpos hu

/-- **Loops of the unipotent radical**: the closure of an orbit contains `t ^ ν` if it contains the
product of such a loop with `t ^ ν`. -/
theorem mem_closure_of_unipotent_mul (h : loopQuotientPoint k H (CommAlgCat.of k k)
      (u * D.tpow (ofAdd ν)) ∈ closure (P.arcOrbit m)) :
    P.grassmannianPoint ν ∈ closure (P.arcOrbit m) := by
  have := hH.1
  obtain ⟨m₀, ⟨hm₀, h₀⟩, -⟩ := P.existsUnique_mem_arcOrbit hH (P.grassmannianPoint m)
  rw [arcOrbit_eq_of_mem P h₀] at h ⊢
  refine (P.semiInfiniteOrbit_inter_closure_arcOrbit hH ν hm₀).1.1 ⟨_, ?_, h⟩
  rw [semiInfiniteOrbit_eq_image hev htor hlpos (radical_eq_radicalIdeal hH F hpos)]
  exact ⟨u, hu, rfl⟩

end HopfAlgebra.BorelTorus

end
