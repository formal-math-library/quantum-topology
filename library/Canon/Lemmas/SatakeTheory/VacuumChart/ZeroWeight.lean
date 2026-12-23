import Canon.Lemmas.SatakeTheory.VacuumChart.Weights

/-!
# Adjoint rows of derivations that come from the torus

Let a torsor be induced from a torsor of a split torus. An adjoint row has weight zero if its
derivation restricts to a derivation of the torsor of the torus.

## Main results

* `SatakeTheory.CoarseFunctor.mem_weightRows_zero`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing B]
  [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U)

variable [Algebra.FiniteType k H] {m : ℕ} {b : Module.Basis (Fin m) k (PointDerivation k H)}
  {d : Fin m → Fin m → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- An adjoint row vanishes if its derivation vanishes on the torsor of the torus. -/
theorem eq_zero_of_weightRows {v : T.rows fun i j ↦ antipode k (d j i)}
    (h : ∀ {n : ℕ} {c : Fin n → Fin n → H} (ψ : Λ), ∀ w ∈ weightRows r c ψ, ∀ j,
      r.toAlgHom ((adjointDerivation T hd v).1 ((w : Fin n → T) j)) = 0) : v = 0 := by
  refine (adjointDerivation T hd).injective (Subtype.ext (LinearMap.ext fun a ↦ ?_))
  obtain ⟨n, c, w, hc, hw, -, ha⟩ := T.coaction.exists_equivariant_row (S := ⊤)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩) _) (x := a) trivial
  have key (x : T.rows c) : (adjointDerivation T hd v).2.mapRows x = 0 := by
    have hx : x ∈ ⨆ χ, weightRows r c χ := by rw [iSup_weightRows r hc]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mem ψ x hx =>
      refine (r.bijective_mapRows hc).1 ((Subtype.ext (funext fun j ↦ h ψ x hx j)).trans
        (map_zero _).symm)
  have : Submodule.span k (Set.range w) ≤ LinearMap.ker (adjointDerivation T hd v).1 :=
    Submodule.span_le.2 <| by
      rintro _ ⟨j, rfl⟩
      exact congrFun (congrArg Subtype.val
        (key ⟨w, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 hw⟩)) j
  rw [map_zero]
  exact this ha

/-- **Adjoint rows of derivations that come from the torus** have weight zero. -/
theorem mem_weightRows_zero (hc : FDComod.IsComatrix (k := k) fun i j ↦ antipode k (d j i))
    {v : T.rows fun i j ↦ antipode k (d j i)} {ε : Module.End k U}
    (hε : U.coaction.IsEquivariant U.coaction ε)
    (h : ∀ a, r.toAlgHom ((adjointDerivation T hd v).1 a) = ε (r.toAlgHom a)) :
    v ∈ weightRows r _ 0 := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp (weightRows r _) v).1
    (by rw [iSup_weightRows r hc]; trivial)
  have key {χ : Λ} (hχ : χ ≠ 0) : f χ = 0 := by
    refine eq_zero_of_weightRows r hd fun {n c} ψ w hw j ↦ ?_
    have h₁ (χ') : r.toAlgHom ((adjointDerivation T hd (f χ')).1 ((w : Fin n → T) j)) ∈
        torusWeight U (ψ + χ') := mapRows_mem_weightRows r hd (hf χ') hw j
    have h₂ : ε (r.toAlgHom ((w : Fin n → T) j)) ∈ torusWeight U ψ := by
      refine (hε.apply _).symm.trans ?_
      rw [show U.coaction.coact (r.toAlgHom ((w : Fin n → T) j)) = _ from hw j]
      rfl
    have h₃ := congrArg (weightPart U.coaction (ψ + χ)) (h ((w : Fin n → T) j))
    rw [weightPart_eq_zero (by simpa using hχ) h₂, Finsupp.sum, map_sum, Submodule.coe_sum,
      LinearMap.sum_apply, map_sum, map_sum] at h₃
    by_cases hs : χ ∈ f.support
    · rw [Finset.sum_eq_single_of_mem χ hs fun χ' _ hχ' ↦
        weightPart_eq_zero (by simpa using hχ') (h₁ χ'), weightPart_eq_self (h₁ χ)] at h₃
      exact h₃
    · rw [Finsupp.notMem_support_iff.1 hs, map_zero]
      exact map_zero _
  have h0 : f.sum (fun _ x ↦ x) = f 0 :=
    Finsupp.sum_eq_single 0 (fun χ _ hχ ↦ key hχ) fun _ ↦ rfl
  exact h0 ▸ hf 0

end SatakeTheory.CoarseFunctor

end
