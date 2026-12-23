import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.MainEquivalence.DeepBundles.SectionMaps
import Canon.Lemmas.MainEquivalence.Parabolic.BoundedPositions

/-!
# Twisted points that stay regular on a modification

Let `P → M` be a map of affine groups with a section, given by `i` and `r` on functions, and let `V`
and `V'` be torsors under `M` over `S` that become the same torsor over `K ⊇ S`. The points of the
kernel of `P → M` twisted by `V` are compared with those twisted by `V'`: as soon as the position of
`V'` relative to `V` is bounded by a matrix `d` whose integral points in `M` conjugate integral
points of the kernel to integral ones, each twisted point for `V` is one for `V'`.

## Main results

* `MainEquivalence.KeepsIntegralPoints`: the condition on the matrix `d`.
* `MainEquivalence.exists_mapTwisted_eq`: twisted points are regular on bounded modifications.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open HopfAlgebra.CellDatum (exists_pointsMap_eq)

namespace MainEquivalence

/-- The points of `M` at which the matrix `d` is integral carry the integral points of the kernel of
`P → M` to integral ones. -/
def KeepsIntegralPoints {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
    [HopfAlgebra k L] (i : H →ₐc[k] L) (r : L →ₐc[k] H) {n : ℕ} (d : Fin n → Fin n → L) : Prop :=
  ∀ {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K},
    Function.Injective j → ∀ m : Points k L K, (∀ a b, pointHom m (d a b) ∈ j.range) →
      ∀ g : Points k H A, Points.comap r g = 1 →
        ∃ g' : Points k H A, pointsMap k H j g * Points.comap i m =
          Points.comap i m * pointsMap k H j g'

variable {k H L S K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing S] [Algebra k S] [CommRing K] [Algebra k K] {i : H →ₐc[k] L}
  {r : L →ₐc[k] H} {n : ℕ} {d : Fin n → Fin n → L} {V V' : AffineTorsor k L S}
  {W : AffineTorsor k L K}

/-- A point that is twisted after an injective map of torsors is twisted. -/
theorem mem_twistedPoints_of_map {χ : S →ₐ[k] K} {ψ : AffineTorsor.Hom χ V W}
    (hψ : Function.Injective ψ.toAlgHom) {g : Points k H V.A}
    (hg : pointsMap k H ψ.toAlgHom g ∈ twistedPoints i r W) : g ∈ twistedPoints i r V := by
  refine ⟨pointsMap_injective hψ ?_, fun B _ _ x t ↦ ?_⟩
  · rw [Points.pointsMap_comap, hg.1, map_one]
  let x₀ : V.A →ₐ[k] V.A ⊗[k] L := Algebra.TensorProduct.includeLeft
  let t₀ : Points k L (V.A ⊗[k] L) := Points.ofAlgHom k L Algebra.TensorProduct.includeRight
  let f : V.A ⊗[k] L →ₐ[k] W.A ⊗[k] L :=
    Algebra.TensorProduct.map ψ.toAlgHom (AlgHom.id k L)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := L) ψ.toAlgHom.toLinearMap hψ
  have key : Points.comap i t₀ * pointsMap k H (V.act x₀ t₀) g =
      pointsMap k H x₀ g * Points.comap i t₀ := by
    refine pointsMap_injective hf ?_
    let y : W.A →ₐ[k] W.A ⊗[k] L := Algebra.TensorProduct.includeLeft
    have hy : y.comp ψ.toAlgHom = f.comp x₀ := AlgHom.ext fun a ↦ by simp [y, f, x₀]
    have h1 : (W.act y (pointsMap k L f t₀)).comp ψ.toAlgHom = f.comp (V.act x₀ t₀) := by
      rw [V.comp_act, ← hy]
      exact V.isAlgebraCoaction.act_comp_of_isEquivariant W.isAlgebraCoaction ψ.isEquivariant y _
    have h2 := hg.2 _ y (pointsMap k L f t₀)
    rw [pointsMap_pointsMap_apply, pointsMap_pointsMap_apply, h1, hy] at h2
    rw [map_mul, map_mul, Points.pointsMap_comap]
    exact h2
  have hc (a : V.A) (b : L) : Commute (x a) (pointHom t b) := Commute.all _ _
  let q : V.A ⊗[k] L →ₐ[k] B := Algebra.TensorProduct.lift x (pointHom t) hc
  have hx : q.comp x₀ = x := Algebra.TensorProduct.lift_comp_includeLeft _ _ hc
  have ht : pointsMap k L q t₀ = t :=
    Units.ext (WithConv.ext (Algebra.TensorProduct.lift_comp_includeRight _ _ hc))
  have h := congrArg (pointsMap k H q) key
  rw [map_mul, map_mul, Points.pointsMap_comap, ht, pointsMap_pointsMap_apply,
    pointsMap_pointsMap_apply, V.comp_act, hx, ht] at h
  exact h

variable [Algebra S K] [IsScalarTower k S K] [Algebra S W] [IsScalarTower S K W]

/-- A twisted point over the larger base is regular on a torsor as soon as it is so after a
faithfully flat change of the smaller one. -/
theorem exists_mapTwisted_eq_of_pointsMap_eq [IsScalarTower k S W.A] {T : Type u} [CommRing T]
    [Algebra k T] [Algebra S T] [IsScalarTower k S T] [Module.FaithfullyFlat S T]
    {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
    (hψ : Function.Injective ψ.toAlgHom) {g : twistedPoints i r W} {g' : Points k H (T ⊗[S] V.A)}
    (hg : pointsMap k H ((Algebra.TensorProduct.includeRight (R := S) (A := T)).restrictScalars k)
        (g : Points k H W.A) =
      pointsMap k H ((Algebra.TensorProduct.map (AlgHom.id S T) ψ.toBaseAlgHom).restrictScalars k)
        g') : ∃ p : twistedPoints i r V, mapTwisted ψ p = g := by
  obtain ⟨p, hp⟩ := exists_pointsMap_eq hψ _ fun a ↦ mem_range_of_tmul_eq (T := T) ψ
    (congrArg (fun q ↦ pointHom q a) hg)
  exact ⟨⟨p, mem_twistedPoints_of_map hψ (hp ▸ g.2)⟩, Subtype.ext hp⟩

/-- **Twisted points of a torsor are regular on its modifications in bounded position.** -/
theorem exists_mapTwisted_eq (hSK : Function.Injective (algebraMap S K))
    (hd : KeepsIntegralPoints i r d) (hc : FDComod.IsComatrix (k := k) d)
    {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
    {ψ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V' W}
    (h : ψ.rowsImage d ≤ ψ'.rowsImage d) (g : twistedPoints i r V) :
    ∃ g' : twistedPoints i r V', mapTwisted ψ' g' = mapTwisted ψ g := by
  have := V.isTorsor.faithfullyFlat
  have : IsScalarTower k S W.A := isScalarTower_torsor (K := K)
  have hψ' := ψ'.injective_toAlgHom hSK
  let j : V.A ⊗[S] V'.A →ₐ[k] V.A ⊗[S] W.A :=
    (Algebra.TensorProduct.map (AlgHom.id S V.A) ψ'.toBaseAlgHom).restrictScalars k
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := V.A) ψ'.toBaseAlgHom.toLinearMap hψ'
  let x : V.A →ₐ[k] V.A ⊗[S] V'.A := (Algebra.TensorProduct.includeLeft (S := S)).restrictScalars k
  obtain ⟨y, m, hy, hm⟩ := exists_act_eq_includeRight ψ (AlgHom.id S V.A)
  have hy' : y.comp ψ.toAlgHom = j.comp x := AlgHom.ext fun v ↦ (hy v).trans (by simp [j, x])
  obtain ⟨g', hg'⟩ := hd hj m (pointHom_mem_range_of_rowsImage_le hc h hy'
    (e' := (Algebra.TensorProduct.includeRight (R := S) (A := V.A)).restrictScalars k)
    (AlgHom.ext fun v ↦ by simp [j]; rfl) hm) (pointsMap k H x g) (by
      rw [← Points.pointsMap_comap, g.2.1, map_one])
  refine exists_mapTwisted_eq_of_pointsMap_eq (T := V.A) hψ' (g' := g') ?_
  have h2 := (mapTwisted ψ g).2.2 _ y m
  rw [hm, coe_mapTwisted, pointsMap_pointsMap_apply (g := y), hy'] at h2
  rw [pointsMap_pointsMap_apply] at hg'
  exact mul_left_cancel (h2.trans hg')

end MainEquivalence
