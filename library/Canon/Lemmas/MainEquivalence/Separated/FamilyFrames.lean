/-
The relative position of two families of torsors that agree over a punctured disc.
-/
import Canon.Lemmas.MainEquivalence.Separated.CocharacterPosition
import Canon.Lemmas.MainEquivalence.Separated.SeriesExpansion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcAlgebra

/-!
# The relative position of two families

Let `A` be the algebra of an affine smooth curve and `L` a field that contains it.  Two torsors on
the product of the curve with a disc, under a connected reductive group, that agree on the product
with the punctured disc have frames over `L⟦X⟧` that differ by the value of a cocharacter at the
coordinate.

## Main results

* `MainEquivalence.exists_series_point`: the frames.
* `MainEquivalence.exists_position`: the relative position.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsTheory WithConv
open LaurentSeries (ofPowerSeriesAlgHom)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Points of a smooth torsor lift over complete algebras. -/
theorem exists_point_lift [Algebra.Smooth k H] {S O E : Type u} [CommRing S] [Algebra k S]
    [CommRing O] [Algebra k O] [CommRing E] [Algebra k E] {T : AffineTorsor k H S} {ψ : S →ₐ[k] O}
    {q : O →ₐ[k] E} (hq : Function.Surjective q) [IsAdicComplete (RingHom.ker q) O]
    (x₀ : T.A →ₐ[k] E) (hx₀ : ∀ s, x₀ (algebraMap S T.A s) = q (ψ s)) :
    ∃ x : T.A →ₐ[k] O, (∀ s, x (algebraMap S T.A s) = ψ s) ∧ ∀ a, q (x a) = x₀ a := by
  have := T.isTorsor.smooth
  let _ : Algebra S O := ψ.toRingHom.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let f : T.A →ₐ[S] O ⧸ RingHom.ker q :=
    { (e.symm.toAlgHom.comp x₀).toRingHom with
      commutes' := fun s => by
        change e.symm (x₀ (algebraMap S T.A s)) = _
        rw [hx₀]
        exact (e.symm_apply_eq.2 rfl) }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  have h1 : ∀ c : k, g (algebraMap k T.A c) = algebraMap k O c := fun c => by
    rw [IsScalarTower.algebraMap_apply k S T.A, g.commutes]
    exact ψ.commutes c
  refine ⟨{ g.toRingHom with commutes' := h1 }, g.commutes, fun a => ?_⟩
  exact (e.symm_apply_eq.1 (DFunLike.congr_fun hg a).symm).symm

section Frames

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {S S₁ S' O F : Type u} [CommRing S] [Algebra k S] [CommRing S₁]
  [Algebra k S₁] [CommRing S'] [Algebra k S'] [CommRing O] [Algebra k O] [CommRing F] [Algebra k F]
  {φ : S →ₐ[k] S'} {φ₁ : S₁ →ₐ[k] S'} {T : AffineTorsor k H S} {T' : AffineTorsor k H S₁}
  {U : AffineTorsor k H S'} (m : AffineTorsor.Hom φ T U) (n : AffineTorsor.Hom φ₁ T' U)
  {i : O →ₐ[k] F} {v : Fˣ}

/-- **Frames of two lattices in the same torsor** can be chosen to differ by a cocharacter if the
group has a Cartan decomposition. -/
theorem exists_frames (hcartan : ∀ g : Points k H F, ∃ (l : Λ →+ ℤ) (a b : Points k H O),
      g = pointsMap k H i a * cocharacterUnitPoint P l v * pointsMap k H i b)
    {ψ : S →ₐ[k] O} {ψ₁ : S₁ →ₐ[k] O} {ψ' : S' →ₐ[k] F} (hψ : ∀ s, ψ' (φ s) = i (ψ s))
    (hψ₁ : ∀ s, ψ' (φ₁ s) = i (ψ₁ s)) {x : T.A →ₐ[k] O} {y : T'.A →ₐ[k] O}
    (hx : ∀ s, x (algebraMap S T.A s) = ψ s) (hy : ∀ s, y (algebraMap S₁ T'.A s) = ψ₁ s) :
    ∃ (l : Λ →+ ℤ) (x₁ : T.A →ₐ[k] O) (y₁ : T'.A →ₐ[k] O) (z : U.A →ₐ[k] F),
      (∀ s, x₁ (algebraMap S T.A s) = ψ s) ∧ (∀ s, y₁ (algebraMap S₁ T'.A s) = ψ₁ s) ∧
      (∀ s, z (algebraMap S' U.A s) = ψ' s) ∧ z.comp m.toAlgHom = i.comp x₁ ∧
      z.comp n.toAlgHom = T'.isAlgebraCoaction.act (i.comp y₁)
        (cocharacterUnitPoint P l v : Points k H F) := by
  obtain ⟨z, ⟨hzx, hzψ⟩, -⟩ := m.existsUnique_algHom (i.comp x) ψ' fun s => by
    rw [AlgHom.comp_apply, hx, hψ]
  obtain ⟨g, hg, -⟩ := T'.isTorsor.existsUnique_act_eq (i.comp y) (z.comp n.toAlgHom) fun s => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hy, n.map_algebraMap, ← hψ₁]
    exact (DFunLike.congr_fun hzψ _).symm
  obtain ⟨l, a, b, hab⟩ := hcartan (Points.ofAlgHom k H g.ofConv)
  replace hab : g = ((pointsMap k H i a * cocharacterUnitPoint P l v * pointsMap k H i b :
      Points k H F) : WithConv (H →ₐ[k] F)) := congrArg Units.val hab
  have hcomp : ∀ {S₂ : Type u} [CommRing S₂] [Algebra k S₂] {W : AffineTorsor k H S₂}
      (w : W.A →ₐ[k] O) (c : Points k H O),
      i.comp (W.isAlgebraCoaction.act w (c : WithConv (H →ₐ[k] O))) =
        W.isAlgebraCoaction.act (i.comp w) (pointsMap k H i c : Points k H F) :=
    fun {_ _ _ W} w c => W.isAlgebraCoaction.comp_act i w _
  refine ⟨l, T.isAlgebraCoaction.act x (b⁻¹ : Points k H O), T'.isAlgebraCoaction.act y a,
    U.isAlgebraCoaction.act z ((pointsMap k H i b)⁻¹ : Points k H F), fun s => ?_, fun s => ?_,
    fun s => ?_, ?_, ?_⟩
  · rw [T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver, hx]
  · rw [T'.isAlgebraCoaction.act_algebraMap T'.isTorsor.isInvariantOver, hy]
  · rw [U.isAlgebraCoaction.act_algebraMap U.isTorsor.isInvariantOver]
    exact DFunLike.congr_fun hzψ s
  · rw [T.isAlgebraCoaction.act_comp_of_isEquivariant U.isAlgebraCoaction m.isEquivariant, hzx,
      hcomp, map_inv]
  · rw [T'.isAlgebraCoaction.act_comp_of_isEquivariant U.isAlgebraCoaction n.isEquivariant, ← hg,
      hab, T'.isAlgebraCoaction.act_act, hcomp, T'.isAlgebraCoaction.act_act, ← Units.val_mul,
      ← Units.val_mul, mul_inv_cancel_right]

end Frames

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {A L : Type u} [CommRing A] [Algebra k A] [IsDedekindDomain A]
  [Algebra.FiniteType k A] [Field L] [Algebra k L] {β : A →ₐ[k] L} (hβ : Function.Injective β)

include hH hβ

/-- A torsor under a connected reductive group has a point over the generic point of a curve. -/
private theorem exists_generic_point {S : Type u} [CommRing S] [Algebra k S]
    (T : AffineTorsor k H S) (ψ : S →ₐ[k] A) :
    ∃ x : T.A →ₐ[k] L, ∀ s, x (algebraMap S T.A s) = β (ψ s) := by
  obtain ⟨b, hb, ⟨f⟩⟩ := SatakeTheory.CoarseFunctor.exists_section_away k hH (T.baseChange ψ)
  have hb' : ∀ y : Submonoid.powers b, IsUnit (β y) := fun ⟨_, n, hn⟩ => by
    subst hn
    rw [map_pow]
    exact (((map_ne_zero_iff β hβ).2 hb).isUnit).pow n
  let g : Localization.Away b →ₐ[k] L := IsLocalization.liftAlgHom hb'
  refine ⟨g.comp ((f.restrictScalars k).comp (T.baseChangeHom ψ).toAlgHom), fun s => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, (T.baseChangeHom ψ).map_algebraMap]
  have h1 : f.restrictScalars k (algebraMap A (T.baseChange ψ).A (ψ s)) =
      algebraMap A (Localization.Away b) (ψ s) := f.commutes _
  rw [h1]
  exact IsLocalization.lift_eq hb' _

variable {R R₁ R' : Type u} [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁] [CommRing R']
  [Algebra k R']

/-- A family of torsors over a disc has a frame over the series at the generic point. -/
theorem exists_series_point (e : R ≃ₐ[k] k⟦X⟧) (T : AffineTorsor k H (R ⊗[k] A)) :
    ∃ x : T.A →ₐ[k] L⟦X⟧, ∀ s, x (algebraMap _ T.A s) = seriesHom β (e : R →ₐ[k] k⟦X⟧) s := by
  have := hH.1
  obtain ⟨x₀, hx₀⟩ := exists_generic_point hH hβ T ((Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map ((centre k).comp (e : R →ₐ[k] k⟦X⟧)) (AlgHom.id k A)))
  have : IsAdicComplete (RingHom.ker (centre (k := k) L)) L⟦X⟧ := by
    rw [ker_centre]
    exact SatakeTheory.isAdicComplete_span_X L
  obtain ⟨x, hx, -⟩ := exists_point_lift (ψ := seriesHom β (e : R →ₐ[k] k⟦X⟧))
    (surjective_centre k L) x₀ fun s => by
      have h : specialHom β (AlgHom.id k k) = β.comp (Algebra.TensorProduct.lid k A).toAlgHom :=
        Algebra.TensorProduct.ext' fun c a => by rw [specialHom_tmul]; simp
      rw [hx₀, ← specialHom_map β e (AlgHom.id k k) ((centre k).comp (e : R →ₐ[k] k⟦X⟧)), h]
      rfl
  exact ⟨x, hx⟩

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {e : R ≃ₐ[k] k⟦X⟧} {e₁ : R₁ ≃ₐ[k] k⟦X⟧} {e' : R' →ₐ[k] k⸨X⸩}
  {μ : R →ₐ[k] R'} {ν : R₁ →ₐ[k] R'} (hμ : ∀ r, e' (μ r) = algebraMap k⟦X⟧ k⸨X⸩ (e r))
  (hν : ∀ r, e' (ν r) = algebraMap k⟦X⟧ k⸨X⸩ (e₁ r)) {T : AffineTorsor k H (R ⊗[k] A)}
  {T' : AffineTorsor k H (R₁ ⊗[k] A)} {U : AffineTorsor k H (R' ⊗[k] A)}
  (m : AffineTorsor.Hom (Algebra.TensorProduct.map μ (AlgHom.id k A)) T U)
  (n : AffineTorsor.Hom (Algebra.TensorProduct.map ν (AlgHom.id k A)) T' U)

include hμ hν in
/-- **The relative position** of two families over a disc that agree over the punctured disc, at the
generic point of the curve. -/
theorem exists_position :
    ∃ (l : Λ →+ ℤ) (x : T.A →ₐ[k] L⟦X⟧) (y : T'.A →ₐ[k] L⟦X⟧) (z : U.A →ₐ[k] L⸨X⸩),
      (∀ s, x (algebraMap _ T.A s) = seriesHom β (e : R →ₐ[k] k⟦X⟧) s) ∧
      (∀ s, y (algebraMap _ T'.A s) = seriesHom β (e₁ : R₁ →ₐ[k] k⟦X⟧) s) ∧
      (∀ s, z (algebraMap _ U.A s) = loopHom β e' s) ∧
      z.comp m.toAlgHom = (ofPowerSeriesAlgHom k L).comp x ∧
      z.comp n.toAlgHom = T'.isAlgebraCoaction.act ((ofPowerSeriesAlgHom k L).comp y)
        (cocharacterUnitPoint P l (variableUnit L) : Points k H L⸨X⸩) := by
  obtain ⟨x, hx⟩ := exists_series_point hH hβ e T
  obtain ⟨y, hy⟩ := exists_series_point hH hβ e₁ T'
  exact exists_frames P m n (fun g => by
    obtain ⟨l, -, a, b, h⟩ := exists_cartan_extension P L hH g
    exact ⟨l, a, b, h⟩) (loopHom_map β hμ) (loopHom_map β hν) hx hy

end MainEquivalence

end
