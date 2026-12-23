/-
The horizontal reduction of the special member of a family given by a relative position.
-/
import Canon.Lemmas.MainEquivalence.Separated.CocharacterPosition
import Canon.Lemmas.MainEquivalence.Separated.LatticeFunctions
import Canon.Lemmas.MainEquivalence.Separated.PointReduction
import Canon.Lemmas.MainEquivalence.Separated.SeriesExpansion

/-!
# The special member of a family with a second extension

Let two families of torsors with connection over a disc agree over the punctured disc, with a
relative position `l` at the generic point of a chart.  Then the special member of the first one has
a horizontal reduction to the attractor of `l` there.

## Main results

* `MainEquivalence.exists_isConnectionAt_special`: the connection of the special member.
* `MainEquivalence.forall_act_eq_zero_iff`: the functions that vanish on a reduction determine it.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsTheory WithConv SatakeTheory.Parabolic PositiveGradedBialgebra
open LanglandsStatement.ProjectiveLine (baseDerivation)
open LaurentSeries (ofPowerSeriesAlgHom)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries LaurentSeries TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Special

variable [IsAlgClosed k] {A L R R₁ R' B : Type u} [CommRing A] [Algebra k A] [Field L] [Algebra k L]
  {β : A →ₐ[k] L} [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁] [CommRing R']
  [Algebra k R'] [CommRing B] [Algebra k B] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (e : R ≃ₐ[k] k⟦X⟧) {e₁ : R₁ →ₐ[k] k⟦X⟧}
  {e' : R' →ₐ[k] k⸨X⸩} (ε : B →ₐ[k] k) {μ : R →ₐ[k] R'} {ν : R₁ →ₐ[k] R'} {p : R →ₐ[k] B}
  {T : AffineTorsor k H (R ⊗[k] A)} {T' : AffineTorsor k H (R₁ ⊗[k] A)}
  {U : AffineTorsor k H (R' ⊗[k] A)} {T₀ : AffineTorsor k H (B ⊗[k] A)}
  (m : AffineTorsor.Hom (Algebra.TensorProduct.map μ (AlgHom.id k A)) T U)
  (n : AffineTorsor.Hom (Algebra.TensorProduct.map ν (AlgHom.id k A)) T' U)
  (j : AffineTorsor.Hom (Algebra.TensorProduct.map p (AlgHom.id k A)) T T₀)
  {D : Derivation k A A} {D₁ : Derivation k L L} (hD : ∀ a, D₁ (β a) = β (D a))
  {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A} {δ'' : Derivation k U.A U.A}
  {δ₀ : Derivation k T₀.A T₀.A} (hδ : T.IsConnectionOver (baseDerivation R D) δ)
  (hδ' : T'.IsConnectionOver (baseDerivation R₁ D) δ')
  (hδ'' : U.IsConnectionOver (baseDerivation R' D) δ'')
  (hδ₀ : T₀.IsConnectionOver (baseDerivation B D) δ₀)
  (hm : ∀ a, m.toAlgHom (δ a) = δ'' (m.toAlgHom a))
  (hn : ∀ a, n.toAlgHom (δ' a) = δ'' (n.toAlgHom a))
  (hj : ∀ a, j.toAlgHom (δ a) = δ₀ (j.toAlgHom a)) {l : Λ →+ ℤ} {x : T.A →ₐ[k] L⟦X⟧}
  {y : T'.A →ₐ[k] L⟦X⟧} {z : U.A →ₐ[k] L⸨X⸩}
  (hx : ∀ s, x (algebraMap _ T.A s) = seriesHom β (e : R →ₐ[k] k⟦X⟧) s)
  (hy : ∀ s, y (algebraMap _ T'.A s) = seriesHom β e₁ s)
  (hz : ∀ s, z (algebraMap _ U.A s) = loopHom β e' s)
  (hzx : z.comp m.toAlgHom = (ofPowerSeriesAlgHom k L).comp x)
  (hzy : z.comp n.toAlgHom = T'.isAlgebraCoaction.act ((ofPowerSeriesAlgHom k L).comp y)
    (cocharacterUnitPoint P l (variableUnit L) : Points k H L⸨X⸩))

include hD hδ hδ' hδ'' hδ₀ hm hn hj hx hy hz hzx hzy in
/-- **The special member is horizontal in the attractor** of the relative position of two families
over a disc that agree over the punctured disc. -/
theorem exists_isConnectionAt_special :
    ∃ (x₀ : T₀.A →ₐ[k] L) (c : Points k H (DualNumber L)),
      (∀ s, x₀ (algebraMap _ T₀.A s) = specialHom β ε s) ∧
      IsConnectionAt T₀.isAlgebraCoaction δ₀ D₁ x₀ c ∧
      ∀ a ∈ attractorIdeal (innerAction P.torus) l, pointHom c a = 0 := by
  have hx' : IsHorizontalOver x (baseDerivation R D) (powerDerivation D₁) := fun s => by
    rw [hx, hx, seriesHom_baseDerivation hD]
  have hcx : ∀ f, D₁ ((centre L : L⟦X⟧ →ₐ[k] L) f) =
      (centre L : L⟦X⟧ →ₐ[k] L) (powerDerivation D₁ f) := fun f =>
    (centre_powerDerivation D₁ f).symm
  obtain ⟨c, hc, hca⟩ := exists_isConnectionAt_attractor P l m n hδ hδ' hδ'' hm hn
    (D := powerDerivation D₁) (D' := laurentDerivation D₁) (D₀ := D₁)
    (i := ofPowerSeriesAlgHom k L) HahnSeries.ofPowerSeries_injective
    (laurentDerivation_ofPowerSeries D₁) (q := centre L) hcx (t := PowerSeries.X)
    PowerSeries.constantCoeff_X (powerDerivation_X D₁) (v := variableUnit L)
    (HahnSeries.ofPowerSeries_X (R := L)) hx'
    (fun s => by rw [hy, hy, seriesHom_baseDerivation hD])
    (fun s => by rw [hz, hz, loopHom_baseDerivation hD]) hzx hzy
  obtain ⟨x₀, ⟨hjx, hx₀⟩, -⟩ := j.existsUnique_algHom ((centre L).comp x) (specialHom β ε)
    fun s => by
      rw [AlgHom.comp_apply, hx]
      exact (specialHom_map β e ε p s).symm
  replace hx₀ := DFunLike.congr_fun hx₀
  have hx₀' : IsHorizontalOver x₀ (baseDerivation B D) D₁ := fun s => by
    rw [show x₀ (algebraMap _ T₀.A s) = _ from hx₀ s, show x₀ (algebraMap _ T₀.A _) = _ from hx₀ _,
      specialHom_baseDerivation hD]
  obtain ⟨c₀, hc₀, -⟩ := hx₀'.existsUnique hδ₀
  have h : c₀ = c := ((hx'.comp hcx).existsUnique hδ).unique
    (hjx ▸ hc₀.comp_right j.isEquivariant hj) hc
  exact ⟨x₀, c₀, hx₀, hc₀, h ▸ hca⟩

end Special

variable {H' S L Ω : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} [CommRing S]
  [Algebra k S] {T : AffineTorsor k H S} [Field L] [Algebra k L] [CommRing Ω] [Algebra k Ω]
  [IsDomain Ω] {ψ : S →ₐ[k] L} {x : T.A →ₐ[k] L} (hx : ∀ s, x (algebraMap S T.A s) = ψ s)
  (hψ : ∀ w, ∃ t, ψ t ≠ 0 ∧ ∃ s, ψ t * w = ψ s)

/-- A point of a torsor over a field trivialises the torsor over this field. -/
private def homOfPoint : AffineTorsor.Hom ψ T (productTorsor k H L) where
  toAlgHom := (reductionOfPoint (BialgHom.id k H) x hx).toAlgHom
  isEquivariant := LinearMap.ext fun a =>
    ((reductionOfPoint (BialgHom.id k H) x hx).coact_apply a).symm
  map_algebraMap := (reductionOfPoint (BialgHom.id k H) x hx).map_algebraMap

include hψ in
/-- **The functions that vanish on a reduction** vanish exactly at the translates by the
subgroup. -/
theorem forall_act_eq_zero_iff (hπ : Function.Surjective π) (f : L →ₐ[k] Ω)
    (g : WithConv (H →ₐ[k] Ω)) :
    (∀ a, (reductionOfPoint π x hx).toAlgHom a = 0 →
        T.isAlgebraCoaction.act (f.comp x) g a = 0) ↔
      ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H')) := by
  have key : ∀ (u : H →ₐ[k] Ω) (z : T.A ⊗[k] H), Algebra.TensorProduct.lift (f.comp x) u
      (fun _ _ => Commute.all _ _) z = Algebra.TensorProduct.lift f u (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map x (AlgHom.id k H) z) := fun u z => by
    induction z with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t h => simp
  have hact : ∀ a, T.isAlgebraCoaction.act (f.comp x) g a = Algebra.TensorProduct.lift f g.ofConv
      (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map x (AlgHom.id k H)
        (T.coaction.coact a)) := fun a => key g.ofConv _
  have hred : ∀ a, (reductionOfPoint π x hx).toAlgHom a =
      Algebra.TensorProduct.map (AlgHom.id k L) (π : H →ₐ[k] H')
        (Algebra.TensorProduct.map x (AlgHom.id k H) (T.coaction.coact a)) := fun a => by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rfl
  constructor
  · intro h
    have hg : ∀ b, π b = 0 → g.ofConv b = 0 := fun b hb => by
      obtain ⟨t, ht, a, ha⟩ := exists_mul_eq_of_forall (homOfPoint hx)
        (M := (nonZeroDivisors L).comap ψ) (fun w => by
          obtain ⟨t, ht, s, h⟩ := hψ w
          exact ⟨t, mem_nonZeroDivisors_of_ne_zero ht, s, h⟩) ((1 : L) ⊗ₜ[k] b)
      replace ha : Algebra.TensorProduct.map x (AlgHom.id k H) (T.coaction.coact a) =
          ψ t ⊗ₜ[k] b := by
        refine Eq.trans ha.symm ?_
        change (ψ t ⊗ₜ[k] (1 : H)) * ((1 : L) ⊗ₜ[k] b) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h0 : Algebra.TensorProduct.map (AlgHom.id k L) (π : H →ₐ[k] H') (ψ t ⊗ₜ[k] b) = 0 := by
        rw [Algebra.TensorProduct.map_tmul, BialgHom.coe_toAlgHom, hb, TensorProduct.tmul_zero]
      have h1 := h a ((hred a).trans (ha ▸ h0))
      rw [hact, ha, Algebra.TensorProduct.lift_tmul] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        ((map_ne_zero_iff f f.toRingHom.injective).2 (nonZeroDivisors.ne_zero ht))
    exact ⟨(π : H →ₐ[k] H').liftOfSurjective hπ g.ofConv hg, congrArg toConv
      ((π : H →ₐ[k] H').liftOfSurjective_comp hπ g.ofConv hg).symm⟩
  · rintro ⟨v, rfl⟩ a ha
    have h1 : ∀ z : L ⊗[k] H, Algebra.TensorProduct.lift f (v.comp (π : H →ₐ[k] H'))
        (fun _ _ => Commute.all _ _) z = Algebra.TensorProduct.lift f v
          (fun _ _ => Commute.all _ _) (Algebra.TensorProduct.map (AlgHom.id k L)
            (π : H →ₐ[k] H') z) := fun z => by
      induction z with
      | zero => simp only [map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul t h => simp
    rw [hact]
    exact (h1 _).trans ((congrArg _ ((hred a).symm.trans ha)).trans (map_zero _))

end MainEquivalence

end
