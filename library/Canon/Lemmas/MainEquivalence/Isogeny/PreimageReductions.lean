import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CompatibleDerivations
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts
import Canon.Lemmas.MainEquivalence.Chart.WeightZero
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Separated.CosetReduction

/-!
# Reductions to inverse images of subgroups

Let `φ : G₂ → G` be a homomorphism of groups that is onto on geometric points, and let a bundle with
connection for `G` over a field come from one for `G₂`.  A horizontal reduction of the first bundle
to a closed subgroup of `G` gives one of the second bundle to its inverse image in `G₂`.

## Main results

* `MainEquivalence.exists_point_preimage`: inverse images of reductions are cosets.
* `MainEquivalence.exists_reduction_preimage`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsSpectral WithConv
  TensorProduct

namespace MainEquivalence

section Torsor

variable {k H S Ω : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing S] [Algebra k S] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

/-- A torsor has a point over each point of its base with values in an algebraically closed
field. -/
theorem _root_.HopfAlgebra.AffineTorsor.exists_algHom_over (T : AffineTorsor k H S)
    (s : S →ₐ[k] Ω) : ∃ x : T.A →ₐ[k] Ω, ∀ b, x (algebraMap S T.A b) = s b := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := T.isTorsor.finitePresentation
  have := T.isTorsor.faithfullyFlat
  let _ : Algebra S Ω := s.toRingHom.toAlgebra
  have : IsScalarTower k S Ω := .of_algebraMap_eq' s.comp_algebraMap.symm
  obtain ⟨y⟩ := Algebra.nonempty_algHom_of_finiteType Ω (Ω ⊗[S] T.A)
  exact ⟨(y.restrictScalars k).comp (Algebra.TensorProduct.includeRight.restrictScalars k), fun b =>
    (congrArg y (Algebra.TensorProduct.includeRight.commutes b)).trans
      ((y.restrictScalars S).commutes b)⟩

variable {H₂ H' K : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [CommRing H'] [HopfAlgebra k H'] [CommRing K] [HopfAlgebra k K] {φ : H →ₐc[k] H₂}
  {π : H →ₐc[k] H'} {ρ : H₂ →ₐc[k] K} {T : AffineTorsor k H S} {T₂ : AffineTorsor k H₂ S}
  {T' : AffineTorsor k H' S}

/-- **The inverse image of a reduction** in the torsor of a larger group is, over a point of the
base, a coset of the inverse image of the subgroup. -/
theorem exists_point_preimage
    (hφ : ∀ g : H →ₐ[k] Ω, ∃ g₂ : H₂ →ₐ[k] Ω, g₂.comp (φ : H →ₐ[k] H₂) = g)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (hker : RingHom.ker (ρ : H₂ →ₐ[k] K) = (RingHom.ker (π : H →ₐ[k] H')).map (φ : H →ₐ[k] H₂))
    (u : HomAlong φ (AlgHom.id k S) T T₂) (f : HomAlong π (AlgHom.id k S) T T') (s : S →ₐ[k] Ω) :
    ∃ x : T₂.A →ₐ[k] Ω, (∀ b, x (algebraMap S T₂.A b) = s b) ∧ ∀ g : WithConv (H₂ →ₐ[k] Ω),
      (∀ b ∈ (RingHom.ker f.toAlgHom).map u.toAlgHom, T₂.isAlgebraCoaction.act x g b = 0) ↔
        ∃ v : K →ₐ[k] Ω, g = toConv (v.comp (ρ : H₂ →ₐ[k] K)) := by
  have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ
  obtain ⟨y₂, hy₂⟩ := T₂.exists_algHom_over s
  obtain ⟨y, hy⟩ := T'.exists_algHom_over s
  have hact {L : Type u} [CommRing L] [HopfAlgebra k L] {ψ : H →ₐc[k] L} {V : AffineTorsor k L S}
      (u : HomAlong ψ (AlgHom.id k S) T V) (x : V.A →ₐ[k] Ω) (g : L →ₐ[k] Ω) :
      (V.isAlgebraCoaction.act x (toConv g)).comp u.toAlgHom =
        T.isAlgebraCoaction.act (x.comp u.toAlgHom) (toConv (g.comp (ψ : H →ₐ[k] L))) :=
    u.act_comp x (Points.ofAlgHom k L g)
  obtain ⟨g, hg, -⟩ := T.isTorsor.existsUnique_act_eq (y₂.comp u.toAlgHom) (y.comp f.toAlgHom)
    fun b => by rw [AlgHom.comp_apply, AlgHom.comp_apply, u.map_algebraMap, f.map_algebraMap, hy,
      hy₂]
  obtain ⟨g₂, hg₂⟩ := hφ g.ofConv
  let x := T₂.isAlgebraCoaction.act y₂ (toConv g₂)
  have hx : x.comp u.toAlgHom = y.comp f.toAlgHom := by
    rw [hact, hg₂]
    exact hg
  refine ⟨x, fun b => (T₂.isAlgebraCoaction.act_algebraMap T₂.isTorsor.isInvariantOver _ _ b).trans
    (hy₂ b), fun g => ?_⟩
  have h₁ : (∀ b ∈ (RingHom.ker f.toAlgHom).map u.toAlgHom,
      T₂.isAlgebraCoaction.act x g b = 0) ↔ ∀ b, f.toAlgHom b = 0 →
        T.isAlgebraCoaction.act (y.comp f.toAlgHom)
          (toConv (g.ofConv.comp (φ : H →ₐ[k] H₂))) b = 0 := by
    rw [← hx, ← hact]
    exact Ideal.map_le_iff_le_comap (K := RingHom.ker (T₂.isAlgebraCoaction.act x g))
  have h₂ : (∃ v : K →ₐ[k] Ω, g = toConv (v.comp (ρ : H₂ →ₐ[k] K))) ↔
      ∀ c, π c = 0 → g.ofConv (φ c) = 0 := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨v, rfl⟩ c hc
      have : (φ : H →ₐ[k] H₂) c ∈ RingHom.ker (ρ : H₂ →ₐ[k] K) :=
        hker ▸ Ideal.mem_map_of_mem _ hc
      exact (congrArg v this).trans (map_zero v)
    · have : RingHom.ker (ρ : H₂ →ₐ[k] K) ≤ RingHom.ker g.ofConv :=
        hker ▸ Ideal.map_le_iff_le_comap.2 h
      exact ⟨AlgHom.liftOfSurjective (ρ : H₂ →ₐ[k] K) hρ g.ofConv this,
        congrArg toConv (AlgHom.liftOfSurjective_comp _ _ _ _).symm⟩
  rw [h₁, h₂]
  refine ⟨fun h c hc => ?_, fun h b hb => ?_⟩
  · let z := AlgHom.liftOfSurjective f.toAlgHom (f.surjective_toAlgHom hπ) _ h
    have hz : z.comp f.toAlgHom = _ := AlgHom.liftOfSurjective_comp _ _ _ _
    obtain ⟨p, hp, -⟩ := T'.isTorsor.existsUnique_act_eq y z fun b => by
      have h₁ := DFunLike.congr_fun hz (algebraMap S T.A b)
      rw [T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver, AlgHom.comp_apply,
        AlgHom.comp_apply, f.map_algebraMap] at h₁
      exact h₁.symm
    have h₂ := (hact f y p.ofConv).symm.trans ((congrArg (fun q => q.comp f.toAlgHom) hp).trans hz)
    have h₃ := (T.isTorsor.existsUnique_act_eq (y.comp f.toAlgHom) _ fun b =>
      (T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver _ _ b).symm).unique h₂ rfl
    exact (DFunLike.congr_fun (congrArg WithConv.ofConv h₃) c).symm.trans
      ((congrArg p.ofConv hc).trans (map_zero _))
  · let v := AlgHom.liftOfSurjective (π : H →ₐ[k] H') hπ (g.ofConv.comp (φ : H →ₐ[k] H₂)) h
    have hv : v.comp (π : H →ₐ[k] H') = g.ofConv.comp (φ : H →ₐ[k] H₂) :=
      AlgHom.liftOfSurjective_comp _ _ _ _
    rw [← hv, ← hact, AlgHom.comp_apply, hb, map_zero]

end Torsor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H →ₐc[k] H₂} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Horizontal reductions have inverse images** along homomorphisms that are onto on geometric
points. -/
theorem exists_reduction_preimage
    (hφ : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (g : H →ₐ[k] Ω),
      ∃ g₂ : H₂ →ₐ[k] Ω, g₂.comp (φ : H →ₐ[k] H₂) = g)
    {a : Reduction φ X} (ha : IsField a.bundle.toBunPoint.algebra) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (algSpec (.of k)).obj (op a.bundle.toBunPoint.algebra))} {c' : Q.ConnectionAlongFst}
    {w : TorsorMapAlong π Q a.bundle.toBunPoint.torsor} (hw : w.IsCompatible c' a.bundle.connection)
    {K : Type u} [CommRing K] [HopfAlgebra k K] {ρ : H₂ →ₐc[k] K} (hρ : Function.Surjective ρ)
    (hker : RingHom.ker (ρ : H₂ →ₐ[k] K) = (RingHom.ker (π : H →ₐ[k] H')).map (φ : H →ₐ[k] H₂)) :
    ∃ (Q₂ : SchemeTorsor ((Spec (.of K)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (.of k)).obj (op a.small.toBunPoint.algebra))) (c₂ : Q₂.ConnectionAlongFst)
      (w₂ : TorsorMapAlong ρ Q₂ a.small.toBunPoint.torsor),
      w₂.IsCompatible c₂ a.small.connection := by
  let _ := ha.toField
  obtain ⟨C, h₀, -, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  have := h₀.1
  have := C.toTwoChartCurve.finiteType₀
  obtain ⟨t, ht⟩ := h₀.2
  let _ : Algebra (Polynomial k) C.toTwoChartCurve.A₀ := t.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ :=
    .of_algebraMap_eq' t.comp_algebraMap.symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := ht
  obtain ⟨D, hD, -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A₀)
  obtain ⟨r, δ, hδ, hd⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D a.bundle
  obtain ⟨r₂, δ₂, hδ₂, hd₂⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D a.small
  obtain ⟨r', δ', hδ', hd'⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D
    ⟨⟨a.bundle.toBunPoint.algebra, Q⟩, c'⟩
  have := C.toTwoChartCurve.isDomain₀ (K := a.bundle.toBunPoint.algebra)
  let S := a.bundle.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A₀
  have hD₀ : D ≠ 0 := by
    rintro rfl
    exact zero_ne_one hD
  obtain ⟨f₂, -, hf₂⟩ := exists_homAlong_of_isCompatible hδ hδ₂ hd hd₂ a.isCompatible
  obtain ⟨f, -, hf⟩ := exists_homAlong_of_isCompatible hδ hδ' hd hd' hw
  let Ω := AlgebraicClosure (FractionRing S)
  have hS : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) Ω]
    exact (algebraMap (FractionRing S) Ω).injective.comp (IsFractionRing.injective S _)
  obtain ⟨x, hx, h⟩ := exists_point_preimage hφ hπ hρ hker f₂ f (IsScalarTower.toAlgHom k S Ω)
  refine exists_reduction_of_coset (A := a.small) ha hD₀ hδ₂ hd₂ hρ (fun b hb => ?_)
    (fun b c h => hS ((hx b).symm.trans (h.trans (hx c)))) h
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨b, hb, rfl⟩ := hb
    refine hf₂ b ▸ Ideal.mem_map_of_mem _ ?_
    exact (hf b).trans ((congrArg δ' hb).trans (map_zero δ'))
  | zero => simp
  | add b c _ _ hb hc =>
    rw [map_add]
    exact add_mem hb hc
  | smul r b hb h =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hb)

end MainEquivalence

end
