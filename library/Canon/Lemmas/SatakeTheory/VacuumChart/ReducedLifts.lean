import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Reduction
import Canon.Lemmas.SatakeTheory.VacuumChart.Submersive

/-!
# Chart lifts and reductions

Let a family of torsors of a group have a reduction to a subgroup. The lifts of a derivation of the
parameters to the reduction on the two charts extend to the family.

## Main result

* `SatakeTheory.CoarseFunctor.ExtendChartLifts.exists_along`
-/

noncomputable section

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H H' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] {C : TwoChartCurve k} {π : H →ₐc[k] H'}

/-- **Chart lifts extend along a reduction.** -/
theorem ExtendChartLifts.exists_along {N : ℕ} {c : Fin N → Fin N → H} {σ : Equiv.Perm (Fin N)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    {T : TwoChartTorsor H C B} {U : TwoChartTorsor H' C B} (r : FamilyAlong π T U)
    {D : Derivation k B B} {e₀ e₁ : Module.End k U.P} (h : ExtendChartLifts U D e₀ e₁) :
    ∃ e₀' e₁', ExtendChartLifts T D e₀' e₁' ∧
      (∀ a, r.hom.toAlgHom (e₀' a) = e₀ (r.hom.toAlgHom a)) ∧
        ∀ a, r.hom.toAlgHom (e₁' a) = e₁ (r.hom.toAlgHom a) := by
  have key {A : Type u} [CommRing A] [Algebra k A] {ψ : B ⊗[k] A →ₐ[k] B ⊗[k] C.A}
      {P : AffineTorsor k H (B ⊗[k] A)} {Q : AffineTorsor k H' (B ⊗[k] A)}
      {ι : AffineTorsor.Hom ψ P T.P} {κ : AffineTorsor.Hom ψ Q U.P}
      {s : HomAlong π (AlgHom.id k _) P Q}
      (hs : r.hom.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp s.toAlgHom)
      {i : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k B) (AlgHom.id k A)) P P}
      {i' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k B) (AlgHom.id k A)) Q Q}
      (hi : ∀ a, i.toAlgHom a = a) (hi' : ∀ a, i'.toAlgHom a = a)
      (hD : ∀ b, paramDerivation D C.A (ψ b) = ψ (paramDerivation D A b)) {e : Module.End k U.P}
      (he : IsTorsorDerivation (TwoChartTorsor.Hom.id U).homOverlap ((D : B →ₗ[k] B).rTensor C.A) e)
      (hd : ∃ d : Module.End k Q, IsTorsorDerivation i' ((D : B →ₗ[k] B).rTensor A) d ∧
        ∀ a, e (κ.toAlgHom a) = κ.toAlgHom (d a)) :
      ∃ e' : Module.End k T.P, IsTorsorDerivation (TwoChartTorsor.Hom.id T).homOverlap
        ((D : B →ₗ[k] B).rTensor C.A) e' ∧ (∃ d : Module.End k P, IsTorsorDerivation i
          ((D : B →ₗ[k] B).rTensor A) d ∧ ∀ a, e' (ι.toAlgHom a) = ι.toAlgHom (d a)) ∧
          ∀ a, r.hom.toAlgHom (e' a) = e (r.hom.toAlgHom a) := by
    obtain ⟨d, hd, hed⟩ := hd
    obtain ⟨d', hd', hdd⟩ := hd.exists_along hσ hc hμ htop s hi hi'
    obtain ⟨e', he', hed'⟩ := hd'.exists_extend (i' := (TwoChartTorsor.Hom.id T).homOverlap)
      (d := paramDerivation D A) (d' := paramDerivation D C.A) hi (fun _ ↦ rfl) ι hD
    refine ⟨e', he', ⟨d', hd', hed'⟩, fun a ↦ ?_⟩
    have hs a : r.hom.toAlgHom (ι.toAlgHom a) = κ.toAlgHom (s.toAlgHom a) := DFunLike.congr_fun hs a
    have h1 (a b : T.P) : e' (a * b) = a * e' b + b * e' a := he'.leibniz a b
    have h2 (a b : U.P) : e (a * b) = a * e b + b * e a := he.leibniz a b
    induction a using ι.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul b a =>
      simp only [h1, h2, map_mul, map_add, he'.apply_algebraMap, r.hom.map_algebraMap, hed', hs,
        hdd, AlgHom.id_apply, he.apply_algebraMap, hed]
      rfl
  obtain ⟨e₀', h0, h0', h0''⟩ := key r.comm₀ (i := (TwoChartTorsor.Hom.id T).hom₀) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun b ↦ paramDerivation_map D C.i₀ b) h.isDerivation₀ h.exists₀
  obtain ⟨e₁', h1, h1', h1''⟩ := key r.comm₁ (i := (TwoChartTorsor.Hom.id T).hom₁) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun b ↦ paramDerivation_map D C.i₁ b) h.isDerivation₁ h.exists₁
  exact ⟨e₀', e₁', ⟨h0, h1, h0', h1'⟩, h0'', h1''⟩

end SatakeTheory.CoarseFunctor
