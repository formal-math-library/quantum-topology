/-
The trace of an infinitesimal automorphism of a torsor on the cohomology of the adjoint bundle.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.TraceEstimate

/-!
# Traces on the adjoint bundle

The trace of an infinitesimal automorphism of a torsor on the cohomology of the adjoint bundle is
that of its commutators on the bundle of the endomorphisms that kill the invariant forms.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_eulerTrace_adjointCoeff_eq`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

/-- **Commutators with an endomorphism that kills the forms** act on a bundle isomorphic to that of
these endomorphisms, with the same trace. -/
theorem StabiliserForms.exists_eulerTrace_lie_eq {k K V V' : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [AddCommGroup V']
    [Module k V'] [Module K V'] [IsScalarTower k K V'] {L : Place k K → Submodule k V}
    {L' : Place k K → Submodule k V'} {α : Type*} {a : α → ℕ} (S : StabiliserForms L a)
    {X : endomorphisms L} (hX : X.1 ∈ S.stabiliser) (Φ : V' ≃ₗ[K] S.stabiliser)
    (hΦ : ∀ x v, (Φ v).1 ∈ homLattice L L x ↔ v ∈ L' x) :
    ∃ (Y : endomorphisms L') (X' : endomorphisms (restrict (homLattice L L) S.stabiliser)),
      (∀ v, (Φ (Y.1 v)).1 = ⁅X.1, (Φ v).1⁆) ∧ (∀ Z, (X'.1 Z).1 = ⁅X.1, Z.1⁆) ∧
        eulerTrace L' Y = eulerTrace _ X' := by
  let X' : End K S.stabiliser :=
    (LinearMap.mulLeft K X.1 - LinearMap.mulRight K X.1).restrict fun _ ↦ S.lie_mem_stabiliser hX
  have hX' : X' ∈ endomorphisms (restrict (homLattice L L) S.stabiliser) := fun x Y hY ↦
    show X.1 * Y.1 - Y.1 * X.1 ∈ homLattice L L x from
      sub_mem (fun v hv ↦ X.2 x _ (hY v hv)) fun v hv ↦ hY _ (X.2 x v hv)
  let Y : End K V' := Φ.symm.conj X'
  have hY (v) : Φ (Y v) = X' (Φ v) := by simp [Y, LinearEquiv.conj_apply]
  exact ⟨⟨Y, fun x v hv ↦ (hΦ x _).1 (hY v ▸ hX' x _ ((hΦ x v).2 hv))⟩, ⟨X', hX'⟩,
    fun v ↦ congrArg Subtype.val (hY v), fun _ ↦ rfl, eulerTrace_congr Φ hΦ hY⟩

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H} {r : ℕ} {C : TwoChartCurve k}
  {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} [IsAlgClosed k]
  [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]

/-- **The trace on the adjoint bundle** is the trace of commutators. -/
theorem exists_eulerTrace_adjointCoeff_eq (e : Basis (Fin r) k (adjointComodule k H))
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤) {α : Type*}
    {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    {S : StabiliserForms (T.lattice ψ c) p}
    (hS : ∀ l (v : Fin (p l) → T.Fibre ψ c), S.form l v = (T.generic ψ).rowForm (hβ l) v)
    {X : endomorphisms (T.lattice ψ c)} (hXS : X.1 ∈ S.stabiliser) {h : Atiyah T}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X.1 (T.toFibre ψ c v)) :
    ∃ X' : endomorphisms (restrict (homLattice (T.lattice ψ c) (T.lattice ψ c)) S.stabiliser),
      (∀ Y, (X'.1 Y : T.Fibre ψ c →ₗ[F] T.Fibre ψ c) = ⁅X.1, (Y : T.Fibre ψ c →ₗ[F] _)⁆) ∧
        h.eulerTrace (adjointCoeff e) 0 = eulerTrace _ X' := by
  have := hψ.isCurveField
  have h0 := exists_adjointEquiv e hc htop hβ hL T hψ S hS
  obtain ⟨Φ, hΦ, hΦL⟩ := h0
  have h1 := S.exists_eulerTrace_lie_eq hXS Φ hΦL
  obtain ⟨Y, X', hY, hX', h1⟩ := h1
  refine ⟨X', hX', Eq.trans ?_ h1⟩
  have hc' := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have hP := poleDivisor_spec (k := k) hψ.transcendental
  have h2 (w : T.P.rows (adjointCoeff e)) :
      T.toFibre ψ _ (h.mapRows w) = Y.1 (T.toFibre ψ _ w) := by
    refine Φ.injective (Subtype.ext ?_)
    rw [hY, hΦ, hΦ, adjointAction_toFibre_mapRows e hc hX]
  have h3 := eulerTrace_eq hψ hc' hP.1 hP.2.1 (m := 0)
    (X := ⟨Y.1, endomorphisms_le_endomorphisms_twist _ Y.2⟩) h2
  refine h3.trans (eulerTrace_congr (.refl F _) (fun x v ↦ ?_) fun _ ↦ rfl)
  rw [zero_smul, ← zero_smul ℤ (0 : Place k F →₀ ℤ),
    twist_smul_eq (T.isLatticeFamily_lattice hψ hc') rfl]
  rfl

end SatakeTheory.CoarseFunctor.Lambda
