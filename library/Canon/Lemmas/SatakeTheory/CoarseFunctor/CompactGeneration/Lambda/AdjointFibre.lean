/-
The adjoint bundle of a torsor on a curve as a bundle of endomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormBundle

/-!
# The adjoint bundle as a bundle of endomorphisms

For a faithful comatrix the adjoint bundle of a torsor on a curve is the bundle of those
endomorphisms of the associated bundle that kill the invariant forms.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_adjointEquiv`
* `SatakeTheory.CoarseFunctor.Lambda.adjointAction_toFibre_mapRows`: infinitesimal automorphisms act
  by commutators.
-/

noncomputable section

open AlgebraicSet CurveField TensorProduct HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H} {r : ℕ}
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  (e : Module.Basis (Fin r) k (adjointComodule k H)) (hc : FDComod.IsComatrix (k := k) c)

/-- **Infinitesimal automorphisms act on the adjoint bundle by commutators.** -/
theorem adjointAction_toFibre_mapRows {T : TwoChartTorsor H C k} {h : Atiyah T}
    {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v))
    (w : T.P.rows (adjointCoeff e)) :
    TwoChartTorsor.adjointAction e T ψ hc (T.toFibre ψ _ (h.mapRows w)) =
      ⁅X, TwoChartTorsor.adjointAction e T ψ hc (T.toFibre ψ _ w)⁆ := by
  have hA (w : T.P.rows (adjointCoeff e)) (v : T.P.rows c) :
      TwoChartTorsor.adjointAction e T ψ hc (T.toFibre ψ _ w) (T.toFibre ψ c v) =
        T.toFibre ψ c (T.P.adjointAction e hc w v) :=
    ((T.genericHom ψ).mapRows_adjointAction e hc w v).symm
  refine LinearMap.ext_on_range ((T.genericHom ψ).span_range_mapRows hc) fun v ↦ ?_
  refine (hA _ v).trans ?_
  have h1 : T.P.adjointAction e hc (h.mapRows w) v =
      h.mapRows (T.P.adjointAction e hc w v) - T.P.adjointAction e hc w (h.mapRows v) :=
    adjointAction_mapRows e hc (δ := h.map) ⟨h.isDerivation.leibniz, h.isDerivation.isEquivariant,
      h.isDerivation.apply_algebraMap⟩ w v
  rw [h1, map_sub, hX, ← hA, ← hA, hX]
  rfl

variable (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
  {α : Type*} {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l))
  (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
    ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
  (T : TwoChartTorsor H C k) [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ)

include htop hβ hL hψ

/-- An element of the adjoint bundle over the field of functions is regular at the places of a chart
if its action is. -/
theorem mem_lattice_of_adjointAction {B : Type u} [CommRing B] [Algebra k B] {φ : B →ₐ[k] F}
    (hφ : Function.Injective φ) {P : AffineTorsor k H B} (g : AffineTorsor.Hom φ P (T.generic ψ))
    {t : F} (ht : Transcendental k t)
    (h : ∀ v : T.Fibre ψ c, v ∈ Set.range g.mapRows ↔
      ∀ x : Place k F, t ∈ x.ring → v ∈ T.lattice ψ c x)
    (h' : ∀ w : P.rows (adjointCoeff e), ∀ x : Place k F, t ∈ x.ring →
      g.mapRows w ∈ T.lattice ψ (adjointCoeff e) x)
    {x : Place k F} (hx : t ∈ x.ring) {w : T.Fibre ψ (adjointCoeff e)}
    (hw : TwoChartTorsor.adjointAction e T ψ hc w ∈
      homLattice (T.lattice ψ c) (T.lattice ψ c) x) :
    w ∈ T.lattice ψ (adjointCoeff e) x := by
  classical
  have := hψ.isCurveField
  let L' := T.lattice ψ (adjointCoeff e)
  let A := TwoChartTorsor.adjointAction e T ψ hc
  obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice (L := L') (a := Pi.single x w)
    (T.isLatticeFamily_lattice hψ
      (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode) ht
    (mem_adeles.2 ((Set.finite_singleton x).subset fun y hy ↦ by_contra fun hyx ↦ hy (by
      rw [Pi.single_eq_of_ne hyx]
      exact zero_mem _)))
  have hAv (y : Place k F) (hy : t ∈ y.ring) :
      A v ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) y := by
    rw [← sub_add_cancel v (Pi.single (M := fun _ ↦ T.Fibre ψ (adjointCoeff e)) x w y),
      map_add]
    refine add_mem (fun u hu ↦ TwoChartTorsor.adjointAction_mem_lattice e hc (hv y hy) hu) ?_
    by_cases hyx : y = x
    · subst hyx
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hyx, map_zero]
      exact zero_mem _
  obtain ⟨v', hv'⟩ := exists_adjointAction_mapRows_eq e hc htop hβ hL hφ g (X := A v)
    (fun l ↦ sum_rowForm_update_adjointAction e hc (hβ l) v) fun u ↦
      (h _).2 fun y hy ↦ hAv y hy _ ((h _).1 ⟨u, rfl⟩ y hy)
  have h₁ : v ∈ L' x := TwoChartTorsor.injective_adjointAction e T ψ hc htop hv' ▸ h' v' x hx
  have h₂ := sub_mem h₁ (hv x hx)
  rwa [Pi.single_eq_same, sub_sub_cancel] at h₂

/-- **The adjoint bundle is the bundle of the endomorphisms that kill the invariant forms.** -/
theorem exists_adjointEquiv (S : StabiliserForms (T.lattice ψ c) p)
    (hS : ∀ l (v : Fin (p l) → T.Fibre ψ c), S.form l v = (T.generic ψ).rowForm (hβ l) v) :
    ∃ Φ : T.Fibre ψ (adjointCoeff e) ≃ₗ[F] S.stabiliser,
      (∀ w, (Φ w).1 = TwoChartTorsor.adjointAction e T ψ hc w) ∧
        ∀ x w, (Φ w).1 ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) x ↔
          w ∈ T.lattice ψ (adjointCoeff e) x := by
  have hmem (X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c) : X ∈ S.stabiliser ↔
      ∀ l (v : Fin (p l) → T.Fibre ψ c),
        ∑ s, (T.generic ψ).rowForm (hβ l) (Function.update v s (X (v s))) = 0 := by
    simp only [S.mem_stabiliser, MultilinearMap.ext_iff, derive_apply, hS]
    rfl
  refine ⟨.ofBijective ((TwoChartTorsor.adjointAction e T ψ hc).codRestrict S.stabiliser fun w ↦
      (hmem _).2 fun l ↦ sum_rowForm_update_adjointAction e hc (hβ l) w)
    ⟨fun w w' h ↦ TwoChartTorsor.injective_adjointAction e T ψ hc htop (congrArg Subtype.val h),
      fun X ↦ ?_⟩, fun _ ↦ rfl, fun x w ↦ ⟨fun h ↦ ?_, fun hw v hv ↦
        TwoChartTorsor.adjointAction_mem_lattice e hc hw hv⟩⟩
  · obtain ⟨w, hw⟩ := exists_adjointAction_eq e hc htop hβ hL ((hmem _).1 X.2)
    exact ⟨w, Subtype.ext hw⟩
  · have hc' := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
    rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
    · exact mem_lattice_of_adjointAction e hc htop hβ hL T hψ
        (φ := (ψ.comp (C.res₀ k)).restrictScalars k)
        (hψ.injective.comp (C.res₀_injective k)) (T.genericHom₀ ψ) hψ.transcendental
        (T.mem_range_toFibre₀_iff hψ hc) (fun w ↦ (T.mem_range_toFibre₀_iff hψ hc' _).1 ⟨w, rfl⟩)
        hx h
    · exact mem_lattice_of_adjointAction e hc htop hβ hL T hψ
        (φ := (ψ.comp (C.res₁ k)).restrictScalars k)
        (hψ.injective.comp (C.res₁_injective k)) (T.genericHom₁ ψ)
        (fun h ↦ hψ.transcendental (inv_inv (ψ (C.coord k)) ▸ h.inv))
        (T.mem_range_toFibre₁_iff hψ hc) (fun w ↦ (T.mem_range_toFibre₁_iff hψ hc' _).1 ⟨w, rfl⟩)
        hx h

end SatakeTheory.CoarseFunctor.Lambda
