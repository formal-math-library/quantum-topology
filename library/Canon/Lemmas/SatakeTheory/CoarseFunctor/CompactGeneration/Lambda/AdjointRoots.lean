/-
The roots of an infinitesimal automorphism of a torsor on the cohomology of the adjoint bundle.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.SectionTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact

/-!
# Roots on the cohomology of the adjoint bundle

An infinitesimal automorphism of a torsor on a curve acts on the two cohomology groups of the
adjoint bundle: on the infinitesimal automorphisms and on the first cohomology.  The roots of these
actions are found from commutators of endomorphisms of a faithful associated bundle at the generic
point.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.applyRoots_lieHom`
* `SatakeTheory.CoarseFunctor.Lambda.applyRoots_onH1`
-/

noncomputable section

open AlgebraicSet CurveField TensorProduct HopfAlgebra SatakeTheory.CoarseFunctor.Point
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- A derivation of a torsor over its base that kills the rows is zero. -/
theorem eq_zero_of_comp_rows {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤) {δ : P →ₗ[k] P}
    (hδ : IsTorsorDerivation (AffineTorsor.Hom.id P) 0 δ)
    (h : ∀ v : P.rows c, δ ∘ (v : Fin n → P) = 0) : δ = 0 := by
  refine (existsUnique_isTorsorDerivation hc htop (X := 0) (ξ := 0) (fun a b ↦ by simp)
    fun v ↦ ?_).unique ⟨hδ, fun v ↦ (h v).trans rfl⟩ ⟨.zero _, fun v ↦ rfl⟩
  ext j
  simp [Matrix.vecMul, dotProduct]

variable [Field F] [Algebra k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T : TwoChartTorsor H C k}

/-- The parameters of an infinitesimal automorphism of a torsor over the ground field. -/
theorem base_eq_zero (y : Atiyah T) : y.base = 0 :=
  LinearMap.ext_ring (by simpa using y.leibniz 1 1)

/-- The infinitesimal automorphisms act additively on sections. -/
def mapRowsHom (T : TwoChartTorsor H C k) (c : Fin n → Fin n → H) :
    Atiyah T →+ T.P.rows c →ₗ[k] T.P.rows c where
  toFun x := x.mapRows
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of products of commutators at the generic point. -/
theorem toFibre_applyRoots_mapRows {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) (l : List ℤ) {y : Atiyah T}
    {Y : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hY : ∀ v, T.toFibre ψ c (y.mapRows v) = Y (T.toFibre ψ c v)) (v : T.P.rows c) :
    T.toFibre ψ c ((applyRoots (lieHom (Atiyah T) h) l y).mapRows v) =
      applyRoots (commutatorHom X) l Y (T.toFibre ψ c v) := by
  induction l generalizing y Y with
  | nil => exact hY v
  | cons a l ih =>
    refine ih fun v ↦ ?_
    have h1 : (⁅h, y⁆ - a • y).mapRows v =
        h.mapRows (y.mapRows v) - y.mapRows (h.mapRows v) - a • y.mapRows v := by
      have h2 := congrArg (· v) (map_sub (mapRowsHom T c) ⁅h, y⁆ (a • y))
      rw [map_zsmul] at h2
      exact h2
    refine (congrArg (T.toFibre ψ c) h1).trans ?_
    rw [map_sub, map_sub, map_zsmul, hX, hY, hY, hX]
    rfl

variable [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]
  (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)

include hψ hc

/-- Infinitesimal automorphisms act by regular endomorphisms. -/
theorem mem_homLattice_of_toFibre_mapRows {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
    (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) (x : Place k F) :
    X ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) x := fun v hv ↦ by
  have h1 : (1 : F) ∈ generatedLattice (fun _ : Unit ↦ (1 : F)) x := by
    simpa using smul_mem_generatedLattice (fun _ : Unit ↦ (1 : F)) (one_mem x.ring) ()
  have h2 : LinearMap.toSpanSingleton F _ X 1 v = X v := by simp
  rw [← h2]
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · rw [T.lattice_eq₀ hx] at hv ⊢
    exact map₂_mem_generatedLattice _ (fun _ v ↦ ⟨h.isDerivation₀.mapRows v, by
      rw [toFibre₀_mapRows hX, LinearMap.toSpanSingleton_apply, one_smul]⟩) h1 hv
  · rw [T.lattice_eq₁ hψ hc hx] at hv ⊢
    exact map₂_mem_generatedLattice _ (fun _ v ↦ ⟨h.isDerivation₁.mapRows v, by
      rw [toFibre₁_mapRows hX, LinearMap.toSpanSingleton_apply, one_smul]⟩) h1 hv

variable (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
  {h : Atiyah T} {X : T.Fibre ψ c →ₗ[F] T.Fibre ψ c}
  (hX : ∀ v, T.toFibre ψ c (h.mapRows v) = X (T.toFibre ψ c v)) {l : List ℤ}

include htop

omit [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)] in
/-- An infinitesimal automorphism that is zero on sections is zero. -/
theorem atiyah_eq_zero {y : Atiyah T} (hy : ∀ v : T.P.rows c, y.mapRows v = 0) : y = 0 := by
  have h1 (v : T.P.rows c) : T.toFibre ψ c (y.mapRows v) = (0 : _ →ₗ[F] _) (T.toFibre ψ c v) := by
    rw [hy, map_zero, LinearMap.zero_apply]
  have h₀ := y.isDerivation₀
  have h₁ := y.isDerivation₁
  have h := y.isDerivation
  rw [base_eq_zero, LinearMap.rTensor_zero] at h₀ h₁ h
  refine FamilyDerivation.ext (base_eq_zero y)
    (eq_zero_of_comp_rows hc htop ⟨h₀.leibniz, h₀.isEquivariant, h₀.apply_algebraMap⟩ fun v ↦ ?_)
    (eq_zero_of_comp_rows hc htop ⟨h₁.leibniz, h₁.isEquivariant, h₁.apply_algebraMap⟩ fun v ↦ ?_)
    (eq_zero_of_comp_rows hc htop ⟨h.leibniz, h.isEquivariant, h.apply_algebraMap⟩ fun v ↦
      congrArg Subtype.val (hy v))
  · exact congrArg Subtype.val (T.toFibre₀_injective hψ hc
      ((toFibre₀_mapRows h1 v).trans (map_zero _).symm))
  · exact congrArg Subtype.val (T.toFibre₁_injective hψ hc
      ((toFibre₁_mapRows h1 v).trans (map_zero _).symm))

variable [Algebra.FiniteType k H]

include hX in
/-- **The roots on infinitesimal automorphisms** are found from commutators of regular endomorphisms
of a faithful associated bundle. -/
theorem applyRoots_lieHom
    (hl : ∀ Y : T.Fibre ψ c →ₗ[F] T.Fibre ψ c,
      (∀ x, Y ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) x) →
        applyRoots (commutatorHom X) l Y = 0)
    (y : Atiyah T) : applyRoots (lieHom (Atiyah T) h) l y = 0 := by
  let e : Module.Basis _ k (adjointComodule k H) := Module.finBasis k _
  have hy := y.isDerivation
  rw [base_eq_zero, LinearMap.rTensor_zero] at hy
  obtain ⟨w, hw⟩ := (adjointDerivation T.P (adjointCoact_basis e)).surjective
    ⟨y.map, hy.leibniz, hy.isEquivariant, hy.apply_algebraMap⟩
  have hY (v : T.P.rows c) : T.toFibre ψ c (y.mapRows v) =
      TwoChartTorsor.adjointAction e T ψ hc (T.toFibre ψ _ w) (T.toFibre ψ c v) := by
    refine Eq.trans (congrArg (T.toFibre ψ c) (Subtype.ext (funext fun j ↦ ?_)))
      ((T.genericHom ψ).mapRows_adjointAction e hc w v)
    refine Eq.trans ?_ (adjointAction_eq e hc w v j).symm
    rw [hw]
    rfl
  refine atiyah_eq_zero hψ hc htop fun v ↦ T.toFibre_injective hψ hc ?_
  rw [toFibre_applyRoots_mapRows hX l hY, hl _ (mem_homLattice_of_toFibre_mapRows hψ hc hY),
    LinearMap.zero_apply, map_zero]

variable {r : ℕ} (e : Module.Basis (Fin r) k (adjointComodule k H))

include hX in
/-- **The roots on the first cohomology of the adjoint bundle** are found from commutators of
endomorphisms that kill the invariant forms. -/
theorem applyRoots_onH1 {α : Type*} {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k}
    (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    (S : StabiliserForms (T.lattice ψ c) p)
    (hS : ∀ l (v : Fin (p l) → T.Fibre ψ c), S.form l v = (T.generic ψ).rowForm (hβ l) v)
    (hl : ∀ Y ∈ S.stabiliser, ∀ U : Set (Place k F), ∃ Z ∈ S.stabiliser,
      (∀ x ∈ U, Z ∈ homLattice (T.lattice ψ c) (T.lattice ψ c) x) ∧
        ∀ x ∉ U, applyRoots (commutatorHom X) l Y - Z ∈
          homLattice (T.lattice ψ c) (T.lattice ψ c) x)
    (v : T.P.rows (adjointCoeff e) ⧸ LinearMap.range (T.cech (adjointCoeff e) 0)) :
    applyRoots (h.onH1 (adjointCoeff e) 0).toAddMonoidHom l v = 0 := by
  have hc' := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_adjointEquiv e hc htop hβ hL T hψ S hS
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  refine (map_applyRoots (f := (Submodule.mkQ _).toAddMonoidHom)
    (T := (h.mapRows (c := adjointCoeff e)).toAddMonoidHom) (fun _ ↦ rfl) l w).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  set u := applyRoots (h.mapRows (c := adjointCoeff e)).toAddMonoidHom l w
  obtain ⟨Z, hZ, hZ₀, hZ₁⟩ := hl _ (Φ (T.toFibre ψ _ w)).2 {x | ψ (C.coord k) ∈ x.ring}
  obtain ⟨z, hz⟩ := Φ.surjective ⟨Z, hZ⟩
  have hu : applyRoots (commutatorHom X) l (Φ (T.toFibre ψ _ w)).1 = (Φ (T.toFibre ψ _ u)).1 := by
    let f : T.P.rows (adjointCoeff e) →+ T.Fibre ψ c →ₗ[F] T.Fibre ψ c :=
      .mk' (fun w ↦ TwoChartTorsor.adjointAction e T ψ hc (T.toFibre ψ _ w)) fun w w' ↦ by
        rw [map_add, map_add]
    rw [hΦ, hΦ]
    exact (map_applyRoots (T := (h.mapRows (c := adjointCoeff e)).toAddMonoidHom) (f := f)
      (T' := commutatorHom X) (fun w ↦ adjointAction_toFibre_mapRows e hc hX w) l w).symm
  have hz₀ (x : Place k F) (hx : ψ (C.coord k) ∈ x.ring) : z ∈ T.lattice ψ (adjointCoeff e) x :=
    (hΦL x z).1 (hz ▸ hZ₀ x hx)
  have hz₁ (x : Place k F) (hx : (ψ (C.coord k))⁻¹ ∈ x.ring) :
      T.toFibre ψ _ u - z ∈ T.lattice ψ (adjointCoeff e) x := by
    by_cases hx' : ψ (C.coord k) ∈ x.ring
    · exact sub_mem ((T.mem_range_toFibre_iff hψ hc' _).1 ⟨u, rfl⟩ x hx' hx) (hz₀ x hx')
    · refine (hΦL x _).1 ?_
      rw [map_sub, hz, Submodule.coe_sub, ← hu]
      exact hZ₁ x hx'
  obtain ⟨z₀, rfl⟩ := (T.mem_range_toFibre₀_iff hψ hc' _).2 hz₀
  obtain ⟨z₁, hz₁⟩ := (T.mem_range_toFibre₁_iff hψ hc' _).2 hz₁
  refine ⟨(z₀, -z₁), T.toFibre_injective hψ hc' ?_⟩
  rw [T.toFibre_cech, zpow_zero, one_smul, map_neg, hz₁]
  abel

end SatakeTheory.CoarseFunctor.Lambda
