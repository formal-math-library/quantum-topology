import Canon.Lemmas.MainEquivalence.Connected.AdjointDuality
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.Connected.FlatForms
import Canon.Lemmas.MainEquivalence.GenusOne.GeneralConnection

/-!
# Flat bundles on a curve of genus one

A connection on a torsor gives a connection on every associated bundle.  On a curve of genus one,
where the differentials have a generator without zeros, it is an operator on the lattices, and the
Euler characteristic of the bundle is zero.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_connection_rows`: the connection
  on an associated bundle.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_connection_lattice`: genus one.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.finrank_ker_scaledCech`: the Euler
  characteristic.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [Field F] [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [IsAlgClosed K]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] {E : C.CoordinateFields}
  [Algebra k F] [IsScalarTower k K F] {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C K}

/-- **A connection on a torsor** acts on the rows of every associated bundle, and so on its generic
fibre. It commutes with constant matrices. -/
theorem FamilyConnection.exists_connection_rows (A : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
    {δ : Derivation K F F} (hδ : ∀ s, δ (ψ s) = ψ (baseDerivation K E.D s))
    (hδ' : ∀ x : Place K F, ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ z ∈ x.ring, δ z ∈ x.ring) ∧
      (ψ (C.coord K) ∈ x.ring → ∀ z ∈ x.ring, (ψ (1 ⊗ₜ E.g))⁻¹ * δ z ∈ x.ring)) :
    ∃ N : T.Fibre ψ c →+ T.Fibre ψ c,
      (∀ (f : F) w, N (f • w) = δ f • w + f • N w) ∧
      (∀ (Z : Matrix (Fin n) (Fin n) k) (J : T.Fibre ψ c → T.Fibre ψ c),
        (∀ w j, (J w).1 j = ∑ i, Z i j • w.1 i) → ∀ w, N (J w) = J (N w)) ∧
      (∀ v : T.P.rows c, ∃ v' : T.P.rows c, (∀ j, v'.1 j = A.conn (v.1 j)) ∧
        N (T.toFibre ψ c v) = T.toFibre ψ c v') ∧
      ∀ x : Place K F,
        ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ w ∈ T.lattice ψ c x, N w ∈ T.lattice ψ c x) ∧
        (ψ (C.coord K) ∈ x.ring → ∀ w ∈ T.lattice ψ c x,
          (ψ (1 ⊗ₜ E.g))⁻¹ • N w ∈ T.lattice ψ c x) := by
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  have h : IsTorsorDerivation (AffineTorsor.Hom.id T.P) (baseDerivation K E.D)
      (A.conn : T.P →ₗ[k] T.P) :=
    ⟨fun a b ↦ A.conn.leibniz a b, A.isConnection.isEquivariant, A.isConnection.apply_algebraMap⟩
  obtain ⟨N, hN, hN'⟩ := IsTorsorDerivation.exists_extend (i' := AffineTorsor.Hom.id (T.generic ψ))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (T.genericHom ψ) (d := baseDerivation K E.D)
    (d' := δ.restrictScalars k) hδ h
  let N' : T.Fibre ψ c →+ T.Fibre ψ c := hN.mapRows.toAddMonoidHom
  have hN'' (f : F) (w : T.Fibre ψ c) : N' (f • w) = δ f • w + f • N' w :=
    (hN.mapRows_smul f w).trans (add_comm _ _)
  have h₀ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₀) (baseDerivation K E.D₀)
      (A.conn₀ : T.P₀ →ₗ[k] T.P₀) :=
    ⟨fun a b ↦ A.conn₀.leibniz a b, A.isConnection₀.isEquivariant, A.isConnection₀.apply_algebraMap⟩
  have h₁ : IsTorsorDerivation (AffineTorsor.Hom.id T.P₁) (baseDerivation K E.D₁)
      (A.conn₁ : T.P₁ →ₗ[k] T.P₁) :=
    ⟨fun a b ↦ A.conn₁.leibniz a b, A.isConnection₁.isEquivariant, A.isConnection₁.apply_algebraMap⟩
  have hrow₁ (w : T.P₁.rows c) : N' (T.toFibre₁ ψ c w) = T.toFibre₁ ψ c (h₁.mapRows w) :=
    Subtype.ext (funext fun j ↦ (hN' _).trans (congrArg (T.genericHom ψ).toAlgHom
      ((A.isRestriction₁ _).trans (by rw [map_one, one_mul]; rfl))))
  have hrow₀ (w : T.P₀.rows c) :
      N' (T.toFibre₀ ψ c w) = ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ c (h₀.mapRows w) := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have h' := congrArg (T.genericHom ψ).toAlgHom (A.isRestriction₀ ((w : Fin n → T.P₀) j))
    rw [map_mul, (T.genericHom ψ).map_algebraMap] at h'
    exact (hN' _).trans (h'.trans (Algebra.smul_def _ _).symm)
  refine ⟨N', hN'', fun Z J hJ w ↦ ?_, fun v ↦ ⟨h.mapRows v, fun _ ↦ rfl,
    Subtype.ext (funext fun j ↦ hN' _)⟩, fun x ↦ ⟨fun hx w hw ↦ ?_, fun hx w hw ↦ ?_⟩⟩
  · refine Subtype.ext (funext fun j ↦ (congrArg N (hJ w j)).trans (Eq.trans ?_ (hJ _ j).symm))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul N _ _
  · rw [T.lattice_eq₁ hψ hc hx] at hw ⊢
    refine derivation_mem_generatedLattice (δ := δ.restrictScalars ℤ) ((hδ' x).1 hx) hN''
      (fun i ↦ ?_) hw
    rw [hrow₁, ← one_smul F (T.toFibre₁ ψ _ _)]
    exact smul_mem_generatedLattice _ (one_mem _) _
  · rw [T.lattice_eq₀ hx] at hw ⊢
    refine derivation_mem_generatedLattice (δ := ((ψ (1 ⊗ₜ E.g))⁻¹ • δ).restrictScalars ℤ)
      (E := (DistribSMul.toAddMonoidHom _ (ψ (1 ⊗ₜ E.g))⁻¹).comp N')
      ((hδ' x).2 hx) (fun f w ↦ ?_) (fun i ↦ ?_) hw
    · change (ψ (1 ⊗ₜ E.g))⁻¹ • N' (f • w) =
        ((ψ (1 ⊗ₜ E.g))⁻¹ • δ f) • w + f • (ψ (1 ⊗ₜ E.g))⁻¹ • N' w
      rw [hN'', smul_add, smul_assoc, smul_comm f]
    · refine Set.mem_of_eq_of_mem ((congrArg ((ψ (1 ⊗ₜ E.g))⁻¹ • ·) (hrow₀ i)).trans
        (inv_smul_smul₀ hg _)) ?_
      rw [← one_smul F (T.toFibre₀ ψ _ _)]
      exact smul_mem_generatedLattice _ (one_mem _) _

/-- **A connection on a torsor** acts on the generic fibre of every associated bundle, and commutes
with constant matrices. -/
theorem FamilyConnection.exists_connection_fibre (A : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
    {δ : Derivation K F F} (hδ : ∀ s, δ (ψ s) = ψ (baseDerivation K E.D s))
    (hδ' : ∀ x : Place K F, ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ z ∈ x.ring, δ z ∈ x.ring) ∧
      (ψ (C.coord K) ∈ x.ring → ∀ z ∈ x.ring, (ψ (1 ⊗ₜ E.g))⁻¹ * δ z ∈ x.ring)) :
    ∃ N : T.Fibre ψ c →+ T.Fibre ψ c,
      (∀ (f : F) w, N (f • w) = δ f • w + f • N w) ∧
      (∀ (Z : Matrix (Fin n) (Fin n) k) (J : T.Fibre ψ c → T.Fibre ψ c),
        (∀ w j, (J w).1 j = ∑ i, Z i j • w.1 i) → ∀ w, N (J w) = J (N w)) ∧
      ∀ x : Place K F,
        ((ψ (C.coord K))⁻¹ ∈ x.ring → ∀ w ∈ T.lattice ψ c x, N w ∈ T.lattice ψ c x) ∧
        (ψ (C.coord K) ∈ x.ring → ∀ w ∈ T.lattice ψ c x,
          (ψ (1 ⊗ₜ E.g))⁻¹ • N w ∈ T.lattice ψ c x) :=
  let ⟨N, h₁, h₂, _, h₃⟩ := A.exists_connection_rows hψ hc hδ hδ'
  ⟨N, h₁, h₂, h₃⟩

/-- **A flat bundle on a curve of genus one**: a connection is an operator on the lattices. -/
theorem FamilyConnection.exists_connection_lattice [CharZero k] [IsCurveField K F]
    (A : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c) {y₀ : C.A₀}
    {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) {η : Ω[F⁄K]} (hη0 : η ≠ 0)
    (hη : ∀ (x : Place K F) f, f • η ∈ regularForms x ↔ f ∈ x.ring) :
    ∃ (δ : Derivation K F F) (N : T.Fibre ψ c →+ T.Fibre ψ c),
      (∀ f, δ f • η = KaehlerDifferential.D K F f) ∧
      (∀ (f : F) w, N (f • w) = δ f • w + f • N w) ∧
      (∀ (Z : Matrix (Fin n) (Fin n) k) (J : T.Fibre ψ c → T.Fibre ψ c),
        (∀ w j, (J w).1 j = ∑ i, Z i j • w.1 i) → ∀ w, N (J w) = J (N w)) ∧
      ∀ x, ∀ w ∈ T.lattice ψ c x, N w ∈ T.lattice ψ c x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hL := T.isLatticeFamily_lattice hψ hc
  obtain ⟨δ, hδ, hδ'⟩ := hψ.exists_derivation E
  obtain ⟨N, hN, hNJ, hNL⟩ := A.exists_connection_fibre hψ hc hδ hδ'
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  have hδ₁ : δ (ψ (C.res₁ K (1 ⊗ₜ y₁))) = 1 := by
    refine (hδ _).trans ((congrArg ψ ((E.baseDerivation_res₁ K _).trans (one_mul _))).trans ?_)
    rw [baseDerivation_tmul, hy₁]
    exact (congrArg ψ (map_one (C.res₁ K))).trans (map_one ψ)
  have hδ₀ : δ (ψ (C.res₀ K (1 ⊗ₜ y₀))) = ψ (1 ⊗ₜ E.g) := by
    refine (hδ _).trans ((congrArg ψ (E.baseDerivation_res₀ K _)).trans ?_)
    rw [baseDerivation_tmul, hy₀]
    exact congrArg ψ ((congrArg (_ * ·) (map_one (C.res₀ K))).trans (mul_one _))
  obtain ⟨r, hr⟩ := exists_smul_eq_of_ne_zero hη0
    (KaehlerDifferential.D K F (ψ (C.res₁ K (1 ⊗ₜ y₁))))
  refine ⟨r • δ, (DistribSMul.toAddMonoidHom _ r).comp N, fun f ↦ ?_, fun f w ↦ ?_,
    fun Z J hJ w ↦ ?_, fun x w hw ↦ ?_⟩
  · rw [← derivation_smul_D hδ₁ f, ← hr, smul_smul, mul_comm]
    rfl
  · change r • N (f • w) = _
    rw [hN, smul_add, smul_comm r f]
    exact congrArg (· + _) (smul_assoc r (δ f) w).symm
  · refine (congrArg (r • ·) (hNJ Z J hJ w)).trans (Subtype.ext (funext fun j ↦ ?_))
    refine (congrArg (r • ·) (hJ (N w) j)).trans (Eq.trans ?_ (hJ (r • N w) j).symm)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm r (Z i j) _
  · change r • N w ∈ _
    by_cases hx : (ψ (C.coord K))⁻¹ ∈ x.ring
    · exact hL.smul_mem ((hη x r).1 (hr ▸ D_mem_regularForms
        ((hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx))) ((hNL x).1 hx w hw)
    · have hx' := (x.ring.mem_or_inv_mem (ψ (C.coord K))).resolve_right hx
      have h := hL.smul_mem ((hη x (ψ (1 ⊗ₜ E.g) * r)).1 (by
        rw [mul_smul, hr, ← hδ₀, derivation_smul_D hδ₁]
        exact D_mem_regularForms ((hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx'))) ((hNL x).2 hx' w hw)
      rwa [smul_smul, mul_right_comm, mul_inv_cancel₀ hg', one_mul] at h

/-- The sections of an associated bundle are those in the lattices. -/
theorem nonempty_ker_scaledCech_equiv_H0 (T : TwoChartTorsor H C K)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c) :
    Nonempty (LinearMap.ker (T.scaledCech c 1) ≃ₗ[K] H0 (T.lattice ψ c)) := by
  have h (v : T.P₀.rows c × T.P₁.rows c) :
      T.scaledCech c 1 v = 0 ↔ T.toFibre₀ ψ c v.1 = T.toFibre₁ ψ c v.2 := by
    rw [scaledCech_apply, sub_eq_zero, show overlapUnit C K 1 = 1 from map_one _, Units.val_one,
      one_smul]
    exact (T.toFibre_injective hψ hc).eq_iff.symm
  let f : LinearMap.ker (T.scaledCech c 1) →ₗ[K] H0 (T.lattice ψ c) :=
    { toFun v := ⟨T.toFibre₀ ψ c v.1.1, mem_H0.2 fun x ↦ by
        rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
        · exact (T.mem_range_toFibre₀_iff hψ hc _).1 ⟨_, rfl⟩ x hx
        · exact (T.mem_range_toFibre₁_iff hψ hc _).1 ⟨_, ((h v.1).1 v.2).symm⟩ x hx⟩
      map_add' v w := Subtype.ext (map_add (T.toFibre₀ ψ c) v.1.1 w.1.1)
      map_smul' r v := Subtype.ext ((T.toFibre₀_smul ψ (algebraMap K _ r) v.1.1).trans
        ((congrArg (· • T.toFibre₀ ψ c v.1.1) ((congrArg ψ ((C.res₀ K).commutes r)).trans
          (ψ.commutes r))).trans (algebraMap_smul F r _))) }
  refine ⟨LinearEquiv.ofBijective f ⟨fun v w hvw ↦ ?_, fun v ↦ ?_⟩⟩
  · have h₀ : T.toFibre₀ ψ c v.1.1 = T.toFibre₀ ψ c w.1.1 := congrArg Subtype.val hvw
    refine Subtype.ext (Prod.ext (T.toFibre₀_injective hψ hc h₀) (T.toFibre₁_injective hψ hc ?_))
    rw [← (h v.1).1 v.2, ← (h w.1).1 w.2, h₀]
  · obtain ⟨v₀, h₀⟩ := (T.mem_range_toFibre₀_iff hψ hc _).2 fun x _ ↦ mem_H0.1 v.2 x
    obtain ⟨v₁, h₁⟩ := (T.mem_range_toFibre₁_iff hψ hc _).2 fun x _ ↦ mem_H0.1 v.2 x
    exact ⟨⟨(v₀, v₁), (h _).2 (h₀.trans h₁.symm)⟩, Subtype.ext h₀⟩

/-- **The Euler characteristic of a flat bundle on a curve of genus one** is zero. -/
theorem FamilyConnection.finrank_ker_scaledCech [CharZero k] (A : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c) {y₀ : C.A₀}
    {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hg : genus K F = 1) :
    finrank K (LinearMap.ker (T.scaledCech c 1)) =
      finrank K (T.P.rows c ⧸ LinearMap.range (T.scaledCech c 1)) := by
  have := hψ.isCurveField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hL := T.isLatticeFamily_lattice hψ hc
  obtain ⟨η, hη0, hη⟩ := exists_form_of_genus_eq_one hg
  obtain ⟨δ, N, hδ, hN, -, hNL⟩ := A.exists_connection_lattice hψ hc hy₀ hy₁ hη0 hη
  obtain ⟨P, hP₀, hP₁, ⟨e⟩⟩ := T.exists_coker_scaledCech_equiv_H1 hψ hc 1
  obtain ⟨f⟩ := T.nonempty_ker_scaledCech_equiv_H0 hψ hc
  have hP : twist (T.lattice ψ c) ((1 : ℤ) • P) = T.lattice ψ c := funext fun x ↦
    twist_smul_eq hL (by
      by_cases hx : (ψ (C.coord K))⁻¹ ∈ x.ring
      · exact hP₁ x hx
      · rw [hP₀ x ((x.ring.mem_or_inv_mem (ψ (C.coord K))).resolve_right hx), neg_eq_zero]
        exact (congrArg (ord x) (map_one ψ)).trans (ord_one x)) 1
  have hchi := hL.chi_eq_of_connection (N := LinearMap.mk₂' K F (fun v φ ↦ φ (N v) • η)
    (fun v w φ ↦ by rw [map_add, map_add, add_smul]) (fun r v φ ↦ by
      rw [← algebraMap_smul F r, hN, δ.map_algebraMap, zero_smul, zero_add, map_smul, smul_assoc,
        algebraMap_smul])
    (fun v φ φ' ↦ add_smul _ _ _) fun a v φ ↦ smul_assoc a (φ (N v)) η) (fun f v φ ↦ by
      change φ (N (f • v)) • η = φ v • KaehlerDifferential.D K F f + f • φ (N v) • η
      rw [hN, map_add, map_smul, map_smul, add_smul, ← hδ f, smul_assoc, smul_assoc, smul_comm])
    fun x v hv φ hφ ↦ (hη x _).2 (hφ _ (hNL x v hv))
  rw [hg, Nat.cast_one, sub_self, mul_zero, chi, sub_eq_zero, Nat.cast_inj] at hchi
  rw [f.finrank_eq, e.finrank_eq, hP, hchi]

end ClassicalLanglands.BunG.TwoChartTorsor
