import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.Links3.Proofs.Hopf.AdicSeries
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalModuleMonoidal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence
import Canon.Published3.Hadic.QuasitriangularIso

/-!
# Isomorphisms of the quantum group with an algebra of formal series

The proofs take an isomorphism of quasitriangular Hopf algebras from the quantum group over formal
power series to `A[[ℏ]]` as one of algebras over `k`, with the coproduct, the counit and the
R-matrix of `A[[ℏ]]` given by series over the tensor powers of `A`.  Such an isomorphism is linear
over the formal power series, and it is one for the official notion.

## Main results

* `tensorSquare_map`: a map to an algebra of series, on the completed tensor squares.
* `isQuasitriangularIso_iff`: the isomorphisms of quasitriangular Hopf algebras agree.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries Canon Canon.FormalQuantumGroup Canon.FormalQuantumGroup.TopologicallyFreeModule
open Hadic (FormalSeries completedTensor completedTensorMap)
open Hadic.FormalSeries (toPowerSeries tensorSquare const)

open scoped TensorProduct

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {A : Type*} [Ring A] [Algebra k A]

/-- A map of the quantum group to an algebra of series is the extension of its values on the
symbols. -/
theorem map_mk (φ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] FormalSeries A)
    {s : Free I k →ₐ[k] PowerSeries A}
    (h : ∀ x, toPowerSeries (φ (mk a d (PowerSeries.C x))) = s x) (u : PowerSeries (Free I k)) :
    toPowerSeries (φ (mk a d u)) = HAdic.extend s u := by
  refine congrArg toPowerSeries (DFunLike.congr_fun (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    (φ.toRingHom.comp (mk a d).toRingHom)
    ((toPowerSeries (S := A)).symm.toRingHom.comp (HAdic.extend s).toRingHom) ?_ ?_
    fun x => toPowerSeries.injective ((h x).trans (HAdic.extend_apply_C s x).symm)) u)
  · simp [mk_X]
  · refine toPowerSeries.injective ((HAdic.extend_X s).trans ?_)
    rw [Hadic.FormalSeries.toPowerSeries_smul, map_one, mul_one, map_X]

/-- A map of a completed tensor power to an algebra of series is the extension of a map of the
symbols when it is so on the legs. -/
theorem map_tensorMk {n : ℕ} {φ : TensorPower a d n →ₐ[k⟦X⟧] FormalSeries A}
    {s : (⨂[k] _ : Fin n, Free I k) →ₐ[k] PowerSeries A}
    (h : ∀ i u, toPowerSeries (φ (tensorLeg a d i (mk a d u))) = HAdic.extend s (legSeries i u))
    (v : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    toPowerSeries (φ (tensorMk a d v)) = HAdic.extend s v := by
  refine congrArg toPowerSeries (DFunLike.congr_fun (seriesHom_ext (k := k)
    (f := φ.toRingHom.comp (tensorMk a d).toRingHom)
    (g := (toPowerSeries (S := A)).symm.toRingHom.comp (HAdic.extend s).toRingHom)
    ?_ ?_ (fun c => toPowerSeries.injective ?_) fun i u => toPowerSeries.injective (h i u)) v)
  · simp [tensorMk_X]
  · refine toPowerSeries.injective ((HAdic.extend_X s).trans ?_)
    rw [Hadic.FormalSeries.toPowerSeries_smul, map_one, mul_one, map_X]
  · refine Eq.trans ?_ (HAdic.extend_apply_C s _).symm
    refine (congrArg (fun z => toPowerSeries (φ z)) (tensorMk_C_algebraMap c)).trans ?_
    rw [AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply, map_C]
    exact ((AlgHom.commutes s c).trans algebraMap_apply).symm

/-- A map of the quantum group to an algebra of series, on the completed tensor squares. -/
theorem tensorSquare_map {φ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] FormalSeries A}
    {s : Free I k →ₐ[k] PowerSeries A} (h : ∀ u, toPowerSeries (φ (mk a d u)) = HAdic.extend s u)
    (v : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    toPowerSeries (tensorSquare k A (completedTensorMap k φ φ
      ((square a d).symm (tensorMk a d v)))) = HAdic.extend (powerMap s 2) v := by
  refine map_tensorMk (φ := ((tensorSquare k A).comp (completedTensorMap k φ φ)).comp
    (square a d).symm.toAlgHom) (fun i u => ?_) v
  change toPowerSeries (tensorSquare k A (completedTensorMap k φ φ
    ((square a d).symm (tensorLeg a d i (mk a d u))))) = _
  rw [HAdic.extend_powerMap_legSeries, square_symm_tensorLeg, ← h]
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Hadic.completedTensorMap_tmul, tensorSquare, Hadic.FormalSeries.tensorLift_tmul, map_one,
      mul_one, one_mul]
    rfl

variable {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)} {ε : A →ₐ[k] PowerSeries k}
  {R : PowerSeries (⨂[k] _ : Fin 2, A)}
  {Δ' : FormalSeries A →ₐ[k⟦X⟧] completedTensor k (FormalSeries A) (FormalSeries A)}
  {ε' : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧} {R' : completedTensor k (FormalSeries A) (FormalSeries A)}

omit [Algebra ℚ k] in
/-- A coproduct of an algebra of series is the extension of its values on constant series. -/
theorem tensorSquare_comul (hΔ : ∀ x, toPowerSeries (tensorSquare k A (Δ' (const x))) = Δ x)
    (u : FormalSeries A) :
    toPowerSeries (tensorSquare k A (Δ' u)) = HAdic.extend Δ (toPowerSeries u) :=
  congrArg toPowerSeries (DFunLike.congr_fun (Hadic.FormalSeries.algHom_ext
    (φ := (tensorSquare k A).comp Δ') (ψ := AdicSeries.extend Δ) fun x =>
      (toPowerSeries.injective (hΔ x)).trans (AdicSeries.extend_const Δ x).symm) u)

omit [Algebra ℚ k] in
/-- A counit of an algebra of series is the extension of its values on constant series. -/
theorem counit_eq_extend (hε : ∀ x, ε' (const x) = ε x) (u : FormalSeries A) :
    ε' u = HAdic.extend ε (toPowerSeries u) := by
  let ψ : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧ :=
    { toPowerSeries.toRingHom.comp (AdicSeries.extend ε).toRingHom with
      commutes' := fun r => by
        refine (congrArg toPowerSeries ((AdicSeries.extend ε).commutes r)).trans ?_
        rw [Hadic.FormalSeries.algebraMap_apply, Algebra.algebraMap_self, PowerSeries.map_id]
        rfl }
  exact DFunLike.congr_fun (Hadic.FormalSeries.algHom_ext (φ := ε') (ψ := ψ) fun x =>
    (hε x).trans (congrArg toPowerSeries (AdicSeries.extend_const ε x)).symm) u

/-- **Isomorphisms of quasitriangular Hopf algebras.**  Let the coproduct, the counit and the
R-matrix of `A[[ℏ]]` be given by series over the tensor powers of `A`.  An isomorphism of algebras
over `k` from the quantum group is one of quasitriangular Hopf algebras exactly when it is linear
over the formal power series and one for the official notion, for the class of a standard
R-matrix. -/
theorem isQuasitriangularIso_iff [Fintype I] [DecidableEq I] (h : IsCompatible a d)
    {R₀ : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hR₀ : IsStandardRMatrix a d R₀)
    (hΔ : ∀ x, toPowerSeries (tensorSquare k A (Δ' (const x))) = Δ x)
    (hε : ∀ x, ε' (const x) = ε x) (hR : toPowerSeries (tensorSquare k A R') = R)
    (e : Canon.FormalQuantumGroup a d ≃ₐ[k] PowerSeries A) :
    Canon.FormalQuantumGroup.IsQuasitriangularIso e Δ ε R ↔
      ∃ φ : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] FormalSeries A,
        (∀ x, toPowerSeries (φ x) = e x) ∧
          IsQuasitriangularIso k (comulHom h) (counitHom h) ((square a d).symm (tensorMk a d R₀))
            Δ' ε' R' φ := by
  have hinj : ∀ {x y}, toPowerSeries (tensorSquare k A x) = toPowerSeries (tensorSquare k A y) →
      x = y := fun hxy =>
    (Hadic.FormalSeries.tensorSquare_bijective k A).1 (toPowerSeries.injective hxy)
  constructor
  · intro hq
    let φ : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] FormalSeries A :=
      AlgEquiv.ofRingEquiv (f := e.toRingEquiv.trans toPowerSeries.symm) fun r =>
        congrArg toPowerSeries.symm ((hq.map_series (scalarSeries r)).trans
          (HAdic.extend_scalarSeries (symbolMap e) r))
    have hφ : ∀ u, toPowerSeries (φ.toAlgHom (mk a d u)) = HAdic.extend (symbolMap e) u :=
      hq.map_series
    refine ⟨φ, fun x => rfl, fun x => hinj ?_, fun x => ?_, hinj ?_⟩
    · obtain ⟨u, rfl⟩ := mk_surjective x
      rw [comulHom_mk, tensorSquare_map hφ, tensorSquare_comul hΔ, hq.map_comul]
      exact congrArg _ (hφ u).symm
    · obtain ⟨u, rfl⟩ := mk_surjective x
      rw [counit_eq_extend hε, counitHom_mk]
      exact (congrArg _ (hφ u)).trans (hq.map_counit u)
    · obtain ⟨R₁, hR₁, e₁⟩ := hq.map_rMatrix
      rw [hR, ← e₁, ← tensorSquare_map hφ, tensorMk_eq_tensorMk_iff.2 (hR₀.sub_mem hR₁)]
  · rintro ⟨φ, hφ, hq⟩
    have hφ' : ∀ u, toPowerSeries (φ.toAlgHom (mk a d u)) = HAdic.extend (symbolMap e) u :=
      map_mk φ.toAlgHom fun x => hφ _
    refine ⟨fun u => (hφ _).symm.trans (hφ' u), fun u => ?_, fun u => ?_, R₀, hR₀, ?_⟩
    · rw [← tensorSquare_map hφ', ← comulHom_mk h, hq.map_comul, tensorSquare_comul hΔ]
      exact congrArg _ (hφ' u)
    · rw [← counitHom_mk h, ← hq.map_counit, counit_eq_extend hε]
      exact (congrArg _ (hφ' u)).symm
    · rw [← tensorSquare_map hφ', ← hR]
      exact congrArg (fun z => toPowerSeries (tensorSquare k A z)) hq.map_rMatrix

end Published3.Links.FormalQuantumGroup
