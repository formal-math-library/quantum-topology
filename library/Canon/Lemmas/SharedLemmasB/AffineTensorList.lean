import Canon.Hopf.FDRep.TensorList
import Canon.Lemmas.Checks.QuantumAffine.TensorProduct
import Canon.Lemmas.QuantumAffine.Borel.TensorSeparation
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.Tilting.Representation
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Tensor products of several modules over a quantum affine algebra

The library brackets the tensor product of several modules of type 1 in two ways.
`QuantumAffine.IsTensorProductList` brackets a list from the right and ends with the trivial
module; `QuantumAffine.IsTensorOfSimples` multiplies simple modules one by one on the right.
For an indecomposable datum of finite type and `q` not a root of unity the modules are objects of
the monoidal category of representations of the affine quantum group, so both give the same
modules.

## Main results

* `SharedLemmasB.isTensorProductList_iff`: the tensor product of a list is that of the monoidal
  category.
* `SharedLemmasB.isTensorOfSimples_iff`: the tensor products of simple modules are those of nonempty
  lists of simple modules.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.QuantumAffine

namespace SharedLemmasB

/-- A homomorphism from a quantum group that sends every `K_μ` to `1` is the counit, if `q` is not
a root of unity. -/
theorem hom_eq_counit {J Λ k B : Type*} [Field k] [AddCommGroup Λ] [Ring B] [Algebra k B]
    {D : CartanDatum J} {R : LatticeDatum D Λ} {v : kˣ} (hv : ¬ IsOfFinOrder v)
    (ρ : Uq k v R →ₐ[k] B) (hK : ∀ μ, ρ (Uq.K k v R μ) = 1) :
    ρ = (Algebra.ofId k B).comp (Uq.counit k v R) := by
  have hzero {n : ℤ} (hn : n ≠ 0) {b : B} (hb : b = ((v ^ n : kˣ) : k) • b) : b = 0 := by
    by_contra h0
    have h1 := smul_left_injective k h0 (hb.symm.trans (one_smul k b).symm)
    exact hn (injective_zpow_iff_not_isOfFinOrder.2 hv
      ((Units.ext h1).trans (zpow_zero v).symm))
  have hd (o) : R.pairing o (R.root o) ≠ 0 := by
    have := D.d_pos o
    rw [Uq.pairing_root_self]
    omega
  refine Uq.hom_ext (fun o => ?_) (fun o => ?_) fun μ => by simp [hK]
  · refine (hzero (hd o) ?_).trans (by simp)
    simpa [hK] using congrArg ρ (Uq.K_mul_E (k := k) (q := v) (R.root o) o)
  · refine (hzero (neg_ne_zero.2 (hd o)) ?_).trans (by simp)
    simpa [hK] using congrArg ρ (Uq.K_mul_F (k := k) (q := v) (R.root o) o)

/-- Another object at the end of a list multiplies the tensor product on the right. -/
theorem nonempty_tensorList_concat_iso {k A : Type} [Field k] [Ring A] [Bialgebra k A]
    (L : List (Hopf.FDRep k A)) (S : Hopf.FDRep k A) :
    Nonempty (Hopf.FDRep.tensorList (L ++ [S]) ≅ Hopf.FDRep.tensorList L ⊗ S) := by
  induction L with
  | nil => exact ⟨(ρ_ S) ≪≫ (λ_ S).symm⟩
  | cons V L ih => exact ih.map fun e => whiskerLeftIso V e ≪≫ (α_ _ _ _).symm

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Representation

variable {hC : C.IsFiniteType} {hind : C.IsIndecomposable}

/-- A module of type 1 as an object of the monoidal category of representations of the quantum
group of the affine datum. -/
noncomputable def affineObj
    (Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q)
    (V : TypeOneModule C q) :
    Hopf.FDRep ℂ (Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))) where
  V := V
  ρ := Checks.QuantumAffine.affineRep Ψ V

variable {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ) (hq : ¬ IsOfFinOrder q)
include hΨ hq

/-- The tensor product of two modules is that of the monoidal category. -/
theorem isTensorProduct_iff_nonempty_iso (V W T : TypeOneModule C q) :
    IsTensorProduct C q V W T ↔ Nonempty (affineObj Ψ V ⊗ affineObj Ψ W ≅ affineObj Ψ T) := by
  rw [Checks.QuantumAffine.isTensorProduct_iff hΨ hq]
  exact ⟨fun ⟨φ, hφ⟩ => ⟨Hopf.FDRep.isoOfLinearEquiv φ hφ⟩, fun ⟨e⟩ =>
    ⟨Hopf.FDRep.linearEquivOfIso e, Hopf.FDRep.isRepHom_linearEquivOfIso e⟩⟩

/-- The trivial module is the unit object. -/
theorem nonempty_unit_iso {U : TypeOneModule C q} (hU : IsTrivialModule C q U) :
    Nonempty (𝟙_ _ ≅ affineObj Ψ U) := by
  have hε := hom_eq_counit hq (Checks.QuantumAffine.affineRep Ψ U) fun μ =>
    LinearMap.ext fun v => by
      rw [Checks.QuantumAffine.affineRep_K hΨ, kWeight_smul_of_eigenvector C q (lam := 0)
        fun i => by simpa using (hU.2 v i).1]
      simp
  let e : ℂ ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ ((Module.finrank_self ℂ).trans hU.1.symm)
  refine ⟨Hopf.FDRep.isoOfLinearEquiv (M := 𝟙_ _) (N := affineObj Ψ U) e fun a =>
    LinearMap.ext fun z => (map_smul e (Uq.counit ℂ q _ a) z).trans ?_⟩
  exact (LinearMap.congr_fun (AlgHom.congr_fun hε a) (e z)).symm

/-- Modules that are isomorphic over the affine quantum group are isomorphic. -/
theorem nonempty_linearEquiv_of_iso {S T : TypeOneModule C q}
    (e : affineObj Ψ S ≅ affineObj Ψ T) : Nonempty (S ≃ₗ[QuantumAffine C q] T) := by
  obtain ⟨U, hU⟩ := exists_isTrivialModule (C := C) (q := q)
  obtain ⟨u⟩ := nonempty_unit_iso hΨ hq hU
  have h := (ρ_ _).symm ≪≫ whiskerLeftIso (affineObj Ψ S) u
  exact IsTensorProduct.nonempty_linearEquiv hC hind (not_isOfFinOrder_qPow (C := C) hq)
    ((isTensorProduct_iff_nonempty_iso hΨ hq S U S).2 ⟨h.symm⟩)
    ((isTensorProduct_iff_nonempty_iso hΨ hq S U T).2 ⟨h.symm ≪≫ e⟩)

/-- The tensor product of a list of modules is that of the monoidal category. -/
theorem isTensorProductList_iff (L : List (TypeOneModule C q)) (T : TypeOneModule C q) :
    IsTensorProductList C q L T ↔
      Nonempty (Hopf.FDRep.tensorList (L.map (affineObj Ψ)) ≅ affineObj Ψ T) := by
  induction L generalizing T with
  | nil =>
    refine ⟨nonempty_unit_iso hΨ hq, fun ⟨e⟩ => ?_⟩
    obtain ⟨U, hU⟩ := exists_isTrivialModule (C := C) (q := q)
    obtain ⟨u⟩ := nonempty_unit_iso hΨ hq hU
    obtain ⟨f⟩ := nonempty_linearEquiv_of_iso hΨ hq (e.symm ≪≫ u)
    refine ⟨(f.restrictScalars ℂ).finrank_eq.trans hU.1, fun v i => ⟨f.injective ?_, fun s r =>
      f.injective ?_⟩⟩
    · rw [map_smul, (hU.2 _ i).1]
    · rw [map_smul, map_zero, (hU.2 _ i).2]
  | cons V L ih =>
    constructor
    · rintro ⟨U, hU, hT⟩
      obtain ⟨u⟩ := (ih U).1 hU
      obtain ⟨t⟩ := (isTensorProduct_iff_nonempty_iso hΨ hq V U T).1 hT
      exact ⟨whiskerLeftIso _ u ≪≫ t⟩
    · rintro ⟨t⟩
      obtain ⟨U, hU⟩ := exists_isTensorProductList (exists_isTensorProduct hC hind hq) L
      obtain ⟨u⟩ := (ih U).1 hU
      exact ⟨U, hU, (isTensorProduct_iff_nonempty_iso hΨ hq V U T).2
        ⟨whiskerLeftIso _ u.symm ≪≫ t⟩⟩

/-- Another factor at the end of a list multiplies the tensor product on the right. -/
theorem isTensorProductList_concat (L : List (TypeOneModule C q)) (S T : TypeOneModule C q) :
    IsTensorProductList C q (L ++ [S]) T ↔
      ∃ W, IsTensorProductList C q L W ∧ IsTensorProduct C q W S T := by
  obtain ⟨e⟩ := nonempty_tensorList_concat_iso (L.map (affineObj Ψ)) (affineObj Ψ S)
  rw [isTensorProductList_iff hΨ hq, List.map_append]
  constructor
  · rintro ⟨t⟩
    obtain ⟨W, hW⟩ := exists_isTensorProductList (exists_isTensorProduct hC hind hq) L
    obtain ⟨w⟩ := (isTensorProductList_iff hΨ hq L W).1 hW
    exact ⟨W, hW, (isTensorProduct_iff_nonempty_iso hΨ hq W S T).2
      ⟨whiskerRightIso w.symm _ ≪≫ e.symm ≪≫ t⟩⟩
  · rintro ⟨W, hW, hT⟩
    obtain ⟨w⟩ := (isTensorProductList_iff hΨ hq L W).1 hW
    obtain ⟨t⟩ := (isTensorProduct_iff_nonempty_iso hΨ hq W S T).1 hT
    exact ⟨e ≪≫ whiskerRightIso w _ ≪≫ t⟩

end Representation

/-- **The two notions agree**: the tensor products of simple modules are the tensor products of the
nonempty lists of simple modules. -/
theorem isTensorOfSimples_iff (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (T : TypeOneModule C q) :
    IsTensorOfSimples C q T ↔ ∃ L : List (TypeOneModule C q), L ≠ [] ∧
      (∀ V ∈ L, IsSimpleModule (QuantumAffine C q) V) ∧ IsTensorProductList C q L T := by
  obtain ⟨l, j, -, -, hpath, -⟩ :=
    exists_path_commutator.{0} (q := q) hC hind (not_isOfFinOrder_qPow (C := C) hq)
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  constructor
  · intro h
    induction h with
    | simple S hS =>
      obtain ⟨U, hU⟩ := exists_isTrivialModule (C := C) (q := q)
      obtain ⟨u⟩ := nonempty_unit_iso hΨ hq hU
      exact ⟨[S], by simp, by simpa using hS, U, hU,
        (isTensorProduct_iff_nonempty_iso hΨ hq S U S).2 ⟨whiskerLeftIso _ u.symm ≪≫ ρ_ _⟩⟩
    | tensor W S T _ hS hT ih =>
      obtain ⟨L, -, hL, hW⟩ := ih
      exact ⟨L ++ [S], by simp, by simpa [or_imp, forall_and] using ⟨hL, hS⟩,
        (isTensorProductList_concat hΨ hq L S T).2 ⟨W, hW, hT⟩⟩
  · rintro ⟨L, hne, hL, h⟩
    induction L using List.reverseRecOn generalizing T with
    | nil => exact (hne rfl).elim
    | append_singleton L S ih =>
      obtain ⟨W, hW, hT⟩ := (isTensorProductList_concat hΨ hq L S T).1 h
      have hS := hL S (by simp)
      rcases eq_or_ne L [] with rfl | hne'
      · obtain ⟨u⟩ := nonempty_unit_iso hΨ hq hW
        obtain ⟨t⟩ := (isTensorProduct_iff_nonempty_iso hΨ hq W S T).1 hT
        obtain ⟨f⟩ := nonempty_linearEquiv_of_iso hΨ hq
          ((λ_ (affineObj Ψ S)).symm ≪≫ whiskerRightIso u _ ≪≫ t)
        exact .simple T (IsSimpleModule.congr f.symm)
      · exact .tensor W S T (ih W hne' (fun V hV => hL V (by simp [hV])) hW) hS hT

end SharedLemmasB
