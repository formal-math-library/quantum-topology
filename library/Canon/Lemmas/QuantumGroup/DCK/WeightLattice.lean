/-
The simply connected De Concini–Kac algebra is the algebra with the torus of the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition
import Canon.QuantumGroup.DeConciniKacSpecialization.WeightLattice
import Canon.QuantumGroup.SimplyConnectedSpecialization

/-!
# The De Concini–Kac algebra with the torus of the weight lattice

Let `C` be the Cartan datum of a semisimple Lie algebra.  A weight is determined by its values on
the simple coroots, which are arbitrary integers.  So the algebra with a torus element for every
family of integers is the algebra with a torus element for every weight.

* `CartanDatum.exists_realWeightLattice_hom`: the isomorphism of the lattices.
* `Uq.latticeSpecialization.map_bijective`: isomorphic lattices give isomorphic algebras.
* `Uq.nonempty_simplyConnectedSpecialization_algEquiv`: the isomorphism of the algebras.
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- A weight is the same as the family of its values on the simple coroots. -/
theorem exists_realWeightLattice_hom (hC : C.IsFiniteType) :
    ∃ f : C.realWeightLattice →+ (I → ℤ), Function.Bijective f ∧
      (∀ i, f ((C.realWeightDatum hC).root i) = C.weightDatum.root i) ∧
        ∀ i x, C.weightDatum.pairing i (f x) = (C.realWeightDatum hC).pairing i x := by
  have hdet := hC.det_cartan_pos.ne'
  choose n hn using fun x : C.realWeightLattice => (C.mem_realWeightLattice_iff hdet x).mp x.2
  let f : C.realWeightLattice →+ (I → ℤ) := AddMonoidHom.mk' n fun x y => by
    ext i
    have h : ((n (x + y) i : ℤ) : ℝ) = (n x i + n y i : ℤ) := by
      rw [← hn, Int.cast_add, ← hn, ← hn, ← Finset.sum_add_distrib]
      simp [mul_add]
    exact_mod_cast h
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      refine Subtype.ext (C.eq_of_coroot_eq hdet fun j => ?_)
      rw [hn, hn]
      exact congrArg (fun m : I → ℤ => (m j : ℝ)) h
    · intro m
      choose ϖ hϖ _ using fun i => C.existsUnique_fundamental hdet i
      have h := C.coroot_sum_zsmul hϖ m
      let x : C.realWeightLattice :=
        ⟨∑ i, m i • ϖ i, (C.mem_realWeightLattice_iff hdet _).mpr fun j => ⟨_, h j⟩⟩
      refine ⟨x, funext fun j => ?_⟩
      exact_mod_cast (hn x j).symm.trans (h j)
  refine ⟨f, hf, fun i => funext fun j => ?_, fun i x => ?_⟩
  · have h := hn ((C.realWeightDatum hC).root i) j
    have h' : ∑ k, (C.cartan j k : ℝ) * (Pi.single i 1 : I → ℝ) k = C.cartan j i := by
      simp [Pi.single_apply]
    exact_mod_cast h.symm.trans h'
  · change (C.d i : ℤ) * n x i = ⌊C.realForm x (Pi.single i 1)⌋
    rw [realForm_single_right, hn]
    exact_mod_cast (Int.floor_intCast (R := ℝ) (C.d i * n x i)).symm

end CartanDatum

namespace Uq

variable {I Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {C : CartanDatum I} {k : Type*}
  [Field k] {R : LatticeDatum C Λ} {R' : LatticeDatum C Λ'}

/-- A bijective map of lattices that respects the simple roots and the pairings with them induces a
bijective map of the specialised forms. -/
theorem latticeSpecialization.map_bijective (f : Λ →+ Λ') (hroot : ∀ i, f (R.root i) = R'.root i)
    (hpair : ∀ i μ, R'.pairing i (f μ) = R.pairing i μ) (ζ : kˣ) (hf : Function.Bijective f) :
    Function.Bijective (map (k := k) (ζ := ζ) f hroot hpair) := by
  refine ⟨map_injective f hroot hpair hf.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective y
  let g : Λ' →+ Λ := (AddEquiv.ofBijective f hf).symm
  have hg (μ) : f (g μ) = μ := (AddEquiv.ofBijective f hf).apply_symm_apply μ
  have hroot' (i) : g (R'.root i) = R.root i := hf.1 ((hg _).trans (hroot i).symm)
  have hpair' (i μ) : R.pairing i (g μ) = R'.pairing i μ := by rw [← hpair, hg]
  have h : (mapLattice f hroot hpair).comp (mapLattice g hroot' hpair') =
      AlgHom.id (RatFunc k) (Uq (RatFunc k) (genericParameter k) R') := by
    apply hom_ext <;> intro <;> simp [hg]
  have hx := DFunLike.congr_fun h (x : Uq (RatFunc k) (genericParameter k) R')
  refine ⟨map g hroot' hpair' (mk k R' ζ x), ?_⟩
  rw [map_mk, map_mk]
  exact congrArg _ (Subtype.ext hx)

/-- The simply connected algebra, whose torus elements are indexed by the values of the weights on
the simple coroots, is the algebra with the torus of the weight lattice. -/
theorem nonempty_simplyConnectedSpecialization_algEquiv [Fintype I] [DecidableEq I]
    (hC : C.IsFiniteType) (ζ : kˣ) (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) :
    Nonempty (simplyConnectedSpecialization k C ζ hζ ≃ₐ[k]
      latticeSpecialization k (C.realWeightDatum hC) ζ) := by
  obtain ⟨f, hf, hroot, hpair⟩ := C.exists_realWeightLattice_hom hC
  exact ⟨(AlgEquiv.ofBijective (latticeSpecialization.map f hroot hpair)
    (latticeSpecialization.map_bijective f hroot hpair ζ hf)).symm⟩

end Uq

end QuantumGroup

end
