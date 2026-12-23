/-
Monopole Floer cohomology, the group 'from', is the group 'to' for the opposite orientation.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TransposeHomology
import Canon.Lemmas.HeegaardFloer.PolynomialHomology.Additive
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.MonopoleFloer.Opposite.Trajectory
import Canon.MonopoleFloer.Homology

/-!
# Duality of monopole Floer groups modulo two

The data for the monopole groups of an oriented three-manifold become data for the opposite
orientation, if frame, field and perturbation are turned into their opposites.  The trajectories run
backwards, and so the “to” complex becomes the transpose of the “from” complex.

## Main results

* `MonopoleFloer.AreOpposite.isFloerDatum`: the data.
* `MonopoleFloer.HasChainAction`: the map `U` is a chain map for all data.
* `MonopoleFloer.exists_isHatCohomologyModTwo`: **duality**.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

section Algebra

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- Matrices which correspond to each other under a bijection have isomorphic homology. -/
theorem nonempty_matrixHomology_equiv {k : G → G → R} {k' : G' → G' → R} (φ : G ≃ G')
    (h : ∀ x y, k' (φ x) (φ y) = k x y) :
    Nonempty (matrixHomology k ≃ₗ[R] matrixHomology k') := by
  refine FurtherTheory.nonempty_homology_equiv (Finsupp.domLCongr φ) fun v => ?_
  refine LinearMap.congr_fun (f := (Finsupp.domLCongr φ).toLinearMap ∘ₗ matrixEndomorphism k)
    (g := matrixEndomorphism k' ∘ₗ (Finsupp.domLCongr φ).toLinearMap)
    (Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_) v
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_single, matrixEndomorphism, Finsupp.linearCombination_single, one_smul]
  rw [← finsum_comp_equiv φ]
  simp only [h]
  refine ((Finsupp.domLCongr (M := R) (R := R) φ).toAddEquiv.map_finsum _).trans
    (finsum_congr fun y => ?_)
  exact Finsupp.domLCongr_single (R := R) φ y _

/-- The transpose of the “from” matrix for the flow run backwards is the “to” matrix. -/
theorem hatMatrix_eq_checkMatrix {A A' : Type*} {O S U : Set A} {O' S' U' : Set A'}
    {n nb : A → A → ZMod 2} {n' nb' : A' → A' → ZMod 2} (φ : A ≃ A') (hO : ∀ a, φ a ∈ O' ↔ a ∈ O)
    (hS : ∀ a, φ a ∈ S' ↔ a ∈ U) (hU : ∀ a, φ a ∈ U' ↔ a ∈ S)
    (hn : ∀ a b, n' (φ b) (φ a) = n a b) (hnb : ∀ a b, nb' (φ b) (φ a) = nb a b)
    {x y : ↥(O ∪ S)} {x' y' : ↥(O' ∪ U')} (hx : φ x = x') (hy : φ y = y') :
    hatMatrix O' S' U' n' nb' y' x' = checkMatrix O S U n nb x y := by
  classical
  have h1 : ∑ᶠ c ∈ S', n' y' c * nb' c x' = ∑ᶠ c ∈ U, nb x c * n c y := by
    rw [← finsum_comp_equiv φ, ← hx, ← hy]
    simp only [hS, hn, hnb, mul_comm]
  rw [hatMatrix, checkMatrix, h1, ← hx, ← hy, ZModModule.neg_eq_self, hn, hnb]
  refine if_congr (hO _) rfl (congrArg (· - _) (if_congr (hU _) rfl rfl))

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

/-- All data have opposite ones. -/
theorem areOpposite_neg (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) :
    AreOpposite e (fun i x => -e i x) u (fun x => -u x)
      q fun x => -oppositeField (q (oppositeField x)) where
  frame := rfl
  field := rfl
  perturbation x := by rw [oppositeField_oppositeField]

namespace AreOpposite

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include h

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The orientations of the frames. -/
theorem orientation {o : Manifold.Orientation (𝓡 3) Y} {x : Y}
    (ho : ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-o).toFun x := by
  have h1 : (he'.toBasisAt (mem_univ x)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) =
      ((he.toBasisAt (mem_univ x)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).unitsSMul fun _ => -1 := by
    obtain rfl := h.frame
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      he'.toBasisAt_coe, he.toBasisAt_coe]
    exact (neg_one_smul ℝ _).symm
  rw [h1, Module.Basis.orientation_unitsSMul, ho, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Odd.neg_one_pow (by rw [finrank_euclideanSpace_fin]; decide), inv_neg,
    inv_one, Module.Ray.neg_units_smul, one_smul]
  rfl

/-- **Data for the monopole groups** become data for the opposite orientation. -/
theorem isFloerDatum [T2Space Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hq : IsFloerDatum o s he u q) :
    IsFloerDatum (-o) (SmoothEulerStructure.conj s) he' u' q' := by
  obtain ⟨ho, ⟨hu, hs⟩, hsm, ht, ha⟩ := hq
  refine ⟨fun x => ?_, ⟨?_, ?_⟩, ?_, h.isTame he he' ht, h.isAdmissiblePerturbation he he' ha⟩
  · exact h.orientation he he' (ho x)
  · rw [h.field]
    exact hu.neg
  · obtain rfl := h.field
    rw [← hs]
    exact (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm
  · rw [h.field]
    exact hsm.neg_section

/-- **The two complexes**: the transpose of the “from” complex is the “to” complex for the opposite
data. -/
theorem nonempty_hatHomology_equiv : Nonempty
    (matrixHomology (fun x y => hatMatrix (irreducibleClasses he' u' q') (stableClasses he' u' q')
        (unstableClasses he' u' q') (fun a b => parity (rigidTrajectories he' u' q' a b))
        (fun a b => parity (rigidReducibleTrajectories he' u' q' a b)) y x) ≃ₗ[ZMod 2]
      matrixHomology (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
        fun a b => parity (rigidReducibleTrajectories he u q a b))) := by
  let φ := h.classEquiv he he'
  have hφ (a) : h.symm.classMap he' he (φ a) = a := h.classMap_classMap he he' a
  have hO (a) : φ a ∈ irreducibleClasses he' u' q' ↔ a ∈ irreducibleClasses he u q :=
    ⟨fun ha => hφ a ▸ h.symm.mem_irreducibleClasses he' he ha, h.mem_irreducibleClasses he he'⟩
  have hS (a) : φ a ∈ stableClasses he' u' q' ↔ a ∈ unstableClasses he u q :=
    ⟨fun ha => hφ a ▸ h.symm.mem_unstableClasses he' he ha, h.mem_stableClasses he he'⟩
  have hU (a) : φ a ∈ unstableClasses he' u' q' ↔ a ∈ stableClasses he u q :=
    ⟨fun ha => hφ a ▸ h.symm.mem_stableClasses he' he ha, h.mem_unstableClasses he he'⟩
  obtain ⟨f⟩ := nonempty_matrixHomology_equiv (R := ZMod 2)
    (k := checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
        fun a b => parity (rigidReducibleTrajectories he u q a b))
    (k' := fun x y => hatMatrix (irreducibleClasses he' u' q') (stableClasses he' u' q')
        (unstableClasses he' u' q') (fun a b => parity (rigidTrajectories he' u' q' a b))
        (fun a b => parity (rigidReducibleTrajectories he' u' q' a b)) y x)
    (φ.subtypeEquiv (p := (· ∈ irreducibleClasses he u q ∪ stableClasses he u q))
      (q := (· ∈ irreducibleClasses he' u' q' ∪ unstableClasses he' u' q'))
      fun a => (or_congr (hO a) (hU a)).symm)
    fun x y => hatMatrix_eq_checkMatrix φ hO hS hU (h.parity_rigidTrajectories he he')
      (h.parity_rigidReducibleTrajectories he he') rfl rfl
  exact ⟨f.symm⟩

end AreOpposite

section Duality

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]

/-- The map `U` commutes with the differential of the “to” complex modulo two, for all data of the
spin-c structure `s` of the oriented manifold `(Y, o)`. -/
def HasChainAction (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y), IsFloerDatum o s he u q →
    ∀ (p : Y) (σ : BlownUp Y → ℂ), IsGenericSection he u q p σ →
      Commute
        (matrixEndomorphism (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
          (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
          (fun a b => parity (rigidReducibleTrajectories he u q a b))
          (fun a b => parity (cutTrajectories he u q σ a b))
          fun a b => parity (cutReducibleTrajectories he u q σ a b)))
        (matrixEndomorphism (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
          (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
          fun a b => parity (rigidReducibleTrajectories he u q a b)))

/-- **Duality**: the “to” homology for the opposite orientation and the conjugate class is, as a
group, the “from” cohomology, as soon as the map `U` commutes with the differential. -/
theorem exists_isHatCohomologyModTwo [SecondCountableTopology Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hU : HasChainAction (-o) (SmoothEulerStructure.conj s))
    {B : ModuleCat (ZMod 2)[X]}
    (hB : IsCheckHomologyModTwo (-o) (SmoothEulerStructure.conj s) B) :
    ∃ W : ModuleCat (ZMod 2), IsHatCohomologyModTwo o s W ∧ Nonempty (W ≃+ B) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hY, e, he, u, q, hq, p, σ, hσ, ⟨f⟩⟩ := hB
  have h := areOpposite_neg e u q
  have he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -e i x) univ :=
    ⟨fun hx => (he.linearIndependent hx).neg, fun {x} hx => by
      refine (he.generating hx).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact neg_mem_iff.1 (Submodule.subset_span ⟨i, rfl⟩),
      fun i => (he.contMDiffOn i).neg_section⟩
  have hq' := h.isFloerDatum he he' hq
  have hs : (SmoothEulerStructure.conj s).conj = s :=
    SmoothEulerStructure.conj_conj_of_boundaryless s
  rw [hs, Manifold.Orientation.neg_neg] at hq'
  obtain ⟨g⟩ := h.nonempty_hatHomology_equiv he he'
  obtain ⟨g'⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv (hU e he u q hq p σ hσ)
  exact ⟨ModuleCat.of _ _, ⟨hY, _, he', _, _, hq', ⟨LinearEquiv.refl _ _⟩⟩,
    ⟨(g.toAddEquiv.trans g').trans f.toAddEquiv⟩⟩

end Duality

end MonopoleFloer
