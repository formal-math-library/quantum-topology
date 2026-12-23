import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Torsors over a finite product of algebras

If maps `π i : B → C i` exhibit an algebra as a finite product, torsors over `B` under an affine
group are the families of torsors over the factors.

## Main results

* `HopfAlgebra.AffineTorsor.exists_product`: the torsor of a family.
* `HopfAlgebra.AffineTorsor.existsUnique_hom_of_pi`: maps into it.
-/

noncomputable section

universe u

open TensorProduct RightComodule

namespace SatakeTheory.DerivedFoundations

/-- Linear maps that exhibit a finite product do so after a tensor product. -/
theorem bijective_rTensor_pi {k V H : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (p : ∀ i, V →ₗ[k] W i)
    (hp : Function.Bijective fun v i ↦ p i v) :
    Function.Bijective fun (z : V ⊗[k] H) i ↦ (p i).rTensor H z := by
  classical
  have := Fintype.ofFinite ι
  let e : V ⊗[k] H ≃ₗ[k] ∀ i, W i ⊗[k] H :=
    (LinearEquiv.rTensor H (LinearEquiv.ofBijective (LinearMap.pi p) hp)) ≪≫ₗ
      TensorProduct.comm k _ _ ≪≫ₗ TensorProduct.piRight k k H W ≪≫ₗ
        LinearEquiv.piCongrRight fun i ↦ TensorProduct.comm k _ _
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp e.bijective
  induction z using TensorProduct.induction_on with
  | zero => exact funext fun i ↦ by simp
  | tmul v h => rfl
  | add a b ha hb => exact (map_add e a b).trans ((congrArg₂ (· + ·) ha hb).trans
      (funext fun i ↦ (map_add _ _ _).symm))

section Square

variable {R : Type u} [CommRing R] {ι : Type*} {S : ι → Type u} [∀ i, CommRing (S i)]
  {φ : ∀ i, R →+* S i} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (S i) (M i)]
  [∀ i, Module R (M i)] (hM : ∀ i r (m : M i), r • m = φ i r • m)

/-- The component of a family of modules, linear along the projection of the rings. -/
abbrev evalFactor (i : ι) : (∀ i, M i) →ₛₗ[φ i] M i where
  toFun m := m i
  map_add' _ _ := rfl
  map_smul' r m := hM i r (m i)

/-- Over a finite product of rings the tensor square of a family of modules is the family of the
tensor squares. -/
theorem bijective_map_evalFactor [Finite ι] (hφ : Function.Bijective fun r i ↦ φ i r) :
    Function.Bijective fun (z : (∀ i, M i) ⊗[R] (∀ i, M i)) i ↦
      TensorProduct.map (evalFactor hM i) (evalFactor hM i) z := by
  classical
  have := Fintype.ofFinite ι
  choose ε hε hε' using RingHom.exists_apply_eq_one φ hφ
  have hsum : ∑ i, ε i = 1 := hφ.1 (funext fun j ↦ by
    dsimp only
    rw [map_sum, map_one, Finset.sum_eq_single j (fun i _ hi ↦ hε' i j hi.symm)
      (fun h ↦ absurd (Finset.mem_univ j) h), hε])
  have hid : ∀ i, ε i * ε i = ε i := fun i ↦ hφ.1 (funext fun j ↦ by
    dsimp only
    rw [map_mul]
    obtain rfl | hj := eq_or_ne j i
    · rw [hε, mul_one]
    · rw [hε' i j hj, mul_zero])
  have hs : ∀ i (m : ∀ i, M i), Pi.single i (m i) = ε i • m := fun i m ↦ funext fun j ↦ by
    rw [Pi.smul_apply, hM]
    obtain rfl | hj := eq_or_ne j i
    · rw [hε, one_smul, Pi.single_eq_same]
    · rw [hε' i j hj, zero_smul, Pi.single_eq_of_ne hj]
  have hr : ∀ i r (m : M i), (Pi.single i (φ i r • m) : ∀ i, M i) = r • Pi.single i m :=
    fun i r m ↦ (congrArg (Pi.single i) (hM i r m).symm).trans (Pi.single_smul i r m)
  let μ : (∀ i, M i) →+ (∀ i, M i) →+ (∀ i, M i) ⊗[R] (∀ i, M i) :=
    LinearMap.toAddMonoidHom'.comp (TensorProduct.mk R _ _).toAddMonoidHom
  let σ : ∀ i, M i ⊗[S i] M i →+ (∀ i, M i) ⊗[R] (∀ i, M i) := fun i ↦
    TensorProduct.liftAddHom ((μ.comp (AddMonoidHom.single M i)).compl₂ (AddMonoidHom.single M i))
      fun c t t' ↦ by
        obtain ⟨b, rfl⟩ := RingHom.surjective_of_bijective_pi φ hφ i c
        show Pi.single i _ ⊗ₜ[R] Pi.single i _ = Pi.single i _ ⊗ₜ[R] Pi.single i _
        rw [hr, hr]
        exact TensorProduct.smul_tmul _ _ _
  have h₁ : ∀ i z, σ i (TensorProduct.map (evalFactor hM i) (evalFactor hM i) z) = ε i • z := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | add z z' h h' => rw [map_add, map_add, h, h', smul_add]
    | tmul a a' =>
      show Pi.single i (a i) ⊗ₜ[R] Pi.single i (a' i) = ε i • (a ⊗ₜ a')
      rw [hs, hs, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, hid]
  have h₂ : ∀ i j w, TensorProduct.map (evalFactor hM j) (evalFactor hM j) (σ i w) =
      (Pi.single i w : ∀ i, M i ⊗[S i] M i) j := by
    intro i j w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Pi.single_zero, Pi.zero_apply]
    | add z z' h h' => rw [map_add, map_add, h, h', Pi.single_add, Pi.add_apply]
    | tmul a a' =>
      show (Pi.single i a : ∀ i, M i) j ⊗ₜ[S j] (Pi.single i a' : ∀ i, M i) j = _
      obtain rfl | hj := eq_or_ne j i
      · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, TensorProduct.zero_tmul, Pi.single_eq_of_ne hj]
  refine ⟨fun z z' h ↦ ?_, fun w ↦ ⟨∑ i, σ i (w i), funext fun j ↦ ?_⟩⟩
  · rw [← one_smul R z, ← one_smul R z', ← hsum, Finset.sum_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦
      (h₁ i z).symm.trans ((congrArg (σ i) (congrFun h i)).trans (h₁ i z'))
  · dsimp only
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ h₂ i j (w i)).trans ?_
    rw [← Finset.sum_apply, Finset.univ_sum_single]

end Square

end SatakeTheory.DerivedFoundations

namespace HopfAlgebra.AffineTorsor

open SatakeTheory.DerivedFoundations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {B : Type u} [CommRing B]
  [Algebra k B]

section Maps

variable {ι : Type*} [Finite ι] {C : ι → Type u} [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)]
  {π : ∀ i, B →ₐ[k] C i} (hπ : Function.Bijective fun b i ↦ π i b) {U : AffineTorsor k H B}
  {T : ∀ i, AffineTorsor k H (C i)} (e : ∀ i, Hom (π i) U (T i))

include hπ in
/-- The functions on a torsor over a finite product are the families of functions on its
restrictions to the factors. -/
theorem bijective_pi_toAlgHom : Function.Bijective fun a i ↦ (e i).toAlgHom a := by
  let _ : ∀ i, Algebra B (C i) := fun i ↦ (π i).toAlgebra
  have : ∀ i, IsScalarTower k B (C i) := fun i ↦ .of_algebraMap_eq fun x ↦ ((π i).commutes x).symm
  choose e' he' he'' using fun i ↦ (e i).exists_hom_baseChange
  have h := bijective_rTensor_pi (k := B) (H := U.A) (fun i ↦ Algebra.linearMap B (C i)) hπ
  have h' := (Function.Bijective.piMap he').comp
    (h.comp (TensorProduct.lid B U.A).symm.bijective)
  refine (congrArg Function.Bijective (funext fun a ↦ funext fun i ↦ ?_)).mp h'
  refine Eq.trans ?_ (DFunLike.congr_fun (he'' i) a)
  exact congrArg (e' i).toAlgHom (congrArg (· ⊗ₜ[B] a) (map_one (algebraMap B (C i))))

include hπ in
/-- **Maps into a torsor over a finite product** are the families of maps into its restrictions to
the factors. -/
theorem existsUnique_hom_of_pi {B' : Type u} [CommRing B'] [Algebra k B'] {w : B' →ₐ[k] B}
    {χ : ∀ i, B' →ₐ[k] C i} (hχ : ∀ i b, χ i b = π i (w b)) {U' : AffineTorsor k H B'}
    (g : ∀ i, Hom (χ i) U' (T i)) :
    ∃! m : Hom w U' U, ∀ i, (e i).toAlgHom.comp m.toAlgHom = (g i).toAlgHom := by
  have hJ := bijective_pi_toAlgHom hπ e
  let E : U.A ≃ₐ[k] ∀ i, (T i).A :=
    AlgEquiv.ofBijective (AlgHom.pi fun i ↦ (e i).toAlgHom) hJ
  let m : U'.A →ₐ[k] U.A := E.symm.toAlgHom.comp (AlgHom.pi fun i ↦ (g i).toAlgHom)
  have hm : ∀ i a, (e i).toAlgHom (m a) = (g i).toAlgHom a := fun i a ↦
    congrFun (E.apply_symm_apply fun i ↦ (g i).toAlgHom a) i
  refine ⟨⟨m, LinearMap.ext fun a ↦ ?_, fun b ↦ hJ.1 (funext fun i ↦ ?_)⟩,
    fun i ↦ AlgHom.ext (hm i), fun m' hm' ↦ Hom.ext (AlgHom.ext fun a ↦ hJ.1 (funext fun i ↦ ?_))⟩
  · refine (bijective_rTensor_pi (H := H) (fun i ↦ (e i).toAlgHom.toLinearMap) hJ).1
      (funext fun i ↦ ?_)
    refine Eq.trans ?_ (LinearMap.congr_fun (e i).isEquivariant (m a)).symm
    refine (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((LinearMap.congr_fun (g i).isEquivariant a).trans
      (congrArg (T i).coaction.coact (hm i a).symm))
    exact congrArg (fun l ↦ LinearMap.rTensor H l (U'.coaction.coact a)) (LinearMap.ext (hm i))
  · exact (hm i _).trans (((g i).map_algebraMap b).trans
      ((congrArg _ (hχ i b)).trans ((e i).map_algebraMap (w b)).symm))
  · exact (DFunLike.congr_fun (hm' i) a).trans (hm i a).symm

end Maps

section Product

variable {ι : Type} [Finite ι] {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  {P : ∀ i, RightComodule k H (A i)} (hP : ∀ i, (P i).IsAlgebraCoaction)

include hP in
/-- The product of finitely many comodule algebras. -/
theorem exists_pi_coaction : ∃ (Q : RightComodule k H (∀ i, A i)) (_ : Q.IsAlgebraCoaction),
    ∀ i, Q.IsEquivariant (P i) (Pi.evalAlgHom k A i).toLinearMap := by
  have hb : ∀ (K : Type u) [AddCommGroup K] [Module k K], Function.Bijective
      fun (z : (∀ i, A i) ⊗[k] K) i ↦ (Pi.evalAlgHom k A i).toLinearMap.rTensor K z :=
    fun K _ _ ↦ bijective_rTensor_pi _ Function.bijective_id
  let K : (∀ i, A i) ⊗[k] H ≃ₐ[k] ∀ i, A i ⊗[k] H := AlgEquiv.ofBijective
    (AlgHom.pi fun i ↦ Algebra.TensorProduct.map (Pi.evalAlgHom k A i) (AlgHom.id k H)) (hb H)
  let ρ : (∀ i, A i) →ₐ[k] (∀ i, A i) ⊗[k] H :=
    K.symm.toAlgHom.comp (AlgHom.pi fun i ↦ (hP i).algHom.comp (Pi.evalAlgHom k A i))
  have hρ : ∀ i a, (Pi.evalAlgHom k A i).toLinearMap.rTensor H (ρ a) = (P i).coact (a i) :=
    fun i a ↦ congrFun (K.apply_symm_apply fun i ↦ (hP i).algHom (a i)) i
  have hρ' : ∀ i, (Pi.evalAlgHom k A i).toLinearMap.rTensor H ∘ₗ ρ.toLinearMap =
      (P i).coact ∘ₗ (Pi.evalAlgHom k A i).toLinearMap := fun i ↦ LinearMap.ext (hρ i)
  have hassoc : ∀ i, (Pi.evalAlgHom k A i).toLinearMap.rTensor (H ⊗[k] H) ∘ₗ
      (TensorProduct.assoc k (∀ i, A i) H H).toLinearMap =
        (TensorProduct.assoc k (A i) H H).toLinearMap ∘ₗ
          ((Pi.evalAlgHom k A i).toLinearMap.rTensor H).rTensor H := fun i ↦
    TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  have hcomm : ∀ {K : Type u} [AddCommGroup K] [Module k K] (f : H →ₗ[k] K) (i : ι) (a : ∀ i, A i),
      (Pi.evalAlgHom k A i).toLinearMap.rTensor K (f.lTensor _ (ρ a)) =
        f.lTensor _ ((P i).coact (a i)) := fun f i a ↦ by
    rw [← hρ, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  refine ⟨RightComodule.ofAlgHom ρ (LinearMap.ext fun a ↦ (hb (H ⊗[k] H)).1 (funext fun i ↦ ?_))
    (LinearMap.ext fun a ↦ funext fun i ↦ ?_), isAlgebraCoaction_ofAlgHom _ _, hρ'⟩
  · refine (LinearMap.congr_fun (hassoc i) (ρ.toLinearMap.rTensor H (ρ a))).trans ?_
    refine Eq.trans ?_ ((LinearMap.congr_fun (P i).coassoc (a i)).trans (hcomm _ i a).symm)
    refine congrArg (TensorProduct.assoc k (A i) H H) ?_
    refine (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans ?_
    rw [hρ']
    exact (LinearMap.rTensor_comp_apply _ _ _ _).trans
      (congrArg ((P i).coact.rTensor H) (hρ i a))
  · refine Eq.trans ?_ (LinearMap.congr_fun (P i).coact_counit (a i))
    refine Eq.trans ?_ (congrArg (TensorProduct.rid k (A i)) (hcomm _ i a))
    exact LinearMap.congr_fun (f := LinearMap.proj i ∘ₗ (TensorProduct.rid k _).toLinearMap)
      (g := (TensorProduct.rid k (A i)).toLinearMap ∘ₗ (Pi.evalAlgHom k A i).toLinearMap.rTensor k)
      (TensorProduct.ext' fun _ _ ↦ rfl) ((Coalgebra.counit (R := k) (A := H)).lTensor _ (ρ a))

end Product

section Existence

variable {ι : Type} [Finite ι] {C : ι → Type u} [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)]
  {π : ∀ i, B →ₐ[k] C i} (hπ : Function.Bijective fun b i ↦ π i b)

include hπ in
/-- A product of faithfully flat algebras over the factors of a finite product is faithfully
flat. -/
theorem faithfullyFlat_pi {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra (C i) (A i)]
    [∀ i, Algebra B (A i)] (hA : ∀ i b, algebraMap B (A i) b = algebraMap (C i) (A i) (π i b))
    [∀ i, Module.FaithfullyFlat (C i) (A i)] : Module.FaithfullyFlat B (∀ i, A i) := by
  classical
  have := Fintype.ofFinite ι
  have hπ' : Function.Bijective fun b i ↦ (π i).toRingHom b := hπ
  let _ : ∀ i, Algebra B (C i) := fun i ↦ (π i).toRingHom.toAlgebra
  have : ∀ i, IsScalarTower B (C i) (A i) := fun i ↦ .of_algebraMap_eq (hA i)
  have : ∀ i, Module.Flat B (C i) := RingHom.flat_of_bijective_pi (fun i ↦ (π i).toRingHom) hπ'
  have : ∀ i, Module.Flat B (A i) := fun i ↦ Module.Flat.trans B (C i) (A i)
  have : Module.Flat B (∀ i, A i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := B) (M := A)).symm
  refine RingHom.faithfullyFlat_algebraMap_iff.1
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
      ⟨RingHom.flat_algebraMap_iff.2 this, fun p ↦ ?_⟩)
  obtain ⟨i, q, rfl⟩ := RingHom.exists_mem_range_comap_of_bijective_pi
    (fun i ↦ (π i).toRingHom) hπ' p
  obtain ⟨r, rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
    (RingHom.faithfullyFlat_algebraMap_iff.2 (‹∀ i, Module.FaithfullyFlat (C i) (A i)› i))).2 q
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom A i) r, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun f ↦ PrimeSpectrum.comap f r) (RingHom.ext (hA i))

include hπ in
/-- **The torsor of a family of torsors** over the factors of a finite product. -/
theorem exists_product (T : ∀ i, AffineTorsor k H (C i)) :
    ∃ U : AffineTorsor k H B, Nonempty (∀ i, Hom (π i) U (T i)) := by
  classical
  have := Fintype.ofFinite ι
  let A : ι → Type u := fun i ↦ (T i).A
  let _ : ∀ i, Algebra B (A i) :=
    fun i ↦ ((algebraMap (C i) (T i).A).comp (π i).toRingHom).toAlgebra
  have hB : ∀ i b, algebraMap B (A i) b = algebraMap (C i) (T i).A (π i b) := fun _ _ ↦ rfl
  have : ∀ i, IsScalarTower k B (A i) := fun i ↦ .of_algebraMap_eq fun x ↦ by
    rw [hB, (π i).commutes]
    exact IsScalarTower.algebraMap_apply k (C i) (T i).A x
  obtain ⟨Q, hQ, he⟩ := exists_pi_coaction fun i ↦ (T i).isAlgebraCoaction
  have he' : ∀ i a, (Pi.evalAlgHom k A i).toLinearMap.rTensor H (Q.coact a) =
      (T i).coaction.coact (a i) := fun i a ↦ LinearMap.congr_fun (he i) a
  have hb : Function.Bijective
      fun (z : (∀ i, A i) ⊗[k] H) i ↦ (Pi.evalAlgHom k A i).toLinearMap.rTensor H z :=
    bijective_rTensor_pi _ Function.bijective_id
  have hinv : Q.IsInvariantOver B := fun b ↦ mem_invariants.mpr (hb.1 (funext fun i ↦
    (he' i _).trans (mem_invariants.mp ((T i).isTorsor.isInvariantOver (π i b)))))
  have : ∀ i, Module.FaithfullyFlat (C i) (A i) := fun i ↦ (T i).isTorsor.faithfullyFlat
  have hff : Module.FaithfullyFlat B (∀ i, A i) := faithfullyFlat_pi hπ hB
  refine ⟨{ A := ∀ i, A i, coaction := Q, isAlgebraCoaction := hQ, isTorsor := ⟨hinv, hff, ?_⟩ },
    ⟨fun i ↦ ⟨Pi.evalAlgHom k A i, he i, fun b ↦ rfl⟩⟩⟩
  have hπ' : Function.Bijective fun b i ↦ (π i).toRingHom b := hπ
  have hM : ∀ i b (a : A i), b • a = (π i).toRingHom b • a := fun i b a ↦
    (Algebra.smul_def b a).trans (Algebra.smul_def (π i b) (a : (T i).A)).symm
  have hα := bijective_map_evalFactor hM hπ'
  have key : ∀ i z, (T i).isAlgebraCoaction.relShear (T i).isTorsor.isInvariantOver
      (TensorProduct.map (evalFactor hM i) (evalFactor hM i) z) =
        (Pi.evalAlgHom k A i).toLinearMap.rTensor H (hQ.relShear hinv z) := fun i z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, map_zero, map_zero, map_zero]
    | add z z' h h' => rw [map_add, map_add, map_add, map_add, h, h']
    | tmul a a' =>
      refine (IsAlgebraCoaction.relShear_tmul _ _ _ _).trans ?_
      rw [IsAlgebraCoaction.relShear_tmul]
      refine Eq.trans ?_ (map_mul (Algebra.TensorProduct.map (Pi.evalAlgHom k A i) (AlgHom.id k H))
        (a ⊗ₜ[k] (1 : H)) (Q.coact a')).symm
      exact congrArg ((a i ⊗ₜ[k] (1 : H)) * ·) (he' i a').symm
  refine ⟨fun z z' h ↦ hα.1 (funext fun i ↦ (T i).isTorsor.bijective_relShear.1
    ((key i z).trans ((congrArg _ h).trans (key i z').symm))), fun w ↦ ?_⟩
  choose v hv using fun i ↦ (T i).isTorsor.bijective_relShear.2
    ((Pi.evalAlgHom k A i).toLinearMap.rTensor H w)
  obtain ⟨z, hz⟩ := hα.2 v
  exact ⟨z, hb.1 (funext fun i ↦ (key i z).symm.trans
    ((congrArg _ (congrFun hz i)).trans (hv i)))⟩

end Existence

end HopfAlgebra.AffineTorsor
