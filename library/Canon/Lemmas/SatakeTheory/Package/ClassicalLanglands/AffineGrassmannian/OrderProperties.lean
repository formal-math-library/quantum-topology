import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.TorsorOrder
import Canon.Lemmas.SatakeTheory.Package.InvariantTheory.Comodule.Residual
import Mathlib.RingTheory.Etale.Descent

/-!
# Torsor orders are torsors

For a normalised integral on `H` and an injective map `S → K`, a torsor order `T` is a torsor
under `G = Spec H` over `Spec S`, trivial over `K`.

## Main results

* `RightComodule.IsAlgebraCoaction.faithfullyFlat_of_invariants`,
  `RightComodule.IsAlgebraCoaction.bijective_shearOver`: a free action whose invariants are the
  image of `S` is a torsor over `S`.
* `HopfAlgebra.IsTorsorOrder.faithfullyFlat`: `T` is faithfully flat over `S`.
* `HopfAlgebra.IsTorsorOrder.bijective_shearOver`: the shear map `T ⊗[S] T → T ⊗ H` is
  bijective.
* `HopfAlgebra.IsTorsorOrder.smooth`: `T` is smooth over `S` when `H` is smooth over `k`.
* `HopfAlgebra.IsTorsorOrder.exists_mul_mem`: over a localisation, every function on the trivial
  torsor has a denominator in `S`.
-/

noncomputable section

open TensorProduct Coalgebra

namespace SatakePackage.RightComodule.IsAlgebraCoaction

open _root_.RightComodule

open SatakePackage

variable {k H A S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing S] [Algebra S A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
  (hinv : ∀ a : A, a ∈ P.invariants ↔ ∃ s : S, algebraMap S A s = a)

/-- The functions of the base as invariant functions. -/
def toInvariants : S →+* hP.invariantSubalgebra where
  toFun s := ⟨algebraMap S A s, (hinv _).mpr ⟨s, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)
  map_mul' _ _ := Subtype.ext (map_mul ..)

/-- Every invariant comes from the base. -/
theorem surjective_toInvariants : Function.Surjective (hP.toInvariants hinv) := fun b ↦ by
  obtain ⟨s, hs⟩ := (hinv b).mp b.2
  exact ⟨s, Subtype.ext hs⟩

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  (hfree : Function.Surjective hP.shear)

include hinv hμ hfree

/-- A free action whose invariants are the image of the base is faithfully flat over it. -/
theorem faithfullyFlat_of_invariants (hinj : Function.Injective (algebraMap S A)) :
    Module.FaithfullyFlat S A := by
  let : Algebra S hP.invariantSubalgebra := (hP.toInvariants hinv).toAlgebra
  have : IsScalarTower S hP.invariantSubalgebra A := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat S hP.invariantSubalgebra :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (RingHom.FaithfullyFlat.of_bijective
      ⟨fun s s' h ↦ hinj (congrArg Subtype.val h), hP.surjective_toInvariants hinv⟩)
  have := hP.faithfullyFlat hμ hfree
  exact Module.FaithfullyFlat.trans S hP.invariantSubalgebra A

omit hμ hfree in
/-- The shear map of an action over the base, linear over the left factor. -/
def shearOver : A ⊗[S] A →ₐ[A] A ⊗[k] H :=
  Algebra.TensorProduct.lift (Algebra.ofId A (A ⊗[k] H))
    { hP.algHom.toRingHom with commutes' := fun s ↦ ((hinv _).mpr ⟨s, rfl⟩ : _) }
    fun _ _ ↦ Commute.all _ _

omit hμ hfree in
/-- The value of the shear map over the base on a pure tensor. -/
@[simp]
theorem shearOver_tmul (a b : A) :
    hP.shearOver hinv (a ⊗ₜ b) = a ⊗ₜ[k] (1 : H) * P.coact b := by
  simp only [shearOver, Algebra.TensorProduct.lift_tmul]
  rfl

/-- A free action whose invariants are the image of the base has bijective shear over it. -/
theorem bijective_shearOver : Function.Bijective (hP.shearOver hinv) := by
  obtain ⟨hinj, hsurj⟩ := hP.bijective_shear hμ hfree
  have hsmul : ∀ (s : S) (a : A), hP.toInvariants hinv s • a = s • a := fun s a ↦
    (Algebra.smul_def s a).symm
  -- balanced over the base is balanced over the invariants
  let F : A ⊗[hP.invariantSubalgebra] A →+ A ⊗[S] A :=
    TensorProduct.liftAddHom
      { toFun := fun a ↦ (TensorProduct.mk S A A a).toAddMonoidHom
        map_zero' := AddMonoidHom.ext fun _ ↦ zero_tmul _ _
        map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ add_tmul _ _ _ }
      fun r a b ↦ by
        obtain ⟨s, rfl⟩ := hP.surjective_toInvariants hinv r
        show (_ • a) ⊗ₜ[S] b = a ⊗ₜ[S] (_ • b)
        rw [hsmul, hsmul, TensorProduct.smul_tmul]
  let G : A ⊗[S] A →+ A ⊗[hP.invariantSubalgebra] A :=
    TensorProduct.liftAddHom
      { toFun := fun a ↦ (TensorProduct.mk hP.invariantSubalgebra A A a).toAddMonoidHom
        map_zero' := AddMonoidHom.ext fun _ ↦ zero_tmul _ _
        map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ add_tmul _ _ _ }
      fun s a b ↦ by
        show (s • a) ⊗ₜ[hP.invariantSubalgebra] b = a ⊗ₜ[hP.invariantSubalgebra] (s • b)
        rw [← hsmul, ← hsmul, TensorProduct.smul_tmul]
  have hFG : ∀ z, F (G z) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hGF : ∀ z, G (F z) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomm : ∀ z, hP.shearOver hinv z = hP.shear (G z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [shearOver_tmul]; exact (hP.shear_tmul a b).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · rw [← hFG x, ← hFG y, hinj ((hcomm x).symm.trans (hxy.trans (hcomm y)))]
  · obtain ⟨z, hz⟩ := hsurj w
    exact ⟨F z, (hcomm _).trans (by rw [hGF, hz])⟩

end SatakePackage.RightComodule.IsAlgebraCoaction

namespace SatakePackage.RightComodule.IsAlgebraCoaction

open _root_.RightComodule _root_.RightComodule.IsAlgebraCoaction

open SatakePackage

variable {k H A B S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [CommRing B]
  [Algebra k B] [CommRing S] [Algebra S A] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)
  {U : Subalgebra k B} (hU : P.IsStable (Subalgebra.toSubmodule U))

/-- The action on a stable subalgebra is free when the shear into the whole algebra reaches the
functions on the group. -/
theorem surjective_shear_restrict
    (hfree : ∀ h : H, ∃ z : U ⊗[k] U, Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft.comp U.val) (hP.algHom.comp U.val) z = (1 : B) ⊗ₜ[k] h) :
    Function.Surjective (hP.isAlgebraCoaction_restrict U hU).shear := by
  refine (hP.isAlgebraCoaction_restrict U hU).surjective_shear_of_adjoin (s := Set.univ)
    (Algebra.adjoin_univ k H) fun h _ ↦ ?_
  let j : U ⊗[k] H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.map U.val (AlgHom.id k H)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  have key : ∀ z : U ⊗[k] U, ∃ w, j ((hP.isAlgebraCoaction_restrict U hU).shear w) =
      Algebra.TensorProduct.productMap (Algebra.TensorProduct.includeLeft.comp U.val)
        (hP.algHom.comp U.val) z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp only [map_zero]⟩
    | tmul a b =>
      refine ⟨a ⊗ₜ b, ?_⟩
      rw [shear_tmul, map_mul, Algebra.TensorProduct.productMap_apply_tmul]
      exact congrArg (_ * ·) ((hP.isEquivariant_val U hU).apply b)
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨u + w, by simp only [map_add, hu, hw]⟩
  obtain ⟨z, hz⟩ := hfree h
  obtain ⟨w, hw⟩ := key z
  have h₁ : j (1 ⊗ₜ h) = 1 ⊗ₜ h := Algebra.TensorProduct.map_tmul ..
  exact ⟨w, hj ((hw.trans hz).trans h₁.symm)⟩

include hU in
/-- **A stable subalgebra on which translation is free is a torsor over its invariants**: it is
faithfully flat over them, and smooth when the group is. -/
theorem faithfullyFlat_and_smooth {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (e : U ≃+* A)
    (hinj : Function.Injective (algebraMap S A))
    (hinv : ∀ a : U, P.coact a = (a : B) ⊗ₜ[k] (1 : H) ↔ ∃ s, algebraMap S A s = e a)
    (hfree : ∀ h : H, ∃ z : U ⊗[k] U, Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft.comp U.val) (hP.algHom.comp U.val) z = (1 : B) ⊗ₜ[k] h) :
    Module.FaithfullyFlat S A ∧ (Algebra.Smooth k H → Algebra.Smooth S A) := by
  let : Algebra S U := (e.symm.toRingHom.comp (algebraMap S A)).toAlgebra
  let e' : U ≃ₐ[S] A := AlgEquiv.ofRingEquiv (f := e) fun s ↦ e.apply_symm_apply _
  have hQ := hP.isAlgebraCoaction_restrict U hU
  have hshear := hP.surjective_shear_restrict hU hfree
  have hinv' : ∀ a : U, a ∈ (hP.restrict U hU).invariants ↔ ∃ s : S, algebraMap S U s = a :=
    fun a ↦ by
      have hj : Function.Injective (Algebra.TensorProduct.map U.val (AlgHom.id k H)) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
      have h₁ : Algebra.TensorProduct.map U.val (AlgHom.id k H) ((hP.restrict U hU).coact a) =
          P.coact a := (hP.isEquivariant_val U hU).apply a
      have h₂ : Algebra.TensorProduct.map U.val (AlgHom.id k H) (a ⊗ₜ 1) = (a : B) ⊗ₜ 1 :=
        Algebra.TensorProduct.map_tmul ..
      rw [mem_invariants, ← hj.eq_iff, h₁, h₂, hinv]
      refine exists_congr fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (congrArg e.symm h).trans (e.symm_apply_apply a)
      · exact (e.apply_symm_apply _).symm.trans (congrArg e h)
  have hinj' : Function.Injective (algebraMap S U) := fun s s' h ↦ hinj (e.symm.injective h)
  have hflat : Module.FaithfullyFlat S U := hQ.faithfullyFlat_of_invariants hinv' hμ hshear hinj'
  refine ⟨Module.FaithfullyFlat.of_linearEquiv _ _ e'.symm.toLinearEquiv, fun _ ↦ ?_⟩
  have : Algebra.Smooth U (U ⊗[S] U) :=
    Algebra.Smooth.of_equiv (A := U ⊗[k] H) (B := U ⊗[S] U)
      (AlgEquiv.ofBijective _ (hQ.bijective_shearOver hinv' hμ hshear)).symm
  have : Algebra.Smooth S U := .of_smooth_tensorProduct_of_faithfullyFlat U
  exact Algebra.Smooth.of_equiv e'

end SatakePackage.RightComodule.IsAlgebraCoaction

open RightComodule

namespace SatakePackage.HopfAlgebra

open _root_.HopfAlgebra

open SatakePackage

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type*} [CommRing K]
  [Algebra k K] {S : Type*} [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]

/-- A subalgebra over `S`, read over `k`. -/
def toOrder (T : Subalgebra S (K ⊗[k] H)) : T.restrictScalars k ≃ₐ[k] T where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

namespace IsTorsorOrder

variable {T : Subalgebra S (K ⊗[k] H)} (hT : IsTorsorOrder T)

include hT

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

include hμ

omit hT in
/-- The base embeds in an order. -/
theorem injective_algebraMap (T : Subalgebra S (K ⊗[k] H)) [FaithfulSMul S K] :
    Function.Injective (algebraMap S T) := fun s s' h ↦ by
  have h' : algebraMap S (K ⊗[k] H) s = algebraMap S (K ⊗[k] H) s' := congrArg Subtype.val h
  simp only [Algebra.TensorProduct.algebraMap_apply] at h'
  have h'' := congrArg (legContract μ) h'
  simp only [legContract_tmul, hμ.map_one, one_smul] at h''
  exact FaithfulSMul.algebraMap_injective S K h''

/-- The functions fixed by translation in a torsor order are those of `S`. -/
theorem coact_eq_iff (t : K ⊗[k] H) (ht : t ∈ T) :
    (cofree k H K).coact t = t ⊗ₜ 1 ↔ ∃ s : S, algebraMap S (K ⊗[k] H) s = t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfix := (cofree k H K).reynolds_of_mem hμ (mem_invariants.mpr h)
    rw [reynolds_cofree hμ] at hfix
    obtain ⟨s, hs⟩ := hT.mem_range (legContract μ t) (hfix.symm ▸ ht)
    exact ⟨s, (Algebra.TensorProduct.algebraMap_apply s).trans (by rw [hs]; exact hfix)⟩
  · rintro ⟨s, rfl⟩
    rw [Algebra.TensorProduct.algebraMap_apply]
    exact cofree_coact_tmul_one _

/-- **A torsor order is a torsor**: faithfully flat, and smooth for a smooth group. -/
theorem faithfullyFlat_and_smooth [FaithfulSMul S K] :
    Module.FaithfullyFlat S T ∧ (Algebra.Smooth k H → Algebra.Smooth S T) :=
  (isAlgebraCoaction_cofree k H K).faithfullyFlat_and_smooth hT.isStable hμ
    (toOrder T).toRingEquiv (injective_algebraMap hμ T)
    (fun a ↦ (hT.coact_eq_iff hμ a.1 a.2).trans (exists_congr fun _ ↦
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)) hT.free

/-- **A torsor order is faithfully flat.** -/
theorem faithfullyFlat [FaithfulSMul S K] : Module.FaithfullyFlat S T :=
  (hT.faithfullyFlat_and_smooth hμ).1

/-- **A torsor order of a smooth group is smooth.** -/
theorem smooth [FaithfulSMul S K] [Algebra.Smooth k H] : Algebra.Smooth S T :=
  (hT.faithfullyFlat_and_smooth hμ).2 ‹_›

omit hμ in
/-- A torsor order generates all functions on the trivial torsor over `K`. -/
theorem adjoin_eq_top : Algebra.adjoin K (T : Set (K ⊗[k] H)) = ⊤ := by
  set U := Algebra.adjoin K (T : Set (K ⊗[k] H))
  -- forget the moving leg along the counit
  let E : K ⊗[k] H →ₐ[k] K := (Algebra.TensorProduct.rid k k K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.counitAlgHom k H))
  let Φ : (K ⊗[k] H) ⊗[k] H →ₐ[k] K ⊗[k] H := Algebra.TensorProduct.map E (AlgHom.id k H)
  have hΦ : ∀ y, Φ ((cofree k H K).coact y) = y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x h =>
      rw [← mul_one x, ← one_mul h, ← Algebra.TensorProduct.tmul_mul_tmul,
        (isAlgebraCoaction_cofree k H K).coact_mul, map_mul, cofree_coact_tmul_one,
        cofree_coact_one_tmul]
      have key : ∀ z : H ⊗[k] H, Φ (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (AlgHom.id k H) z) =
          1 ⊗ₜ TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [Φ, E, TensorProduct.smul_tmul']
        | add a b ha hb => simp only [map_add, ha, hb, tmul_add]
      rw [key, Coalgebra.rTensor_counit_comul]
      simp [Φ, E]
  have hΦU : ∀ z, Φ (orderShear T z) ∈ U := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [orderShear_tmul, map_mul, hΦ]
      refine mul_mem ?_ (Algebra.subset_adjoin (R := K) (show (b : K ⊗[k] H) ∈ T from b.2))
      have : Φ ((a : K ⊗[k] H) ⊗ₜ[k] (1 : H)) = E (a : K ⊗[k] H) ⊗ₜ 1 := by simp [Φ]
      rw [this]
      exact U.algebraMap_mem (E (a : K ⊗[k] H))
    | add u w hu hw => rw [map_add, map_add]; exact add_mem hu hw
  refine eq_top_iff.mpr fun a _ ↦ ?_
  induction a using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul x h =>
    have h1 : (1 : K) ⊗ₜ[k] h ∈ U := by
      obtain ⟨z, hz⟩ := hT.free h
      have h2 := hΦU z
      rw [show orderShear T z = (1 : K ⊗[k] H) ⊗ₜ[k] h from hz] at h2
      simpa [Φ] using h2
    rw [← mul_one x, ← smul_eq_mul x 1, ← smul_tmul' x (1 : K) h]
    exact U.smul_mem h1 x

omit hμ in
/-- Over a localisation every function on the trivial torsor has a denominator in `S`. -/
theorem exists_mul_mem (f : S) [IsLocalization.Away f K] (a : K ⊗[k] H) :
    ∃ N : ℕ, algebraMap S (K ⊗[k] H) f ^ N * a ∈ T := by
  have ha : a ∈ Algebra.adjoin K (T : Set (K ⊗[k] H)) := hT.adjoin_eq_top ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | algebraMap x =>
    obtain ⟨⟨s, ⟨_, N, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) x
    refine ⟨N, ?_⟩
    have : algebraMap S (K ⊗[k] H) f ^ N * algebraMap K (K ⊗[k] H) x =
        algebraMap S (K ⊗[k] H) s := by
      rw [← map_pow, IsScalarTower.algebraMap_apply S K, IsScalarTower.algebraMap_apply S K,
        ← map_mul, mul_comm]
      exact congrArg _ hs
    rw [this]
    exact T.algebraMap_mem s
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, ?_⟩
    rw [mul_add, pow_add, mul_right_comm, mul_assoc _ _ y]
    exact add_mem (mul_mem hM (pow_mem (T.algebraMap_mem f) N))
      (mul_mem (pow_mem (T.algebraMap_mem f) M) hN)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem hM hN

end IsTorsorOrder

end SatakePackage.HopfAlgebra

end
