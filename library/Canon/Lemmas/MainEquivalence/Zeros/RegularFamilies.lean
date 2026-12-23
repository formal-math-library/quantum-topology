import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Canon.Lemmas.MainEquivalence.Zeros.FiniteZeros
import Canon.Lemmas.MainEquivalence.Zeros.IdealQuotient

/-!
# Regular equations on a family of curves

Let a locally principal ideal on a family of smooth projective curves, over any base, be not zero on
the geometric fibres.  Then its local equations are not zero divisors.

The functions on a product of affine open sets are a free module over those on the base.  If the
ideal kills a function `g`, let `I` be the ideal of the coordinates of `g`.  If `I` is not zero, it
has a nonzero map to a residue field of the base, and this gives a nonzero function on a fibre that
the ideal kills; but the fibre is integral.

## Main results

* `MainEquivalence.eq_zero_of_forall_isMaximal`: zero functions of free algebras.
* `MainEquivalence.hasRegularEquations_of_comap_ne_bot`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands ClassicalLanglands.Picard DetCohomology
open scoped TensorProduct

namespace MainEquivalence

section Algebra

/-- A finitely generated module that is not zero has a nonzero map to a residue field. -/
theorem exists_residueField_map {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Nontrivial M] :
    ∃ (m : Ideal A) (_ : m.IsMaximal) (φ : M →ₗ[A] A ⧸ m), Function.Surjective φ := by
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A M)).resolve_left bot_ne_top
  have := isSimpleModule_iff_isCoatom.2 hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  exact ⟨m, hm, e.toLinearMap ∘ₗ N.mkQ, e.surjective.comp N.mkQ_surjective⟩

/-- A function of a free algebra is zero if for each maximal ideal of the base some function that is
regular on the fibre kills it. -/
theorem eq_zero_of_forall_isMaximal {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] {g : B} (h : ∀ m : Ideal A, m.IsMaximal → ∃ e : B, e * g = 0 ∧
      IsSMulRegular (B ⊗[A] (A ⧸ m)) e) : g = 0 := by
  classical
  let b := Module.Free.chooseBasis A B
  let I : Ideal A := Ideal.span (b.repr g '' (b.repr g).support)
  have hI (i) : b.repr g i ∈ I := by
    by_cases hi : i ∈ (b.repr g).support
    · exact Ideal.subset_span ⟨i, hi, rfl⟩
    · simp [Finsupp.notMem_support_iff.1 hi]
  by_contra hg
  have : Module.Finite A I := Module.Finite.iff_fg.2
    ⟨(b.repr g).support.image (b.repr g), by rw [Finset.coe_image]⟩
  obtain ⟨j, hj⟩ : ∃ j, b.repr g j ≠ 0 := by
    by_contra! h
    exact hg (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have : Nontrivial I := ⟨⟨b.repr g j, hI j⟩, 0, fun h => hj (congrArg Subtype.val h)⟩
  obtain ⟨m, hm, φ, hφ⟩ := exists_residueField_map (A := A) (M := I)
  obtain ⟨e, he, hreg⟩ := h m hm
  let c := Finsupp.onFinset (b.repr g).support (fun i => (⟨b.repr g i, hI i⟩ : I)) fun i hi =>
    Finsupp.mem_support_iff.2 fun h => hi (Subtype.ext h)
  let x : B ⊗[A] I := (TensorProduct.equivFinsuppOfBasisLeft b).symm c
  have hx₀ {N : Type _} [AddCommGroup N] [Module A N] (ψ : I →ₗ[A] N) :
      ψ.baseChange B x = c.sum fun i n => b i ⊗ₜ ψ n := by
    simp [x, Finsupp.sum]
  let r := TensorProduct.AlgebraTensorModule.rid A B B
  have hr : r (I.subtype.baseChange B x) = g := by
    rw [hx₀, Finsupp.onFinset_sum _ fun i => by rw [map_zero, TensorProduct.tmul_zero], map_sum]
    refine Eq.trans ?_ (b.linearCombination_repr g)
    simp [r, Finsupp.sum, Finsupp.linearCombination_apply]
  have hx : e • x = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := B) I.subtype
      I.subtype_injective (r.injective ?_)
    change r (I.subtype.baseChange B (e • x)) = r (I.subtype.baseChange B 0)
    rw [map_smul, map_smul, hr, map_zero, map_zero]
    exact he
  have h₀ : φ.baseChange B x = 0 := hreg.right_eq_zero_of_smul (by rw [← map_smul, hx, map_zero])
  rw [hx₀] at h₀
  have h₁ := TensorProduct.sum_tmul_basis_left_eq_zero b (c.mapRange φ φ.map_zero) (by
    rwa [Finsupp.sum_mapRange_index fun i => TensorProduct.tmul_zero _ _])
  have h₂ : I ≤ (LinearMap.ker φ).map I.subtype := Submodule.span_le.2 (by
    rintro _ ⟨i, -, rfl⟩
    exact ⟨⟨_, hI i⟩, DFunLike.congr_fun h₁ i, rfl⟩)
  obtain ⟨y, hy⟩ := hφ 1
  obtain ⟨z, hz, h⟩ := h₂ y.2
  rw [← show z = y from Subtype.ext h, LinearMap.mem_ker.1 hz] at hy
  exact zero_ne_one hy

/-- A function is regular on the fibre at a maximal ideal if it is not zero after a change of the
base over this ideal to a domain. -/
theorem isSMulRegular_tensor_quotient {A B K B' : Type*} [CommRing A] [CommRing B] [CommRing K]
    [CommRing B'] [Algebra A B] [Algebra A K] [Algebra A B'] [Algebra K B'] [Algebra B B']
    [IsScalarTower A K B'] [IsScalarTower A B B'] [Algebra.IsPushout A B K B'] [Module.Flat A B]
    [Nontrivial K] [IsDomain B'] {m : Ideal A} [m.IsMaximal] (hm : m ≤ RingHom.ker (algebraMap A K))
    {e : B} (he : algebraMap B B' e ≠ 0) : IsSMulRegular (B ⊗[A] (A ⧸ m)) e := by
  let := Ideal.Quotient.field m
  let ψ : A ⧸ m →ₗ[A] K := m.liftQ (Algebra.linearMap A K) hm
  have hψ : Function.Injective ψ :=
    (Ideal.Quotient.lift m (algebraMap A K) fun a ha => hm ha).injective
  let j : B ⊗[A] (A ⧸ m) →ₗ[B] B' :=
    (Algebra.IsPushout.equiv A B K B').toLinearEquiv.toLinearMap ∘ₗ ψ.baseChange B
  have hj : Function.Injective j := (Algebra.IsPushout.equiv A B K B').injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := B) ψ hψ)
  intro x y hxy
  refine hj (mul_left_cancel₀ he ?_)
  rw [← Algebra.smul_def, ← Algebra.smul_def, ← map_smul, ← map_smul]
  exact congrArg j hxy

end Algebra

/-- The ideal sheaf of an integral scheme that vanishes on an open set is zero. -/
theorem eq_bot_of_ideal_eq_bot {Y : Scheme.{u}} [IsIntegral Y] {I : Y.IdealSheafData}
    {V : Y.affineOpens} (hV : (V.1 : Set Y).Nonempty) (h : I.ideal V = ⊥) : I = ⊥ := by
  refine Scheme.IdealSheafData.support_eq_top_iff.1 (SetLike.coe_injective ?_)
  have hVI : (V.1 : Set Y) ⊆ I.support := fun y hy => by
    have := (I.coe_support_inter V).ge ⟨?_, hy⟩
    · exact this.1
    · rw [h]
      simp
  exact Set.eq_univ_of_univ_subset ((V.1.isOpen.dense hV).closure_eq.ge.trans
    (I.support.isClosed.closure_subset_iff.2 hVI))

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {J : (Limits.pullback X.hom S.hom).IdealSheafData}

variable (X) in
/-- A smooth projective curve is integral over all fields. -/
theorem isIntegral_tensor_field (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    IsIntegral (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have := C.isSmoothProjectiveCurve_snd K
  have := this.connectedSpace
  have h := CurveBridge.isIntegral_of_connected (snd X (specOver k K)).left
  exact h

/-- A function on a product of affine open sets is zero if the ideal kills it. -/
theorem eq_zero_of_ideal_mul_eq_zero (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        J.comap (X ◁ y).left ≠ ⊥) {U : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : (U : Set X.left).Nonempty) {W : S.left.Opens}
    (hW : IsAffineOpen W) {g : Γ(Total X.hom S, box X.hom S U W)}
    (hg : ∀ e ∈ J.ideal ⟨box X.hom S U W, isAffineOpen_box hU hW⟩, e * g = 0) : g = 0 := by
  let := boxAlgebra (f := X.hom) (S := S) U W
  have := free_box (f := X.hom) (S := S) hU hW
  refine eq_zero_of_forall_isMaximal (A := Γ(S.left, W)) fun m hm => ?_
  obtain ⟨K, _, _, b, y, hy⟩ := S.exists_geometricPoint (hW.fromSpec ⟨m, hm.isPrime⟩)
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = b := ⟨_, Spec.map_preimage b⟩
  let := φ.hom.toAlgebra
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (Spec.map φ)
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of K)))
  have : IsIntegral T.left := inferInstanceAs (IsIntegral (Spec (.of K)))
  have hT : (⊤ : T.left.Opens) ≤ y.left ⁻¹ᵁ W := fun p _ => by
    obtain rfl : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    change y.left _ ∈ W
    rw [hy]
    exact hW.range_fromSpec.le ⟨_, rfl⟩
  have hp := isPushout_box (f := X.hom) (U := U) y hU hW (isAffineOpen_top T.left) hT
  let y' := (totalMap X.hom y).appLE (box X.hom S U W) (box X.hom T U ⊤)
    (box_le_preimage_totalMap y U hT)
  let q := (Limits.pullback.snd X.hom T.hom).appLE ⊤ (box X.hom T U ⊤) (box_le_preimage U ⊤)
  let := (y.left.appLE W ⊤ hT).hom.toAlgebra
  let := y'.hom.toAlgebra
  let := q.hom.toAlgebra
  let := (y'.hom.comp (algebraMap Γ(S.left, W) Γ(Total X.hom S, box X.hom S U W))).toAlgebra
  have : IsScalarTower Γ(S.left, W) Γ(Total X.hom S, box X.hom S U W)
    Γ(Total X.hom T, box X.hom T U ⊤) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S.left, W) Γ(T.left, ⊤) Γ(Total X.hom T, box X.hom T U ⊤) :=
    .of_algebraMap_eq fun c => ConcreteCategory.congr_hom hp.w c
  have : Algebra.IsPushout Γ(S.left, W) Γ(Total X.hom S, box X.hom S U W) Γ(T.left, ⊤)
    Γ(Total X.hom T, box X.hom T U ⊤) := CommRingCat.isPushout_iff_isPushout.1 hp
  have hT' : (⊤ : T.left.Opens) ≠ ⊥ := top_ne_bot
  have hne : (box X.hom T U ⊤ : Set (Total X.hom T)).Nonempty := by
    obtain ⟨x, hx⟩ := hU'
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom) (g := T.hom) x
      (IsLocalRing.closedPoint K) (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    exact ⟨z, show _ ∈ U from hz ▸ hx, trivial⟩
  have : Nonempty (box X.hom T U ⊤) := hne.to_subtype
  have : IsIntegral (Total X.hom T) := isIntegral_tensor_field X K
  have hker : m ≤ RingHom.ker (algebraMap Γ(S.left, W) Γ(T.left, ⊤)) := fun a ha => by
    refine (basicOpen_eq_bot_iff _).1 ((Scheme.basicOpen_appLE y.left ⊤ W hT a).trans
      (eq_bot_iff.2 fun p hp => ?_))
    obtain rfl : p = IsLocalRing.closedPoint K := Subsingleton.elim (α := T.left) _ _
    have h₁ : hW.fromSpec ⟨m, hm.isPrime⟩ ∈ S.left.basicOpen a := hy ▸ hp.2
    have h₂ := (hW.fromSpec_preimage_basicOpen a).le h₁
    exact h₂ ha
  obtain ⟨e, he, he'⟩ : ∃ e ∈ J.ideal ⟨box X.hom S U W, isAffineOpen_box hU hW⟩, y' e ≠ 0 := by
    by_contra! h'
    have h₁ : J.comap (totalMap X.hom y) = ⊥ := eq_bot_of_ideal_eq_bot
      (V := ⟨_, isAffineOpen_box hU (isAffineOpen_top T.left)⟩) hne ?_
    · exact h K y h₁
    · rw [Scheme.IdealSheafData.ideal_comap_eq_map J _ ⟨_, isAffineOpen_box hU hW⟩ _
        (box_le_preimage_totalMap y U hT), Ideal.map_eq_bot_iff_le_ker]
      exact h'
  exact ⟨e, hg e he, isSMulRegular_tensor_quotient hker he'⟩

/-- **A locally principal ideal on a family of curves that is not zero on the fibres** has regular
equations. -/
theorem hasRegularEquations_of_comap_ne_bot (hJ : IsLocallyPrincipal J)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        J.comap (X ◁ y).left ≠ ⊥) : HasRegularEquations J := by
  have hfg : ∀ V, (J.ideal V).FG := fg_ideal fun z => by
    obtain ⟨U, hz, ⟨a, ha⟩⟩ := hJ z
    exact ⟨U, hz, ha ▸ ⟨{a}, by simp⟩⟩
  have hann : idealQuotient hfg ⊥ = ⊥ := by
    choose U hU hzU _ using fun z : Total X.hom S =>
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (Limits.pullback.fst X.hom S.hom) z) trivial
    choose W hW hzW _ using fun z : Total X.hom S =>
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := (Limits.pullback.snd X.hom S.hom) z) trivial
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun z => ⟨box X.hom S (U z) (W z), isAffineOpen_box (hU z) (hW z)⟩)
      (top_le_iff.1 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hzU z, hzW z⟩) fun z => ?_
    refine eq_bot_iff.2 fun g hg => eq_zero_of_ideal_mul_eq_zero h (hU z) ⟨_, hzU z⟩ (hW z)
      fun e he => ?_
    exact (mul_comm _ _).trans (Submodule.mem_colon.1 hg e he)
  intro z
  obtain ⟨W, hzW, ⟨a, ha⟩⟩ := hJ z
  refine ⟨W.1, hzW, fun V hV => ?_⟩
  have h₁ := J.map_ideal (U := V) (V := W) hV
  rw [ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton] at h₁
  refine ⟨_, fun b c hbc => sub_eq_zero.1 ?_, h₁.symm⟩
  have h₂ : b - c ∈ (idealQuotient hfg ⊥).ideal V := Submodule.mem_colon.2 fun e he => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 (h₁.ge he)
    rw [smul_eq_mul, mul_left_comm, sub_mul, mul_comm b, mul_comm c]
    exact (mul_eq_zero_of_right d (sub_eq_zero.2 hbc))
  rwa [hann] at h₂

end MainEquivalence

end
