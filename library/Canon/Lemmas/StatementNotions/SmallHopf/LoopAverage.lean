/-
Linear maps on the entries of a loop with values in the functions of its point.
-/
import Canon.Lemmas.Hopf.Radford
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# Point functionals of the loops of a surface

The matrix of a loop times an integral of the small quantum group has functions of the point of the
loop for entries.  This gives a linear map from the entries of the loop to the functions of its
point, the average.  Its contractions with further objects have all values at the identity that an
element of the small quantum group can have, since the integral generates the small quantum group
under contraction of its coproduct.

* `StatementNotions.SmallHopf.exists_isPointFunctional`: linear maps from families of matrices.
* `StatementNotions.SmallHopf.exists_isAverage`: the averages.
* `StatementNotions.SmallHopf.exists_isPointFunctional_counit`: the values at the identity.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization AffineGroup
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model
open scoped Coalgebra

noncomputable section

namespace StatementNotions.SmallHopf

section Contraction

variable {k U V W B : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Ring B] [Algebra k B]

/-- The last of three factors can be contracted first. -/
theorem contractRight_of_assoc (η : Module.Dual k (Module.End k W)) {y : Module.End k U ⊗[k] B}
    {N : Module.End k (V ⊗[k] W) ⊗[k] B} {M : Module.End k ((U ⊗[k] V) ⊗[k] W) ⊗[k] B}
    (h : EndIntertwines (TensorProduct.assoc k U V W).toLinearMap M
      (leftFactor (V ⊗[k] W) y * rightFactor U N)) :
    contractRight (U ⊗[k] V) B η M = leftFactor V y * rightFactor U (contractRight V B η N) := by
  let Ψ : ((U ⊗[k] V) ⊗[k] W →ₗ[k] U ⊗[k] (V ⊗[k] W)) →ₗ[k] Module.End k (U ⊗[k] V) :=
    contractSecond (U ⊗[k] V) (U ⊗[k] V) η ∘ₗ
      LinearMap.compRight k (TensorProduct.assoc k U V W).symm.toLinearMap
  have h1 (x) : Ψ.rTensor B (afterMap B (TensorProduct.assoc k U V W).toLinearMap x) =
      contractRight (U ⊗[k] V) B η x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      refine congrArg (· ⊗ₜ[k] b) (congrArg (contractSecond (U ⊗[k] V) (U ⊗[k] V) η) ?_)
      exact LinearMap.ext fun x => LinearEquiv.symm_apply_apply _ _
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← h1, h]
  clear h h1
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    induction N using TensorProduct.induction_on with
    | zero => simp
    | tmul S c =>
      obtain ⟨x, rfl⟩ := (homTensorHomEquiv k V W V W).surjective S
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f d =>
        rw [homTensorHomEquiv_apply, homTensorHomMap_apply, ChainFactorization.contractRight,
          LinearMap.rTensor_tmul, contractSecond_map]
        simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
        refine congrArg (· ⊗ₜ[k] (b * c)) ?_
        have h (f : V →ₗ[k] V) : Module.End.rTensorAlgHom k U V e *
            Module.End.lTensorAlgHom k V U f = TensorProduct.map e f :=
          LinearMap.rTensor_comp_lTensor _ _ _
        rw [h, TensorProduct.map_smul_right, ← contractSecond_map η]
        exact congrArg (contractSecond (U ⊗[k] V) (U ⊗[k] V) η) (TensorProduct.ext_threefold
          fun u v w => rfl)
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, mul_add, hx, hy]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The entries can be mapped before or after the contraction. -/
theorem map_contractRight {B' : Type*} [Ring B'] [Algebra k B'] (F : B →ₐ[k] B')
    (η : Module.Dual k (Module.End k W)) (M : Module.End k (U ⊗[k] W) ⊗[k] B) :
    Algebra.TensorProduct.map (AlgHom.id k _) F (contractRight U B η M) =
      contractRight U B' η (Algebra.TensorProduct.map (AlgHom.id k _) F M) :=
  LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ (contractSecond U U η) F.toLinearMap).trans
    (LinearMap.rTensor_comp_lTensor _ (contractSecond U U η) F.toLinearMap).symm) M

/-- The entries of a contracted product with a constant matrix. -/
theorem entriesOf_contractRight_mul_const (η : Module.Dual k (Module.End k W))
    (M : Module.End k (U ⊗[k] W) ⊗[k] B) (c : Module.End k (U ⊗[k] W))
    (ξ : Module.Dual k (Module.End k U)) :
    entriesOf (contractRight U B η (M * (c ⊗ₜ[k] 1))) ξ =
      entriesOf M (ξ ∘ₗ contractSecond U U η ∘ₗ LinearMap.mulRight k c) := by
  induction M using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [ChainFactorization.contractRight, entriesOf_tmul]
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]

/-- Every element of a finite-dimensional Hopf algebra is a contraction of the coproduct of a
nonzero integral. -/
theorem exists_lTensor_comul_eq {H : Type*} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {t : H} (ht : Hopf.IsLeftIntegral k t) (h0 : t ≠ 0) (h : H) :
    ∃ f : Module.Dual k H, TensorProduct.rid k H (f.lTensor H (Coalgebra.comul t)) = h := by
  obtain ⟨φ, hφ0, hφ⟩ := Hopf.exists_isLeftIntegralOn_ne_zero k H
  obtain ⟨x, rfl⟩ := (Hopf.antipode_bijective k H).2 h
  have hφt := hφ.apply_isLeftIntegral_ne_zero hφ0 ht h0
  refine ⟨(φ t)⁻¹ • φ ∘ₗ LinearMap.mulLeft k x, ?_⟩
  have hc := (ℛ k t).eq
  have h1 := Hopf.sum_leftIntegralOn_mul_leftIntegral hφ ht _ _ _ hc x
  rw [← hc]
  simp [← Finset.smul_sum, h1, hφt]

end Contraction

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- A function of the point of a loop is determined by its values. -/
theorem injective_invertedPoint (s : Loops g) :
    Function.Injective (invertedPoint G g s).hom := by
  let P : Points ℂ (ClassicalFunctions G) (ClassicalFunctions G) := Points.of (AlgHom.id ℂ _)
  obtain ⟨F, hF⟩ : ∃ F : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ClassicalFunctions G,
      Points.map F (invertedPoint G g s) = P := by
    rcases s with n | n
    · exact ⟨framedLift fun _ => P, map_framedLift_universalPoint _ _⟩
    · refine ⟨framedLift fun _ => P⁻¹, ?_⟩
      rw [invertedPoint, Sum.elim_inr, map_inv, map_framedLift_universalPoint, inv_inv]
  have h : F.comp (invertedPoint G g s).hom = AlgHom.id ℂ _ := congrArg Points.hom hF
  exact Function.LeftInverse.injective (g := F) fun x => DFunLike.congr_fun h x

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- The functions of the point of a loop go to entries of the loop. -/
theorem entriesOf_loopPoint_eq (p : Fin (2 * g)) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]
    (v : V.V) (φ : Module.Dual ℂ V.V) :
    entriesOf (loopPoint hq.1 Fr p V) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      Fr ((invertedPoint G g (placeEquiv p)).hom (ClassicalFunctions.coeff V v φ)) := by
  rw [← entriesOf_coeffMatrix_applyₗ, ← entriesOf_map, ← entriesOf_map]
  rfl

/-- A point-linear family of matrices whose entries are functions of the point of the loop gives a
point functional. -/
theorem exists_isPointFunctional (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) {p : Fin (2 * g)}
    {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g}
    (hZ : IsPointLinear hq.1 Fr p Z)
    (h : ∀ W, ∃ z : Module.End ℂ W.obj.V ⊗[ℂ] ClassicalFunctions G, Algebra.TensorProduct.map
      (AlgHom.id ℂ _) (Fr.comp (invertedPoint G g (placeEquiv p)).hom) z = Z W) :
    ∃ ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G, IsPointFunctional Fr (placeEquiv p) ψ ∧
      ∀ W ξ, Fr ((invertedPoint G g (placeEquiv p)).hom
        (ψ (entriesOf (loopMatrix D g (placeLoop (placeEquiv p)) W) ξ))) = entriesOf (Z W) ξ := by
  let Φ : ClassicalFunctions G →ₐ[ℂ] moduliAlgebra D g :=
    Fr.comp (invertedPoint G g (placeEquiv p)).hom
  have hΦ : Function.Injective Φ :=
    (injective_of_isFrobeniusMap hFr).comp (injective_invertedPoint _)
  choose z hz using h
  obtain ⟨ψ, hψ⟩ := exists_linearMap_of_natural (D := D) (orderedLoop_mem_positiveLoops p) (X := z)
    fun f => endIntertwines_of_injective hΦ (by rw [hz, hz]; exact hZ.natural f)
  have hψΦ (W ξ) : Φ (ψ (entriesOf (loopMatrix D g (orderedLoop p) W) ξ)) = entriesOf (Z W) ξ := by
    rw [hψ, ← entriesOf_map, hz]
  have hp : placeLoop (placeEquiv p) = orderedLoop p := (orderedLoop_eq_elim p).symm
  refine ⟨ψ, fun h x hx => ?_, fun W ξ => hp ▸ hψΦ W ξ⟩
  rw [hp] at hx
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  have hh : h ∈ Submodule.span ℂ (Set.range b) := b.span_eq.ge Submodule.mem_top
  change ψ (Φ h * x) = h * ψ x
  induction hh using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨i, rfl⟩ := hh
    obtain ⟨V, hV, v, φ, hi⟩ := hb i
    have h1 := (hZ.map_point_mul hD hFr (ψ := Φ.toLinearMap ∘ₗ ψ) hψΦ V
      (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) hx).2
    have h2 : entriesOf (loopPoint hq.1 Fr p V) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) = Φ (b i) :=
      (entriesOf_loopPoint_eq p V v φ).trans (congrArg Φ hi.symm)
    refine hΦ ((congrArg (fun c => Φ (ψ (c * x))) h2).symm.trans (h1.trans ?_))
    exact (congrArg (· * Φ (ψ x)) h2).trans (map_mul Φ _ _).symm
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add, add_mul, map_add, hy, hy', add_mul]
  | smul c y _ hy => rw [map_smul, smul_mul_assoc, map_smul, hy, smul_mul_assoc]

/-- The matrices of a loop times an element of the small quantum group are point-linear. -/
theorem isPointLinear_loopMatrix_mul (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) (p : Fin (2 * g)) (t : SmallHopf G q) :
    IsPointLinear hq.1 Fr p fun W => loopMatrix D g (orderedLoop p) W * (rep W t ⊗ₜ[ℂ] 1) := by
  simpa only [map_one, ← Algebra.TensorProduct.one_def, one_mul] using
    (isPointLinear_loopMatrix hq.1 hD hFr p).mul_rep hq.1 1 t

/-- **The averaged loops** are functions of the point of the loop. -/
theorem exists_isAverage (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) {t : SmallHopf G q} (ht : Hopf.IsLeftIntegral ℂ t)
    (s : Loops g) : ∃ ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G,
      IsPointFunctional Fr s ψ ∧ IsAverage Fr t s ψ := by
  obtain ⟨p, rfl⟩ := placeEquiv.surjective s
  obtain ⟨ψ, hψ, h⟩ := exists_isPointFunctional hD hFr (isPointLinear_loopMatrix_mul hD hFr p t)
    (exists_map_eq_loopMatrix_mul hFr ht p)
  have hp : placeLoop (placeEquiv p) = orderedLoop p := (orderedLoop_eq_elim p).symm
  exact ⟨ψ, hψ, fun W ξ => (h W ξ).trans (hp ▸ rfl)⟩

/-- A point-linear family can be contracted with another object. -/
theorem IsPointLinear.contractRight {B : Type*} [Ring B] [Algebra ℂ B]
    {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B} {p : Fin (2 * g)}
    {Z : ∀ W : FreeLusztigRep G ℂ q, Module.End ℂ W.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 π p Z) (P : FreeLusztigRep G ℂ q)
    (η : Module.Dual ℂ (Module.End ℂ P.obj.V)) :
    IsPointLinear hq.1 π p fun W =>
      ChainFactorization.contractRight W.obj.V B η (tensorValue Z W P) where
  natural f := (hZ.natural (f ▷ P)).contractRight η
  tensor V _ W := contractRight_of_assoc η
    ((hZ.natural (α_ (pullFree hq.1 V) W P).hom).trans (congrArg _ (hZ.tensor V (W ⊗ P))))

omit hq in
/-- The action on a tensor product, contracted on the second factor. -/
theorem contractSecond_rep (W P : FreeLusztigRep G ℂ q) (η : Module.Dual ℂ (Module.End ℂ P.obj.V))
    (t : SmallHopf G q) :
    contractSecond W.obj.V W.obj.V η (rep (ModuliGenerators.tensorObj W P) t) =
      rep W (TensorProduct.rid ℂ _
        ((η ∘ₗ (rep P).toLinearMap).lTensor _ (Coalgebra.comul t))) := by
  rw [rep_tensorObj]
  change contractSecond W.obj.V W.obj.V η (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep W) (rep P) (Coalgebra.comul t))) = _
  generalize Coalgebra.comul (R := ℂ) t = y
  induction y using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearEquiv.map_zero, map_zero (rep W),
      map_zero (Algebra.TensorProduct.map _ _), map_zero, LinearMap.map_zero]
  | tmul a b =>
    refine (contractSecond_map η (rep W a) (rep P b)).trans ?_
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The value at the identity of the entries of a loop. -/
theorem exists_functional_counit (hFr : IsFrobeniusMap D g Fr) (p : Fin (2 * g)) :
    ∃ χ : Module.Dual ℂ (moduliAlgebra D g),
      (∀ W ξ, χ (entriesOf (loopMatrix D g (orderedLoop p) W) ξ) = ξ 1) ∧
        ∀ f, χ (Fr ((invertedPoint G g (placeEquiv p)).hom f)) = Coalgebra.counit (R := ℂ) f := by
  obtain ⟨χ, hχ⟩ := exists_functional_loopMatrix (D := D) (orderedLoop_mem_positiveLoops p)
    (fun _ => 1) fun _ _ _ => rfl
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  refine ⟨χ, hχ, LinearMap.congr_fun
    (f := χ ∘ₗ (Fr.comp (invertedPoint G g (placeEquiv p)).hom).toLinearMap) (b.ext fun i => ?_)⟩
  obtain ⟨V, hV, v, φ, hi⟩ := hb i
  have h : Coalgebra.counit (R := ℂ) (ClassicalFunctions.coeff V v φ) = φ v :=
    congrArg (fun e : Module.End ℂ V.V => φ (e v)) (map_one V.ρ)
  rw [hi, h]
  refine (congrArg χ (entriesOf_loopPoint_eq p V v φ).symm).trans ?_
  rw [loopPoint_eq_loopMatrix hq.1 hFr]
  exact hχ _ _

/-- **Point functionals with given values at the identity**: those of the action of an element of
the small quantum group. -/
theorem exists_isPointFunctional_counit (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) (s : Loops g) (h : SmallHopf G q) :
    ∃ ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G, IsPointFunctional Fr s ψ ∧ ∀ W ξ,
      Coalgebra.counit (R := ℂ) (ψ (entriesOf (loopMatrix D g (placeLoop s) W) ξ)) =
        ξ (rep W h) := by
  obtain ⟨p, rfl⟩ := placeEquiv.surjective s
  obtain ⟨t, ht0, ht⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  obtain ⟨f, rfl⟩ := exists_lTensor_comul_eq ht ht0 h
  obtain ⟨r, hr⟩ := (rep P).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hP)
  obtain ⟨η, rfl⟩ : ∃ η : Module.Dual ℂ (Module.End ℂ P.obj.V), η ∘ₗ (rep P).toLinearMap = f :=
    ⟨f ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
  obtain ⟨ψ, hψ, h⟩ := exists_isPointFunctional hD hFr
    ((isPointLinear_loopMatrix_mul hD hFr p t).contractRight P η) fun W => by
      obtain ⟨z, hz⟩ := exists_map_eq_loopMatrix_mul hFr ht p (W ⊗ P)
      exact ⟨contractRight W.obj.V _ η z, (map_contractRight _ η z).trans (congrArg _ hz)⟩
  obtain ⟨χ, hχ, hχΦ⟩ := exists_functional_counit hFr p
  refine ⟨ψ, hψ, fun W ξ => ?_⟩
  rw [← hχΦ, h, ← contractSecond_rep]
  refine ((congrArg χ (entriesOf_contractRight_mul_const η _ _ ξ)).trans (hχ (W ⊗ P) _)).trans ?_
  exact congrArg (ξ ∘ₗ contractSecond W.obj.V W.obj.V η) (one_mul _)

end StatementNotions.SmallHopf

end
