import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootVectors
import Canon.Lemmas.SatakeTheory.VacuumChart.ExponentialPoint
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusAction
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightCohomology

/-!
# Products of exponentials of positive root vectors as points of the unipotent radical

The exponential of the derivation of an adjoint row of a positive root moves the section of the
bundle by a point of the one-parameter subgroup of the root. So a product of such exponentials is a
point of the unipotent radical, whose coordinates are triangular in the parameters.

## Main result

* `SatakeTheory.CoarseFunctor.exists_triangular`
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule PositiveGradedBialgebra BunUnipotent WithConv
open HopfAlgebra HopfAlgebra.BorelTorus
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The action of a vertical derivation at a section is determined on the image of a torsor. -/
theorem apply_eq_of_forall_map {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
    {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} (f : AffineTorsor.Hom ψ T T')
    {η : Module.End k T'}
    (hη : η ∈ verticalDerivations T') (x : T'.A →ₐ[B'] B') {ξ : WithConv (H →ₗ[k] k)} {e : B'}
    (h : ∀ a, x (η (f.toAlgHom a)) = e * x (T'.coaction.convAction ξ (f.toAlgHom a))) (a : T') :
    x (η a) = e * x (T'.coaction.convAction ξ a) := by
  induction a using f.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  | mul y a =>
    have h₁ : T'.coaction.convAction ξ (algebraMap B' T' y * f.toAlgHom a) =
        algebraMap B' T' y * T'.coaction.convAction ξ (f.toAlgHom a) :=
      ((T'.isAlgebraCoaction.isEquivariant_mulLeft (T'.isTorsor.isInvariantOver y)).convAction_apply
        ξ _).symm
    rw [h₁, hη.leibniz, hη.apply_algebraMap]
    simp only [AffineTorsor.Hom.id_toAlgHom, AlgHom.id_apply, LinearMap.zero_apply, map_zero,
      mul_zero, add_zero, map_mul, h, x.commutes]
    exact mul_left_comm _ _ _

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] [DecidableEq Λ] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} [P.radical.IsHopfIdeal k] {deg : Λ →+ ℤ} {I : Type u} [Fintype I]
  [DecidableEq I]
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {C : TwoChartCurve k} (t : Multiplicative Λ →* C.A) {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₀ : FamilyAlong P.torus T₀ U₀)
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition t))
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

omit [IsAddTorsionFree Λ] [Fintype I] [DecidableEq I] in
include hG hd in
/-- The weight line of a generator. -/
theorem exists_isWeightLine_dualVector (i : I) : ∃ l, IsWeightLine P.torus d (G.degree i)
    (b.repr (P.radicalTangent (G.dualVector hA i))) l := by
  have h {α : Λ} {ξ : PointDerivation k H} :
      ξ ∈ FDComod.weightSpace P.torus (adjointComodule k H) α ↔ ξ ∈ P.weightSpace α :=
    mem_weightSpace_adjointComodule_iff.trans P.mem_weightSpace_iff_forall_lie.symm
  exact exists_isWeightLine (M := adjointComodule k H) hd
    (P.radicalTangent_dualVector_ne_zero G hA i) (h.2 (P.radicalTangent_dualVector_mem G hA i))
    fun ξ hξ ↦ P.exists_smul_radicalTangent hG G hA i (h.1 hξ)

include hG hA in
/-- **Products of exponentials of positive root vectors are triangular points of the unipotent
radical**: if the rows of positive weights are a basis of the first cohomology of the positive part
of the adjoint bundle, the product of their exponentials moves the first section by a point of the
radical whose coordinates are triangular in the parameters. -/
theorem exists_triangular {r : ℕ} {χ : Fin r → Λ} (hχ : ∀ i, -χ i ∈ P.positiveRoots)
    (hχ₀ : ∀ i, χ i ≠ 0) {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0)) :
    ∃ (g : Fin r → I) (e : Fin r → C.A) (s : ∀ A : CommAlgCat.{u} k, (Fin r → A) →
        Points k (H ⧸ P.radical) (C.A ⊗[k] A)),
      (∀ i, G.degree (g i) = -χ i) ∧
      (∀ i, LinearIndependent k fun j : {j // g j = i} ↦ (LinearMap.range
        (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
          (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) ∧
      (∀ i, Submodule.span k (Set.range fun j : {j // g j = i} ↦ (LinearMap.range
        (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
          (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) = ⊤) ∧
      (∀ A, s A 0 = 1) ∧ (∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : Fin r → A),
        pointsMap k (H ⧸ P.radical) (Algebra.TensorProduct.map (.id k C.A) f.hom) (s A x) =
          s B fun i ↦ f (x i)) ∧
      (∀ (A : CommAlgCat.{u} k) (x x' : Fin r → A) (i : I),
        (∀ j, deg (G.degree (g j)) < deg (G.degree i) → x j = x' j) →
          G.coord (s A x) i - G.coord (s A x') i = ∑ j with g j = i, e j ⊗ₜ (x j - x' j)) ∧
      ∀ {T' : TwoChartTorsor H C (MvPolynomial (Fin r) k)}
        (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ T')
        {η : Fin r → nilpotentDerivations T'.P}
        (_ : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a))
        {γ : H →ₐ[k] MvPolynomial (Fin r) k ⊗[k] C.A} (F' : T'.Frame γ)
        (_ : ∀ a, F'.over₀ (j.map a) = Algebra.TensorProduct.map
          (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) (.id k C.A)
            (F₀.over₀ (r₀.hom.toAlgHom a))) (a : T'.P),
        F'.over₀ a = Algebra.TensorProduct.lift (F'.over₀.restrictScalars k)
          (((Algebra.TensorProduct.comm k C.A (MvPolynomial (Fin r) k)).toAlgHom.comp
            (pointHom (s (.of k (MvPolynomial (Fin r) k)) MvPolynomial.X))).comp
              (Ideal.Quotient.mkₐ k P.radical)) (fun _ _ ↦ .all _ _)
          (T'.P.coaction.coact ((paramWord (List.ofFn fun i ↦ (.X i, η i))).toAlgHom a)) := by
  classical
  have hc : FDComod.IsComatrix (k := k) d := isComatrix_of_coact (M := adjointComodule k H) hd
  choose l hl using exists_isWeightLine_dualVector hG G hA hd
  choose g hg hg' using fun i ↦ P.existsUnique_degree_eq hG G hA (hχ i)
  have hp (i : I) (j) : g j = i ↔ χ j = -G.degree i := by
    refine ⟨fun h ↦ by rw [← h, hg, neg_neg], fun h ↦ (hg' j i ?_).symm⟩
    simp only [h, neg_neg]
  have hb (i : I) := hbasis (-G.degree i) (by simpa using P.degree_mem_positiveRoots hG G hA i)
  let e' : Fin r → C.A := fun j ↦ overlapValue r₀ F₀ (l (g j)) (v j)
  refine ⟨g, fun j ↦ -e' j, fun A x ↦ (List.ofFn fun j ↦
    (rootPoint (G.curve hA (g j)) (e' j ⊗ₜ[k] x j))⁻¹).prod, hg, fun i ↦ ?_, fun i ↦ ?_,
    fun A ↦ ?_, fun f x ↦ ?_, fun A x x' i h ↦ ?_, ?_⟩
  · convert (hl i).linearIndependent_mkQ r₀ F₀ hc hv (hb i) (hp i) using 4 with j
    exact congrArg (fun i ↦ overlapValue r₀ F₀ (l i) (v j)) j.2
  · convert (hl i).span_mkQ r₀ F₀ hc hv (hb i) (hp i) using 6 with j
    exact congrArg (fun i ↦ overlapValue r₀ F₀ (l i) (v j)) j.2
  · refine List.prod_eq_one fun z hz ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
    rw [Pi.zero_apply, tmul_zero, G.rootPoint_curve_zero hA, inv_one]
  · rw [map_list_prod, List.map_ofFn]
    refine congrArg (fun z ↦ (List.ofFn z).prod) (funext fun j ↦ ?_)
    rw [Function.comp_apply, map_inv, pointsMap_rootPoint]
    rfl
  · refine (G.coord_prod_curve_sub hA g fun j hj ↦ by rw [h j hj]).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [neg_tmul, tmul_sub, neg_sub]
  · intro T' j η hη γ F' hF' a
    let x : T'.P →ₐ[k] MvPolynomial (Fin r) k ⊗[k] C.A := F'.over₀.restrictScalars k
    let c : C.A ⊗[k] MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k ⊗[k] C.A :=
      (Algebra.TensorProduct.comm k C.A (MvPolynomial (Fin r) k)).toAlgHom
    let δ (i : Fin r) : Points k H (MvPolynomial (Fin r) k ⊗[k] C.A) := pointsMap k H c
      (subgroupPoints P.radical (rootPoint (G.curve hA (g i)) (e' i ⊗ₜ[k] MvPolynomial.X i)))
    have h₁ (i : Fin r) : x.comp (expHom (scale (.X i ⊗ₜ 1) (η i))).toAlgHom =
        T'.P.isAlgebraCoaction.act x (δ i) := by
      have h₀ (a : T'.P) : x ((η i).1 a) = 1 ⊗ₜ[k] e' i * x (T'.P.coaction.convAction
          (toConv (PointDerivation.toForm k H (P.radicalTangent (G.dualVector hA (g i))))) a) := by
        refine apply_eq_of_forall_map j.homOverlap (η i).2.1 F'.over₀ (fun a ↦ ?_) a
        have h₂ := (hl (g i)).apply_adjointDerivation hd r₀.hom F₀.over₀
          (v := v i) ((hp (g i) i).1 rfl ▸ hv i) a
        have h₃ : rowValue r₀.hom F₀.over₀ (l (g i)) (v i) = 1 ⊗ₜ e' i :=
          ((Algebra.TensorProduct.lid k C.A).symm_apply_apply _).symm
        refine (congrArg F'.over₀ (hη i a)).trans ((hF' _).trans ?_)
        refine (congrArg _ h₂).trans ?_
        rw [map_mul, h₃, Algebra.TensorProduct.map_tmul, map_one, ← hF']
        exact congrArg (_ * F'.over₀ ·) (j.homOverlap.isEquivariant.convAction_apply _ _)
      refine (comp_expHom x (u := (G.curve hA (g i)).comp (Ideal.Quotient.mkₐ k P.radical))
        (ξ := toConv (PointDerivation.toForm k H (P.radicalTangent (G.dualVector hA (g i)))))
        (fun f n ↦ ?_) _ (e := .X i ⊗ₜ e' i) fun a ↦ ?_).trans ?_
      · rw [P.pow_toForm_radicalTangent]
        exact coeff_expCurve _ _ _ _
      · have h : x ((scale (.X i ⊗ₜ 1) (η i)).1 a) = (.X i ⊗ₜ 1) * x ((η i).1 a) := by
          refine (map_mul x _ _).trans (congrArg (· * _) (F'.over₀.commutes _))
        rw [h, h₀, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · refine congrArg (T'.P.isAlgebraCoaction.act x) (congrArg toConv (AlgHom.ext fun f ↦ ?_))
        exact Polynomial.aeval_algHom_apply c (e' i ⊗ₜ[k] MvPolynomial.X i) _
    have h₂ := act_comp_expWord x (List.finRange r) h₁
    have h₃ : ((List.finRange r).map fun i ↦ (δ i)⁻¹).prod = pointsMap k H c
        (subgroupPoints P.radical (List.ofFn fun i ↦
          (rootPoint (G.curve hA (g i)) (e' i ⊗ₜ[k] MvPolynomial.X i))⁻¹).prod) := by
      rw [map_list_prod, map_list_prod, List.ofFn_eq_map, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
      simp only [Function.comp_apply, map_inv, δ]
    rw [h₃, ← T'.P.isAlgebraCoaction.act_comp_of_isEquivariant T'.P.isAlgebraCoaction
      (expWord _).isEquivariant] at h₂
    have h₄ : paramWord (List.ofFn fun i ↦ (MvPolynomial.X i, η i)) =
        expWord ((List.finRange r).map fun i ↦ (.X i ⊗ₜ 1, η i)) := by
      rw [paramWord, List.ofFn_eq_map, List.map_map]
      rfl
    rw [h₄]
    exact (DFunLike.congr_fun h₂ a).symm

end SatakeTheory.CoarseFunctor
