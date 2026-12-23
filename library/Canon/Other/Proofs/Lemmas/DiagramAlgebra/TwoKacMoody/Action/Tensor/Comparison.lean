import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.OneColour
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The comparison of one colour on a tensor product

On linear presheaves, seen at an argument `N`, the action on the values is the action at the value
`M N` and the action on the arguments is, up to a sign, the action at `N` read backwards. If the
dots of the values are nilpotent and those of the arguments are killed by polynomials with
invertible constant term, the comparison of the sum at index `n₁ - n₂` is bijective as soon as the
two comparisons, of indices `n₁` and `n₂`, have inverses.

## Main statements

* `Canon.TwoKacMoody.Action.bijective_comparisonMap_tensor`: this criterion.
-/

noncomputable section

open CategoryTheory Opposite Polynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex ComparisonLattice

universe u v₁ v₂ w₁ w₂ z

/-- A polynomial that kills `a` kills `b` when a linear map sends the powers of `a` to those of
`b`. -/
lemma aeval_eq_zero_of_map_pow {k : Type*} [CommRing k] {R S : Type*} [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (φ : R →ₗ[k] S) {a : R} {b : S} (h : ∀ n : ℕ, φ (a ^ n) = b ^ n)
    {Z : k[X]} (hZ : aeval a Z = 0) : aeval b Z = 0 := by
  rw [aeval_eq_sum_range] at hZ ⊢
  simpa [map_sum, h] using congrArg φ hZ

variable {k : Type z} [Field k] {C₁ : Type v₁} [Category.{w₁} C₁] [Preadditive C₁]
  [Linear k C₁] {C₂ : Type v₂} [Category.{w₂} C₂] [Preadditive C₂] [Linear k C₂] {I : Type u}

/-- A linear functor keeps the relations of an endomorphism. -/
lemma aeval_map_eq_zero (F : C₁ ⥤ C₁) [F.Additive] [F.Linear k] {P : C₁} {f : End P} {Z : k[X]}
    (h : aeval f Z = 0) : aeval (End.of (F.map (End.asHom f))) Z = 0 :=
  aeval_eq_zero_of_map_pow (F.mapLinearMap k (X := P) (Y := P))
    (fun n => map_pow (F.mapEnd P) f n) h

/-- A linear presheaf keeps the relations of an endomorphism of an argument. -/
lemma aeval_map_op_eq_zero (M : LinearPresheaf k C₂ C₁) {N : C₂} {f : End N} {Z : k[X]}
    (h : aeval f Z = 0) : aeval (End.of (M.obj.map (End.asHom f).op)) Z = 0 :=
  aeval_eq_zero_of_map_pow (R := End N) (S := End (M.obj.obj (op N)))
    { toFun := fun g => M.obj.map (End.asHom g).op
      map_add' := fun _ _ => M.obj.map_add
      map_smul' := fun r g => M.map_op_smul g r }
    (fun n => by
      induction n with
      | zero => exact M.obj.map_id _
      | succ n ih =>
        show M.obj.map (End.asHom (f ^ (n + 1))).op = _
        rw [pow_succ, pow_succ', ← ih]
        exact M.obj.map_comp _ _)
    h

variable {A₁ : Action k C₁ I} {A₂ : Action k C₂ I} {Q : I → I → MvPolynomial (Fin 2) k}
  (M : LinearPresheaf k C₂ C₁) (N : C₂) (i : I)

/-- The comparisons on the arguments are, up to sign, those of the arguments read backwards. -/
lemma preAction_sigma_app (i j : I) :
    ((preAction C₁ A₂).sigma i j M).hom.app (op N) =
      (KLR.crossSign j i : k) • M.obj.map (A₂.sigma i j N).op := by
  show M.obj.map ((A₂.G (neg j)).map ((A₂.G (pos i)).map (A₂.counitApp j N))).op ≫
    ((KLR.crossSign j i : k) • M.obj.map ((A₂.G (neg j)).map
      (A₂.crossApp j i ((A₂.G (neg j)).obj N))).op) ≫
        M.obj.map (A₂.unitApp j ((A₂.G (pos i)).obj ((A₂.G (neg j)).obj N))).op = _
  rw [Linear.smul_comp, Linear.comp_smul, M.map_op_comp, M.map_op_comp, Category.assoc]
  rfl

/-- The dotted counits on the arguments are the dotted units read backwards. -/
lemma preAction_dottedCounit_app (m : ℕ) :
    ((preAction C₁ A₂).dottedCounit i m M).hom.app (op N) =
      M.obj.map (A₂.dottedUnit i m N).op :=
  (congrArg (· ≫ M.obj.map (A₂.unitApp i N).op)
    (preAction_dotPow_app C₁ A₂ i m (((preAction C₁ A₂).G (neg i)).obj M) N)).trans
      (M.map_op_comp _ _)

/-- The dotted units on the arguments are the dotted counits read backwards. -/
lemma preAction_dottedUnit_app (m : ℕ) :
    ((preAction C₁ A₂).dottedUnit i m M).hom.app (op N) =
      M.obj.map (A₂.dottedCounit i m N).op :=
  (congrArg (M.obj.map (A₂.counitApp i N).op ≫ ·)
    (preAction_dotPow_app C₁ A₂ i m M ((A₂.G (neg i)).obj N))).trans (M.map_op_comp _ _)

/-- An inverse for the arguments inverts the comparison read backwards, of opposite index. -/
theorem IsInverse.bijective_comparisonMap_preAction {n : ℤ} {e : A₂.Entries i N}
    (h : IsInverse n e) (T : C₁) :
    Function.Bijective
      ((preAction C₁ A₂).comparisonMap (LinearPresheaf.eval k C₂ C₁ N) (-n) i M T) := by
  rw [show ⇑((preAction C₁ A₂).comparisonMap (LinearPresheaf.eval k C₂ C₁ N) (-n) i M T) = _ from
    funext fun p => comparisonMap_apply _ _ (-n) i M T p.1 p.2]
  have hz : ∀ P P' : C₂, M.obj.map (0 : P ⟶ P').op = 0 := fun P P' => M.obj.map_zero _ _
  have hsum : ∀ {P P' : C₂} (s : Finset ℕ) (f : ℕ → (P ⟶ P')),
      ∑ m ∈ s, M.obj.map (f m).op = M.obj.map (∑ m ∈ s, f m).op :=
    fun s f => (M.map_op_sum s f).symm
  refine bijective_of_inverse T (w := -M.obj.map e.crossInv.op)
    (c := fun m => ((preAction C₁ A₂).dottedCounit i m M).hom.app (op N))
    (d := fun m => ((preAction C₁ A₂).dottedUnit i m M).hom.app (op N))
    (cup := fun m => M.obj.map (e.capInv m).op) (cap := fun m => M.obj.map (e.cupInv m).op)
    ?_ ?_ (fun m hm => ?_) (fun m hm => ?_) (fun m l hm hl => ?_) (fun m hm => ?_)
    (fun m hm => ?_) fun m l hm hl => ?_
  all_goals
    simp only [LinearPresheaf.eval, Functor.comp_map, ObjectProperty.ι_map, evaluation_obj_map,
      preAction_sigma_app, KLR.crossSign_self, neg_one_smul, preAction_dottedCounit_app,
      preAction_dottedUnit_app,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, neg_eq_zero, M.map_op_comp]
  · rw [hsum, ← M.obj.map_add, ← op_add, h.inv_hom]
    exact M.obj.map_id _
  · rw [hsum, ← M.obj.map_add, ← op_add, h.hom_inv]
    exact M.obj.map_id _
  · exact (congrArg (M.obj.map ·.op) (h.unit_crossInv m (by omega))).trans (hz _ _)
  · exact (congrArg (M.obj.map ·.op) (h.sigma_capInv m (by omega))).trans (hz _ _)
  · rw [h.unit_capInv l m (by omega) (by omega)]
    split_ifs with h₁ h₂ h₂
    exacts [M.obj.map_id _, absurd h₁.symm h₂, absurd h₂.symm h₁, hz _ _]
  · exact (congrArg (M.obj.map ·.op) (h.crossInv_counit m (by omega))).trans (hz _ _)
  · exact (congrArg (M.obj.map ·.op) (h.cupInv_sigma m (by omega))).trans (hz _ _)
  · rw [h.cupInv_counit l m (by omega) (by omega)]
    split_ifs with h₁ h₂ h₂
    exacts [M.obj.map_id _, absurd h₁.symm h₂, absurd h₂.symm h₁, hz _ _]

/-- Every endomorphism of the value lifts to the comparison datum of the values. -/
lemma homDatum_postAction_lifts (hA : (postAction C₂ A₁).IsQuiverHecke Q) :
    ((postAction C₂ A₁).homDatum (LinearPresheaf.eval k C₂ C₁ N) hA i M).Lifts := fun φ =>
  ⟨(A₁.G (pos i)).map ((A₁.G (neg i)).map φ), (A₁.G (neg i)).map ((A₁.G (pos i)).map φ),
    A₁.sigma_naturality i i φ, A₁.counitApp_naturality i φ, A₁.unitApp_naturality i φ,
    (A₁.dot i).naturality _,
    ((A₁.G (neg i)).map_comp _ _).symm.trans
      ((congrArg (A₁.G (neg i)).map ((A₁.dot i).naturality φ)).trans
        ((A₁.G (neg i)).map_comp _ _))⟩

/-- Some power of `X` of at least a given degree kills the dots at three objects. -/
lemma exists_X_pow_annihilates (hnil : ∀ P : C₁, IsNilpotent (End.of ((A₁.dot i).app P)))
    (P : Fin 3 → C₁) (d : ℕ) : ∃ e : ℕ, d ≤ e ∧ ∀ l,
      aeval (End.of ((A₁.dot i).app (P l))) ((Polynomial.X : k[X]) ^ e) = 0 := by
  choose e he using fun l => hnil (P l)
  refine ⟨d + ∑ l, e l, Nat.le_add_right _ _, fun l => ?_⟩
  rw [map_pow, aeval_X]
  exact pow_eq_zero_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (e j))
    (Finset.mem_univ l)).trans (Nat.le_add_left _ _)) (he l)

/-- The comparison of one colour of the sum at `N` is bijective. -/
theorem bijective_comparisonMap_tensor [∀ P P' : C₁, FiniteDimensional k (P ⟶ P')]
    {X : MixedCrossings (postAction C₂ A₁) (preAction C₁ A₂)} (hX : IsMixing Q X)
    {S : Action k (LinearPresheaf k C₂ C₁) I} (T : Blocks X S)
    (hA : A₁.IsQuiverHecke Q) (hB : A₂.IsQuiverHecke Q)
    (hQ : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)
    (hnil : ∀ P : C₁, IsNilpotent (End.of ((A₁.dot i).app P)))
    (hann : ∀ P : C₂, ∃ ψ : k[X], ψ.Monic ∧ ψ.coeff 0 ≠ 0 ∧
      aeval (End.of ((A₂.dot i).app P)) ψ = 0)
    (h₁₂ : IsIso (X.mate i i M)) (h₂₁ : IsIso (X.symm.mate i i M))
    {n₁ n₂ : ℤ} {e₁ : A₁.Entries i (M.obj.obj (op N))} (he₁ : IsInverse n₁ e₁)
    {e₂ : A₂.Entries i N} (he₂ : IsInverse n₂ e₂) (W : C₁) :
    Function.Bijective
      (S.comparisonMap (LinearPresheaf.eval k C₂ C₁ N) (n₁ + -n₂) i M W) := by
  set Φ := LinearPresheaf.eval k C₂ C₁ N
  have hA' := hA.postAction (C₂ := C₂)
  have hB' := hB.preAction (C₁ := C₁) hQ
  -- annihilators
  obtain ⟨e, hd, he⟩ := exists_X_pow_annihilates i hnil
    ![(A₁.G (neg i)).obj (M.obj.obj (op N)), M.obj.obj (op N),
      (A₁.G (neg i)).obj (M.obj.obj (op ((A₂.G (pos i)).obj ((A₂.G (neg i)).obj N))))]
    n₁.natAbs
  obtain ⟨ψ, hψ, hψ₀, hψN⟩ := hann N
  obtain ⟨χ, hχ, hχ₀, hχN⟩ := hann ((A₂.G (neg i)).obj N)
  set Z₂ : k[X] := ψ * χ * (Polynomial.X - C 1) ^ n₂.natAbs with hZ₂
  have hm₂ : Z₂.Monic := (hψ.mul hχ).mul ((monic_X_sub_C 1).pow _)
  have hd₂ : (-n₂).natAbs ≤ Z₂.natDegree := by
    rw [hZ₂, (hψ.mul hχ).natDegree_mul ((monic_X_sub_C 1).pow _), natDegree_pow,
      natDegree_X_sub_C]
    omega
  have hcop : IsCoprime ((Polynomial.X : k[X]) ^ e) Z₂ := by
    refine IsCoprime.pow_left
      ((Polynomial.irreducible_X (R := k)).coprime_iff_not_dvd.2 fun h => ?_)
    rw [X_dvd_iff, hZ₂, mul_coeff_zero, mul_coeff_zero] at h
    simp [coeff_zero_eq_eval_zero] at h hψ₀ hχ₀
    exact h.elim hψ₀ hχ₀
  have kill₁ : ∀ {P : C₂} {f : End P}, aeval f ψ = 0 → aeval f Z₂ = 0 := fun h => by
    rw [hZ₂, map_mul, map_mul, h, zero_mul, zero_mul]
  have kill₂ : ∀ {P : C₂} {f : End P}, aeval f χ = 0 → aeval f Z₂ = 0 := fun {_ f} h => by
    rw [hZ₂, mul_comm ψ, map_mul, map_mul, h, zero_mul, zero_mul]
  have yN : aeval (End.of ((A₂.G (neg i)).map ((A₂.dot i).app N))) Z₂ = 0 :=
    aeval_eq_zero_of_map_pow ((A₂.G (neg i)).mapLinearMap k)
      (fun n => map_pow ((A₂.G (neg i)).mapEnd _) (End.of ((A₂.dot i).app N)) n) (kill₁ hψN)
  have xN : aeval (End.of ((A₂.dot i).app ((A₂.G (neg i)).obj N))) Z₂ = 0 := kill₂ hχN
  -- the two comparisons
  set DA := (postAction C₂ A₁).homDatum Φ hA' i M
  set DB := (preAction C₁ A₂).homDatum Φ hB' i M
  have hDA : ∀ T, (DA.datum (k := k) T).IsComparison ((Polynomial.X : k[X]) ^ e) n₁ := fun T => by
    refine Datum.IsComparison.of_bijective (monic_X_pow e) (LinearMap.ext fun a => ?_)
      (LinearMap.ext fun a => ?_) (by rw [natDegree_X_pow]; exact hd) ?_
    · exact (aeval_rightComp DA.x T _ a).trans (by erw [he 0]; exact Limits.comp_zero)
    · refine (aeval_rightComp DA.y T _ a).trans ?_
      erw [aeval_map_eq_zero (A₁.G (neg i)) (he 1)]
      exact Limits.comp_zero
    · show Function.Bijective
        (((A₁.homDatum (𝟭 C₁) hA i (M.obj.obj (op N))).datum (k := k) T).comparisonMap n₁)
      rw [homDatum_comparisonMap]
      exact he₁.bijective_comparisonMap (𝟭 C₁) T
  have hDB : ∀ T, (DB.datum (k := k) T).IsComparison Z₂ (-n₂) := fun T => by
    refine Datum.IsComparison.of_bijective hm₂ (LinearMap.ext fun a => ?_)
      (LinearMap.ext fun a => ?_) hd₂ ?_
    · refine (aeval_rightComp DB.x T _ a).trans ?_
      erw [aeval_map_op_eq_zero M yN]
      exact Limits.comp_zero
    · refine (aeval_rightComp DB.y T _ a).trans ?_
      erw [aeval_map_op_eq_zero M xN]
      exact Limits.comp_zero
    · rw [homDatum_comparisonMap]
      exact he₂.bijective_comparisonMap_preAction M N i T
  -- the coupling
  obtain ⟨a, b, hab⟩ := hcop
  have hU : (Polynomial.X : k[X]) ^ e ∣ b * Z₂ - 1 := ⟨-a, by linear_combination hab⟩
  have hU' : Z₂ ∣ a * (Polynomial.X : k[X]) ^ e - 1 := ⟨-b, by linear_combination hab⟩
  refine T.bijective_comparisonMap Φ i M hA' hB' _ W inferInstance inferInstance ?_
  refine HomDatum.bijective_coupled (homDatum_postAction_lifts M N i hA') ⟨a, b, hab⟩ hU hU' _ _
    (fun T a => MixedCrossings.comp_map_coupling Φ hA' hB' i M X hX ?_ ?_ hU' T a)
    (fun T a => MixedCrossings.comp_map_coupling Φ hB' hA' i M X.symm hX.symm ?_ ?_ hU T a)
    W hDA hDB
  · exact he 2
  · exact aeval_map_op_eq_zero M xN
  · exact aeval_map_eq_zero (A₁.G (neg i))
      (aeval_map_eq_zero (A₁.G (pos i)) (aeval_map_op_eq_zero M yN))
  · exact aeval_map_eq_zero (A₁.G (neg i)) (he 1)

end Canon.TwoKacMoody.Action

end
