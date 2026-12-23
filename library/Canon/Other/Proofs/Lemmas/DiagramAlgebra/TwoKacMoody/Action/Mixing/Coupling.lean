import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.HomDatum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Comparison
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Slides

/-!
# The coupling of two comparisons as a series

Seen through a functor under which the dots of the two actions are killed by coprime polynomials,
the coupling of the comparisons of one colour is the numerator of the first comparison, divided
modulo the annihilator of the second and evaluated at the dot of the second: it is the coupling of
two comparison data in `Canon.ComparisonLattice`.

## Main statements

* `Canon.TwoKacMoody.Action.MixedCrossings.comp_map_coupling`: the coupling in terms of data.
-/

noncomputable section

open CategoryTheory Polynomial PolynomialModule

namespace Canon.TwoKacMoody.Action

open SignedIndex ComparisonLattice MixedCrossings

universe u v w v' w' z

variable {k : Type z} [Field k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B : Action k D I} {Q : I → I → MvPolynomial (Fin 2) k}
  {E : Type v'} [Category.{w'} E] [Preadditive E] [Linear k E]

/-- A polynomial in postcomposition is postcomposition by the polynomial. -/
lemma aeval_rightComp {P : E} (f : P ⟶ P) (T : E) (p : k[X]) (a : T ⟶ P) :
    aeval (Linear.rightComp k T f) p a = a ≫ End.asHom (aeval (End.of f) p) := by
  induction p using Polynomial.induction_on' generalizing a with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add]
    exact (Preadditive.comp_add _ _ _ _ _ _).symm
  | monomial l c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    have : ∀ l : ℕ, ((Linear.rightComp k T f : Module.End k (T ⟶ P)) ^ l) a =
        a ≫ End.asHom (End.of f ^ l) := fun l => by
      induction l with
      | zero => exact (Category.comp_id a).symm
      | succ l ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
        exact Category.assoc _ _ _
    rw [this, ← Algebra.smul_def]
    exact (Linear.comp_smul _ _ _ _ _ _).symm

/-- `Σ_{l < j} ε u ^ l v ^ (j - 1 - l)` under a strand of the second action. -/
def quotientBlock (A B : Action k D I) (i : I) (M : D) : ℕ →
    ((B.G (pos i)).obj ((A.G (pos i)).obj ((A.G (neg i)).obj M)) ⟶ (B.G (pos i)).obj M)
  | 0 => 0
  | j + 1 => quotientBlock A B i M j ≫ (B.dot i).app M +
      (B.G (pos i)).map (A.dottedCounit i j M)

lemma dot_map_dottedCounit (i : I) (j : ℕ) (M : D) :
    (A.dot i).app ((A.G (neg i)).obj M) ≫ A.dottedCounit i j M = A.dottedCounit i (j + 1) M := by
  rw [dottedCounit, dottedCounit, ← Category.assoc]
  refine congrArg (· ≫ A.counitApp i M) ?_
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    rw [dotPow_succ_app, ← Category.assoc, ih]
    rfl

/-- The difference of the dots times the quotient is a difference of powers. -/
lemma dotSub_quotientBlock (i : I) (M : D) (j : ℕ) :
    dotSub B A i ((A.G (neg i)).obj M) ≫ quotientBlock A B i M j =
      (B.G (pos i)).map (A.counitApp i M) ≫ (B.dotPow i j).app M -
        (B.G (pos i)).map (A.dottedCounit i j M) := by
  induction j with
  | zero => simp [quotientBlock, dottedCounit, dotPow]
  | succ j ih =>
    rw [quotientBlock, Preadditive.comp_add, reassoc_of% ih, Preadditive.sub_comp,
      Preadditive.sub_comp, ← Functor.map_comp, dot_map_dottedCounit, ← (B.dot i).naturality,
      dotPow_succ_app, Category.assoc]
    abel

variable (Φ : D ⥤ E) [Φ.Additive] [Φ.Linear k] (hA : A.IsQuiverHecke Q) (hB : B.IsQuiverHecke Q)
  (i : I) (M : D)

omit [Φ.Linear k] in
/-- The delta of a principal part of the first comparison is the unit followed by the quotient. -/
lemma delta_principal (T : E)
    (a : T ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M))) (j : ℕ) :
    ((B.homDatum Φ hB i M).datum (k := k) T).delta
        (((A.homDatum Φ hA i M).datum (k := k) T).principal j a) =
      a ≫ Φ.map (B.unitApp i _ ≫ (B.G (neg i)).map (quotientBlock A B i M j)) := by
  induction j with
  | zero => simp [Datum.principal, quotientBlock]
  | succ j ih =>
    rw [Datum.principal_succ, map_add, Datum.delta_smul, aeval_X, ih, Datum.delta_single,
      pow_zero, Module.End.one_apply, homDatum_counit_x_pow, quotientBlock, Functor.map_add,
      Preadditive.comp_add, Φ.map_add, Preadditive.comp_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · show (a ≫ Φ.map _) ≫ Φ.map ((B.G (neg i)).map ((B.dot i).app M)) = _
      simp only [Functor.map_comp, Category.assoc]
    · show (a ≫ Φ.map _) ≫ Φ.map (B.unitApp i M) = _
      rw [Category.assoc, ← Φ.map_comp, B.unitApp_naturality]

/-- The coupling seen on the morphisms out of `T`. -/
theorem MixedCrossings.comp_map_coupling (X : MixedCrossings A B) (hX : IsMixing Q X)
    {Z Z' U : k[X]}
    (hu : aeval (End.of (Φ.map ((B.G (neg i)).map ((B.G (pos i)).map
      ((A.dot i).app ((A.G (neg i)).obj M)))))) Z = 0)
    (hv : aeval (End.of (Φ.map ((B.G (neg i)).map ((B.dot i).app M)))) Z' = 0)
    (hU : Z' ∣ U * Z - 1) (T : E)
    (a : T ⟶ Φ.obj ((A.G (pos i)).obj ((A.G (neg i)).obj M))) :
    a ≫ Φ.map (X.coupling i M) = ((B.homDatum Φ hB i M).datum (k := k) T).delta
      (U • ((A.homDatum Φ hA i M).datum (k := k) T).numerator Z a) := by
  set Ψ := B.G (neg i) ⋙ Φ
  set v := End.of (Φ.map ((B.G (neg i)).map ((B.dot i).app M)))
  set u := End.of (Φ.map ((B.G (neg i)).map ((B.G (pos i)).map
      ((A.dot i).app ((A.G (neg i)).obj M)))))
  set W := ∑ j ∈ Z.support, Z.coeff j • quotientBlock A B i M j with hW
  set ε := Ψ.map ((B.G (pos i)).map (A.counitApp i M))
  have hpowv : ∀ j, Ψ.map ((B.dotPow i j).app M) = End.asHom (v ^ j) :=
    fun j => (congrArg (Ψ.mapEnd ((B.G (pos i)).obj M)) (dotPow_app_eq_pow B i j M)).trans
      (map_pow _ _ _)
  have hpowu : ∀ j, Ψ.map ((B.G (pos i)).map (A.dottedCounit i j M)) =
      End.asHom (u ^ j) ≫ ε := fun j => by
    rw [dottedCounit, Functor.map_comp, Functor.map_comp]
    exact congrArg (· ≫ ε)
      ((congrArg ((B.G (pos i) ⋙ Ψ).mapEnd _)
        (dotPow_app_eq_pow A i j ((A.G (neg i)).obj M))).trans (map_pow _ _ _))
  have hsum : ∀ {P : E} (f : End P),
      ∑ j ∈ Z.support, Z.coeff j • End.asHom (f ^ j) = End.asHom (aeval f Z) := fun f => by
    rw [aeval_eq_sum_range' (n := Z.natDegree + 1) (Nat.lt_succ_self _)]
    exact Finset.sum_subset (fun j hj =>
      Finset.mem_range_succ_iff.2 (le_natDegree_of_mem_supp j hj)) fun j _ hj => by
        simp [notMem_support_iff.1 hj]
  have key : Ψ.map (dotSub B A i ((A.G (neg i)).obj M)) ≫ Ψ.map W =
      ε ≫ End.asHom (aeval v Z) := by
    rw [← Ψ.map_comp, hW, Preadditive.comp_sum, Ψ.map_sum, ← hsum v, Preadditive.comp_sum]
    have h0 : ∑ j ∈ Z.support, Z.coeff j • (End.asHom (u ^ j) ≫ ε) = 0 := by
      simp only [← Linear.smul_comp]
      rw [← Preadditive.sum_comp, hsum u, hu]
      exact Limits.zero_comp
    rw [← sub_zero (∑ j ∈ Z.support, ε ≫ _), ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Linear.comp_smul, dotSub_quotientBlock, Functor.map_smul, Functor.map_sub,
      Functor.map_comp, hpowv, hpowu, smul_sub, Linear.comp_smul]
  have hinv : End.asHom (aeval v Z) ≫ End.asHom (aeval v U) = 𝟙 _ := by
    obtain ⟨c, hc⟩ := hU
    show aeval v U * aeval v Z = 1
    rw [← map_mul, eq_add_of_sub_eq hc, map_add, map_mul, hv, zero_mul, zero_add, map_one]
  have hr : Ψ.map (X.r' i ((A.G (neg i)).obj M)) ≫ Ψ.map (dotSub B A i ((A.G (neg i)).obj M)) =
      𝟙 _ := by
    rw [← Ψ.map_comp]
    exact (congrArg Ψ.map (hX.right.stay_dotSub i _)).trans (Ψ.map_id _)
  have hmain : Ψ.map (X.r' i ((A.G (neg i)).obj M)) ≫ ε =
      Ψ.map W ≫ End.asHom (aeval v U) := by
    calc Ψ.map (X.r' i ((A.G (neg i)).obj M)) ≫ ε
        = Ψ.map (X.r' i ((A.G (neg i)).obj M)) ≫ (ε ≫ End.asHom (aeval v Z)) ≫
            End.asHom (aeval v U) := by
          rw [Category.assoc]
          exact congrArg (_ ≫ ·) ((congrArg (ε ≫ ·) hinv).trans (Category.comp_id ε)).symm
      _ = _ := by rw [← key, Category.assoc, reassoc_of% hr]
  rw [Datum.delta_smul]
  refine Eq.trans ?_ (aeval_rightComp _ T U _).symm
  rw [Datum.numerator_apply, Polynomial.sum_def, map_sum, Preadditive.sum_comp]
  simp only [_root_.map_smul, delta_principal, Linear.smul_comp, Category.assoc]
  rw [coupling, Φ.map_comp, Φ.map_comp]
  show a ≫ Φ.map _ ≫ Ψ.map _ ≫ ε = _
  rw [hmain, hW, Ψ.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Φ.map_comp,
    Category.assoc]
  rfl

end Canon.TwoKacMoody.Action

end
