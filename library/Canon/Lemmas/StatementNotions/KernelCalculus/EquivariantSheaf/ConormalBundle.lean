/-
The first Tor of two closed subschemes as a line bundle on their intersection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientOperations
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ExcessTensor

/-!
# The first Tor of two closed subschemes as a line bundle on their intersection

Let `S` be trivialised and `T` cyclic on every open, and restrict `S` to the closed subscheme of
ideals `I`, `T` having the ideals `J`.  On every open let a function in both ideals generate their
intersection modulo their product and be regular modulo their sum.  Its multiples of the generators
are glued by the transition functions of a line bundle `L`, so the cohomology of the derived tensor
product in degree minus one is `L` on the intersection, up to a twist.

## Main definitions and results

* `GradedRingDiagram.Subquotient.ConormalBundle`
* `GradedRingDiagram.Subquotient.ConormalBundle.linearHom`
* `GradedRingDiagram.Subquotient.ConormalBundle.nonempty_homology_neg_one_iso`
-/

open CategoryTheory Matrix LaurentCoaction LaurentPolynomial

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

open KernelCalculus

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] (S : X.Subquotient ι) (T : X.Subquotient κ) (L : X.Subquotient μ)
  (I J : ∀ U, Ideal (X.ring U))
  (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)

/-- Generators of two subquotients and of a line bundle on every open, with a function generating
the intersection of the two ideals modulo their product, regular modulo their sum, whose multiples
of the generators change as the generators of the bundle. -/
structure ConormalBundle (m : ℤ) where
  /-- The generator of the first. -/
  gen : ∀ U, ι → X.ring U
  /-- The form of the first. -/
  form : ∀ U, ι → X.ring U
  /-- The weight of the first. -/
  wt : P → ℤ
  isTrivialised : ∀ U, S.IsTrivialisedBy U (gen U) (form U) (wt U)
  /-- The generator of the second. -/
  gen' : ∀ U, κ → X.ring U
  /-- The form of the second. -/
  form' : ∀ U, κ → X.ring U
  /-- The weight of the second. -/
  wt' : P → ℤ
  isCyclic : ∀ U, T.IsCyclicBy U (gen' U) (form' U) (wt' U) (J U)
  /-- The generator of the bundle. -/
  lineGen : ∀ U, μ → X.ring U
  /-- The form of the bundle. -/
  lineForm : ∀ U, μ → X.ring U
  /-- The weight of the bundle. -/
  lineWt : P → ℤ
  isTrivialisedLine : ∀ U, L.IsTrivialisedBy U (lineGen U) (lineForm U) (lineWt U)
  hasComponents : ∀ U, HasComponents (I U)
  /-- The function. -/
  elt : ∀ U, X.ring U
  elt_mem_piece : ∀ U, elt U ∈ X.piece U (lineWt U + m - (wt U + wt' U))
  elt_mem : ∀ U, elt U ∈ I U
  elt_mem' : ∀ U, elt U ∈ J U
  inf_le : ∀ U, I U ⊓ J U ≤ Ideal.span {elt U} ⊔ I U * J U
  regular : ∀ U a, elt U * a ∈ I U * J U → a ∈ I U ⊔ J U
  compatible : ∀ {U V : P} (h : U ≤ V),
    X.res h ∘ (elt U • fun p : ι × κ => gen U p.1 * gen' U p.2) -
      (lineForm V ⬝ᵥ (X.res h ∘ lineGen U)) • elt V • (fun p : ι × κ => gen V p.1 * gen' V p.2) ∈
        ((S.idealPart I hI).tensorSpan T).den V

namespace ConormalBundle

variable {S T L I J hI} {m : ℤ} (D : ConormalBundle S T L I J hI m)

theorem smul_gen_mem {U : P} {a : X.ring U} (ha : a ∈ I U) :
    a • D.gen U ∈ (S.idealPart I hI).num U :=
  ⟨Submodule.smul_mem _ _ (D.isTrivialised U).mem_num,
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha (D.isTrivialised U).mem_num)⟩

/-- The multiples of the product of the generators by the product of the ideals are zero. -/
theorem smul_mem_den {U : P} {r : X.ring U} (hr : r ∈ I U * J U) :
    r • (fun p : ι × κ => D.gen U p.1 * D.gen' U p.2) ∈
      ((S.idealPart I hI).tensorSpan T).den U := by
  induction hr using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨_, D.smul_gen_mem ha, _,
      (D.isCyclic U).smul_mem b hb, funext fun p => ?_⟩)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | add a _ b _ ha hb => rw [add_smul]; exact add_mem ha hb

/-- The section of the bundle over `U` as a multiple of the generators. -/
@[reducible] def section' (U : P) : ι × κ → X.ring U :=
  D.elt U • fun p : ι × κ => D.gen U p.1 * D.gen' U p.2

/-- The form of the bundle as a linear map. -/
def lineEval (U : P) : (μ → X.ring U) →ₗ[X.ring U] X.ring U where
  toFun v := D.lineForm U ⬝ᵥ v
  map_add' := dotProduct_add _
  map_smul' r v := dotProduct_smul r _ v

/-- The sections as a map out of the bundle on the intersection. -/
def linearHom (K : ∀ U, Ideal (X.ring U)) (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, X.res h x ∈ K V)
    (hKeq : ∀ U, K U = I U ⊔ J U) :
    (L.restrictTo K hK).LinearHom ((S.idealPart I hI).tensorSpan T) m where
  lin U := (D.lineEval U).smulRight (D.section' U)
  mem_num U v _ := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, D.smul_gen_mem (D.elt_mem U), _, (D.isCyclic U).mem_num,
      funext fun p => (mul_assoc _ _ _).symm⟩)
  mem_den U v hv hd := by
    have h := ((D.isTrivialisedLine U).mem_den_restrictTo_iff (hI := hK) hv).1 hd
    rw [hKeq] at h
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
    show (D.lineForm U ⬝ᵥ v) • D.section' U ∈ _
    rw [← e, add_smul, smul_smul, smul_smul]
    exact add_mem (D.smul_mem_den (Ideal.mul_mem_mul ha (D.elt_mem' U)))
      (D.smul_mem_den (by rw [mul_comm b]; exact Ideal.mul_mem_mul (D.elt_mem U) hb))
  piece U v k _ hv p := by
    show (D.lineForm U ⬝ᵥ v) * (D.elt U * (D.gen U p.1 * D.gen' U p.2)) ∈ _
    rw [show k + m - ((S.idealPart I hI).tensorSpan T).exp p = (k - D.lineWt U) +
      ((D.lineWt U + m - (D.wt U + D.wt' U)) +
        ((D.wt U - S.exp p.1) + (D.wt' U - T.exp p.2))) by
        show k + m - (S.exp p.1 + T.exp p.2) = _
        ring]
    exact mul_mem_piece ((D.isTrivialisedLine U).dot_mem_piece hv) (mul_mem_piece
      (D.elt_mem_piece U)
      (mul_mem_piece ((D.isTrivialised U).isHomogeneous _) ((D.isCyclic U).isHomogeneous _)))
  natural {U V} h v hv := by
    have h0 : D.lineForm V ⬝ᵥ (X.res h ∘ v) =
        X.res h (D.lineForm U ⬝ᵥ v) * (D.lineForm V ⬝ᵥ (X.res h ∘ D.lineGen U)) := by
      obtain ⟨a, ha, b, hb, e⟩ : ∃ a ∈ L.den U, ∃ b, b = (D.lineForm U ⬝ᵥ v) • D.lineGen U ∧
          a + b = v :=
        ⟨_, (D.isTrivialisedLine U).sub_mem v hv, _, rfl, sub_add_cancel _ _⟩
      rw [← e] at ⊢
      rw [show X.res h ∘ (a + b) = X.res h ∘ a + X.res h (D.lineForm U ⬝ᵥ v) •
          (X.res h ∘ D.lineGen U) from funext fun p => by
            simp [hb, map_add, map_mul],
        dotProduct_add, (D.isTrivialisedLine V).dot_den _ (L.res_den h a ha), zero_add,
        dotProduct_smul, smul_eq_mul, e]
    show X.res h ∘ ((D.lineForm U ⬝ᵥ v) • D.section' U) -
      (D.lineForm V ⬝ᵥ (X.res h ∘ v)) • D.section' V ∈ _
    rw [h0, mul_smul,
      show X.res h ∘ ((D.lineForm U ⬝ᵥ v) • D.section' U) =
        X.res h (D.lineForm U ⬝ᵥ v) • (X.res h ∘ D.section' U) from
        funext fun p => map_mul _ _ _, ← smul_sub]
    exact Submodule.smul_mem _ _ (D.compatible h)

variable (K : ∀ U, Ideal (X.ring U)) (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, X.res h x ∈ K V)
  (hKeq : ∀ U, K U = I U ⊔ J U)

theorem linearHom_injective (A : X.Site) :
    Function.Injective ((D.linearHom K hK hKeq).toHomTwist.hom.app A) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h := ((D.linearHom K hK hKeq).toHomTwist_eq_zero_iff v).1 hy
  change (D.lineForm A.pos ⬝ᵥ v.1) • D.section' A.pos ∈ _ at h
  have h' := (D.isTrivialised A.pos).dot_mem_of_mem_den I hI (D.isCyclic A.pos) h
  refine (Submodule.Quotient.mk_eq_zero _).2
    (((D.isTrivialisedLine A.pos).mem_den_restrictTo_iff (hI := hK) v.2.1).2 ?_)
  rw [hKeq]
  refine D.regular _ _ ?_
  refine Eq.mp (congrArg (· ∈ I A.pos * J A.pos) ?_) h'
  rw [section', dotProduct_smul, dotProduct_smul, IsCyclicBy.dot_mul_mul,
    (D.isTrivialised A.pos).dot_eq_one, (D.isCyclic A.pos).dot_eq_one, mul_one, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm]

theorem linearHom_comp :
    (D.linearHom K hK hKeq).toHomTwist ≫ (idealPartTensorLin S T I hI).toHom = 0 := by
  ext A y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show (D.lineForm A.pos ⬝ᵥ v.1) • D.section' A.pos ∈ (S.tensorSpan T).den A.pos
  refine Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span
    ⟨_, (D.isTrivialised A.pos).mem_num, _, (D.isCyclic A.pos).smul_mem _ (D.elt_mem' A.pos),
      funext fun p => ?_⟩))
  simp only [section', Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_of_eq_zero (A : X.Site)
    (x : ((S.idealPart I hI).tensorSpan T).toModule.obj.obj A)
    (hx : (idealPartTensorLin S T I hI).toHom.hom.app A x = 0) :
    ∃ y, (D.linearHom K hK hKeq).toHomTwist.hom.app A y = x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hu : u.1 ∈ (S.tensorSpan T).den A.pos :=
    ((idealPartTensorLin S T I hI).toHom_eq_zero_iff u).1 hx
  have h := (D.isTrivialised A.pos).isCyclicBy.tensor (D.isCyclic A.pos)
  let G : ι × κ → X.ring A.pos := fun p => D.gen A.pos p.1 * D.gen' A.pos p.2
  let c := (fun p : ι × κ => D.form A.pos p.1 * D.form' A.pos p.2) ⬝ᵥ u.1
  have hJc : c ∈ J A.pos := by
    simpa using h.dot_den _ hu
  have hIc : c ∈ I A.pos :=
    (D.isTrivialised A.pos).dot_mem_of_mem_num (φ' := D.form' A.pos) I hI u.2.1
  have hc : c ∈ X.piece A.pos (A.wt - (D.wt A.pos + D.wt' A.pos)) := h.dot_mem_piece u.2.2
  obtain ⟨w, hw, r, hr, e⟩ := Submodule.mem_sup.1 (D.inf_le A.pos ⟨hIc, hJc⟩)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  let a' := (X.coaction A.pos a).coeff (A.wt - m - D.lineWt A.pos)
  let r' := (X.coaction A.pos r).coeff (A.wt - (D.wt A.pos + D.wt' A.pos))
  have hr' : r' ∈ I A.pos * J A.pos :=
    ((D.hasComponents A.pos).mul (D.isCyclic A.pos).hasComponents) r hr _
  have he : a' * D.elt A.pos + r' = c := by
    have hcc : (X.coaction A.pos c).coeff (A.wt - (D.wt A.pos + D.wt' A.pos)) = c :=
      (congrArg (fun z : LaurentPolynomial (X.ring A.pos) =>
        z.coeff (A.wt - (D.wt A.pos + D.wt' A.pos))) ((mem_piece (X.coaction A.pos)).1 hc)).trans
          (by rw [coeff_C_mul_T, if_pos rfl])
    have e' := congrArg (fun x => (X.coaction A.pos x).coeff
      (A.wt - (D.wt A.pos + D.wt' A.pos))) e
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at e'
    rw [mul_comm a, coeff_coaction_mul (D.elt_mem_piece A.pos)] at e'
    rw [show A.wt - (D.wt A.pos + D.wt' A.pos) -
        (D.lineWt A.pos + m - (D.wt A.pos + D.wt' A.pos)) = A.wt - m - D.lineWt A.pos by
      ring, hcc, mul_comm] at e'
    exact e'
  let v : (L.restrictTo K hK).weightPart ((Site.shiftWeight m).obj A) :=
    ⟨a' • D.lineGen A.pos, mem_weightPart_restrictTo L hK
      ((D.isTrivialisedLine A.pos).smul_mem_weightPart
        (LaurentCoaction.coeff_mem_piece (X.isCoaction A.pos) a _))⟩
  refine ⟨Submodule.Quotient.mk v, (Submodule.Quotient.eq _).2 ?_⟩
  show (D.lineForm A.pos ⬝ᵥ (a' • D.lineGen A.pos)) • D.section' A.pos - u.1 ∈
    ((S.idealPart I hI).tensorSpan T).den A.pos
  rw [dotProduct_smul, (D.isTrivialisedLine A.pos).dot_eq_one,
    smul_eq_mul, mul_one]
  have hsub := (D.isTrivialised A.pos).sub_mem_den_idealPart I hI (D.isCyclic A.pos) u.2.1
  change u.1 - c • G ∈ _ at hsub
  rw [← he, add_smul, ← smul_smul] at hsub
  refine neg_mem_iff.1 ?_
  rw [neg_sub]
  have := add_mem hsub (D.smul_mem_den hr')
  rwa [show u.1 - (a' • D.elt A.pos • G + r' • G) + r' • G = u.1 - a' • D.elt A.pos • G by abel]
    at this

include D hKeq in
/-- **Degree minus one is the bundle on the intersection, twisted.** -/
theorem nonempty_homology_neg_one_iso :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules (-1)).obj
      (DerivedTensorOpen.derivedTensorSingle (S.restrictTo I hI).toModule T.toModule) ≅
        (X.twist m).obj (L.restrictTo K hK).toModule) :=
  nonempty_homology_neg_one_derivedTensor_restrictTo I @hI
    (fun U => ⟨_, _, _, D.isTrivialised U⟩) D.hasComponents
    (fun U => ⟨_, _, _, _, D.isCyclic U⟩) (D.linearHom K hK hKeq).toHomTwist
    (D.linearHom_comp K hK hKeq) (D.linearHom_injective K hK hKeq)
    (D.exists_of_eq_zero K hK hKeq)

end ConormalBundle

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

end
