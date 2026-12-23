import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAssociative
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.UnipotentPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.NearSection

/-!
# The defect of additivity of a local lift

The sum of the lifts of two points close to `1` and the lift of their product differ by the
exponential of a nilpotent function, the defect: a natural symmetric two-cocycle vanishing when a
point is `1`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.NearSection.defect`: the defect.

## Main results

* `AlgebraicGeometry.SchemeTorsor.NearSection.defect_cocycle`: it is a cocycle.
* `AlgebraicGeometry.SchemeTorsor.NearSection.map_defect`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.NearSection

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {O : V.left.Opens}
  (N : E.NearSection e₀ O) (Φ : E.Addition e₀) {T : Type u} [CommRing T] [Algebra k T]

/-- The lift lies over the parameter. -/
theorem map_proj_snd (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.map t v hv ≫ E.proj ≫ snd A V = v := by
  rw [← Category.assoc, N.map_proj, lift_snd]

/-- The lifts of two points over one parameter can be added. -/
theorem addable (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.map s v hv ≫ E.proj ≫ snd A V = N.map t v hv ≫ E.proj ≫ snd A V := by
  rw [N.map_proj_snd, N.map_proj_snd]

/-- The lift of a product lies over the sum of the lifts. -/
theorem map_mul_proj (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.map (s * t) v hv ≫ E.proj =
      Φ.add (N.map s v hv) (N.map t v hv) (N.addable s t v hv) ≫ E.proj := by
  rw [Φ.add_proj, N.map_proj, N.map_proj_snd, ← Category.assoc, ← Category.assoc, N.map_proj,
    N.map_proj, lift_fst, lift_fst]
  rfl

/-- The element carrying the lift of a product to the sum of the lifts. -/
def defectPoint (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k :=
  E.fibreQuotient (N.map (s * t) v hv) (Φ.add (N.map s v hv) (N.map t v hv) (N.addable s t v hv))
    (N.map_mul_proj Φ s t v hv)

/-- **The defect**: the logarithm of the element carrying the lift of a product to the sum. -/
def defect [Algebra ℚ T] (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) : T :=
  IsNilpotent.logUnipotent (MultiplicativePoint.value (N.defectPoint Φ s t v hv))

/-- Lifts with equal arguments are equal. -/
theorem map_congr {s t : closeUnit A T}
    {v w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V} (hst : s = t) (hvw : v = w) (hv) (hw) :
    N.map s v hv = N.map t w hw := by
  subst hst hvw
  rfl

variable {T' : Type u} [CommRing T'] [Algebra k T']

/-- The element of the defect is natural. -/
theorem comp_defectPoint (φ : T →ₐ[k] T') (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) (hv') :
    algHomEquivSpec φ ≫ N.defectPoint Φ s t v hv =
      N.defectPoint Φ (pullClose φ s) (pullClose φ t) (algHomEquivSpec φ ≫ v) hv' := by
  rw [defectPoint, E.comp_fibreQuotient]
  unfold defectPoint
  congr 1
  · rw [N.comp_map φ _ v hv hv', map_mul]
  · rw [Φ.comp_add]
    exact Φ.add_congr (N.comp_map φ _ v hv hv') (N.comp_map φ _ v hv hv') _ _

/-- The lift on the reduced algebra is zero. -/
theorem reduced_map (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ N.map t v hv =
      (algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ v) ≫ e₀ := by
  rw [N.comp_map _ t v hv fun z => hv _,
    N.map_congr (show pullClose (Ideal.Quotient.mkₐ k (nilradical T)) t = 1 from Subtype.ext t.2)
      rfl _ fun z => hv _, N.map_one]

/-- **The element of the defect is unipotent.** -/
theorem isNilpotent_defectPoint (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    IsNilpotent (MultiplicativePoint.value (N.defectPoint Φ s t v hv) - 1) := by
  refine mem_nilradical.1 (MultiplicativePoint.value_sub_one_mem ?_)
  rw [defectPoint, E.comp_fibreQuotient]
  refine (E.eq_fibreQuotient _ (g := 1) ?_).symm
  rw [E.action.act_one_point, N.reduced_map, Φ.comp_add,
    Φ.add_congr (N.reduced_map s v hv) (N.reduced_map t v hv) _ rfl, ← Φ.comp_add _ _ _ rfl,
    Φ.zero_add_zero]

variable [Algebra ℚ T] [Algebra ℚ T']

/-- The defect is nilpotent. -/
theorem isNilpotent_defect (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    IsNilpotent (N.defect Φ s t v hv) :=
  IsNilpotent.isNilpotent_logUnipotent _

/-- **The sum of the lifts is the lift of the product moved by the exponential of the defect.** -/
theorem act_expPoint_defect (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    lift (N.map (s * t) v hv) (MultiplicativePoint.expPoint (N.defect Φ s t v hv)) ≫ E.act =
      Φ.add (N.map s v hv) (N.map t v hv) (N.addable s t v hv) := by
  rw [defect, MultiplicativePoint.expPoint_log (N.isNilpotent_defectPoint Φ s t v hv)]
  exact E.act_fibreQuotient _ _ _

/-- **The defect is natural.** -/
theorem map_defect (φ : T →ₐ[k] T') (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) (hv') :
    φ (N.defect Φ s t v hv) =
      N.defect Φ (pullClose φ s) (pullClose φ t) (algHomEquivSpec φ ≫ v) hv' := by
  rw [defect, defect, ← N.comp_defectPoint Φ φ s t v hv hv', MultiplicativePoint.value_comp]
  exact IsNilpotent.map_logUnipotent φ (N.isNilpotent_defectPoint Φ s t v hv)

/-- The defect is determined by the element. -/
theorem defect_eq_of_act {s t : closeUnit A T}
    {v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V} {hv : ∀ z, v.left z ∈ O} {a : T}
    (ha : IsNilpotent a)
    (h : lift (N.map (s * t) v hv) (MultiplicativePoint.expPoint a) ≫ E.act =
      Φ.add (N.map s v hv) (N.map t v hv) (N.addable s t v hv)) :
    N.defect Φ s t v hv = a := by
  have e := congrArg MultiplicativePoint.value (E.eq_fibreQuotient (N.map_mul_proj Φ s t v hv) h)
  rw [MultiplicativePoint.value_expPoint ha] at e
  rw [defect, defectPoint, ← e, IsNilpotent.logUnipotent_exp ha]

variable [IsAlgClosed k] [IsAbelianVariety A] (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

include he₀ in
/-- The defect vanishes when the first point is `1`. -/
theorem defect_one_left (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) : N.defect Φ 1 t v hv =
    0 := by
  refine N.defect_eq_of_act Φ .zero ?_
  rw [MultiplicativePoint.expPoint_zero, E.action.act_one_point]
  have h0 : N.map 1 v hv = (N.map t v hv ≫ E.proj ≫ snd A V) ≫ e₀ := by
    rw [N.map_proj_snd, N.map_one]
  rw [Φ.add_congr h0 rfl _ (by rw [← h0, N.map_proj_snd, N.map_proj_snd]),
    Φ.zero_add he₀]
  exact N.map_congr (one_mul t) rfl _ _

variable [IsCommMonObj A]

include he₀ in
/-- **The defect is symmetric.** -/
theorem defect_comm (s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.defect Φ s t v hv = N.defect Φ t s v hv := by
  refine N.defect_eq_of_act Φ (N.isNilpotent_defect Φ _ _ v hv) ?_
  rw [N.map_congr (mul_comm s t) rfl hv hv, N.act_expPoint_defect, Φ.comm he₀]

include he₀ in
/-- The defect vanishes when the second point is `1`. -/
theorem defect_one_right (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) : N.defect Φ t 1 v hv =
    0 := by
  rw [N.defect_comm Φ he₀, N.defect_one_left Φ he₀]

omit [IsCommMonObj A] in
include he₀ in
/-- **The defect is a two-cocycle.** -/
theorem defect_cocycle (r s t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (hv : ∀ z, v.left z ∈ O) :
    N.defect Φ r s v hv + N.defect Φ (r * s) t v hv =
      N.defect Φ s t v hv + N.defect Φ r (s * t) v hv := by
  have hn := N.isNilpotent_defect Φ (T := T)
  have hl := fun a b => N.addable a b v hv
  have e₁ : Φ.add (Φ.add (N.map r v hv) (N.map s v hv) (hl r s)) (N.map t v hv)
      (by rw [Φ.add_proj_snd]; exact hl r t) =
      lift (N.map (r * s * t) v hv) (MultiplicativePoint.expPoint (N.defect Φ r s v hv +
        N.defect Φ (r * s) t v hv)) ≫ E.act := by
    rw [add_comm (N.defect Φ r s v hv), MultiplicativePoint.expPoint_add (hn _ _ v hv)
      (hn _ _ v hv), E.action.act_mul, N.act_expPoint_defect,
      ← Φ.add_act_left (N.map (r * s) v hv) (N.map t v hv)
        (MultiplicativePoint.expPoint (N.defect Φ r s v hv)) (hl (r * s) t)
        (by rw [act_proj_snd]; exact hl (r * s) t)]
    exact Φ.add_congr (N.act_expPoint_defect Φ r s v hv).symm rfl _ _
  have e₂ : Φ.add (N.map r v hv) (Φ.add (N.map s v hv) (N.map t v hv) (hl s t))
      (by rw [Φ.add_proj_snd]; exact hl r s) =
      lift (N.map (r * s * t) v hv) (MultiplicativePoint.expPoint (N.defect Φ s t v hv +
        N.defect Φ r (s * t) v hv)) ≫ E.act := by
    rw [add_comm (N.defect Φ s t v hv), MultiplicativePoint.expPoint_add (hn _ _ v hv)
      (hn _ _ v hv), E.action.act_mul, N.map_congr (mul_assoc r s t) rfl hv hv,
      N.act_expPoint_defect,
      ← Φ.add_act_right (N.map r v hv) (N.map (s * t) v hv)
        (MultiplicativePoint.expPoint (N.defect Φ s t v hv)) (hl r (s * t))
        (by rw [act_proj_snd]; exact hl r (s * t))]
    exact Φ.add_congr rfl (N.act_expPoint_defect Φ s t v hv).symm _ _
  have e := e₁.symm.trans ((Φ.assoc he₀ _ _ _ (hl r s) (hl s t)).trans e₂)
  have hp : (lift (N.map (r * s * t) v hv) (MultiplicativePoint.expPoint (N.defect Φ s t v hv +
      N.defect Φ r (s * t) v hv)) ≫ E.act) ≫ E.proj = N.map (r * s * t) v hv ≫ E.proj := by
    rw [Category.assoc, E.act_proj, lift_fst_assoc]
  have he := congrArg MultiplicativePoint.value
    ((E.eq_fibreQuotient hp.symm e).trans (E.eq_fibreQuotient hp.symm rfl).symm)
  have hs : ∀ a b : T, IsNilpotent a → IsNilpotent b → IsNilpotent (a + b) := fun a b =>
    (Commute.all a b).isNilpotent_add
  rw [MultiplicativePoint.value_expPoint (hs _ _ (hn _ _ v hv) (hn _ _ v hv)),
    MultiplicativePoint.value_expPoint (hs _ _ (hn _ _ v hv) (hn _ _ v hv))] at he
  exact IsNilpotent.exp_injOn (hs _ _ (hn _ _ v hv) (hn _ _ v hv))
    (hs _ _ (hn _ _ v hv) (hn _ _ v hv)) he

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.NearSection

end
