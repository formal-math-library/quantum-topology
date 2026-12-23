import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FourMarksCut
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MiddleRelabelling
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# Values of surfaces that descend to local relations

A value of the surfaces between two diagrams extends linearly to combinations, and to morphisms
modulo local relations as soon as it vanishes on every surface under a relation glued beside the
upper diagram: a picture glued lower down slides up. Four marks may be closed off by a collar.

## Main definitions

* `ClarkMorrisonWalker.combinationValue`: the value of a combination;
* `ClarkMorrisonWalker.localValue`: the value of a morphism modulo local relations.

## Main results

* `ClarkMorrisonWalker.localValue_comp`,
  `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_stack_insertPicture_cut`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan Sum DisorientedSurface LocalPictures

variable {S T U : DisorientedSmoothing}

/-- A surface under a picture on four marks is the surface cut there under the closed picture. -/
theorem DisorientedSurface.isHomeomorphic_stack_insertPicture_cut [IsEmpty S.Mark]
    [IsEmpty T.Mark] {W : DisorientedSurface S (DisorientedSmoothing.disjointUnion T fourMarks)}
    {p : Bool} (hp : FourMarks.IsPaired W p)
    (Q : DisorientedSurface fourMarks DisorientedSmoothing.empty) :
    (W.stack (insertPicture T Q)).IsHomeomorphic
      ((FourMarks.cut W p hp).stack (insertPicture T ((FourMarks.collar p).stack Q))) := by
  simp only [insertPicture_eq_relabel]
  exact (((FourMarks.isHomeomorphic_cut_stack hp).symm.stack (isHomeomorphic_refl _)).trans
    (isHomeomorphic_stack_assoc _ _ _)).trans ((isHomeomorphic_refl _).stack
      ((isHomeomorphic_stack_relabel _ _ _).trans
        (((isHomeomorphic_sideBySide_stack _ _ _ _).trans
          ((isHomeomorphic_refl_stack _).sideBySide (isHomeomorphic_refl _))).relabel _ _)))

variable {R : Type} [CommRing R] {K : Type*} [CommRing K] (φ : R →+* K)

section combinations

variable (v : DisorientedSurface S T → K) (hv : ∀ f g, f.IsHomeomorphic g → v f = v g)

/-- The term of a combination at a surface. -/
abbrev surfaceTerm (f : DisorientedSurface S T) (a : R) : Free.of R S ⟶ Free.of R T :=
  Finsupp.single (DottedDisorientedCobordism.mk f) a

/-- The value of a combination of surfaces. -/
def combinationValue : (Free.of R S ⟶ Free.of R T) →+ K :=
  Finsupp.liftAddHom (M := R) (N := K) fun c : DottedDisorientedCobordism S T =>
    (AddMonoidHom.mulRight (Quotient.lift v hv c)).comp φ.toAddMonoidHom

/-- The value of one surface. -/
theorem combinationValue_single (f : DisorientedSurface S T) (a : R) :
    combinationValue φ v hv (surfaceTerm f a) = φ a * v f :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans rfl

/-- Scalars come out. -/
theorem combinationValue_smul (c : R) (z : Free.of R S ⟶ Free.of R T) :
    combinationValue φ v hv (c • z) = φ c * combinationValue φ v hv z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [smul_zero, _root_.map_zero, mul_zero]
  | add a b ha hb => rw [smul_add, _root_.map_add, _root_.map_add, ha, hb, mul_add]
  | single d b =>
    induction d using Quotient.ind with
    | _ f =>
      refine (congrArg (combinationValue φ v hv)
        (Finsupp.smul_single c (DottedDisorientedCobordism.mk f) b)).trans ?_
      refine (combinationValue_single φ v hv f (c • b)).trans
        (Eq.trans ?_ (congrArg (_ * ·) (combinationValue_single φ v hv f b)).symm)
      rw [smul_eq_mul, _root_.map_mul, mul_assoc]

variable {rels : Set (DisorientedPicture R)}
  (hrel : ∀ r ∈ rels, ∀ W : DisorientedSurface S (DisorientedSmoothing.disjointUnion T r.1),
    (r.2.sum fun Q a => φ a * v (W.stack (insertPicture T Q))) = 0)

include hrel in
/-- A glued relation between two surfaces has value zero. -/
theorem combinationValue_glueRelation {r : DisorientedPicture R} (hr : r ∈ rels)
    (F : DisorientedSurface S (DisorientedSmoothing.disjointUnion U r.1))
    (G : DisorientedSurface U T) (a b : R) :
    combinationValue φ v hv (surfaceTerm F a ≫ glueRelation U r ≫ surfaceTerm G b) = 0 := by
  classical
  have hx : glueRelation U r = ∑ Q ∈ r.2.support, surfaceTerm (insertPicture U Q) (r.2 Q) := rfl
  rw [hx, Preadditive.sum_comp, Preadditive.comp_sum, _root_.map_sum]
  refine (Finset.sum_congr rfl fun Q _ => ?_).trans ((Finset.mul_sum r.2.support
    (fun Q => φ (r.2 Q) *
      v ((F.stack (G.sideBySide (DisorientedSurface.refl r.1))).stack (insertPicture T Q)))
    (φ (a * b))).symm.trans (mul_eq_zero_of_right _ (hrel r hr _)))
  refine (congrArg (combinationValue φ v hv) ((congrArg (surfaceTerm F a ≫ ·)
    (Free.single_comp_single ..)).trans (Free.single_comp_single ..))).trans ?_
  refine (combinationValue_single φ v hv (F.stack ((insertPicture U Q).stack G))
    (a * (r.2 Q * b))).trans ?_
  rw [hv _ _ (((isHomeomorphic_refl F).stack (isHomeomorphic_insertPicture_stack G Q)).trans
    (isHomeomorphic_stack_assoc _ _ _).symm)]
  simp only [_root_.map_mul]
  ring

include hrel in
/-- What vanishes by the relations has value zero. -/
theorem combinationValue_eq_zero {w : Free.of R S ⟶ Free.of R T}
    (hw : w ∈ relationSubmodule rels _ _) : combinationValue φ v hv w = 0 := by
  induction hw using Submodule.span_induction with
  | zero => exact _root_.map_zero _
  | add a b _ _ ha hb => rw [_root_.map_add, ha, hb, add_zero]
  | smul c a _ ha => exact (combinationValue_smul φ v hv c a).trans (mul_eq_zero_of_right _ ha)
  | mem w hw =>
    obtain ⟨r, hr, V, f, g, rfl⟩ := hw
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Preadditive.add_comp, _root_.map_add, ha, hb, add_zero]
    | single c a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add u u' hu hu' =>
        rw [Preadditive.comp_add, Preadditive.comp_add, _root_.map_add, hu, hu', add_zero]
      | single d b =>
        induction c using Quotient.ind with
        | _ F =>
          induction d using Quotient.ind with
          | _ G =>
            exact combinationValue_glueRelation (S := S) (T := T) (U := V) φ v hv hrel hr F G a b

/-- The value of a morphism modulo the relations. -/
def localValue :
    ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) →+ K where
  toFun z := Quot.liftOn z (fun a : Free.of R S ⟶ Free.of R T => combinationValue φ v hv a)
    fun a b h => by
      rw [HomRel.compClosure_eq_self] at h
      exact sub_eq_zero.1 ((_root_.map_sub (combinationValue (S := S) (T := T) φ v hv)
          a b).symm.trans
        (combinationValue_eq_zero (S := S) (T := T) φ v hv hrel h))
  map_zero' := _root_.map_zero (combinationValue φ v hv)
  map_add' z w := by
    induction z using Quot.ind with | _ a =>
    induction w using Quot.ind with | _ b => exact _root_.map_add (combinationValue φ v hv) a b

/-- The value of the class of a surface. -/
theorem localValue_ofSurface (f : DisorientedSurface S T) :
    localValue φ v hv hrel (DisorientedLocalCob.ofSurface f) = v f :=
  (combinationValue_single φ v hv f 1).trans (by rw [_root_.map_one, one_mul])

/-- Scalars come out. -/
theorem localValue_smul (c : R)
    (z : (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) :
    localValue φ v hv hrel (c • z) = φ c * localValue φ v hv hrel z := by
  induction z using Quot.ind with | _ a =>
  exact combinationValue_smul (S := S) (T := T) φ v hv c a

end combinations

variable {ι : Type*} [Fintype ι] {v : DisorientedSurface S U → K}
  {hv : ∀ f g, f.IsHomeomorphic g → v f = v g} {v₁ : ι → DisorientedSurface S T → K}
  {hv₁ : ∀ i f g, f.IsHomeomorphic g → v₁ i f = v₁ i g} {v₂ : ι → DisorientedSurface T U → K}
  {hv₂ : ∀ i f g, f.IsHomeomorphic g → v₂ i f = v₂ i g}
  (hstack : ∀ f g, v (f.stack g) = ∑ i, v₁ i f * v₂ i g)

include hstack in
/-- A value that multiplies under stacking does so on combinations. -/
theorem combinationValue_comp (f : Free.of R S ⟶ Free.of R T) (g : Free.of R T ⟶ Free.of R U) :
    combinationValue φ v hv (f ≫ g) =
      ∑ i, combinationValue φ (v₁ i) (hv₁ i) f * combinationValue φ (v₂ i) (hv₂ i) g := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Preadditive.add_comp, _root_.map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_add, add_mul]
  | single c a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' =>
      rw [Preadditive.comp_add, _root_.map_add, hu, hu', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_add, mul_add]
    | single d b =>
      induction c using Quotient.ind with
      | _ W =>
        induction d using Quotient.ind with
        | _ G =>
          refine (congrArg (combinationValue φ v hv) (Free.single_comp_single R
            DisorientedSmoothing (DottedDisorientedCobordism.mk W)
              (DottedDisorientedCobordism.mk G) a b)).trans
              ((combinationValue_single φ v hv
                (DisorientedSurface.stack (S := S) (T := T) (U := U) W G) (a * b)).trans ?_)
          rw [hstack W G, Finset.mul_sum, _root_.map_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·)
            (combinationValue_single φ (v₁ i) (hv₁ i) W a).symm
            (combinationValue_single φ (v₂ i) (hv₂ i) G b).symm)

include hstack in
/-- A value that multiplies under stacking does so modulo the relations. -/
theorem localValue_comp {rels : Set (DisorientedPicture R)} {hrel : ∀ r ∈ rels, ∀ W :
      DisorientedSurface S (DisorientedSmoothing.disjointUnion U r.1),
        (r.2.sum fun Q a => φ a * v (W.stack (insertPicture U Q))) = 0}
    {hrel₁ : ∀ i, ∀ r ∈ rels, ∀ W :
      DisorientedSurface S (DisorientedSmoothing.disjointUnion T r.1),
        (r.2.sum fun Q a => φ a * v₁ i (W.stack (insertPicture T Q))) = 0}
    {hrel₂ : ∀ i, ∀ r ∈ rels, ∀ W :
      DisorientedSurface T (DisorientedSmoothing.disjointUnion U r.1),
        (r.2.sum fun Q a => φ a * v₂ i (W.stack (insertPicture U Q))) = 0}
    (f : (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T)
    (g : (DisorientedLocalCob.of T : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of U) :
    localValue φ v hv hrel (f ≫ g) = ∑ i, localValue φ (v₁ i) (hv₁ i) (hrel₁ i) f *
      localValue φ (v₂ i) (hv₂ i) (hrel₂ i) g := by
  induction f using Quot.ind with | _ a =>
  induction g using Quot.ind with | _ b =>
  exact combinationValue_comp (S := S) (T := T) (U := U) φ hstack a b

end Canon.ClarkMorrisonWalker

end
