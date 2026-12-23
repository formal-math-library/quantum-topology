import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.CrossSign
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Interchange
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.LinearPresheaf

/-!
# The two commuting actions on linear presheaves

An action on the category of values and an action on the category of arguments act on linear
presheaves by composition, and these two commute. Composition on the arguments reverses morphisms:
it exchanges units with counits and the two arguments of the parameters, and the crossing of equal
colours changes sign.

## Main definitions

* `Canon.TwoKacMoody.Action.postAction`, `Canon.TwoKacMoody.Action.preAction`: the two actions.
* `Canon.TwoKacMoody.Action.interchange`: they commute.
-/

noncomputable section

open CategoryTheory Opposite MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v₁ v₂ w₁ w₂ z

variable {k : Type z} [CommRing k] {C₁ : Type v₁} [Category.{w₁} C₁] [Preadditive C₁]
  [Linear k C₁] {C₂ : Type v₂} [Category.{w₂} C₂] [Preadditive C₂] [Linear k C₂] {I : Type u}

section post

variable (C₂) (A : Action k C₁ I)

/-- The action by composition on the values. -/
def postAction : Action k (LinearPresheaf k C₂ C₁) I where
  G s := LinearPresheaf.postFunctor C₂ (A.G s)
  additive _ := inferInstance
  linear _ := inferInstance
  dot i := LinearPresheaf.natOfApp (fun M X => (A.dot i).app (M.obj.obj (op X)))
    (fun _ _ _ _ => (A.dot i).naturality _) (fun _ _ => (A.dot i).naturality _)
  cross i j := LinearPresheaf.natOfApp (fun M X => A.crossApp i j (M.obj.obj (op X)))
    (fun _ _ _ _ => A.crossApp_naturality i j _) (fun _ _ => A.crossApp_naturality i j _)
  unit i := LinearPresheaf.natOfApp (fun M X => A.unitApp i (M.obj.obj (op X)))
    (fun _ _ _ _ => A.unitApp_naturality i _) (fun _ _ => A.unitApp_naturality i _)
  counit i := LinearPresheaf.natOfApp (fun M X => A.counitApp i (M.obj.obj (op X)))
    (fun _ _ _ _ => A.counitApp_naturality i _) (fun _ _ => A.counitApp_naturality i _)

lemma postAction_dotPow_app (i : I) (n : ℕ) (M : LinearPresheaf k C₂ C₁) (X : C₂) :
    (((postAction C₂ A).dotPow i n).app M).hom.app (op X) =
      (A.dotPow i n).app (M.obj.obj (op X)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ≫ (A.dot i).app _) ih

variable {A} {Q : I → I → MvPolynomial (Fin 2) k}

/-- Composition on the values keeps the quiver Hecke relations. -/
theorem IsQuiverHecke.postAction (h : A.IsQuiverHecke Q) :
    (postAction C₂ A).IsQuiverHecke Q where
  nilHecke_left i M := LinearPresheaf.hom_ext fun X => h.nilHecke_left i (M.obj.obj (op X))
  nilHecke_right i M := LinearPresheaf.hom_ext fun X => h.nilHecke_right i (M.obj.obj (op X))
  dotSlide_left i j hij M :=
    LinearPresheaf.hom_ext fun X => h.dotSlide_left i j hij (M.obj.obj (op X))
  dotSlide_right i j hij M :=
    LinearPresheaf.hom_ext fun X => h.dotSlide_right i j hij (M.obj.obj (op X))
  cross_square i j M := LinearPresheaf.hom_ext fun X => by
    refine (h.cross_square i j (M.obj.obj (op X))).trans
      (Eq.symm ((LinearPresheaf.sum_app _ _ X).trans (Finset.sum_congr rfl fun m _ => ?_)))
    exact congrArg _ (congrArg₂ (· ≫ ·) (postAction_dotPow_app C₂ A i _ _ X)
      (congrArg _ (postAction_dotPow_app C₂ A j _ _ X)))
  braid i j l hl M := LinearPresheaf.hom_ext fun X => h.braid i j l hl (M.obj.obj (op X))
  braid_difference i j hij M := LinearPresheaf.hom_ext fun X => by
    refine (h.braid_difference i j hij (M.obj.obj (op X))).trans
      (Eq.symm ((LinearPresheaf.sum_app _ _ X).trans (Finset.sum_congr rfl fun m _ => ?_)))
    refine congrArg _ ((LinearPresheaf.sum_app _ _ X).trans (Finset.sum_congr rfl fun n _ => ?_))
    exact congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (postAction_dotPow_app C₂ A i _ _ X)
      (congrArg _ (congrArg _ (postAction_dotPow_app C₂ A i _ _ X))))
      (congrArg _ (postAction_dotPow_app C₂ A j _ _ X))

/-- A zigzag in the values gives one on presheaves. -/
theorem postAction_zigzag_pos (i : I)
    (h : ∀ N, (A.G (pos i)).map (A.unitApp i N) ≫ A.counitApp i ((A.G (pos i)).obj N) = 𝟙 _)
    (M : LinearPresheaf k C₂ C₁) :
    ((postAction C₂ A).G (pos i)).map ((postAction C₂ A).unitApp i M) ≫
      (postAction C₂ A).counitApp i (((postAction C₂ A).G (pos i)).obj M) = 𝟙 _ :=
  LinearPresheaf.hom_ext fun X => h (M.obj.obj (op X))

/-- The other zigzag in the values gives one on presheaves. -/
theorem postAction_zigzag_neg (i : I)
    (h : ∀ N, A.unitApp i ((A.G (neg i)).obj N) ≫ (A.G (neg i)).map (A.counitApp i N) = 𝟙 _)
    (M : LinearPresheaf k C₂ C₁) :
    (postAction C₂ A).unitApp i (((postAction C₂ A).G (neg i)).obj M) ≫
      ((postAction C₂ A).G (neg i)).map ((postAction C₂ A).counitApp i M) = 𝟙 _ :=
  LinearPresheaf.hom_ext fun X => h (M.obj.obj (op X))

end post

section pre

variable (C₁) (A : Action k C₂ I)

/-- The action by composition on the arguments. -/
def preAction : Action k (LinearPresheaf k C₂ C₁) I where
  G s := LinearPresheaf.preFunctor C₁ (A.G s)
  additive _ := inferInstance
  linear _ := inferInstance
  dot i := LinearPresheaf.natOfApp (fun M X => M.obj.map ((A.dot i).app X).op)
    (fun M _ _ f => ((M.map_op_comp _ _).trans
      (congrArg (fun g => M.obj.map g.op) ((A.dot i).naturality f).symm)).trans
        (M.map_op_comp _ _).symm)
    (fun α _ => (α.hom.naturality _).symm)
  cross i j := LinearPresheaf.natOfApp
    (fun M X => (KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op)
    (fun M _ _ f => (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg ((KLR.crossSign i j : k) • ·)
      (((M.map_op_comp _ _).trans
        (congrArg (fun g => M.obj.map g.op) (A.crossApp_naturality i j f).symm)).trans
          (M.map_op_comp _ _).symm)).trans (Linear.smul_comp _ _ _ _ _ _).symm))
    (fun α _ => (Linear.comp_smul _ _ _ _ _ _).trans
      ((congrArg ((KLR.crossSign i j : k) • ·) (α.hom.naturality _).symm).trans
        (Linear.smul_comp _ _ _ _ _ _).symm))
  unit i := LinearPresheaf.natOfApp (fun M X => M.obj.map (A.counitApp i X).op)
    (fun M _ _ f => ((M.map_op_comp _ _).trans
      (congrArg (fun g => M.obj.map g.op) (A.counitApp_naturality i f).symm)).trans
        (M.map_op_comp _ _).symm)
    (fun α _ => (α.hom.naturality _).symm)
  counit i := LinearPresheaf.natOfApp (fun M X => M.obj.map (A.unitApp i X).op)
    (fun M _ _ f => ((M.map_op_comp _ _).trans
      (congrArg (fun g => M.obj.map g.op) (A.unitApp_naturality i f).symm)).trans
        (M.map_op_comp _ _).symm)
    (fun α _ => (α.hom.naturality _).symm)

lemma dotPow_comp_dot_comm (i : I) (n : ℕ) (X : C₂) :
    (A.dot i).app X ≫ (A.dotPow i n).app X = (A.dotPow i n).app X ≫ (A.dot i).app X := by
  induction n with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih => rw [dotPow_succ_app, ← Category.assoc, ih]

lemma preAction_dotPow_app (i : I) (n : ℕ) (M : LinearPresheaf k C₂ C₁) (X : C₂) :
    (((preAction C₁ A).dotPow i n).app M).hom.app (op X) =
      M.obj.map ((A.dotPow i n).app X).op := by
  induction n with
  | zero => exact (M.obj.map_id _).symm
  | succ n ih =>
    refine (congrArg (· ≫ M.obj.map ((A.dot i).app X).op) ih).trans ?_
    exact (M.map_op_comp _ _).trans (congrArg (fun g => M.obj.map g.op)
      (dotPow_comp_dot_comm A i n X))

variable {A} {Q : I → I → MvPolynomial (Fin 2) k}

/-- A zigzag in the arguments gives one on presheaves. -/
theorem preAction_zigzag_pos (i : I)
    (h : ∀ N, (A.G (pos i)).map (A.unitApp i N) ≫ A.counitApp i ((A.G (pos i)).obj N) = 𝟙 _)
    (M : LinearPresheaf k C₂ C₁) :
    ((Action.preAction C₁ A).G (pos i)).map ((preAction C₁ A).unitApp i M) ≫
      (preAction C₁ A).counitApp i (((Action.preAction C₁ A).G (pos i)).obj M) = 𝟙 _ :=
  LinearPresheaf.hom_ext fun X => (M.map_op_comp _ _).trans
    ((congrArg (fun g => M.obj.map g.op) (h X)).trans (M.obj.map_id _))

/-- The other zigzag in the arguments gives one on presheaves. -/
theorem preAction_zigzag_neg (i : I)
    (h : ∀ N, A.unitApp i ((A.G (neg i)).obj N) ≫ (A.G (neg i)).map (A.counitApp i N) = 𝟙 _)
    (M : LinearPresheaf k C₂ C₁) :
    (preAction C₁ A).unitApp i (((Action.preAction C₁ A).G (neg i)).obj M) ≫
      ((Action.preAction C₁ A).G (neg i)).map ((preAction C₁ A).counitApp i M) = 𝟙 _ :=
  LinearPresheaf.hom_ext fun X => (M.map_op_comp _ _).trans
    ((congrArg (fun g => M.obj.map g.op) (h X)).trans (M.obj.map_id _))

/-- Composition on the arguments keeps the quiver Hecke relations with the two variables of the
parameters exchanged. -/
theorem IsQuiverHecke.preAction (h : A.IsQuiverHecke Q)
    (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) :
    (preAction C₁ A).IsQuiverHecke Q where
  nilHecke_left i M := LinearPresheaf.hom_ext fun X => by
    show M.obj.map ((A.G (pos i)).map ((A.dot i).app X)).op ≫
        ((KLR.crossSign i i : k) • M.obj.map (A.crossApp i i X).op) -
      ((KLR.crossSign i i : k) • M.obj.map (A.crossApp i i X).op) ≫
        M.obj.map ((A.dot i).app ((A.G (pos i)).obj X)).op = 𝟙 _
    rw [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, M.map_op_comp, KLR.crossSign_self,
      neg_one_smul, neg_one_smul, neg_sub_neg, ← M.obj.map_sub, ← op_sub, h.nilHecke_left i X]
    exact M.obj.map_id _
  nilHecke_right i M := LinearPresheaf.hom_ext fun X => by
    show ((KLR.crossSign i i : k) • M.obj.map (A.crossApp i i X).op) ≫
        M.obj.map ((A.G (pos i)).map ((A.dot i).app X)).op -
      M.obj.map ((A.dot i).app ((A.G (pos i)).obj X)).op ≫
        ((KLR.crossSign i i : k) • M.obj.map (A.crossApp i i X).op) = 𝟙 _
    rw [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, M.map_op_comp, KLR.crossSign_self,
      neg_one_smul, neg_one_smul, neg_sub_neg, ← M.obj.map_sub, ← op_sub, h.nilHecke_right i X]
    exact M.obj.map_id _
  dotSlide_left i j hij M := LinearPresheaf.hom_ext fun X => by
    show M.obj.map ((A.G (pos j)).map ((A.dot i).app X)).op ≫
        ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op) =
      ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op) ≫
        M.obj.map ((A.dot i).app ((A.G (pos j)).obj X)).op
    rw [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, M.map_op_comp,
      h.dotSlide_left i j hij X]
  dotSlide_right i j hij M := LinearPresheaf.hom_ext fun X => by
    show M.obj.map ((A.dot j).app ((A.G (pos i)).obj X)).op ≫
        ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op) =
      ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op) ≫
        M.obj.map ((A.G (pos i)).map ((A.dot j).app X)).op
    rw [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, M.map_op_comp,
      h.dotSlide_right i j hij X]
  cross_square i j M := LinearPresheaf.hom_ext fun X => by
    classical
    refine Eq.trans (b := M.obj.map (A.evalTwo (Q j i) j i X).op) ?_ ?_
    · show ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j X).op) ≫
        ((KLR.crossSign j i : k) • M.obj.map (A.crossApp j i X).op) = _
      rw [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, smul_smul, KLR.crossSign_comm j i,
        KLR.crossSign_mul_self, one_smul, h.cross_square]
    · have hs : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap _ _).injective
      refine Eq.symm ((LinearPresheaf.sum_app _ _ X).trans (Eq.symm ?_))
      rw [← hQ i j, evalTwo, support_rename_of_injective hs,
        Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hs h, M.map_op_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
        simp
      have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
        simp
      rw [coeff_rename_mapDomain _ hs, h0, h1, M.map_op_smul, ← M.map_op_comp]
      exact congrArg (coeff m (Q i j) • ·) (congrArg₂ (· ≫ ·)
        (preAction_dotPow_app C₁ A i (m 0) (((Action.preAction C₁ A).G (pos j)).obj M) X).symm
        (preAction_dotPow_app C₁ A j (m 1) M ((A.G (pos i)).obj X)).symm)
  braid i j l hl M := LinearPresheaf.hom_ext fun X => by
    show ((KLR.crossSign i j : k) • M.obj.map ((A.G (pos l)).map (A.crossApp i j X)).op) ≫
        ((KLR.crossSign i l : k) • M.obj.map (A.crossApp i l ((A.G (pos j)).obj X)).op) ≫
          ((KLR.crossSign j l : k) • M.obj.map ((A.G (pos i)).map (A.crossApp j l X)).op) =
      ((KLR.crossSign j l : k) • M.obj.map (A.crossApp j l ((A.G (pos i)).obj X)).op) ≫
        ((KLR.crossSign i l : k) • M.obj.map ((A.G (pos j)).map (A.crossApp i l X)).op) ≫
          ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j ((A.G (pos l)).obj X)).op)
    simp only [Linear.comp_smul, Linear.smul_comp, M.map_op_comp, smul_smul, Category.assoc]
    rw [h.braid i j l hl X]
    congr 1
    ring
  braid_difference i j hij M := LinearPresheaf.hom_ext fun X => by
    refine Eq.trans (b := M.obj.map (A.evalDiff (Q i j) i j X).op) ?_ ?_
    · show ((KLR.crossSign i j : k) • M.obj.map ((A.G (pos i)).map (A.crossApp i j X)).op) ≫
          ((KLR.crossSign i i : k) • M.obj.map (A.crossApp i i ((A.G (pos j)).obj X)).op) ≫
            ((KLR.crossSign j i : k) • M.obj.map ((A.G (pos i)).map (A.crossApp j i X)).op) -
        ((KLR.crossSign j i : k) • M.obj.map (A.crossApp j i ((A.G (pos i)).obj X)).op) ≫
          ((KLR.crossSign i i : k) • M.obj.map ((A.G (pos j)).map (A.crossApp i i X)).op) ≫
            ((KLR.crossSign i j : k) • M.obj.map (A.crossApp i j ((A.G (pos i)).obj X)).op) = _
      simp only [KLR.crossSign_of_ne hij, KLR.crossSign_of_ne hij.symm, KLR.crossSign_self,
          one_smul,
        neg_one_smul, Preadditive.neg_comp, Preadditive.comp_neg, M.map_op_comp, Category.assoc]
      rw [← h.braid_difference i j hij X, op_sub, M.obj.map_sub]
      abel
    · refine Eq.symm ((LinearPresheaf.sum_app _ _ X).trans (Eq.symm ?_))
      rw [evalDiff, M.map_op_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [M.map_op_smul, M.map_op_sum, ← Finset.sum_range_reflect _ (m 0)]
      refine congrArg (coeff m (Q i j) • ·)
        (Eq.symm ((LinearPresheaf.sum_app _ _ X).trans (Eq.symm ?_)))
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : m 0 - 1 - (m 0 - 1 - n) = n := by
        have := Finset.mem_range.1 hn
        omega
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
        (congrArg₂ (· ≫ ·)
          (preAction_dotPow_app C₁ A i n (((Action.preAction C₁ A).G (pos j)).obj
            (((Action.preAction C₁ A).G (pos i)).obj M)) X).symm
          (preAction_dotPow_app C₁ A i (m 0 - 1 - n) M
            ((A.G (pos j)).obj ((A.G (pos i)).obj X))).symm)
        (preAction_dotPow_app C₁ A j (m 1) (((Action.preAction C₁ A).G (pos i)).obj M)
          ((A.G (pos i)).obj X)).symm)
      show _ = (M.obj.map ((A.G (pos i)).map ((A.G (pos j)).map ((A.dotPow i n).app X))).op ≫
        M.obj.map ((A.dotPow i (m 0 - 1 - n)).app _).op) ≫
          M.obj.map ((A.G (pos i)).map ((A.dotPow j (m 1)).app _)).op
      rw [M.map_op_comp, M.map_op_comp, hn']
      congr 2
      simp only [Category.assoc]
      rw [← (A.G (pos i)).map_comp, (A.dotPow j (m 1)).naturality, (A.G (pos i)).map_comp,
        ← Category.assoc, ← (A.dotPow i (m 0 - 1 - n)).naturality, Category.assoc]

end pre

variable (A₁ : Action k C₁ I) (A₂ : Action k C₂ I)

/-- Composition on the values commutes with composition on the arguments. -/
def interchange : Interchange (postAction C₂ A₁) (preAction C₁ A₂) where
  iso _ _ := Iso.refl _
  dot_left _ _ _ := LinearPresheaf.hom_ext fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  dot_right s j M := LinearPresheaf.hom_ext fun X =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  cross_left i j t M := LinearPresheaf.hom_ext fun X => by
    show A₁.crossApp i j (M.obj.obj (op ((A₂.G t).obj X))) ≫ (A₁.G (pos j)).map (𝟙 _) ≫ 𝟙 _ =
      (A₁.G (pos i)).map (𝟙 _) ≫ 𝟙 _ ≫ A₁.crossApp i j (M.obj.obj (op ((A₂.G t).obj X)))
    simp
  cross_right s i j M := LinearPresheaf.hom_ext fun X => by
    show (A₁.G s).map ((KLR.crossSign i j : k) • M.obj.map (A₂.crossApp i j X).op) ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ ((KLR.crossSign i j : k) • (A₁.G s).map (M.obj.map (A₂.crossApp i j X).op))
    simp [Functor.map_smul]
  unit_left i t M := LinearPresheaf.hom_ext fun X => by
    show A₁.unitApp i (M.obj.obj (op ((A₂.G t).obj X))) ≫ (A₁.G (neg i)).map (𝟙 _) ≫ 𝟙 _ =
      A₁.unitApp i (M.obj.obj (op ((A₂.G t).obj X)))
    simp
  counit_left i t M := LinearPresheaf.hom_ext fun X => by
    show (A₁.G (pos i)).map (𝟙 _) ≫ 𝟙 _ ≫ A₁.counitApp i (M.obj.obj (op ((A₂.G t).obj X))) =
      A₁.counitApp i (M.obj.obj (op ((A₂.G t).obj X)))
    simp
  unit_right _ _ _ := LinearPresheaf.hom_ext fun _ =>
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)
  counit_right _ _ _ := LinearPresheaf.hom_ext fun _ =>
    (Category.id_comp _).trans (Category.id_comp _)

end Canon.TwoKacMoody.Action

end
