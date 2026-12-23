/-
The grading of the bimodules over the algebra of functions on the group.
-/
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.Bimod.TensorPi
import Canon.Lemmas.TensorCat.EquivariantFusion.FunctionAlgebra
import Canon.Lemmas.TensorCat.GradingOfProjections

/-!
# The grading of the bimodules over the algebra of functions

Let `T` be an action of a finite group `G` on a monoidal category `C`, as in
`TensorCat.Equivariant.funAlg`, and `M` a bimodule over the algebra of functions on `G` in the
equivariantization. The points of the algebra act on the underlying object of `M` on the left
and on the right by orthogonal idempotents `lproj M g` and `rproj M g`, which the structure
isomorphisms of `M` permute. The sums `∑ g, lproj M g ≫ rproj M (g * d)` are maps of bimodules,
and they are the projections of a grading of the category of bimodules by `G`.

* `TensorCat.Equivariant.lproj`, `TensorCat.Equivariant.rproj`: the idempotents.
* `TensorCat.Equivariant.gradeProj M d`: the projection of degree `d`.
* `TensorCat.Equivariant.bimodGrading T hss`: the grading of the bimodules, when each of them
  is a direct sum of finitely many simple bimodules.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

section Proj

variable (M : BimodCatB (funAlg T))

/-- The left action of a bimodule over the algebra of functions, in `C`. -/
noncomputable def actL : (⨁ indFamily T (𝟙_ C)) ⊗ M.X.obj ⟶ M.X.obj :=
  M.actLeft.1

/-- The right action of a bimodule over the algebra of functions, in `C`. -/
noncomputable def actR : M.X.obj ⊗ (⨁ indFamily T (𝟙_ C)) ⟶ M.X.obj :=
  M.actRight.1

/-- The left action of a bimodule over the algebra of functions is associative. -/
theorem actL_assoc :
    (indMulHom T (𝟙_ C) (𝟙_ C) ≫ biproduct.map fun x => (T.F x).map (λ_ (𝟙_ C)).hom) ▷
        M.X.obj ≫ actL M =
      (α_ (⨁ indFamily T (𝟙_ C)) (⨁ indFamily T (𝟙_ C)) M.X.obj).hom ≫
        (⨁ indFamily T (𝟙_ C)) ◁ actL M ≫ actL M :=
  congrArg Subtype.val M.left_assoc

/-- The right action of a bimodule over the algebra of functions is associative. -/
theorem actR_assoc :
    M.X.obj ◁ (indMulHom T (𝟙_ C) (𝟙_ C) ≫
        biproduct.map fun x => (T.F x).map (λ_ (𝟙_ C)).hom) ≫ actR M =
      (α_ M.X.obj (⨁ indFamily T (𝟙_ C)) (⨁ indFamily T (𝟙_ C))).inv ≫
        actR M ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M :=
  congrArg Subtype.val M.right_assoc

/-- The left and the right action of a bimodule over the algebra of functions commute. -/
theorem actL_actR :
    actL M ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M =
      (α_ (⨁ indFamily T (𝟙_ C)) M.X.obj (⨁ indFamily T (𝟙_ C))).hom ≫
        (⨁ indFamily T (𝟙_ C)) ◁ actR M ≫ actL M :=
  congrArg Subtype.val M.middle_assoc

/-- The unit of the algebra of functions acts on the left by the identity. -/
theorem one_actL : indUnitHom T ▷ M.X.obj ≫ actL M = (λ_ M.X.obj).hom :=
  congrArg Subtype.val M.one_actLeft

/-- The unit of the algebra of functions acts on the right by the identity. -/
theorem actR_one : M.X.obj ◁ indUnitHom T ≫ actR M = (ρ_ M.X.obj).hom :=
  congrArg Subtype.val M.actRight_one

/-- The left action of a bimodule over the algebra of functions is a morphism of equivariant
objects. -/
theorem map_actL_comp (x : G) :
    (T.F x).map (actL M) ≫ (M.X.u x).hom =
      Functor.OplaxMonoidal.δ (T.F x) (⨁ indFamily T (𝟙_ C)) M.X.obj ≫
        (indHom T (𝟙_ C) x ⊗ₘ (M.X.u x).hom) ≫ actL M :=
  (M.actLeft.2 x).trans (Category.assoc _ _ _)

/-- The right action of a bimodule over the algebra of functions is a morphism of equivariant
objects. -/
theorem map_actR_comp (x : G) :
    (T.F x).map (actR M) ≫ (M.X.u x).hom =
      Functor.OplaxMonoidal.δ (T.F x) M.X.obj (⨁ indFamily T (𝟙_ C)) ≫
        ((M.X.u x).hom ⊗ₘ indHom T (𝟙_ C) x) ≫ actR M :=
  (M.actRight.2 x).trans (Category.assoc _ _ _)

/-- A map of bimodules over the algebra of functions commutes with the left actions. -/
theorem actL_comp_hom {M N : BimodCatB (funAlg T)} (f : M ⟶ N) :
    actL M ≫ f.hom.1 = (⨁ indFamily T (𝟙_ C)) ◁ f.hom.1 ≫ actL N :=
  congrArg Subtype.val f.left_act_hom

/-- A map of bimodules over the algebra of functions commutes with the right actions. -/
theorem actR_comp_hom {M N : BimodCatB (funAlg T)} (f : M ⟶ N) :
    actR M ≫ f.hom.1 = f.hom.1 ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR N :=
  congrArg Subtype.val f.right_act_hom

/-- The idempotent of the underlying object of a bimodule over the algebra of functions by
which the point of `g` acts on the left. -/
noncomputable def lproj (g : G) : M.X.obj ⟶ M.X.obj :=
  Bimod.leftPoint (actL M) (indPoint T g)

/-- The idempotent of the underlying object of a bimodule over the algebra of functions by
which the point of `g` acts on the right. -/
noncomputable def rproj (g : G) : M.X.obj ⟶ M.X.obj :=
  Bimod.rightPoint (actR M) (indPoint T g)

/-- The left idempotents commute with the right idempotents. -/
theorem lproj_comp_rproj (g h : G) : lproj M g ≫ rproj M h = rproj M h ≫ lproj M g :=
  Bimod.leftPoint_comp_rightPoint (actL_actR M) _ _

/-- A map of bimodules over the algebra of functions commutes with the left idempotents. -/
theorem lproj_comp_hom {M N : BimodCatB (funAlg T)} (f : M ⟶ N) (g : G) :
    lproj M g ≫ f.hom.1 = f.hom.1 ≫ lproj N g :=
  Bimod.leftPoint_comp_hom (actL_comp_hom f) _

/-- A map of bimodules over the algebra of functions commutes with the right idempotents. -/
theorem rproj_comp_hom {M N : BimodCatB (funAlg T)} (f : M ⟶ N) (g : G) :
    rproj M g ≫ f.hom.1 = f.hom.1 ≫ rproj N g :=
  Bimod.rightPoint_comp_hom (actR_comp_hom f) _

/-- The structure isomorphisms of a bimodule permute the left idempotents. -/
theorem map_lproj_comp (x g : G) :
    (T.F x).map (lproj M g) ≫ (M.X.u x).hom = (M.X.u x).hom ≫ lproj M (x * g) :=
  Bimod.map_leftPoint_comp (T.F x) (map_actL_comp M x) (map_indPoint_comp_indHom T x g)

/-- The structure isomorphisms of a bimodule permute the right idempotents. -/
theorem map_rproj_comp (x g : G) :
    (T.F x).map (rproj M g) ≫ (M.X.u x).hom = (M.X.u x).hom ≫ rproj M (x * g) :=
  Bimod.map_rightPoint_comp (T.F x) (map_actR_comp M x) (map_indPoint_comp_indHom T x g)

/-- The left action commutes with the right idempotents. -/
theorem actL_comp_rproj (g : G) :
    actL M ≫ rproj M g = (⨁ indFamily T (𝟙_ C)) ◁ rproj M g ≫ actL M :=
  Bimod.comp_rightPoint_of_middle (actL_actR M) _

/-- The right action commutes with the left idempotents. -/
theorem actR_comp_lproj (g : G) :
    actR M ≫ lproj M g = lproj M g ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M :=
  Bimod.comp_leftPoint_of_middle (actL_actR M) _

variable [MonoidalPreadditive C]

/-- The left idempotents are orthogonal idempotents. -/
theorem lproj_comp_lproj [DecidableEq G] (g h : G) :
    lproj M g ≫ lproj M h = if g = h then lproj M g else 0 :=
  Bimod.leftPoint_comp_leftPoint_of_idempotents (indPoint_tensor_indPoint_comp_mul T)
    (actL_assoc M) g h

/-- The right idempotents are orthogonal idempotents. -/
theorem rproj_comp_rproj [DecidableEq G] (g h : G) :
    rproj M g ≫ rproj M h = if g = h then rproj M g else 0 :=
  Bimod.rightPoint_comp_rightPoint_of_idempotents (indPoint_tensor_indPoint_comp_mul T)
    (actR_assoc M) g h

/-- The left idempotents add up to the identity. -/
theorem sum_lproj : ∑ g, lproj M g = 𝟙 M.X.obj :=
  Bimod.sum_leftPoint (sum_indPoint T) (one_actL M)

/-- The right idempotents add up to the identity. -/
theorem sum_rproj : ∑ g, rproj M g = 𝟙 M.X.obj :=
  Bimod.sum_rightPoint (sum_indPoint T) (actR_one M)

/-- The left action commutes with the left idempotents: the algebra of functions is
commutative. -/
theorem actL_comp_lproj (g : G) :
    actL M ≫ lproj M g = (⨁ indFamily T (𝟙_ C)) ◁ lproj M g ≫ actL M := by
  classical
  have hc := Bimod.leftPoint_mul_eq_rightPoint_mul (sum_indCopoint_comp_indPoint T)
    (indPoint_tensor_indPoint_comp_mul T) g
  have h1 := Bimod.comp_leftPoint (actL_assoc M) (indPoint T g)
  have h2 := Bimod.whiskerLeft_leftPoint_comp (actL_assoc M) (indPoint T g)
  rw [hc] at h1
  exact h1.trans h2.symm

/-- The right action commutes with the right idempotents: the algebra of functions is
commutative. -/
theorem actR_comp_rproj (g : G) :
    actR M ≫ rproj M g = rproj M g ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M := by
  classical
  have hc := Bimod.leftPoint_mul_eq_rightPoint_mul (sum_indCopoint_comp_indPoint T)
    (indPoint_tensor_indPoint_comp_mul T) g
  have h1 := Bimod.comp_rightPoint (actR_assoc M) (indPoint T g)
  have h2 := Bimod.rightPoint_whiskerRight_comp_self (actR_assoc M) (indPoint T g)
  rw [← hc] at h1
  exact h1.trans h2.symm

omit [MonoidalPreadditive C] in
/-- The sum of the products of the left idempotent of `g` and the right idempotent of `g * d`
is a morphism of equivariant objects. -/
theorem isHom_gradeProj (d : G) : IsHom M.X M.X (∑ g, lproj M g ≫ rproj M (g * d)) :=
  fun x => by
  rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    ← Equiv.sum_comp (Equiv.mulLeft x) fun g => (M.X.u x).hom ≫ lproj M g ≫ rproj M (g * d)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Functor.map_comp, Category.assoc, map_rproj_comp, reassoc_of% map_lproj_comp M x g,
    Equiv.coe_mulLeft, mul_assoc]

/-- The sum of the products of the left idempotent of `g` and the right idempotent of `g * d`
commutes with the left action. -/
theorem actL_comp_sum (d : G) :
    actL M ≫ ∑ g, lproj M g ≫ rproj M (g * d) =
      (⨁ indFamily T (𝟙_ C)) ◁ (∑ g, lproj M g ≫ rproj M (g * d)) ≫ actL M := by
  rw [Preadditive.comp_sum, whiskerLeft_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by
    rw [reassoc_of% actL_comp_lproj M g, actL_comp_rproj,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The sum of the products of the left idempotent of `g` and the right idempotent of `g * d`
commutes with the right action. -/
theorem actR_comp_sum (d : G) :
    actR M ≫ ∑ g, lproj M g ≫ rproj M (g * d) =
      (∑ g, lproj M g ≫ rproj M (g * d)) ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M := by
  rw [Preadditive.comp_sum, sum_whiskerRight, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by
    rw [reassoc_of% actR_comp_lproj M g, actR_comp_rproj, comp_whiskerRight, Category.assoc]

/-- The projection onto the part of degree `d` of a bimodule over the algebra of functions:
the sum of the products of the left idempotent of `g` and the right idempotent of `g * d`. -/
noncomputable def gradeProj (d : G) : M ⟶ M where
  hom := ⟨∑ g, lproj M g ≫ rproj M (g * d), isHom_gradeProj M d⟩
  left_act_hom := Subtype.ext (actL_comp_sum M d)
  right_act_hom := Subtype.ext (actR_comp_sum M d)

/-- The projection onto the part of degree `d`, on the underlying object. -/
theorem gradeProj_hom_val (d : G) :
    (gradeProj M d).hom.1 = ∑ g, lproj M g ≫ rproj M (g * d) :=
  rfl

/-- The projections of degree `d` commute with the maps of bimodules. -/
theorem gradeProj_comp_hom {M N : BimodCatB (funAlg T)} (f : M ⟶ N) (d : G) :
    gradeProj M d ≫ f = f ≫ gradeProj N d := by
  apply Bimod.hom_ext
  apply Subtype.ext
  change (∑ g, lproj M g ≫ rproj M (g * d)) ≫ f.hom.1 =
    f.hom.1 ≫ ∑ g, lproj N g ≫ rproj N (g * d)
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun g _ => by
    rw [Category.assoc, rproj_comp_hom, reassoc_of% lproj_comp_hom f g]

/-- The projections of different degrees are orthogonal. -/
theorem gradeProj_val_comp_of_ne {d d' : G} (h : d ≠ d') :
    (gradeProj M d).hom.1 ≫ (gradeProj M d').hom.1 = 0 := by
  classical
  rw [gradeProj_hom_val, gradeProj_hom_val, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun g' _ => ?_
  rw [Category.assoc, ← reassoc_of% lproj_comp_rproj M g' (g * d),
    reassoc_of% lproj_comp_lproj M g g', rproj_comp_rproj]
  by_cases hg : g = g'
  · subst hg
    rw [if_pos rfl, if_neg fun h' => h (mul_left_cancel h'), comp_zero]
  · rw [if_neg hg, zero_comp]

/-- The projections of all degrees add up to the identity. -/
theorem sum_gradeProj_val : ∑ d, (gradeProj M d).hom.1 = 𝟙 M.X.obj := by
  simp only [gradeProj_hom_val]
  rw [Finset.sum_comm]
  calc ∑ g, ∑ d, lproj M g ≫ rproj M (g * d) = ∑ g, lproj M g ≫ ∑ d, rproj M d := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Preadditive.comp_sum]
        exact Equiv.sum_comp (Equiv.mulLeft g) fun d => lproj M g ≫ rproj M d
    _ = 𝟙 M.X.obj := by
        simp only [sum_rproj, Category.comp_id]
        exact sum_lproj M

/-- On a bimodule whose projection of degree `d` is the identity, the left idempotent of `g` is
the right idempotent of `g * d`. -/
theorem lproj_eq_rproj_of_gradeProj {d : G} (h : (gradeProj M d).hom.1 = 𝟙 M.X.obj) (g : G) :
    lproj M g = rproj M (g * d) := by
  classical
  rw [gradeProj_hom_val] at h
  have h1 : lproj M g = lproj M g ≫ rproj M (g * d) := by
    calc lproj M g = lproj M g ≫ ∑ g', lproj M g' ≫ rproj M (g' * d) := by
          rw [h, Category.comp_id]
      _ = lproj M g ≫ rproj M (g * d) := by
          rw [Preadditive.comp_sum, Finset.sum_eq_single g]
          · rw [← Category.assoc, lproj_comp_lproj, if_pos rfl]
          · intro g' _ hg'
            rw [← Category.assoc, lproj_comp_lproj, if_neg (Ne.symm hg'), zero_comp]
          · intro hg
            exact absurd (Finset.mem_univ g) hg
  have h2 : rproj M (g * d) = lproj M g ≫ rproj M (g * d) := by
    calc rproj M (g * d) = (∑ g', lproj M g' ≫ rproj M (g' * d)) ≫ rproj M (g * d) := by
          rw [h, Category.id_comp]
      _ = lproj M g ≫ rproj M (g * d) := by
          rw [Preadditive.sum_comp, Finset.sum_eq_single g]
          · rw [Category.assoc, rproj_comp_rproj, if_pos rfl]
          · intro g' _ hg'
            rw [Category.assoc, rproj_comp_rproj, if_neg fun h' => hg' (mul_right_cancel h'),
              comp_zero]
          · intro hg
            exact absurd (Finset.mem_univ g) hg
  exact h1.trans h2.symm

/-- The projection of degree `d` is the identity on a bimodule on which the left idempotent of
`g` is the right idempotent of `g * d`, for all `g`. -/
theorem gradeProj_val_of_lproj_eq_rproj {d : G} (h : ∀ g, lproj M g = rproj M (g * d)) :
    (gradeProj M d).hom.1 = 𝟙 M.X.obj := by
  classical
  rw [gradeProj_hom_val, ← sum_lproj M]
  exact Finset.sum_congr rfl fun g _ => by rw [← h g, lproj_comp_lproj, if_pos rfl]

end Proj

section Tensor

variable [MonoidalPreadditive C] [HasCoequalizers (Equivariant T)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (M N : BimodCatB (funAlg T))

/-- The projection onto the tensor product of two bimodules over the algebra of functions,
in `C`. -/
noncomputable def tensorπHom : M.X.obj ⊗ N.X.obj ⟶ (M.tensorBimod N).X.obj :=
  (Bimod.tensorπ M N).1

omit [MonoidalPreadditive C] in
/-- The left idempotents of a tensor product of bimodules are induced by those of the first
factor. -/
theorem tensorπHom_comp_lproj (g : G) :
    tensorπHom M N ≫ lproj (M.tensorBimod N) g = lproj M g ▷ N.X.obj ≫ tensorπHom M N :=
  Bimod.comp_leftPoint_of_whiskerLeft
    (congrArg Subtype.val (Bimod.whiskerLeft_tensorπ_actLeft M N)) _

omit [MonoidalPreadditive C] in
/-- The right idempotents of a tensor product of bimodules are induced by those of the second
factor. -/
theorem tensorπHom_comp_rproj (g : G) :
    tensorπHom M N ≫ rproj (M.tensorBimod N) g = M.X.obj ◁ rproj N g ≫ tensorπHom M N :=
  Bimod.comp_rightPoint_of_whiskerRight
    (congrArg Subtype.val (Bimod.tensorπ_whiskerRight_actRight M N)) _

omit [MonoidalPreadditive C] in
/-- On the tensor product of two bimodules the right idempotents of the first factor and the
left idempotents of the second factor agree. -/
theorem rproj_whiskerRight_comp_tensorπHom (g : G) :
    rproj M g ▷ N.X.obj ≫ tensorπHom M N = M.X.obj ◁ lproj N g ≫ tensorπHom M N :=
  Bimod.rightPoint_whiskerRight_comp (congrArg Subtype.val (Bimod.tensorπ_condition M N)) _

/-- The tensor product of bimodules of degrees `a` and `b` has degree `a * b`. -/
theorem gradeProj_tensorBimod {a b : G} (hM : gradeProj M a = 𝟙 M) (hN : gradeProj N b = 𝟙 N) :
    gradeProj (M.tensorBimod N) (a * b) = 𝟙 (M.tensorBimod N) := by
  classical
  have hMg := lproj_eq_rproj_of_gradeProj M (congrArg (fun f : M ⟶ M => f.hom.1) hM)
  have hNg := lproj_eq_rproj_of_gradeProj N (congrArg (fun f : N ⟶ N => f.hom.1) hN)
  have key : tensorπHom M N ≫ ∑ g, lproj (M.tensorBimod N) g ≫
      rproj (M.tensorBimod N) (g * (a * b)) = tensorπHom M N := by
    calc tensorπHom M N ≫ ∑ g, lproj (M.tensorBimod N) g ≫
          rproj (M.tensorBimod N) (g * (a * b))
        = ∑ g, rproj M (g * a) ▷ N.X.obj ≫ tensorπHom M N := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [reassoc_of% tensorπHom_comp_lproj M N g, tensorπHom_comp_rproj, ← mul_assoc,
            ← hNg (g * a), ← rproj_whiskerRight_comp_tensorπHom, hMg g,
            ← comp_whiskerRight_assoc, rproj_comp_rproj, if_pos rfl]
      _ = (∑ g, rproj M g) ▷ N.X.obj ≫ tensorπHom M N := by
          rw [sum_whiskerRight, Preadditive.sum_comp]
          exact Equiv.sum_comp (Equiv.mulRight a) fun g => rproj M g ▷ N.X.obj ≫ tensorπHom M N
      _ = tensorπHom M N := by rw [sum_rproj, id_whiskerRight, Category.id_comp]
  apply Bimod.hom_ext
  have : Epi (Bimod.tensorπ M N) := Bimod.epi_tensorπ M N
  rw [← cancel_epi (Bimod.tensorπ M N)]
  exact Subtype.ext (key.trans (Category.comp_id _).symm)

end Tensor

section Grading

variable [MonoidalPreadditive C] [HasCoequalizers (Equivariant T)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [HasCoequalizers (Equivariant T)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projections of all degrees of a bimodule add up to the identity. -/
theorem sum_gradeProj (M : BimodCatB (funAlg T)) : ∑ d, gradeProj M d = 𝟙 M := by
  apply Bimod.hom_ext
  apply Subtype.ext
  have h1 : (∑ d, gradeProj M d).hom.1 = ∑ d, (gradeProj M d).hom.1 :=
    map_sum ({ toFun := fun f : M ⟶ M => f.hom.1, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (M ⟶ M) →+ (M.X.obj ⟶ M.X.obj)) _ _
  exact h1.trans (sum_gradeProj_val M)

variable (T) in
/-- The grading by the group of the category of bimodules over the algebra of functions on the
group, when every bimodule is a direct sum of finitely many simple bimodules: a bimodule has
degree `d` when its projection of degree `d` is the identity, that is when the point of `g`
acts on the left as the point of `g * d` acts on the right. -/
noncomputable def bimodGrading [HasKernels (BimodCatB (funAlg T))]
    (hss : ∀ M : BimodCatB (funAlg T), ∃ (n : ℕ) (S : Fin n → BimodCatB (funAlg T))
      (b : Bicone S), (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt)) :
    Grading G (BimodCatB (funAlg T)) :=
  haveI := BimodCatB.monoidalPreadditiveB (funAlg T)
  Grading.ofProjections hss (fun d (M : BimodCatB (funAlg T)) => gradeProj M d)
    (fun d _ _ f => gradeProj_comp_hom f d)
    (fun _ _ h M => Bimod.hom_ext _ _ (Subtype.ext (gradeProj_val_comp_of_ne M h)))
    (fun M => sum_gradeProj M)
    (fun _ _ M N hM hN => gradeProj_tensorBimod M N hM hN)

end Grading

end Equivariant

end TensorCat
