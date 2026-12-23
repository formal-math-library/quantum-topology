import Canon.TemperleyLieb.Fusion
import Canon.Lemmas.TemperleyLieb.MinimalIdeal
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Canon.Lemmas.CategoryTheory.MatMonoidal.Monoidal
import Canon.Lemmas.TensorCat.MatCompletion

/-!
# Negligible morphisms of the additive envelope of the idempotent completion

The idempotent completion (Karoubi envelope) of the Temperley–Lieb category is a linear monoidal
category, and so is its additive envelope, the category of finite families of its objects and
matrices of morphisms. The Markov trace extends to the endomorphisms of a family: the trace of a
matrix is the sum of the Markov traces of its diagonal entries.

* `karoubiMonoidalCategory`, `karoubiMonoidalLinear`, `envelopeMonoidalCategory`,
  `envelopeLinear`, `envelopeMonoidalLinear`: the instances;
* `sum_markovTrace_comp_comm`: the trace of a composite of two matrices does not depend on the
  order of the factors;
* `forall_sum_markovTrace_comp_eq_zero_iff`: the trace of `F ≫ G` vanishes for every `G` exactly
  when all the entries of `F` are negligible morphisms of the Temperley–Lieb category;
* `isNegligible_comp_apply_left`, `isNegligible_comp_apply_right`,
  `isNegligible_tensorHom_apply_left`, `isNegligible_tensorHom_apply_right`: the matrices with
  negligible entries are stable under composition and under tensor products with arbitrary
  matrices.
-/

open CategoryTheory MonoidalCategory
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

universe u

namespace TemperleyLiebB

variable {k : Type u} [CommRing k] {δ : k}

/-- The idempotent completion of the Temperley–Lieb category is monoidal: the tensor product of
`(a, e)` and `(b, e')` is `(a + b, e ⊗ e')`. -/
noncomputable instance karoubiMonoidalCategory :
    MonoidalCategory (Idempotents.Karoubi (TLCat k δ)) :=
  Idempotents.Karoubi.monoidalCategory

/-- The tensor product of the idempotent completion of the Temperley–Lieb category is linear in
each variable. -/
instance karoubiMonoidalLinear : MonoidalLinear k (Idempotents.Karoubi (TLCat k δ)) :=
  Idempotents.Karoubi.monoidalLinear k

/-- The additive envelope of the idempotent completion of the Temperley–Lieb category is
monoidal: the tensor product of two families is the family of the tensor products of their
members, indexed by the pairs of indices, and the tensor product of two matrices is the matrix of
the tensor products of their entries. -/
noncomputable instance envelopeMonoidalCategory :
    MonoidalCategory (Mat_ (Idempotents.Karoubi (TLCat k δ))) :=
  CategoryTheory.Mat_.instMonoidalCategory_canon

/-- The additive envelope of the idempotent completion of the Temperley–Lieb category is linear:
the scalars act on the entries of a matrix of morphisms. -/
noncomputable instance envelopeLinear :
    Linear k (Mat_ (Idempotents.Karoubi (TLCat k δ))) :=
  TensorCat.matCompletionLinear k _

/-- The tensor product of the additive envelope of the idempotent completion of the
Temperley–Lieb category is linear in each variable. -/
instance envelopeMonoidalLinear :
    MonoidalLinear k (Mat_ (Idempotents.Karoubi (TLCat k δ))) where
  whiskerLeft_smul M {N N'} r f := by
    refine funext fun p => funext fun q => ?_
    change (𝟙 M : M ⟶ M) p.1 q.1 ⊗ₘ (r • f p.2 q.2) = r • ((𝟙 M : M ⟶ M) p.1 q.1 ⊗ₘ f p.2 q.2)
    simp [tensorHom_def]
  smul_whiskerRight r {N N'} f M := by
    refine funext fun p => funext fun q => ?_
    change (r • f p.1 q.1) ⊗ₘ (𝟙 M : M ⟶ M) p.2 q.2 = r • (f p.1 q.1 ⊗ₘ (𝟙 M : M ⟶ M) p.2 q.2)
    simp [tensorHom_def]

section Trace

variable {M N L : Mat_ (Idempotents.Karoubi (TLCat k δ))}

/-- The diagonal entries of a composite of two matrices, as sums of composites in the
Temperley–Lieb category. -/
theorem comp_apply_f (F : M ⟶ N) (G : N ⟶ L) (i : M.ι) (l : L.ι) :
    ((F ≫ G) i l).f = ∑ j, (F i j).f ≫ (G j l).f := by
  rw [Mat_.comp_apply, Idempotents.Karoubi.sum_hom]
  rfl

/-- The trace of the additive envelope, the sum of the Markov traces of the diagonal entries,
takes the same value on `F ≫ G` and on `G ≫ F`. -/
theorem sum_markovTrace_comp_comm (F : M ⟶ N) (G : N ⟶ M) :
    ∑ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f =
      ∑ j, markovTrace k δ (N.X j).X ((G ≫ F) j j).f := by
  have h1 : ∀ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f =
      ∑ j, markovTrace k δ (M.X i).X ((F i j).f ≫ (G j i).f) := fun i => by
    rw [comp_apply_f]
    exact map_sum (markovTrace k δ (M.X i).X) _ _
  have h2 : ∀ j, markovTrace k δ (N.X j).X ((G ≫ F) j j).f =
      ∑ i, markovTrace k δ (N.X j).X ((G j i).f ≫ (F i j).f) := fun j => by
    rw [comp_apply_f]
    exact map_sum (markovTrace k δ (N.X j).X) _ _
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact markovTrace_comp_comm (m := (M.X i).X) (n := (N.X j).X) (F i j).f (G j i).f

/-- A finite sum of negligible morphisms is negligible. -/
theorem isNegligible_sum {a b : TLCat k δ} {J : Type*} (s : Finset J) (x : J → (a ⟶ b))
    (h : ∀ j ∈ s, IsNegligible k δ (x j)) : IsNegligible k δ (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNegligible_zero
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self c s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The Markov trace of `f ≫ q ≫ y ≫ p`, where `q` and `p` are absorbed by `f`, is the Markov
trace of `y ≫ f`. -/
theorem markovTrace_comp_comp_comp {m n : ℕ} (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (q : TLCat.obj k δ n ⟶ TLCat.obj k δ n) (y : TLCat.obj k δ n ⟶ TLCat.obj k δ m)
    (p : TLCat.obj k δ m ⟶ TLCat.obj k δ m) (hq : f ≫ q = f) (hp : p ≫ f = f) :
    markovTrace k δ m (f ≫ q ≫ y ≫ p) = markovTrace k δ n (y ≫ f) := by
  have h1 : f ≫ q ≫ y ≫ p = (f ≫ y) ≫ p := by
    rw [← Category.assoc f q, hq, Category.assoc]
  rw [h1, markovTrace_comp_comm (f ≫ y) p, ← Category.assoc, hp, markovTrace_comp_comm f y]

/-- If all the entries of a matrix are negligible, then the trace of its composite with any
matrix vanishes. -/
theorem sum_markovTrace_comp_eq_zero {F : M ⟶ N} (h : ∀ i j, IsNegligible k δ (F i j).f)
    (G : N ⟶ M) : ∑ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : IsNegligible k δ (∑ j, (F i j).f ≫ (G j i).f) :=
    isNegligible_sum _ _ fun j _ => (h i j).comp_right (G j i).f
  have h2 := h1 (𝟙 _)
  have h3 : ((F ≫ G) i i).f = 𝟙 _ ≫ ∑ j, (F i j).f ≫ (G j i).f :=
    (comp_apply_f F G i i).trans (Category.id_comp _).symm
  exact (congrArg (markovTrace k δ (M.X i).X) h3).trans h2

/-- If the trace of the composite of a matrix with any matrix vanishes, then all the entries of
the matrix are negligible. -/
theorem isNegligible_apply_of_sum_markovTrace {F : M ⟶ N}
    (h : ∀ G : N ⟶ M, ∑ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f = 0) (i : M.ι)
    (j : N.ι) : IsNegligible k δ (F i j).f := by
  intro y
  let g : N.X j ⟶ M.X i :=
    ⟨(N.X j).p ≫ y ≫ (M.X i).p, by
      simp only [Category.assoc, (M.X i).idem]
      rw [← Category.assoc, (N.X j).idem]⟩
  let E : (⟨PUnit, fun _ => N.X j⟩ : Mat_ (Idempotents.Karoubi (TLCat k δ))) ⟶
      ⟨PUnit, fun _ => M.X i⟩ := fun _ _ => g
  have hassoc : ((F ≫ Mat_.memberProj N j) ≫ E) ≫ Mat_.memberIncl M i =
      F ≫ Mat_.memberProj N j ≫ E ≫ Mat_.memberIncl M i :=
    (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have hG : ∑ i', markovTrace k δ (M.X i').X
      ((((F ≫ Mat_.memberProj N j) ≫ E) ≫ Mat_.memberIncl M i) i' i').f = 0 :=
    hassoc ▸ h (Mat_.memberProj N j ≫ E ≫ Mat_.memberIncl M i)
  have h0 := (sum_markovTrace_comp_comm ((F ≫ Mat_.memberProj N j) ≫ E)
    (Mat_.memberIncl M i)).symm.trans hG
  have he : (Mat_.memberIncl M i ≫ ((F ≫ Mat_.memberProj N j) ≫ E)) PUnit.unit PUnit.unit =
      F i j ≫ g := by
    rw [Mat_.memberIncl, Mat_.mono_comp_apply, Category.id_comp, Mat_.comp_apply,
      Fintype.sum_unique, Mat_.memberProj, Mat_.comp_comono_apply, Category.comp_id]
  have h1 : markovTrace k δ (M.X i).X (F i j ≫ g).f = 0 :=
    (congrArg (fun z : M.X i ⟶ M.X i => markovTrace k δ (M.X i).X z.f) he).symm.trans
      ((Fintype.sum_unique _).symm.trans h0)
  exact (markovTrace_comp_comp_comp (m := (M.X i).X) (n := (N.X j).X) (F i j).f (N.X j).p y
    (M.X i).p (Idempotents.Karoubi.comp_p _) (Idempotents.Karoubi.p_comp _)).symm.trans h1

/-- The trace of the composite of a matrix `F` with every matrix vanishes exactly when all the
entries of `F` are negligible morphisms of the Temperley–Lieb category. -/
theorem forall_sum_markovTrace_comp_eq_zero_iff (F : M ⟶ N) :
    (∀ G : N ⟶ M, ∑ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f = 0) ↔
      ∀ i j, IsNegligible k δ (F i j).f :=
  ⟨fun h i j => isNegligible_apply_of_sum_markovTrace h i j,
    fun h G => sum_markovTrace_comp_eq_zero h G⟩

/-- The entries of a composite `G ≫ F` are negligible when those of `F` are. -/
theorem isNegligible_comp_apply_left {F : M ⟶ N} (h : ∀ i j, IsNegligible k δ (F i j).f)
    (G : L ⟶ M) (l : L.ι) (j : N.ι) : IsNegligible k δ ((G ≫ F) l j).f := by
  rw [comp_apply_f]
  exact isNegligible_sum _ _ fun i _ => (h i j).comp_left (G l i).f

/-- The entries of a composite `F ≫ G` are negligible when those of `F` are. -/
theorem isNegligible_comp_apply_right {F : M ⟶ N} (h : ∀ i j, IsNegligible k δ (F i j).f)
    (G : N ⟶ L) (i : M.ι) (l : L.ι) : IsNegligible k δ ((F ≫ G) i l).f := by
  rw [comp_apply_f]
  exact isNegligible_sum _ _ fun j _ => (h i j).comp_right (G j l).f

variable {M' N' : Mat_ (Idempotents.Karoubi (TLCat k δ))}

/-- The entries of a tensor product `F ⊗ G` are negligible when those of `F` are. -/
theorem isNegligible_tensorHom_apply_right {F : M ⟶ N} (h : ∀ i j, IsNegligible k δ (F i j).f)
    (G : M' ⟶ N') (p : (M ⊗ M').ι) (q : (N ⊗ N').ι) :
    IsNegligible k δ ((F ⊗ₘ G) p q).f :=
  (h p.1 q.1).tensorHom_right (G p.2 q.2).f

/-- The entries of a tensor product `G ⊗ F` are negligible when those of `F` are. -/
theorem isNegligible_tensorHom_apply_left {F : M ⟶ N} (h : ∀ i j, IsNegligible k δ (F i j).f)
    (G : M' ⟶ N') (p : (M' ⊗ M).ι) (q : (N' ⊗ N).ι) :
    IsNegligible k δ ((G ⊗ₘ F) p q).f :=
  (h p.2 q.2).tensorHom_left (G p.1 q.1).f

end Trace

end TemperleyLiebB
