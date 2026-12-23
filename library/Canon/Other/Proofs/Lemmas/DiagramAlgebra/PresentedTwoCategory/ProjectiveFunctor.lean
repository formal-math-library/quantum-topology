import Canon.Other.Proofs.Category.GradedProjective
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.PathRing

/-!
# Projective modules as 1-arrows

A degree preserving algebra map from a graded algebra `A` to the 2-arrows between finitely many
paths from `lam` to `mu` sends a graded projective `A`-module to a 1-arrow of the completion: a
free module `A{a}` goes to the sum of all the paths shifted by `a`, and an idempotent matrix to
the summand that the images of its entries cut out.

## Main definitions

* `Canon.TwoPresentation.projectiveFunctor`: the functor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X A : Type*} [CommRing k] [AddCommGroup X] [Ring A] [Algebra k A]
  {S : TwoPresentation.{w} k L X ℤ} {lam mu : X} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {π : ι → List L} {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]

namespace TwoPresentation

namespace ShiftedPath

/-- The 2-arrows given by combinations of diagrams add up to the 2-arrow of their sum. -/
lemma sum_homMk {κ : Type*} (s : Finset κ) {M N : S.ShiftedPath lam mu}
    (a : κ → S.quiver.DiagramAlgebra k)
    (ha : ∀ r, a r ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift)) :
    ∑ r ∈ s, homMk (a r) (ha r) = homMk (∑ r ∈ s, a r) (sum_mem fun r _ => ha r) :=
  (map_sum (Submodule.mkQ _) (fun r => (⟨a r, ha r⟩ :
      S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))) s).symm.trans
    (congrArg _ (Subtype.ext (by simp [AddSubmonoidClass.coe_finsetSum])))

end ShiftedPath

variable (hw : ∀ s, lam + S.quiver.pathWeight (π s) = mu) (Φ : A →ₐ[k] S.PathRing lam π)
  (hΦ : ∀ {n a}, a ∈ 𝒜 n → Φ a ∈ PathRing.homogeneous (S := S) (lam := lam) (π := π) n)

/-- A matrix of homogeneous representatives of the image of a homogeneous element. -/
def representative {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) : S.pathMatrices π :=
  Classical.choose (hΦ ha)

omit [SetLike.GradedMonoid 𝒜] in
lemma representative_mem {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) (s t : ι) :
    (representative Φ hΦ ha : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t ∈
      S.quiver.homogeneousDiagrams k lam (π s) (π t) n :=
  (Classical.choose_spec (hΦ ha)).1 s t

omit [SetLike.GradedMonoid 𝒜] in
lemma mk_representative {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) :
    PathRing.mk (representative Φ hΦ ha) = Φ a :=
  (Classical.choose_spec (hΦ ha)).2

/-- The entry at `(s, t)` of the image of an element of degree `d - d'`, as a 2-arrow between the
shifts by `d` and by `d'` of the paths. -/
def entryHom (s t : ι) (d d' : ℤ) (a : A) (ha : a ∈ 𝒜 (d - d')) :
    (⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩ :=
  ShiftedPath.homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩)
    ((representative Φ hΦ ha : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t)
    (representative_mem Φ hΦ ha s t)

omit [SetLike.GradedMonoid 𝒜] in
/-- Any matrix of homogeneous representatives gives the entries. -/
lemma entryHom_eq (s t : ι) {d d' : ℤ} {a : A} (ha : a ∈ 𝒜 (d - d')) (M : S.pathMatrices π)
    (hM : (M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t ∈
      S.quiver.homogeneousDiagrams k lam (π s) (π t) (d - d')) (e : Φ a = PathRing.mk M) :
    entryHom hw Φ hΦ s t d d' a ha =
      ShiftedPath.homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩)
        ((M : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t) hM :=
  by
  have h : PathRing.mk (lam := lam) (representative Φ hΦ ha) = PathRing.mk M :=
    (mk_representative Φ hΦ ha).trans e
  have h' := PathRing.mk_eq_iff.1 h s t
  exact ShiftedPath.homMk_eq (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩)
    (representative_mem Φ hΦ ha s t) hM h'

omit [SetLike.GradedMonoid 𝒜] in
lemma entryHom_congr (s t : ι) {d d' : ℤ} {a b : A} (ha : a ∈ 𝒜 (d - d'))
    (hb : b ∈ 𝒜 (d - d')) (h : a = b) :
    entryHom hw Φ hΦ s t d d' a ha = entryHom hw Φ hΦ s t d d' b hb := by
  subst h
  rfl

omit [SetLike.GradedMonoid 𝒜] in
lemma entryHom_add (s t : ι) {d d' : ℤ} {a b : A} (ha : a ∈ 𝒜 (d - d'))
    (hb : b ∈ 𝒜 (d - d')) :
    entryHom hw Φ hΦ s t d d' (a + b) (add_mem ha hb) =
      entryHom hw Φ hΦ s t d d' a ha + entryHom hw Φ hΦ s t d d' b hb :=
  (entryHom_eq hw Φ hΦ s t (add_mem ha hb) ((representative Φ hΦ ha) + (representative Φ hΦ hb))
    (add_mem (representative_mem Φ hΦ ha s t) (representative_mem Φ hΦ hb s t))
    (by rw [map_add, map_add, (mk_representative Φ hΦ ha), (mk_representative Φ hΦ hb)])).trans
    (map_add (Submodule.mkQ (S.homogeneousRelations lam (π s) (π t) (d - d')))
      (⟨_, representative_mem Φ hΦ ha s t⟩ : S.quiver.homogeneousDiagrams k lam (π s)
          (π t) (d - d'))
      ⟨_, representative_mem Φ hΦ hb s t⟩)

omit [SetLike.GradedMonoid 𝒜] in
lemma entryHom_sum {κ : Type*} (r : Finset κ) (s t : ι) {d d' : ℤ} (a : κ → A)
    (ha : ∀ x, a x ∈ 𝒜 (d - d')) :
    entryHom hw Φ hΦ s t d d' (∑ x ∈ r, a x) (sum_mem fun x _ => ha x) =
      ∑ x ∈ r, entryHom hw Φ hΦ s t d d' (a x) (ha x) := by
  refine (entryHom_eq hw Φ hΦ s t (sum_mem fun x _ => ha x) (∑ x ∈ r, representative Φ hΦ (ha x))
    ?_
    ?_).trans ?_
  · rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    exact sum_mem fun x _ => representative_mem Φ hΦ (ha x) s t
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ => (mk_representative Φ hΦ (ha x)).symm
  · refine Eq.trans ?_ (ShiftedPath.sum_homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) r _
      fun x => representative_mem Φ hΦ (ha x) s t).symm
    refine ShiftedPath.homMk_eq (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) _ _ ?_
    simp [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]

omit [SetLike.GradedMonoid 𝒜] in
/-- Composing entries and summing over the middle path gives the entry of the product. -/
lemma sum_entryHom_comp (s u : ι) {d d' d'' : ℤ} {a b : A} (ha : a ∈ 𝒜 (d - d'))
    (hb : b ∈ 𝒜 (d' - d'')) (hab : a * b ∈ 𝒜 (d - d'')) :
    ∑ t, entryHom hw Φ hΦ s t d d' a ha ≫ entryHom hw Φ hΦ t u d' d'' b hb =
      entryHom hw Φ hΦ s u d d'' (a * b) hab := by
  have hM : ∀ t, ((representative Φ hΦ ha) : Matrix ι ι (S.quiver.DiagramAlgebra k)) s t *
      ((representative Φ hΦ hb) : Matrix ι ι (S.quiver.DiagramAlgebra k)) t u ∈
      S.quiver.homogeneousDiagrams k lam (π s) (π u) (d - d'') := fun t =>
    GradedTwoQuiver.mul_mem_homogeneousDiagrams (representative_mem Φ hΦ ha s t)
      (representative_mem Φ hΦ hb t u) (sub_add_sub_cancel _ _ _)
  refine ((Finset.sum_congr rfl fun t _ => ShiftedPath.homMk_comp
    (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) (M' := ⟨π u, hw u, d''⟩) _ _
    (representative_mem Φ hΦ ha s t) (representative_mem Φ hΦ hb t u)).trans
    (ShiftedPath.sum_homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π u, hw u, d''⟩) Finset.univ _ hM)).trans
    ?_
  refine Eq.trans ?_ (entryHom_eq hw Φ hΦ s u hab (representative Φ hΦ ha *
      representative Φ hΦ hb)
    (by rw [MulMemClass.coe_mul, Matrix.mul_apply]; exact sum_mem fun t _ => hM t)
    (by rw [map_mul, map_mul, (mk_representative Φ hΦ ha), (mk_representative Φ hΦ hb)])).symm
  exact ShiftedPath.homMk_eq (M := ⟨π s, hw s, d⟩) (N := ⟨π u, hw u, d''⟩) _ _
    (by simp [Matrix.mul_apply])

/-- The formal sum of shifted paths of a graded projective module: the paths of each shift. -/
def projectiveMat (M : GradedProjective 𝒜) : Mat_ (S.ShiftedPath lam mu) :=
  { ι := M.index × Fin (Fintype.card ι)
    X := fun p => ⟨π ((Fintype.equivFin ι).symm p.2), hw _, M.deg p.1⟩ }

/-- The matrix of 2-arrows of a homogeneous matrix over `A`. -/
def projectiveMatHom {M N : GradedProjective 𝒜} (f : Matrix M.index N.index A)
    (hf : ∀ i j, f i j ∈ 𝒜 (M.deg i - N.deg j)) :
    projectiveMat hw M ⟶ projectiveMat hw N :=
  fun p q => entryHom hw Φ hΦ _ _ _ _ (f p.1 q.1) (hf p.1 q.1)

omit [SetLike.GradedMonoid 𝒜] in
lemma projectiveMatHom_congr {M N : GradedProjective 𝒜} {f g : Matrix M.index N.index A}
    (hf : ∀ i j, f i j ∈ 𝒜 (M.deg i - N.deg j)) (hg : ∀ i j, g i j ∈ 𝒜 (M.deg i - N.deg j))
    (h : f = g) : projectiveMatHom hw Φ hΦ f hf = projectiveMatHom hw Φ hΦ g hg := by
  subst h
  rfl

lemma projectiveMatHom_comp {M N O : GradedProjective 𝒜} (f : Matrix M.index N.index A)
    (hf : ∀ i j, f i j ∈ 𝒜 (M.deg i - N.deg j)) (g : Matrix N.index O.index A)
    (hg : ∀ i j, g i j ∈ 𝒜 (N.deg i - O.deg j))
    (hfg : ∀ i j, (f * g) i j ∈ 𝒜 (M.deg i - O.deg j)) :
    projectiveMatHom hw Φ hΦ f hf ≫ projectiveMatHom hw Φ hΦ g hg =
      projectiveMatHom hw Φ hΦ (f * g) hfg := by
  funext p q
  obtain ⟨i, c⟩ := p
  obtain ⟨l, c'⟩ := q
  refine ((Mat_.comp_apply (projectiveMatHom hw Φ hΦ f hf) (projectiveMatHom hw Φ hΦ g hg) (i, c)
    (l, c')).trans (Fintype.sum_prod_type _)).trans ?_
  have hj : ∀ j, f i j * g j l ∈ 𝒜 (M.deg i - O.deg l) := fun j => by
    simpa using SetLike.GradedMul.mul_mem (hf i j) (hg j l)
  refine Eq.trans (b := ∑ j, entryHom hw Φ hΦ ((Fintype.equivFin ι).symm c)
    ((Fintype.equivFin ι).symm c') (M.deg i) (O.deg l) (f i j * g j l) (hj j)) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun t =>
      entryHom hw Φ hΦ _ t _ (N.deg j) (f i j) (hf i j) ≫
        entryHom hw Φ hΦ t _ (N.deg j) _ (g j l) (hg j l)).trans
      (sum_entryHom_comp hw Φ hΦ _ _ _ _ (hj j))
  · exact (entryHom_sum hw Φ hΦ Finset.univ _ _ _ hj).symm.trans
      (entryHom_congr hw Φ hΦ _ _ _ _ Matrix.mul_apply.symm)

/-- The 1-arrow of a graded projective module. -/
def projectiveObj (M : GradedProjective 𝒜) : S.Completion lam mu where
  X := projectiveMat hw M
  p := projectiveMatHom hw Φ hΦ M.idem M.idem_mem
  idem := (projectiveMatHom_comp hw Φ hΦ _ _ _ _ fun i j => by
      rw [M.idem_mul_idem]; exact M.idem_mem i j).trans
    (projectiveMatHom_congr hw Φ hΦ _ _ M.idem_mul_idem)

/-- Graded projective modules as 1-arrows of the completion. -/
def projectiveFunctor : GradedProjective 𝒜 ⥤ S.Completion lam mu where
  obj := projectiveObj hw Φ hΦ
  map {M N} f :=
    ⟨projectiveMatHom hw Φ hΦ (GradedProjective.matrix f) (GradedProjective.matrix_mem f), by
      show projectiveMatHom hw Φ hΦ M.idem M.idem_mem ≫
        projectiveMatHom hw Φ hΦ _ _ ≫ projectiveMatHom hw Φ hΦ N.idem N.idem_mem = _
      rw [projectiveMatHom_comp hw Φ hΦ _ _ _ _ fun i j => by
          rw [GradedProjective.matrix_mul_idem]; exact GradedProjective.matrix_mem f i j,
        projectiveMatHom_comp hw Φ hΦ _ _ _ _ fun i j => by
          rw [GradedProjective.matrix_mul_idem, GradedProjective.idem_mul_matrix]
          exact GradedProjective.matrix_mem f i j]
      exact projectiveMatHom_congr hw Φ hΦ _ _ (by simp)⟩
  map_id M := Karoubi.hom_ext _ _ rfl
  map_comp f g := Karoubi.hom_ext _ _
    (projectiveMatHom_comp hw Φ hΦ (GradedProjective.matrix f) (GradedProjective.matrix_mem f)
      (GradedProjective.matrix g) (GradedProjective.matrix_mem g)
      (GradedProjective.matrix_mem (f ≫ g))).symm

instance : (projectiveFunctor hw Φ hΦ).Additive where
  map_add {M N f g} := Karoubi.hom_ext _ _ (by
    funext p q
    exact entryHom_add hw Φ hΦ _ _ (GradedProjective.matrix_mem f p.1 q.1)
      (GradedProjective.matrix_mem g p.1 q.1))

end TwoPresentation

end Canon

end
