import Canon.Other.Proofs.Category.GradedProjective.Shift
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveFunctor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers

/-!
# Classes of the 1-arrows of projective modules

The functor that sends graded projective modules to 1-arrows commutes with the shift, so it gives
a map of Grothendieck groups over Laurent polynomials. The module of an idempotent that acts as
the unit of one path goes to the class of that path.

## Main definitions

* `Canon.TwoPresentation.projectiveClass`: the map of Grothendieck groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X A : Type*} [CommRing k] [AddCommGroup X] [Ring A] [Algebra k A]
  {S : TwoPresentation.{w} k L X ℤ} {lam mu : X} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {π : ι → List L} {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]
  (hw : ∀ s, lam + S.quiver.pathWeight (π s) = mu) (Φ : A →ₐ[k] S.PathRing lam π)
  (hΦ : ∀ {n a}, a ∈ 𝒜 n →
    Φ a ∈ TwoPresentation.PathRing.homogeneous (S := S) (lam := lam) (π := π) n)

namespace TwoPresentation

omit [SetLike.GradedMonoid 𝒜] in
lemma entryHom_shift (s t : ι) (d d' n : ℤ) {a : A} (ha : a ∈ 𝒜 (d - d'))
    (ha' : a ∈ 𝒜 (d + n - (d' + n))) :
    entryHom hw Φ hΦ s t (d + n) (d' + n) a ha' =
      (ShiftedPath.shiftFunctor n).map (entryHom hw Φ hΦ s t d d' a ha) := by
  refine (entryHom_eq hw Φ hΦ s t ha' (representative Φ hΦ ha)
    (by rw [add_sub_add_right_eq_sub]; exact representative_mem Φ hΦ ha s t)
    (mk_representative Φ hΦ ha).symm).trans ?_
  rfl

/-- The 1-arrow of a shifted module is the shift of its 1-arrow. -/
def projectiveShiftIso (n : ℤ) (M : GradedProjective 𝒜) :
    (projectiveFunctor hw Φ hΦ).obj ((GradedProjective.shift n).obj M) ≅
      ((projectiveFunctor hw Φ hΦ).obj M).shiftBy n :=
  Mat_.karoubiDiagonalIso (fun _ => Iso.refl _) fun p q => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact entryHom_shift hw Φ hΦ _ _ _ _ n (M.idem_mem p.1 q.1) _

/-- The map of Grothendieck groups given by the functor. -/
def projectiveClass :
    GradedProjective.K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 S lam mu :=
  let f : GradedProjective.K0 𝒜 →+ K0 S lam mu := SplitK0.map (projectiveFunctor hw Φ hΦ)
  { f with
    map_smul' := K0.map_smul_of_map_T_one f fun x => by
      refine DFunLike.congr_fun (f := f.comp
          (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)))
        (g := (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)).comp f)
        (SplitK0.hom_ext fun M => ?_) x
      show f ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • GradedProjective.K0.of M) =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • f (GradedProjective.K0.of M)
      rw [GradedProjective.K0.T_smul_of]
      refine (SplitK0.map_of _ _).trans ?_
      rw [show f (GradedProjective.K0.of M) = K0.of ((projectiveFunctor hw Φ hΦ).obj M) from
        SplitK0.map_of _ _, K0.T_one_smul_of]
      exact SplitK0.of_eq_of_iso (projectiveShiftIso hw Φ hΦ 1 M) }

lemma projectiveClass_of (M : GradedProjective 𝒜) :
    projectiveClass hw Φ hΦ (GradedProjective.K0.of M) =
      K0.of ((projectiveFunctor hw Φ hΦ).obj M) :=
  SplitK0.map_of _ _

omit [SetLike.GradedMonoid 𝒜] in
/-- An element whose image has one nonzero entry has no others. -/
lemma entryHom_eq_zero_of_single {c : A} {d d' : ℤ} (hc : c ∈ 𝒜 (d - d')) {s t : ι}
    {b : S.quiver.DiagramAlgebra k} {hb : b ∈ S.quiver.diagrams k (π s) (π t)}
    (h : Φ c = PathRing.mk (PathRing.single s t b hb)) {u v : ι} (hne : u ≠ s ∨ v ≠ t) :
    entryHom hw Φ hΦ u v d d' c hc = 0 := by
  have h0 : Matrix.single s t b u v = 0 := by
    rw [Matrix.single_apply]
    exact if_neg fun e => hne.elim (fun hu => hu e.1.symm) fun ht => ht e.2.symm
  refine (entryHom_eq hw Φ hΦ u v hc (PathRing.single s t b hb)
    (by show Matrix.single s t b u v ∈ _
        rw [h0]; exact Submodule.zero_mem _) h).trans ?_
  refine (ShiftedPath.homMk_eq (M := ⟨π u, hw u, d⟩) (N := ⟨π v, hw v, d'⟩) (b := 0) _
    (Submodule.zero_mem _) (Congr.of_eq h0)).trans ?_
  rfl

omit [SetLike.GradedMonoid 𝒜] in
/-- The entry of such an element. -/
lemma entryHom_of_single {c : A} {d d' : ℤ} (hc : c ∈ 𝒜 (d - d')) {s t : ι}
    {b : S.quiver.DiagramAlgebra k}
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam (π s) (π t) (d - d'))
    {hb' : b ∈ S.quiver.diagrams k (π s) (π t)}
    (h : Φ c = PathRing.mk (PathRing.single s t b hb')) :
    entryHom hw Φ hΦ s t d d' c hc =
      ShiftedPath.homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) b hb := by
  refine (entryHom_eq hw Φ hΦ s t hc (PathRing.single s t b hb')
    (by show Matrix.single s t b s t ∈ _
        rw [Matrix.single_apply_same]; exact hb) h).trans ?_
  exact ShiftedPath.homMk_eq (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) _ hb
    (Congr.of_eq (Matrix.single_apply_same s t b))

omit [SetLike.GradedMonoid 𝒜] in
/-- Entries of an idempotent with one entry compose through it. -/
lemma entryHom_comp_of_single {e : A} {d : ℤ} (he : e ∈ 𝒜 (d - d))
    (hee : e * e = e) (s u t : ι) {b : S.quiver.DiagramAlgebra k}
    {hb : b ∈ S.quiver.diagrams k (π s) (π s)}
    (h : Φ e = PathRing.mk (PathRing.single s s b hb)) :
    entryHom hw Φ hΦ u s d d e he ≫ entryHom hw Φ hΦ s t d d e he =
      entryHom hw Φ hΦ u t d d e he :=
  ((Fintype.sum_eq_single (f := fun r => entryHom hw Φ hΦ u r d d e he ≫
    entryHom hw Φ hΦ r t d d e he) s fun r hr => by
      rw [entryHom_eq_zero_of_single hw Φ hΦ he h (.inr hr), Limits.zero_comp]).symm.trans
    (sum_entryHom_comp hw Φ hΦ u t he he (hee.symm ▸ he))).trans
      (entryHom_congr hw Φ hΦ u t _ he hee)

/-- The module of an idempotent with one entry gives the summand of that path cut out by it. -/
def projectiveSummandIso {e : A} (he : e ∈ 𝒜 0) (hee : e * e = e) (s : ι)
    {b : S.quiver.DiagramAlgebra k} (a : ℤ)
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam (π s) (π s) (a - a))
    (h : Φ e = PathRing.mk (PathRing.single s s b
      (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ hb)))
    (hidem : ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))
        (N := ⟨π s, hw s, a⟩) b hb ≫
      ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu)) (N := ⟨π s, hw s, a⟩) b hb =
        ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))
        (N := ⟨π s, hw s, a⟩) b hb) :
    (projectiveFunctor hw Φ hΦ).obj (GradedProjective.ofIdempotent a e he hee) ≅
      pathSummand (ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))
        (N := ⟨π s, hw s, a⟩) b hb) hidem :=
  have he' : e ∈ 𝒜 (a - a) := by rw [sub_self]; exact he
  have hcomp := fun u t => entryHom_comp_of_single hw Φ hΦ he' hee s u t h
  have hss := entryHom_of_single hw Φ hΦ he' hb h
  { hom := ⟨fun p _ => entryHom hw Φ hΦ _ s a a e he', by
      funext p q
      refine (Mat_.comp_apply _ _ p q).trans ?_
      refine (Fintype.sum_eq_single ((), Fintype.equivFin ι s) fun r hr => ?_).trans ?_
      · refine (congrArg (· ≫ _) (entryHom_eq_zero_of_single hw Φ hΦ _ h
          (.inr fun hr' => hr ?_))).trans Limits.zero_comp
        exact Prod.ext rfl ((Equiv.symm_apply_eq _).1 hr')
      · refine (congrArg (_ ≫ ·) ((Mat_.comp_apply _ _ _ q).trans
          (Fintype.sum_eq_single PUnit.unit fun r hr => absurd rfl hr))).trans ?_
        show entryHom hw Φ hΦ _ ((Fintype.equivFin ι).symm (Fintype.equivFin ι s)) a a e _ ≫
          entryHom hw Φ hΦ ((Fintype.equivFin ι).symm (Fintype.equivFin ι s)) s a a e _ ≫
            ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))
              (N := ⟨π s, hw s, a⟩) b hb = _
        rw [Equiv.symm_apply_apply, ← hss, hcomp, hcomp]⟩
    inv := ⟨fun _ q => entryHom hw Φ hΦ s _ a a e he', by
      funext p q
      refine (Mat_.comp_apply _ _ p q).trans
        ((Fintype.sum_eq_single PUnit.unit fun r hr => absurd rfl hr).trans ?_)
      refine (congrArg (_ ≫ ·) ((Mat_.comp_apply _ _ _ q).trans
        (Fintype.sum_eq_single ((), Fintype.equivFin ι s) fun r hr => ?_))).trans ?_
      · refine (congrArg (_ ≫ ·) (entryHom_eq_zero_of_single hw Φ hΦ _ h
          (.inl fun hr' => hr ?_))).trans Limits.comp_zero
        exact Prod.ext rfl ((Equiv.symm_apply_eq _).1 hr')
      · show ShiftedPath.homMk (M := (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))
              (N := ⟨π s, hw s, a⟩) b hb ≫
          entryHom hw Φ hΦ s ((Fintype.equivFin ι).symm (Fintype.equivFin ι s)) a a e _ ≫
            entryHom hw Φ hΦ ((Fintype.equivFin ι).symm (Fintype.equivFin ι s)) _ a a e _ = _
        rw [Equiv.symm_apply_apply, ← hss, hcomp, hcomp]⟩
    hom_inv_id := Karoubi.hom_ext _ _ (by
      funext p q
      refine (Mat_.comp_apply _ _ p q).trans ?_
      refine (Fintype.sum_eq_single PUnit.unit fun r hr => absurd rfl hr).trans ?_
      exact hcomp _ _)
    inv_hom_id := Karoubi.hom_ext _ _ (by
      funext p q
      refine (Mat_.comp_apply _ _ p q).trans ?_
      refine (Fintype.sum_eq_single ((), Fintype.equivFin ι s) fun r hr => ?_).trans ?_
      · refine (congrArg (· ≫ _) (entryHom_eq_zero_of_single hw Φ hΦ _ h
          (.inr fun hr' => hr ?_))).trans Limits.zero_comp
        exact Prod.ext rfl ((Equiv.symm_apply_eq _).1 hr')
      · show entryHom hw Φ hΦ s ((Fintype.equivFin ι).symm (Fintype.equivFin ι s)) a a e _ ≫
          entryHom hw Φ hΦ _ _ a a e _ = _
        rw [Equiv.symm_apply_apply, hcomp, hss]
        rfl) }

/-- The module of an idempotent acting as the unit of one path gives that path. -/
def projectiveUnitIso {e : A} (he : e ∈ 𝒜 0) (hee : e * e = e) (s : ι)
    (h : Φ e = PathRing.unit s) (a : ℤ) :
    (projectiveFunctor hw Φ hΦ).obj (GradedProjective.ofIdempotent a e he hee) ≅
      Completion.of ⟨π s, hw s, a⟩ :=
  have h1 : (1 : S.quiver.DiagramAlgebra k) ∈
      S.quiver.homogeneousDiagrams k lam (π s) (π s) (a - a) := by
    simpa using GradedTwoQuiver.one_mem_homogeneousDiagrams lam (π s)
  projectiveSummandIso hw Φ hΦ he hee s (b := 1) a h1 h
      (Category.id_comp (𝟙 (⟨π s, hw s, a⟩ : S.ShiftedPath lam mu))) ≪≫
    { hom := ⟨𝟙 _, by
        show (Mat_.embedding _).map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        simp⟩
      inv := ⟨𝟙 _, by
        show 𝟙 _ ≫ 𝟙 _ ≫ (Mat_.embedding _).map (𝟙 _) = 𝟙 _
        simp⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        show 𝟙 _ ≫ 𝟙 _ = (Mat_.embedding _).map (𝟙 _)
        simp)
      inv_hom_id := Karoubi.hom_ext _ _ (Category.id_comp _) }

omit [SetLike.GradedMonoid 𝒜] in
/-- If up to given sets of 2-arrows each 2-arrow between two shifted paths is the only entry of an
element, then each matrix of 2-arrows is that of a matrix of elements up to those sets. -/
lemma exists_projectiveMatHom_sub_mem
    (T : ∀ M N : S.ShiftedPath lam mu, Set (M ⟶ N))
    (h : ∀ (s t : ι) (d d' : ℤ) (f : (⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩),
      ∃ (c : A) (hc : c ∈ 𝒜 (d - d')), f - entryHom hw Φ hΦ s t d d' c hc ∈ T _ _ ∧
        ∀ u v, u ≠ s ∨ v ≠ t → entryHom hw Φ hΦ u v d d' c hc = 0)
    (Y Y' : GradedProjective 𝒜) (m : projectiveMat hw Y ⟶ projectiveMat hw Y') :
    ∃ (g : Matrix Y.index Y'.index A) (hg : ∀ i j, g i j ∈ 𝒜 (Y.deg i - Y'.deg j)),
      ∀ p q, m p q - projectiveMatHom hw Φ hΦ g hg p q ∈ T _ _ := by
  have h' : ∀ (p : Y.index × Fin (Fintype.card ι)) (q : Y'.index × Fin (Fintype.card ι)),
      ∃ (c : A) (hc : c ∈ 𝒜 (Y.deg p.1 - Y'.deg q.1)),
        (show (⟨π ((Fintype.equivFin ι).symm p.2), hw _, Y.deg p.1⟩ : S.ShiftedPath lam mu) ⟶
          ⟨π ((Fintype.equivFin ι).symm q.2), hw _, Y'.deg q.1⟩ from m p q) -
            entryHom hw Φ hΦ ((Fintype.equivFin ι).symm p.2) ((Fintype.equivFin ι).symm q.2)
              (Y.deg p.1) (Y'.deg q.1) c hc ∈ T _ _ ∧
        ∀ u v, u ≠ (Fintype.equivFin ι).symm p.2 ∨ v ≠ (Fintype.equivFin ι).symm q.2 →
          entryHom hw Φ hΦ u v (Y.deg p.1) (Y'.deg q.1) c hc = 0 := fun p q =>
    h _ _ _ _ _
  choose c hc hmem hzero using h'
  refine ⟨Matrix.of fun i j => ∑ rt : Fin (Fintype.card ι) × Fin (Fintype.card ι),
      c (i, rt.1) (j, rt.2),
    fun i j => sum_mem fun rt _ => hc (i, rt.1) (j, rt.2), fun p q => ?_⟩
  obtain ⟨i, r⟩ := p
  obtain ⟨j, t⟩ := q
  have hz : ∀ rt : Fin (Fintype.card ι) × Fin (Fintype.card ι), rt ≠ (r, t) →
      entryHom hw Φ hΦ ((Fintype.equivFin ι).symm r) ((Fintype.equivFin ι).symm t) (Y.deg i)
        (Y'.deg j) (c (i, rt.1) (j, rt.2)) (hc (i, rt.1) (j, rt.2)) = 0 := fun rt hrt =>
    hzero (i, rt.1) (j, rt.2) _ _ (by
      by_contra! h
      exact hrt (Prod.ext ((Fintype.equivFin ι).symm.injective h.1.symm)
        ((Fintype.equivFin ι).symm.injective h.2.symm)))
  have e := (entryHom_sum hw Φ hΦ Finset.univ ((Fintype.equivFin ι).symm r)
    ((Fintype.equivFin ι).symm t) (fun rt : Fin (Fintype.card ι) × Fin (Fintype.card ι) =>
      c (i, rt.1) (j, rt.2)) fun rt => hc (i, rt.1) (j, rt.2)).trans
        (Fintype.sum_eq_single (r, t) hz)
  show (show (⟨π ((Fintype.equivFin ι).symm r), hw _, Y.deg i⟩ : S.ShiftedPath lam mu) ⟶
      ⟨π ((Fintype.equivFin ι).symm t), hw _, Y'.deg j⟩ from m (i, r) (j, t)) -
    entryHom hw Φ hΦ ((Fintype.equivFin ι).symm r) ((Fintype.equivFin ι).symm t) (Y.deg i)
      (Y'.deg j) (∑ rt : Fin (Fintype.card ι) × Fin (Fintype.card ι), c (i, rt.1) (j, rt.2)) _ ∈
        T _ _
  rw [e]
  exact hmem (i, r) (j, t)

/-- A matrix of elements between two modules gives, once multiplied with the idempotents, a map
of modules. -/
lemma projectiveMat_comp_sub_comp {Y Y' : GradedProjective 𝒜}
    (m : projectiveMat hw Y ⟶ projectiveMat hw Y') (g : Matrix Y.index Y'.index A)
    (hg : ∀ i j, g i j ∈ 𝒜 (Y.deg i - Y'.deg j)) :
    ∃ (g' : Y ⟶ Y'), projectiveMatHom hw Φ hΦ Y.idem Y.idem_mem ≫
        (m - projectiveMatHom hw Φ hΦ g hg) ≫ projectiveMatHom hw Φ hΦ Y'.idem Y'.idem_mem =
      projectiveMatHom hw Φ hΦ Y.idem Y.idem_mem ≫ m ≫
          projectiveMatHom hw Φ hΦ Y'.idem Y'.idem_mem -
        projectiveMatHom hw Φ hΦ (GradedProjective.matrix g') (GradedProjective.matrix_mem g') := by
  have hg₁ : ∀ i j, (g * Y'.idem) i j ∈ 𝒜 (Y.deg i - Y'.deg j) := fun i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => by simpa using SetLike.GradedMul.mul_mem (hg i l) (Y'.idem_mem l j)
  have hg₂ : ∀ i j, (Y.idem * (g * Y'.idem)) i j ∈ 𝒜 (Y.deg i - Y'.deg j) := fun i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => by simpa using SetLike.GradedMul.mul_mem (Y.idem_mem i l) (hg₁ l j)
  refine ⟨GradedProjective.homMk (Y.idem * (g * Y'.idem)) hg₂
    (by rw [← Matrix.mul_assoc, Y.idem_mul_idem])
    (by rw [Matrix.mul_assoc, Matrix.mul_assoc, Y'.idem_mul_idem]), ?_⟩
  rw [Preadditive.sub_comp, Preadditive.comp_sub, projectiveMatHom_comp hw Φ hΦ _ _ _ _ hg₁,
    projectiveMatHom_comp hw Φ hΦ _ _ _ _ hg₂]
  rfl

/-- A matrix of elements gives a map of modules whose image differs from a given 2-arrow by what
the matrix of their difference induces. -/
lemma exists_map_sub_eq {Y Y' : GradedProjective 𝒜}
    (f : (projectiveFunctor hw Φ hΦ).obj Y ⟶ (projectiveFunctor hw Φ hΦ).obj Y')
    (g : Matrix Y.index Y'.index A) (hg : ∀ i j, g i j ∈ 𝒜 (Y.deg i - Y'.deg j)) :
    ∃ g' : Y ⟶ Y', projectiveMatHom hw Φ hΦ Y.idem Y.idem_mem ≫
        ((show projectiveMat hw Y ⟶ projectiveMat hw Y' from f.f) -
          projectiveMatHom hw Φ hΦ g hg) ≫ projectiveMatHom hw Φ hΦ Y'.idem Y'.idem_mem =
      (f - (projectiveFunctor hw Φ hΦ).map g').f :=
  let ⟨g', hg'⟩ := projectiveMat_comp_sub_comp hw Φ hΦ
    (show projectiveMat hw Y ⟶ projectiveMat hw Y' from f.f) g hg
  ⟨g', hg'.trans ((congrArg (· - projectiveMatHom hw Φ hΦ (GradedProjective.matrix g')
    (GradedProjective.matrix_mem g')) f.comm).trans
      (map_sub (Karoubi.inclusionHom _ _) f ((projectiveFunctor hw Φ hΦ).map g')).symm)⟩

end TwoPresentation

end Canon

end
