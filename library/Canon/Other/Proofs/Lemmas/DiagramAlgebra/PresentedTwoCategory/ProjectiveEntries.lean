import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveFunctor

/-!
# The entries of 2-arrows between 1-arrows of projective modules

The 1-arrow of a graded projective module is cut out of sums of all the paths. A 2-arrow between
two of them thus has, for each pair of shifts, an entry in the ring of 2-arrows between the paths;
the entries multiply as matrices, and those of the image of a map are the images of its entries.

## Main definitions

* `Canon.TwoPresentation.entryClass`: the entry.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X A : Type*} [CommRing k] [AddCommGroup X] [Ring A] [Algebra k A]
  {S : TwoPresentation.{w} k L X ℤ} {lam mu : X} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {π : ι → List L} {𝒜 : ℤ → Submodule k A} [SetLike.GradedMonoid 𝒜]

namespace TwoPresentation

variable (lam) in
/-- A 2-arrow between two of the paths as an element of their ring. -/
def twoHomSingle (s t : ι) (n : ℤ) : S.TwoHom lam (π s) (π t) n →ₗ[k] S.PathRing lam π :=
  Submodule.liftQ _
    { toFun := fun a => PathRing.mk
        (PathRing.single s t a.1 (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ a.2))
      map_add' := fun a b => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (Matrix.single_add s t _ _))
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (Matrix.smul_single c s t _).symm) }
    fun a ha => by
      refine (PathRing.mk_eq_iff (N := 0)).2 (fun u v => ?_) |>.trans (map_zero _)
      show Matrix.single s t a.1 u v - 0 ∈ _
      rw [sub_zero, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact ha
      · exact Submodule.zero_mem _

variable (hw : ∀ s, lam + S.quiver.pathWeight (π s) = mu)

/-- A 2-arrow between shifts of two of the paths as an element of their ring. -/
def shiftedSingle (s t : ι) (d d' : ℤ) :
    ((⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩) →ₗ[k] S.PathRing lam π :=
  twoHomSingle lam s t (d - d')

lemma shiftedSingle_homMk (s t : ι) {d d' : ℤ} (a : S.quiver.DiagramAlgebra k)
    (h : a ∈ S.quiver.homogeneousDiagrams k lam (π s) (π t) (d - d')) :
    shiftedSingle hw s t d d'
        (ShiftedPath.homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) a h) =
      PathRing.mk (PathRing.single s t a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) :=
  rfl

lemma shiftedSingle_mem_homogeneous (s t : ι) (d d' : ℤ)
    (x : (⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩) :
    shiftedSingle hw s t d d' x ∈ PathRing.homogeneous (d - d') := by
  obtain ⟨⟨a, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact PathRing.mk_single_mem_homogeneous (π := π) (s := s) (t := t) h

/-- 2-arrows compose as their elements multiply. -/
lemma shiftedSingle_comp (s t u : ι) {d d' d'' : ℤ}
    (x : (⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩)
    (y : (⟨π t, hw t, d'⟩ : S.ShiftedPath lam mu) ⟶ ⟨π u, hw u, d''⟩) :
    shiftedSingle hw s u d d'' (x ≫ y) =
      shiftedSingle hw s t d d' x * shiftedSingle hw t u d' d'' y := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  show shiftedSingle hw s u d d''
      (ShiftedPath.homMk (M := ⟨π s, hw s, d⟩) (N := ⟨π t, hw t, d'⟩) a ha ≫
        ShiftedPath.homMk (M := ⟨π t, hw t, d'⟩) (N := ⟨π u, hw u, d''⟩) b hb) =
    PathRing.mk (PathRing.single s t a _) * PathRing.mk (PathRing.single t u b _)
  rw [ShiftedPath.homMk_comp, ← map_mul, PathRing.single_mul_single]
  rfl

lemma shiftedSingle_mul_eq_zero (s t t' u : ι) (h : t ≠ t') {d d' d'' : ℤ}
    (x : (⟨π s, hw s, d⟩ : S.ShiftedPath lam mu) ⟶ ⟨π t, hw t, d'⟩)
    (y : (⟨π t', hw t', d'⟩ : S.ShiftedPath lam mu) ⟶ ⟨π u, hw u, d''⟩) :
    shiftedSingle hw s t d d' x * shiftedSingle hw t' u d' d'' y = 0 := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  show PathRing.mk (PathRing.single s t a _) * PathRing.mk (PathRing.single t' u b _) =
    (0 : S.PathRing lam π)
  rw [← map_mul, PathRing.single_mul_single_of_ne h, map_zero]

variable (Φ : A →ₐ[k] S.PathRing lam π)
  (hΦ : ∀ {n a}, a ∈ 𝒜 n → Φ a ∈ PathRing.homogeneous (S := S) (lam := lam) (π := π) n)

/-- One component of a 2-arrow between the 1-arrows of `M` and `N`. -/
def component {M N : GradedProjective 𝒜} (i : M.index) (j : N.index)
    (c c' : Fin (Fintype.card ι))
    (f : (projectiveFunctor hw Φ hΦ).obj M ⟶ (projectiveFunctor hw Φ hΦ).obj N) :
    (⟨π ((Fintype.equivFin ι).symm c), hw _, M.deg i⟩ : S.ShiftedPath lam mu) ⟶
      ⟨π ((Fintype.equivFin ι).symm c'), hw _, N.deg j⟩ :=
  f.f (i, c) (j, c')

/-- The entry for the shifts `i`, `j` of a 2-arrow between the 1-arrows of `M` and `N`. -/
def entryClass {M N : GradedProjective 𝒜} (i : M.index) (j : N.index) :
    ((projectiveFunctor hw Φ hΦ).obj M ⟶ (projectiveFunctor hw Φ hΦ).obj N) →ₗ[k]
      S.PathRing lam π where
  toFun f := ∑ c, ∑ c', shiftedSingle hw ((Fintype.equivFin ι).symm c)
    ((Fintype.equivFin ι).symm c') (M.deg i) (N.deg j) (component hw Φ hΦ i j c c' f)
  map_add' f g := by
    have h : ∀ c c', component hw Φ hΦ i j c c' (f + g) =
      component hw Φ hΦ i j c c' f + component hw Φ hΦ i j c c' g := fun _ _ => rfl
    simp only [h, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    have h : ∀ c c', component hw Φ hΦ i j c c' (r • f) =
      r • component hw Φ hΦ i j c c' f := fun _ _ => rfl
    simp only [h, map_smul, RingHom.id_apply, Finset.smul_sum]

lemma entryClass_mem_homogeneous {M N : GradedProjective 𝒜} (i : M.index) (j : N.index)
    (f : (projectiveFunctor hw Φ hΦ).obj M ⟶ (projectiveFunctor hw Φ hΦ).obj N) :
    entryClass hw Φ hΦ i j f ∈ PathRing.homogeneous (M.deg i - N.deg j) := by
  show (∑ c, ∑ c', shiftedSingle hw _ _ _ _ (component hw Φ hΦ i j c c' f)) ∈ _
  exact sum_mem fun _ _ => sum_mem fun _ _ => shiftedSingle_mem_homogeneous hw _ _ _ _ _

lemma component_comp {M N O : GradedProjective 𝒜} (i : M.index) (l : O.index)
    (c c' : Fin (Fintype.card ι))
    (f : (projectiveFunctor hw Φ hΦ).obj M ⟶ (projectiveFunctor hw Φ hΦ).obj N)
    (g : (projectiveFunctor hw Φ hΦ).obj N ⟶ (projectiveFunctor hw Φ hΦ).obj O) :
    component hw Φ hΦ i l c c' (f ≫ g) =
      ∑ j, ∑ e, component hw Φ hΦ i j c e f ≫ component hw Φ hΦ j l e c' g :=
  (Mat_.comp_apply f.f g.f (i, c) (l, c')).trans (Fintype.sum_prod_type _)

/-- The entries of a composite are those of the product of matrices. -/
lemma entryClass_comp {M N O : GradedProjective 𝒜} (i : M.index) (l : O.index)
    (f : (projectiveFunctor hw Φ hΦ).obj M ⟶ (projectiveFunctor hw Φ hΦ).obj N)
    (g : (projectiveFunctor hw Φ hΦ).obj N ⟶ (projectiveFunctor hw Φ hΦ).obj O) :
    entryClass hw Φ hΦ i l (f ≫ g) =
      ∑ j, entryClass hw Φ hΦ i j f * entryClass hw Φ hΦ j l g := by
  simp only [entryClass, LinearMap.coe_mk, AddHom.coe_mk, component_comp, map_sum,
    shiftedSingle_comp, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => ?_)
  symm
  refine Finset.sum_eq_single_of_mem e (Finset.mem_univ e) fun e' _ he => ?_
  exact Finset.sum_eq_zero fun c' _ => shiftedSingle_mul_eq_zero hw _ _ _ _
    (fun h => he ((Fintype.equivFin ι).symm.injective h).symm) _ _

omit [SetLike.GradedMonoid 𝒜] in
lemma sum_shiftedSingle_entryHom {d d' : ℤ} {a : A} (ha : a ∈ 𝒜 (d - d')) :
    ∑ s, ∑ t, shiftedSingle hw s t d d' (entryHom hw Φ hΦ s t d d' a ha) = Φ a := by
  have h : Φ a = ∑ s, ∑ t, PathRing.unit s * Φ a * PathRing.unit t := by
    conv_lhs => rw [← mul_one (Φ a), ← one_mul (Φ a), ← PathRing.sum_unit, Finset.sum_mul,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [h]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [entryHom, shiftedSingle_homMk, ← mk_representative Φ hΦ ha, PathRing.unit_mul_mk_mul_unit]

/-- The entries of the image of a map are the images of its entries. -/
lemma entryClass_map {M N : GradedProjective 𝒜} (g : M ⟶ N) (i : M.index) (j : N.index) :
    entryClass hw Φ hΦ i j ((projectiveFunctor hw Φ hΦ).map g) =
      Φ (GradedProjective.matrix g i j) := by
  rw [← sum_shiftedSingle_entryHom hw Φ hΦ (GradedProjective.matrix_mem g i j)]
  simp only [entryClass, LinearMap.coe_mk, AddHom.coe_mk]
  refine Eq.trans ?_ (Equiv.sum_comp (Fintype.equivFin ι).symm _)
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Fintype.equivFin ι).symm _)
  exact Finset.sum_congr rfl fun c' _ => rfl

end TwoPresentation

end Canon

end
