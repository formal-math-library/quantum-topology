import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Residue
import Canon.Other.Proofs.Lemmas.Category.Rigidity.PairingRank
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.LayerPart
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TorsionFree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Paths
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveClass
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveEntries

/-!
# Multiplicities in the top layer

When the layer of `ν` and `ν'` has tests, taking the layer part entry by entry is a functorial
left inverse of the functor from graded projective `R(ν) ⊗ R(ν')`-modules to 1-arrows, zero on
what passes through lower sequences. So for an indecomposable module there is an additive function
on the Grothendieck group of 1-arrows that counts it in the images of modules and vanishes on
lower sequences.

## Main definitions

* `Canon.CategorifiedQuantumGroup.layerRetract`: the left inverse.
* `Canon.CategorifiedQuantumGroup.layerRank`: the function.

## Main statements

* `Canon.CategorifiedQuantumGroup.layerRank_layerClass`: it counts the module.
* `Canon.CategorifiedQuantumGroup.layerRank_smul_ofPath_eq_zero`: it vanishes on lower sequences.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X} {ν ν' : I →₀ ℕ}

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex

open scoped Classical

variable (R P) in
lemma layerMap_mem_homogeneous (lam : X) {n : ℤ} {x : LayerAlgebra P ν ν'}
    (hx : x ∈ layerPiece P ν ν' n) :
    layerMap R P lam ν ν' x ∈ PathRing.homogeneous n := by
  suffices h : layerPiece P ν ν' n ≤
      (PathRing.homogeneous n).comap (layerMap R P lam ν ν').toLinearMap from h hx
  refine tensorPiece_le fun i a b ha hb => ?_
  exact sortedMap_mem_homogeneous R P lam ν ν' (show _ ∈ sortedPiece R P lam ν ν' n by
    simpa using tmul_mem_tensorPiece ha
      (tmul_mem_tensorPiece (j := 0) hb (SetLike.GradedOne.one_mem (A := circlePiece R P lam))))

lemma lam_add_pathWeight (hμ : sortedWeight R lam ν ν' = mu) (s : Seq ν × (Seq ν' × Unit)) :
    lam + (presentation R P).quiver.pathWeight (sortedPaths ν ν' s) = mu :=
  (seqWeight_sortedPaths (R := R) P lam ν ν' s).trans hμ

variable (R P) in
/-- Graded projective `R(ν) ⊗ R(ν')`-modules as 1-arrows. -/
abbrev layerFunctor (hμ : sortedWeight R lam ν ν' = mu) :
    GradedProjective (layerPiece P ν ν') ⥤ (presentation R P).Completion lam mu :=
  projectiveFunctor (lam_add_pathWeight hμ) (layerMap R P lam ν ν')
    fun h => layerMap_mem_homogeneous R P lam h

variable (R P) in
/-- The map of Grothendieck groups of the layer. -/
def layerClass (hμ : sortedWeight R lam ν ν' = mu) :
    GradedProjective.K0 (layerPiece P ν ν') →ₗ[LaurentPolynomial ℤ]
      K0 (presentation R P) lam mu :=
  projectiveClass (lam_add_pathWeight hμ) (layerMap R P lam ν ν')
    fun h => layerMap_mem_homogeneous R P lam h

variable [P.IsCyclic] (hT : HasTopTests R P lam)

include hT in
omit [P.IsCyclic] in
lemma layerPart_unique {d : ℤ}
    {q : (presentation R P).PathRing lam (sortedPaths (I := I) ν ν')}
    {x y : LayerAlgebra P ν ν'} (hx : x ∈ layerPiece P ν ν' d) (hy : y ∈ layerPiece P ν ν' d)
    (hqx : q - layerMap R P lam ν ν' x ∈ negligible R P lam ν ν' d)
    (hqy : q - layerMap R P lam ν ν' y ∈ negligible R P lam ν ν' d) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_mem_negligible hT (sub_mem hx hy) ?_)
  have h := sub_mem hqy hqx
  rwa [sub_sub_sub_cancel_left, ← map_sub] at h

/-- The part in the layer, as a map on the 2-arrows of degree `d`. -/
def layerPart (d : ℤ) :
    (PathRing.homogeneous (S := presentation R P) (lam := lam)
      (π := sortedPaths (I := I) ν ν') d) →ₗ[k] LayerAlgebra P ν ν' where
  toFun q := (exists_layerPart q.2).choose
  map_add' q q' := by
    refine layerPart_unique hT (exists_layerPart (q + q').2).choose_spec.1
      (add_mem (exists_layerPart q.2).choose_spec.1 (exists_layerPart q'.2).choose_spec.1)
      (exists_layerPart (q + q').2).choose_spec.2 ?_
    show (q.1 + q'.1) - _ ∈ _
    rw [map_add, add_sub_add_comm]
    exact add_mem (exists_layerPart q.2).choose_spec.2 (exists_layerPart q'.2).choose_spec.2
  map_smul' c q := by
    refine layerPart_unique hT (exists_layerPart (c • q).2).choose_spec.1
      (Submodule.smul_mem _ c (exists_layerPart q.2).choose_spec.1)
      (exists_layerPart (c • q).2).choose_spec.2 ?_
    show c • q.1 - layerMap R P lam ν ν' (c • _) ∈ _
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c (exists_layerPart q.2).choose_spec.2

lemma layerPart_mem {d : ℤ} (q : (PathRing.homogeneous (S := presentation R P) (lam := lam)
    (π := sortedPaths (I := I) ν ν') d)) : layerPart hT d q ∈ layerPiece P ν ν' d :=
  (exists_layerPart q.2).choose_spec.1

lemma sub_layerPart_mem {d : ℤ} (q : (PathRing.homogeneous (S := presentation R P) (lam := lam)
    (π := sortedPaths (I := I) ν ν') d)) :
    q.1 - layerMap R P lam ν ν' (layerPart hT d q) ∈ negligible R P lam ν ν' d :=
  (exists_layerPart q.2).choose_spec.2

lemma layerPart_eq {d : ℤ} {q : (PathRing.homogeneous (S := presentation R P) (lam := lam)
    (π := sortedPaths (I := I) ν ν') d)} {x : LayerAlgebra P ν ν'}
    (hx : x ∈ layerPiece P ν ν' d)
    (h : q.1 - layerMap R P lam ν ν' x ∈ negligible R P lam ν ν' d) :
    layerPart hT d q = x :=
  layerPart_unique hT (layerPart_mem hT q) hx (sub_layerPart_mem hT q) h

variable (hμ : sortedWeight R lam ν ν' = mu)

/-- The entries in the layer of a 2-arrow between images of modules. -/
def layerEntries {M N : GradedProjective (layerPiece P ν ν')}
    (f : (layerFunctor R P hμ).obj M ⟶ (layerFunctor R P hμ).obj N) :
    Matrix M.index N.index (LayerAlgebra P ν ν') :=
  Matrix.of fun i j => layerPart hT (M.deg i - N.deg j)
    ⟨entryClass _ _ _ i j f, entryClass_mem_homogeneous _ _ _ i j f⟩

lemma layerEntries_map {M N : GradedProjective (layerPiece P ν ν')} (g : M ⟶ N) :
    layerEntries hT hμ ((layerFunctor R P hμ).map g) = GradedProjective.matrix g := by
  refine Matrix.ext fun i j => layerPart_eq hT (GradedProjective.matrix_mem g i j) ?_
  show entryClass _ _ _ i j ((projectiveFunctor _ _ _).map g) - _ ∈ _
  rw [entryClass_map, sub_self]
  exact zero_mem _

lemma layerEntries_comp {M N O : GradedProjective (layerPiece P ν ν')}
    (f : (layerFunctor R P hμ).obj M ⟶ (layerFunctor R P hμ).obj N)
    (g : (layerFunctor R P hμ).obj N ⟶ (layerFunctor R P hμ).obj O) :
    layerEntries hT hμ (f ≫ g) = layerEntries hT hμ f * layerEntries hT hμ g := by
  refine Matrix.ext fun i l => layerPart_eq hT ?_ ?_
  · rw [Matrix.mul_apply]
    refine sum_mem fun j _ => ?_
    have h := SetLike.GradedMul.mul_mem
      (layerPart_mem hT ⟨entryClass (lam_add_pathWeight hμ) _ _ i j f,
        entryClass_mem_homogeneous _ _ _ i j f⟩)
      (layerPart_mem hT ⟨entryClass (lam_add_pathWeight hμ) _ _ j l g,
        entryClass_mem_homogeneous _ _ _ j l g⟩)
    rwa [sub_add_sub_cancel] at h
  · show entryClass _ _ _ i l (f ≫ g) - _ ∈ _
    rw [entryClass_comp, Matrix.mul_apply, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [map_mul]
    have h₁ := sub_layerPart_mem hT (ν := ν) (ν' := ν') ⟨_,
      entryClass_mem_homogeneous (lam_add_pathWeight hμ) _ _ i j f⟩
    have h₂ := sub_layerPart_mem hT (ν := ν) (ν' := ν') ⟨_,
      entryClass_mem_homogeneous (lam_add_pathWeight hμ) _ _ j l g⟩
    have e := add_mem (add_mem (mul_mem_negligible h₁ h₂)
      (mul_layerMap_mem_negligible h₁ (layerPart_mem hT ⟨_,
        entryClass_mem_homogeneous (lam_add_pathWeight hμ) _ _ j l g⟩)).1)
      (mul_layerMap_mem_negligible h₂ (layerPart_mem hT ⟨_,
        entryClass_mem_homogeneous (lam_add_pathWeight hμ) _ _ i j f⟩)).2
    rw [sub_add_sub_cancel] at e
    convert e using 1
    simp only [layerEntries, Matrix.of_apply, sub_mul, mul_sub]
    abel

/-- The left inverse of the functor of the layer, on maps. -/
def layerRetract (M N : GradedProjective (layerPiece P ν ν')) :
    ((layerFunctor R P hμ).obj M ⟶ (layerFunctor R P hμ).obj N) →ₗ[k] (M ⟶ N) where
  toFun f := GradedProjective.homMk (layerEntries hT hμ f)
    (fun i j => layerPart_mem hT _)
    (by
      calc M.idem * layerEntries hT hμ f
          = layerEntries hT hμ ((layerFunctor R P hμ).map (𝟙 M)) * layerEntries hT hμ f := by
            rw [layerEntries_map, GradedProjective.matrix_id]
        _ = layerEntries hT hμ f := by
            rw [← layerEntries_comp, CategoryTheory.Functor.map_id, Category.id_comp])
    (by
      calc layerEntries hT hμ f * N.idem
          = layerEntries hT hμ f * layerEntries hT hμ ((layerFunctor R P hμ).map (𝟙 N)) := by
            rw [layerEntries_map, GradedProjective.matrix_id]
        _ = layerEntries hT hμ f := by
            rw [← layerEntries_comp, CategoryTheory.Functor.map_id, Category.comp_id])
  map_add' f g := GradedProjective.hom_ext (Matrix.ext fun i j => by
    show layerPart hT _ _ = layerPart hT _ _ + layerPart hT _ _
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add _ f g)))
  map_smul' c f := GradedProjective.hom_ext (Matrix.ext fun i j => by
    show layerPart hT _ _ = c • layerPart hT _ _
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (map_smul _ c f)))

lemma layerRetract_map {M N : GradedProjective (layerPiece P ν ν')} (g : M ⟶ N) :
    layerRetract hT hμ M N ((layerFunctor R P hμ).map g) = g :=
  GradedProjective.hom_ext (layerEntries_map hT hμ g)

lemma layerRetract_comp {M N O : GradedProjective (layerPiece P ν ν')}
    (f : (layerFunctor R P hμ).obj M ⟶ (layerFunctor R P hμ).obj N)
    (g : (layerFunctor R P hμ).obj N ⟶ (layerFunctor R P hμ).obj O) :
    layerRetract hT hμ M O (f ≫ g) =
      layerRetract hT hμ M N f ≫ layerRetract hT hμ N O g :=
  GradedProjective.hom_ext (layerEntries_comp hT hμ f g)

/-- What passes through lower sequences has no part in the layer. -/
lemma layerRetract_comp_eq_zero {M N : GradedProjective (layerPiece P ν ν')}
    {O : (presentation R P).Completion lam mu} (hO : ∀ o, IsLower ν ν' (O.X.X o).path)
    (f : (layerFunctor R P hμ).obj M ⟶ O) (g : O ⟶ (layerFunctor R P hμ).obj N) :
    layerRetract hT hμ M N (f ≫ g) = 0 := by
  refine GradedProjective.hom_ext (Matrix.ext fun i j => layerPart_eq hT (zero_mem _) ?_)
  rw [show GradedProjective.matrix (0 : M ⟶ N) i j = 0 from rfl, map_zero, sub_zero]
  refine lowerSpan_le_negligible _ ?_
  show (∑ c, ∑ c', shiftedSingle (lam_add_pathWeight hμ) _ _ _ _
    (component (lam_add_pathWeight hμ) _ _ i j c c' (f ≫ g))) ∈ _
  refine sum_mem fun c _ => sum_mem fun c' _ => ?_
  rw [show component (lam_add_pathWeight hμ) _ _ i j c c' (f ≫ g) =
      ∑ o, f.f (i, c) o ≫ g.f o (j, c') from Mat_.comp_apply f.f g.f (i, c) (j, c')]
  erw [map_sum]
  refine sum_mem fun o _ => ?_
  obtain ⟨⟨a, ha⟩, ea⟩ := Submodule.Quotient.mk_surjective _ (f.f (i, c) o)
  obtain ⟨⟨b, hb⟩, eb⟩ := Submodule.Quotient.mk_surjective _ (g.f o (j, c'))
  rw [← ea, ← eb]
  exact Submodule.subset_span ⟨_, _, _, hO o, a, b,
    GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ ha,
    GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ hb, rfl⟩

variable [Finite I] {Y : GradedProjective (layerPiece P ν ν')}

omit [P.IsCyclic] [Finite I] in
/-- All indecomposable projective modules of the layer are absolutely local. -/
theorem isAbsolutelyLocal_layer (Z : GradedProjective (layerPiece P ν ν'))
    (hZ : IsLocalRing (End Z)) : GradedProjective.IsAbsolutelyLocal Z :=
  GradedProjective.isAbsolutelyLocal_tensor (degreePiece_fg P) (degreePiece_bddBelow P)
    (degreePiece_fg P) (degreePiece_bddBelow P) (isAbsolutelyLocal_of_isLocalRing P)
    (isAbsolutelyLocal_of_isLocalRing P) Z hZ

/-- How often `Y` occurs in the part of a class in the layer. -/
def layerRank (hY : GradedProjective.IsAbsolutelyLocal Y) :
    K0 (presentation R P) lam mu →+ ℤ :=
  have : ∀ F G : (presentation R P).Completion lam mu, FiniteDimensional k (F ⟶ G) :=
    finiteDimensional_completion_hom R P
  pairingRank ((GradedProjective.residue hY).comp (layerRetract hT hμ Y Y))

/-- It vanishes on 1-arrows of lower sequences. -/
lemma layerRank_of_eq_zero (hY : GradedProjective.IsAbsolutelyLocal Y)
    {O : (presentation R P).Completion lam mu} (hO : ∀ o, IsLower ν ν' (O.X.X o).path) :
    layerRank hT hμ hY (K0.of O) = 0 :=
  have : ∀ F G : (presentation R P).Completion lam mu, FiniteDimensional k (F ⟶ G) :=
    finiteDimensional_completion_hom R P
  pairingRank_eq_zero _ fun f g => by
    rw [LinearMap.comp_apply, layerRetract_comp_eq_zero hT hμ hO]
    exact map_zero _

/-- It vanishes on the combinations of classes of lower sequences. -/
lemma layerRank_smul_ofPath_eq_zero (hY : GradedProjective.IsAbsolutelyLocal Y)
    {z : SignedSequence I} (hz : IsLower ν ν' z)
    (h : lam + (presentation R P).quiver.pathWeight z = mu) (c : LaurentPolynomial ℤ) :
    layerRank hT hμ hY (c • K0.ofPath z h) = 0 := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_zero]
  | C_mul_T n a =>
    rw [eq_intCast LaurentPolynomial.C a, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, K0.ofPath,
      K0.T_smul_of_path, layerRank_of_eq_zero hT hμ hY (fun _ => hz), smul_zero]

/-- On the classes of the layer it is the multiplicity. -/
theorem layerRank_layerClass (hY : GradedProjective.IsAbsolutelyLocal Y)
    (x : GradedProjective.K0 (layerPiece P ν ν')) :
    layerRank hT hμ hY (layerClass R P hμ x) =
      GradedProjective.multiplicity (tensorPiece_fg (degreePiece_fg P) (degreePiece_bddBelow P)
        (degreePiece_fg P) (degreePiece_bddBelow P)) hY x := by
  have hfin := tensorPiece_fg (degreePiece_fg (ν := ν) P) (degreePiece_bddBelow P)
    (degreePiece_fg (ν := ν') P) (degreePiece_bddBelow P)
  have : ∀ F G : (presentation R P).Completion lam mu, FiniteDimensional k (F ⟶ G) :=
    finiteDimensional_completion_hom R P
  suffices key : ∀ M : GradedProjective (layerPiece P ν ν'),
      layerRank hT hμ hY (layerClass R P hμ (GradedProjective.K0.of M)) =
        GradedProjective.multiplicity hfin hY (GradedProjective.K0.of M) from
    DFunLike.congr_fun (f := (layerRank hT hμ hY).comp (layerClass R P hμ).toAddMonoidHom)
      (g := GradedProjective.multiplicity hfin hY) (SplitK0.hom_ext key) x
  intro M
  obtain ⟨n, Z, -, -, -, -, -, hZ, hM⟩ := GradedProjective.exists_local_decomposition hfin M
  rw [hM, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [layerClass, projectiveClass_of]
  by_cases h : Nonempty (Y ≅ Z t)
  · rw [GradedProjective.multiplicity_self hfin hY h.some]
    refine pairingRank_self _ ?_ (fun f g => ?_) ((layerFunctor R P hμ).mapIso h.some)
    · rw [LinearMap.comp_apply, ← CategoryTheory.Functor.map_id, layerRetract_map]
      exact GradedProjective.residue_one hY
    · rw [LinearMap.comp_apply, show layerRetract hT hμ Y Y (f ≫ g) =
        layerRetract hT hμ Y Y f ≫ layerRetract hT hμ Y Y g from layerRetract_comp hT hμ f g]
      exact GradedProjective.residue_comp hY _ _
  · rw [GradedProjective.multiplicity_eq_zero hfin hY (hZ t) (not_nonempty_iff.1 h)]
    refine pairingRank_eq_zero _ fun f g => ?_
    have := hZ t
    rw [LinearMap.comp_apply, show layerRetract hT hμ Y Y (f ≫ g) =
      layerRetract hT hμ Y (Z t) f ≫ layerRetract hT hμ (Z t) Y g from layerRetract_comp hT hμ f g]
    refine GradedProjective.residue_eq_zero hY fun hu => h ?_
    obtain ⟨u, hu⟩ := hu
    refine Canon.nonempty_iso_of_retract (layerRetract hT hμ Y (Z t) f)
      (layerRetract hT hμ (Z t) Y g ≫ End.asHom (↑u⁻¹ : End Y)) ?_ hY.1
    rw [← Category.assoc, ← hu]
    exact u.inv_mul

end CategorifiedQuantumGroup

end Canon

end
