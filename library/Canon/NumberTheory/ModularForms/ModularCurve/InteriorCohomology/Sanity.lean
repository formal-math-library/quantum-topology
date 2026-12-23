import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.Lemmas.ComplementaryLemmas.EtalePush.OpenImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.NumberTheory.ModularForms.ModularCurve.InteriorCohomology
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Tests for interior cohomology
-/

namespace InteriorCohomologySanity

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas MonObj

universe u

section Compactification

variable {U B : Scheme.{u}} {s : U ⟶ B}

/-- A proper curve is its own compactification, with empty boundary. -/
noncomputable def ofProper (s : U ⟶ B) [IsProper s] : CurveCompactification s where
  C := U
  a := s
  isProper_a := inferInstance
  j := 𝟙 U
  isOpenImmersion_j := inferInstance
  j_a := Category.id_comp s
  finite_boundary := ⟨∅, Scheme.emptyTo U, inferInstance, by
    rw [Set.range_eq_empty, eq_comm, Set.compl_empty_iff, Set.range_eq_univ]
    exact fun x ↦ ⟨x, rfl⟩, inferInstance⟩

/-- The projective line is a compactification of the affine line. -/
theorem affineLine (k : Type u) [Field k] :
    ∃ K : CurveCompactification
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))),
      K.C = (projectiveLine k).left := by
  let a : Spec (.of k) ⟶ (projectiveLine k).left :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 ↦ (0 : k))) ≫
      projectiveLine.chart k 0
  have ha : a ≫ (projectiveLine k).hom = 𝟙 _ := by
    rw [Category.assoc, projectiveLine.chart_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [show (MvPolynomial.eval fun _ : Fin 1 ↦ (0 : k)).comp (algebraMap k _) = RingHom.id k from
      RingHom.ext fun r ↦ MvPolynomial.eval_C r]
    exact Spec.map_id _
  obtain ⟨j, hj, h, hr⟩ := projectiveLine.exists_affineLine_compl_point k a ha
  have : IsClosedImmersion (a ≫ (projectiveLine k).hom) := ha ▸ inferInstance
  have : IsClosedImmersion a := .of_comp _ (projectiveLine k).hom
  exact ⟨{ C := (projectiveLine k).left
           a := (projectiveLine k).hom
           isProper_a := inferInstance
           j := j
           isOpenImmersion_j := hj
           j_a := h
           finite_boundary := ⟨_, a, inferInstance, by
            ext z
            rw [Set.mem_compl_iff, hr, not_not, Set.mem_range]
            exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x default], fun h ↦ ⟨_, h.symm⟩⟩,
            inferInstance⟩ }, rfl⟩

/-- An elliptic curve `E` is a compactification of `E` without its zero section. -/
theorem puncturedElliptic (E : EllipticCurve B) :
    ∃ (W : E.obj.X.left.Opens) (K : CurveCompactification (W.ι ≫ E.obj.X.hom)),
      (W : Set E.obj.X.left) = (Set.range η[E.obj.X].left)ᶜ ∧ K.C = E.obj.X.left := by
  have := E.property.1
  have h : η[E.obj.X].left ≫ E.obj.X.hom = 𝟙 B := Over.w η[E.obj.X]
  have : IsClosedImmersion (η[E.obj.X].left ≫ E.obj.X.hom) := by
    rw [h]; exact inferInstanceAs (IsClosedImmersion (𝟙 B))
  have : IsClosedImmersion η[E.obj.X].left := .of_comp _ E.obj.X.hom
  exact ⟨⟨_, η[E.obj.X].left.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
    { C := E.obj.X.left
      a := E.obj.X.hom
      isProper_a := inferInstance
      j := Scheme.Opens.ι _
      isOpenImmersion_j := inferInstance
      j_a := rfl
      finite_boundary := ⟨B, η[E.obj.X].left, inferInstance, by
        rw [Scheme.Opens.range_ι]; exact (compl_compl _).symm, by
        rw [h]; exact inferInstanceAs (IsFinite (𝟙 B))⟩ }, rfl, rfl⟩

/-- A compactification adds finitely many points to every fibre. -/
theorem finite_boundary_fibre (K : CurveCompactification s) (b : B) :
    {x | x ∉ Set.range K.j ∧ K.a x = b}.Finite := by
  obtain ⟨Z, i, _, hi, _⟩ := K.finite_boundary
  refine (((i ≫ K.a).finite_preimage_singleton b).image i).subset fun x ⟨hx, hb⟩ ↦ ?_
  obtain ⟨z, rfl⟩ := hi.ge hx
  exact ⟨z, hb, rfl⟩

/-- Only a proper curve has a compactification with empty boundary. -/
theorem isProper_of_surjective (K : CurveCompactification s) [Surjective K.j] : IsProper s := by
  have := K.isProper_a
  have := K.isOpenImmersion_j
  have : IsIso K.j := (isIso_iff_isOpenImmersion_and_epi_base _).2 ⟨inferInstance, by
    rw [TopCat.epi_iff_surjective]; exact K.j.surjective⟩
  rw [← K.j_a]
  infer_instance

/-- A curve with a compactification is separated and locally of finite type. -/
theorem isSeparated (K : CurveCompactification s) : IsSeparated s ∧ LocallyOfFiniteType s := by
  have := K.isProper_a
  have := K.isOpenImmersion_j
  rw [← K.j_a]
  exact ⟨inferInstance, inferInstance⟩

end Compactification

section Cohomology

variable {U V B : Scheme.{u}} {s : U ⟶ B} {s' : V ⟶ B} {K : CurveCompactification s}
  {K' : CurveCompactification s'} {J : Type*} [Category* J] (n : ℕ)
  {F : J ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u}}
  {G : J ⥤ Sheaf V.smallEtaleTopology AddCommGrpCat.{u}} {q : V ⟶ U} (e : K.Extension K' q)

/-- For a proper curve the interior cohomology is the higher direct image. -/
theorem cohomology_ofProper [IsProper s] :
    Nonempty ((ofProper s).cohomology n F ≅ F ⋙ s.etaleHigherDirectImage n) :=
  ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F
    (higherDirectImagePushIso (𝟙 U) s s (Category.id_comp s) n)⟩

/-- In degree one this is Deligne's `R¹s̃_! F`, the image of `R¹s_! F → R¹s_* F`, where `R¹s_! F` is
`R¹a_*(j_! F)`. -/
theorem cohomology_one_iso_image (m : J) :
    have := K.isOpenImmersion_j
    Nonempty ((K.cohomology 1 F).obj m ≅
      image ((forgetSupports K.j K.a s K.j_a 1).app (F.obj m))) := by
  have := K.isOpenImmersion_j
  obtain ⟨Z, i, _, hi, _⟩ := K.finite_boundary
  obtain ⟨e, -⟩ := exists_iso_image_forgetSupports K.j K.a s K.j_a i
    (by rw [hi, compl_compl]) (F.obj m)
  exact ⟨e⟩

/-- If the curve is closed in its compactification, then the natural map from the interior
cohomology to the higher direct image is an isomorphism. -/
theorem isIso_higherDirectImageEdge_of_isFinite [IsFinite K.j] (m : J) :
    IsIso ((higherDirectImageEdge K.j K.a s K.j_a n).app (F.obj m)) := by
  rw [higherDirectImageEdge_eq_higherDirectImagePushIso]
  infer_instance

/-- If a map of coefficients `F → q_* G` is an isomorphism, then so is the pull-back of
cohomology. -/
theorem isIso_pullback (u : F ⟶ G ⋙ etalePush q) [IsIso u] : IsIso (e.pullback n u) := by
  have := e.isFinite_r
  have : IsIso (extendPullback q K.j K'.j e.r e.q_j u) := by
    unfold extendPullback
    infer_instance
  change IsIso (higherPullback e.r K.a K'.a e.r_a (extendPullback q K.j K'.j e.r e.q_j u) n)
  unfold higherPullback
  infer_instance

/-- Two compactifications with a finite map between them give the same cohomology. -/
theorem nonempty_cohomology_iso {K K' : CurveCompactification s} (e : K.Extension K' (𝟙 U)) :
    Nonempty (K.cohomology n F ≅ K'.cohomology n F) := by
  let u : F ≅ F ⋙ etalePush (𝟙 U) :=
    F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F (etalePushId U).symm
  have := isIso_pullback n e u.hom
  exact ⟨asIso (e.pullback n u.hom)⟩

/-- Pull-back along `q` followed by push-forward is given by the composite on coefficients. -/
theorem pullback_push (u : F ⟶ G ⋙ etalePush q) (t : G ⋙ etalePush q ⟶ F) :
    e.pullback n u ≫ e.push n t = Functor.whiskerRight
      (Functor.whiskerRight (u ≫ t) (etalePush K.j)) (K.a.etaleHigherDirectImage n) := by
  have := e.isFinite_r
  refine (higherPullback_higherTrace _ _ _ _ _ _ _).trans ?_
  rw [extendPullback_extendTrace]

/-- If `u` and `t` compose to multiplication by `d` on coefficients, then the pull-back and the
push-forward compose to multiplication by `d` on cohomology. -/
theorem pullback_push_eq_nsmul (u : F ⟶ G ⋙ etalePush q) (t : G ⋙ etalePush q ⟶ F) (d : ℕ)
    (h : u ≫ t = d • 𝟙 F) : e.pullback n u ≫ e.push n t = d • 𝟙 (K.cohomology n F) := by
  rw [pullback_push, h, whiskerRight_nsmul_id, whiskerRight_nsmul_id]
  rfl

/-- Base change along the identity of the base is an isomorphism. -/
theorem isIso_restrict_id {s₀ : V ⟶ B} {K₀ : CurveCompactification s₀}
    (e : K.Extension (K₀.over (𝟙 B)) q) (u : F ⟶ G ⋙ etalePush q) [IsIso u] :
    IsIso (e.restrict n u) := by
  have : (etalePush (𝟙 B)).IsEquivalence := Functor.isEquivalence_of_iso (etalePushId B).symm
  have h := @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_pullback n e u)
    (Functor.isoWhiskerLeft (G ⋙ etalePush K₀.j)
      (higherDirectImageThenPushIso K₀.a (𝟙 B) _ rfl n)).isIso_inv
  unfold CurveCompactification.Extension.restrict
  rw [Adjunction.homEquiv_counit]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ h)
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m ↦ ?_)
  simp only [Adjunction.whiskerRight_counit_app_app]
  infer_instance

end Cohomology

end InteriorCohomologySanity
