import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple
import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Where two points of a separated scheme agree

Of two points of a separated scheme of finite type over a field finitely many functions decide over
which reduced algebras they agree and over which their graphs are disjoint.

## Main results

* `SatakeTheory.exists_finset_agree`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement

namespace SatakeTheory

/-- Two points of a scheme with values in a reduced scheme agree when the pair lands in the
diagonal. -/
theorem eq_of_range_subset_diagonal {X S T : Scheme.{u}} (f : X ⟶ S) [IsReduced T] {x y : T ⟶ X}
    (h : x ≫ f = y ≫ f)
    (hr : Set.range (pullback.lift x y h) ⊆ Set.range (pullback.diagonal f)) : x = y := by
  obtain ⟨t, ht⟩ := exists_lift_of_range_subset (pullback.diagonal f) (pullback.lift x y h) hr
  have h₁ := congrArg (· ≫ pullback.fst f f) ht
  have h₂ := congrArg (· ≫ pullback.snd f f) ht
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Two points of a scheme have disjoint graphs exactly when the pair misses the diagonal. -/
theorem liesOffGraphs_iff_range_subset {X S T : Scheme.{u}} (f : X ⟶ S) {x y : T ⟶ X}
    (h : x ≫ f = y ≫ f) :
    LiesOffGraphs (fun _ : PUnit.{1} => x) (𝟙 T) y ↔
      Set.range (pullback.lift x y h) ⊆ (Set.range (pullback.diagonal f))ᶜ := by
  refine ⟨fun hoff => ?_, fun hr t _ e => ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    have hl : (T.fromSpecResidueField t ≫ x) ≫ f = (T.fromSpecResidueField t ≫ y) ≫ f := by
      rw [Category.assoc, h, Category.assoc]
    have he : pullback.lift _ _ hl = T.fromSpecResidueField t ≫ pullback.lift x y h :=
      pullback.hom_ext (by simp [pullback.lift_fst]) (by simp [pullback.lift_snd])
    refine hoff t PUnit.unit ((Category.id_comp x).symm ▸
      (eq_of_range_subset_diagonal f hl ?_).symm)
    rw [he]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply, show T.fromSpecResidueField t z = t by simp]
    exact ht
  · have he : T.fromSpecResidueField t ≫ pullback.lift x y h =
        (T.fromSpecResidueField t ≫ x) ≫ pullback.diagonal f :=
      pullback.hom_ext (by simp [pullback.lift_fst]) (by simpa [pullback.lift_snd] using e)
    obtain ⟨z⟩ : Nonempty (Spec (T.residueField t)) := inferInstance
    have h' := congrArg (fun φ => φ z) he
    simp only [Scheme.Hom.comp_apply, show T.fromSpecResidueField t z = t by simp] at h'
    exact hr ⟨t, rfl⟩ ⟨_, h'.symm⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- **Finitely many functions decide where two points agree** over reduced algebras and where their
graphs are disjoint. -/
theorem exists_finset_agree {R : CommAlgCat.{u} k} (x y : testScheme R ⟶ X) :
    ∃ t : Finset R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), _root_.IsReduced S →
      (testHom φ ≫ x = testHom φ ≫ y ↔ ∀ a ∈ t, φ.hom a = 0) ∧
        (LiesOffGraphs (fun _ : PUnit.{1} => (testHom φ ≫ x).left) (𝟙 _) (testHom φ ≫ y).left ↔
          Ideal.span (φ.hom '' (t : Set R)) = ⊤) := by
  have hw : x.left ≫ X.hom = y.left ≫ X.hom := (Over.w x).trans (Over.w y).symm
  obtain ⟨t, ht⟩ := exists_finset_point_locus (pullback.fst X.hom X.hom ≫ X.hom)
    (pullback.diagonal X.hom).isClosedEmbedding.isClosed_range.isOpen_compl (CommRingCat.of R)
    (pullback.lift x.left y.left hw)
  refine ⟨t, fun S φ hS => ?_⟩
  obtain ⟨h₁, h₂⟩ := ht (CommRingCat.of S) (CommRingCat.ofHom φ.hom.toRingHom)
  have hφ : (testHom φ ≫ x).left ≫ X.hom = (testHom φ ≫ y).left ≫ X.hom :=
    (Over.w _).trans (Over.w _).symm
  have he : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ pullback.lift x.left y.left hw =
      pullback.lift _ _ hφ :=
    pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _).symm))
  rw [he] at h₁ h₂
  have : AlgebraicGeometry.IsReduced (testScheme S).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of S)))
  refine ⟨?_, (liesOffGraphs_iff_range_subset X.hom hφ).trans h₁⟩
  rw [compl_compl] at h₂
  refine Iff.trans ⟨fun e => ?_, fun hr => Over.OverMorphism.ext
    (eq_of_range_subset_diagonal X.hom hφ hr)⟩ (h₂.trans
      (forall₂_congr fun _ _ => isNilpotent_iff_eq_zero))
  rw [show pullback.lift _ _ hφ = (testHom φ ≫ x).left ≫ pullback.diagonal X.hom from
    pullback.hom_ext (by simp [pullback.lift_fst]) (by simp [pullback.lift_snd, e])]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- **The loci where two points of a scheme agree and where their graphs are disjoint** are cut out
in every prestack in groupoids. -/
theorem cutOut_agree {W : ClassicalPrestack k} {x y : ∀ a : W.obj, testScheme (W.p.obj a) ⟶ X}
    (hx : ∀ {a b : W.obj} (φ : a ⟶ b), testHom (W.p.map φ) ≫ x a = x b)
    (hy : ∀ {a b : W.obj} (φ : a ⟶ b), testHom (W.p.map φ) ≫ y a = y b) :
    LanglandsTheory.Kashiwara.CutOut W {a | x a = y a}
      {a | LiesOffGraphs (fun _ : PUnit.{1} => (x a).left) (𝟙 _) (y a).left} := by
  intro a _
  obtain ⟨t, ht⟩ := exists_finset_agree (x a) (y a)
  refine ⟨t, fun b φ hb => ?_⟩
  have := ht _ (W.p.map φ) hb
  rwa [hx, hy] at this

end SatakeTheory
