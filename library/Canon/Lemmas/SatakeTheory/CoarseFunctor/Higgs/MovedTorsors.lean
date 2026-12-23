import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovingPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm

/-!
# Torsors with a frame on a disc that moves

A torsor with a frame on a disc is deformed together with the disc: it is constant off the disc, and
the frame moves by a loop.  The value of a covector on a modification of the deformation is that on
the loop by which the frames differ.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.exists_movedTorsor`: the deformation.
* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_eq_loopValue_ofFrame`: values of covectors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom]
  {R : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}
  {C' : DiscCover (X ⊗ testScheme (dual R))} (φ : Hom (X ◁ testHom (dualι R)) C' C)

omit [QuasiCompact X.hom] in
/-- The open does not change in the closed fibre. -/
theorem comp_off_eq_id {o : C.off ⟶ C'.off} (ho : o ≫ C'.offι = C.offι ≫ X ◁ testHom (dualπ R)) :
    o ≫ φ.off = 𝟙 _ := by
  have := C.hasGlueCharts.1
  have : Mono C.offι := Over.mono_of_mono_left _
  rw [← cancel_mono C.offι, Category.assoc, φ.off_comp, reassoc_of% ho, whiskerLeft_testHom_comp,
    dualι_dualπ, Category.id_comp]
  simp [testHom]

section Value

variable {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {τ' : C'.punctured ⟶ P'.tot}
  {g g' : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
  {h : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
  {γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}

/-- **The value of a covector on a modification of a deformation** that is constant off a moving
point. -/
theorem deformationValue_eq_loopValue_ofFrame (hτ' : τ' ≫ P'.proj = C'.toOff)
    (b : MapOver φ.off P' P) (hb : τ' ≫ b.hom = lift (φ.punctured ≫ τ) g ≫ P.act)
    (S : C.Glued P (lift τ h ≫ P.act)) (S' : C'.Glued P' (lift τ' g' ≫ P'.act))
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R S.torsor))
    (hγ : C.closed.punctured ≫ γ = 1)
    (hg : g * g' = (φ.punctured ≫ h) * (φ.toThick.punctured ≫ γ))
    (n : MapOver (X ◁ testHom (dualπ R)) S.torsor S'.torsor) {o : C.off ⟶ C'.off}
    (ho : o ≫ C'.offι = C.offι ≫ X ◁ testHom (dualπ R)) (m : MapOver o P P')
    (hm : m.hom ≫ b.hom = 𝟙 _) (hn : S.off.hom ≫ n.hom = m.hom ≫ S'.off.hom) :
    deformationValue ξ n = loopValue (.ofFrame C S.torsor S.frame_proj)
      (C.puncturedFrame_proj S.torsor S.frame_proj) ξ hγ := by
  have ho' := comp_off_eq_id φ ho
  let e := MapOver.ofPullback S.torsor C.offι
  let m₁ : MapOver φ.off P' (S.torsor.pullback C.offι) := e.lift (b.comp S.off) φ.off rfl
  let l := S.off.lift e (𝟙 _) (Category.id_comp _)
  let m₂ : MapOver o (S.torsor.pullback C.offι) P' := l.compOver m (Category.id_comp _)
  have h₁ : m₁.hom ≫ e.hom = b.hom ≫ S.off.hom := MapOver.lift_hom_fst _ _ _ _
  have h₂ : l.hom ≫ S.off.hom = e.hom := MapOver.lift_hom_fst _ _ _ _
  refine deformationValue_eq_loopValue φ (.ofFrame C S.torsor S.frame_proj)
    (C.puncturedFrame_proj S.torsor S.frame_proj) ξ S' (by rw [act_lift_proj, hτ']) m₁ hγ ?_ n ho m₂
    ?_ ?_
  · refine (S.torsor.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
    · have hS : (φ.punctured ≫ C.puncturedFrame S.torsor S.frame_proj) ≫ e.hom =
          (lift (φ.punctured ≫ τ) (φ.punctured ≫ h) ≫ P.act) ≫ S.off.hom := by
        refine (Category.assoc _ _ _).trans ((congrArg (φ.punctured ≫ ·)
          ((IsPullback.lift_fst _ _ _ _).trans S.comp_off.symm)).trans ?_)
        rw [← Category.assoc, comp_lift_assoc]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine Eq.trans ?_ ((act_lift_mapOver e _ _).trans
        (congrArg (fun a ↦ lift a _ ≫ S.torsor.act) hS)).symm
      rw [← act_lift_mapOver S.off, ← P.action.act_mul, ← hg, P.action.act_mul, ← hb,
        ← act_lift_mapOver b, Category.assoc _ b.hom]
    · rw [Category.assoc, m₁.isPullback.w, ← Category.assoc, act_lift_proj, hτ', act_lift_proj,
        Category.assoc, C.puncturedFrame_proj, φ.punctured_comp_toOff]
  · refine (S.torsor.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (l.hom ≫ ·) ?_)).trans (h₂.trans
        (Category.id_comp _).symm)
      rw [reassoc_of% hm]
    · rw [Category.assoc, m₁.isPullback.w, ← Category.assoc, m₂.isPullback.w, Category.assoc, ho',
        Category.comp_id, Category.id_comp]
  · refine (congrArg (· ≫ n.hom) h₂.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (l.hom ≫ ·) hn).trans (Category.assoc _ _ _).symm

end Value

section Deformation

variable (i : Hom (X ◁ testHom (dualπ R)) C C')
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {σ : C.disc ⟶ E.tot} (hσ : σ ≫ E.proj = C.discι)
  {g : C'.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}

/-- **A torsor with a frame moves with the disc**: it is constant off the disc, and the frame moves
by a loop. -/
theorem exists_movedTorsor (hi : i.punctured ≫ φ.punctured = 𝟙 _) (hg : i.punctured ≫ g = 1) :
    ∃ (E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R)))
      (n : MapOver (X ◁ testHom (dualπ R)) E E') (σ' : C'.disc ⟶ E'.tot)
      (hσ' : σ' ≫ E'.proj = C'.discι)
      (b : MapOver φ.off (E'.pullback C'.offι) (E.pullback C.offι)),
      i.disc ≫ σ' = σ ≫ n.hom ∧
      C'.puncturedFrame E' hσ' ≫ b.hom =
        lift (φ.punctured ≫ C.puncturedFrame E hσ) g ≫ (E.pullback C.offι).act ∧
      ∀ {o : C.off ⟶ C'.off} (m : MapOver o (E.pullback C.offι) (E'.pullback C'.offι)),
        o ≫ C'.offι = C.offι ≫ X ◁ testHom (dualπ R) →
        m.hom ≫ E'.pullbackFst _ = E.pullbackFst _ ≫ n.hom → m.hom ≫ b.hom = 𝟙 _ := by
  let P := E.pullback C.offι
  let τ := C.puncturedFrame E hσ
  have hτ : τ ≫ P.proj = C.toOff := C.puncturedFrame_proj E hσ
  let κ : C'.punctured ⟶ (P.pullback φ.off).tot := (P.isPullback_pullbackFst φ.off).lift
    (lift (φ.punctured ≫ τ) g ≫ P.act) C'.toOff
    (by rw [act_lift_proj, Category.assoc, hτ, φ.punctured_comp_toOff])
  have hκ : κ ≫ (P.pullback φ.off).proj = C'.toOff := IsPullback.lift_snd _ _ _ _
  have hκ' : κ ≫ P.pullbackFst φ.off = lift (φ.punctured ≫ τ) g ≫ P.act :=
    IsPullback.lift_fst _ _ _ _
  obtain ⟨T⟩ := nonempty_glued hκ
  have hio := comp_off_eq_id φ i.off_comp
  let m : MapOver i.off P (P.pullback φ.off) :=
    (MapOver.ofPullback P φ.off).lift (MapOver.idMap P rfl) i.off hio
  have hm : m.hom ≫ P.pullbackFst φ.off = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  obtain ⟨n, hn, hn'⟩ := T.exists_map i (.ofFrame C E hσ) m 1 (by
    rw [MonObj.comp_one, (P.pullback φ.off).action.act_one_point]
    refine (P.isPullback_pullbackFst φ.off).hom_ext ?_ ?_
    · rw [Category.assoc, hm, Category.assoc, hκ', comp_lift_assoc, reassoc_of% hi, hg,
        P.action.act_one_point, Category.comp_id]
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, hτ, Category.assoc, hκ,
        i.punctured_comp_toOff]) hτ
  let e := MapOver.ofPullback T.torsor C'.offι
  let l := T.off.lift e (𝟙 _) (Category.id_comp _)
  have hl : l.hom ≫ T.off.hom = e.hom := MapOver.lift_hom_fst _ _ _ _
  refine ⟨T.torsor, n, T.frame, T.frame_proj,
    l.compOver (MapOver.ofPullback P φ.off) (Category.id_comp _), ?_, ?_, fun m' ho h ↦ ?_⟩
  · exact (hn'.trans (T.torsor.action.act_one_point _)).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.pullbackFst φ.off) ?_).trans hκ')
    refine T.off.isPullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans
        ((IsPullback.lift_fst _ _ _ _).trans T.comp_off.symm))
    · rw [Category.assoc, l.isPullback.w, Category.comp_id, C'.puncturedFrame_proj, hκ]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.pullbackFst φ.off) ?_).trans hm)
    have := C'.hasGlueCharts.1
    have : Mono C'.offι := Over.mono_of_mono_left _
    refine T.off.isPullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl).trans (h.trans hn))
    · rw [Category.assoc, l.isPullback.w, Category.comp_id, m'.isPullback.w, m.isPullback.w,
        (cancel_mono C'.offι).1 (ho.trans i.off_comp.symm)]

end Deformation

end SatakeTheory.CoarseFunctor.DiscCover
