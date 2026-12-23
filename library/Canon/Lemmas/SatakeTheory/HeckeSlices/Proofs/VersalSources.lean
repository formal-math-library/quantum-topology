import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.ReductionForms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.MovedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalHoms

/-!
# Bundles as modifications of versal bundles

A bundle over an algebraically closed field with a frame on the disc at a point is the source of a
modification, by a given loop, of a fibre of a versal bundle.

## Main results

* `SatakeTheory.HeckeSlices.exists_versal_mapOver`
* `SatakeTheory.HeckeSlices.exists_versal_source`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open scoped MonObj

namespace SatakeTheory.HeckeSlices

section Reglued

variable {S : Scheme.{u}} {G Y Z U : Over S} [GrpObj G] {P : SchemeTorsor G Y}
  {E E' : SchemeTorsor G Z} {f : Z ⟶ Y} {j : U ⟶ Z} (e : MapOver f E' P)
  (m : MapOver j (E.pullback j) E') {g : U ⟶ Y} (hg : j ≫ f = g)

/-- A torsor that agrees on an open with the inverse image of another torsor. -/
def regluedOff : MapOver j (P.pullback g) E :=
  (m.lift (e.lift (.ofPullback P g) j hg) (𝟙 U) (Category.id_comp j)).compOver
    (.ofPullback E j) (Category.id_comp j)

theorem comp_regluedOff {T : Over S} {t : T ⟶ (P.pullback g).tot} {q : T ⟶ (E.pullback j).tot}
    (h : t ≫ P.pullbackFst g = q ≫ m.hom ≫ e.hom)
    (h' : t ≫ (P.pullback g).proj = q ≫ (E.pullback j).proj) :
    t ≫ (regluedOff e m hg).hom = q ≫ E.pullbackFst j := by
  let a := e.lift (.ofPullback P g) j hg
  let b := m.lift a (𝟙 U) (Category.id_comp j)
  have ha : t ≫ a.hom = q ≫ m.hom := e.isPullback.hom_ext
    (by rw [Category.assoc, MapOver.lift_hom_fst, Category.assoc, ← h]; rfl)
    (by rw [Category.assoc, a.isPullback.w, ← Category.assoc, h', Category.assoc, Category.assoc,
      m.isPullback.w])
  have hb : t ≫ b.hom = q := m.isPullback.hom_ext
    (by rw [Category.assoc, MapOver.lift_hom_fst, ha])
    (by rw [Category.assoc, b.isPullback.w, Category.comp_id, h'])
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)

end Reglued

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

section Frame

variable {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} (τ : DiscFrame hV hs hx P)
  {φ : (R : Type u) →ₐ[k] A} {E E' : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
  (e : MapOver (X ◁ algHomEquivSpec φ) E' P)
  (m : MapOver (graphsComplementι (paramTuple (oneTuple x) φ)) (E.pullback _) E')

/-- **A bundle is a modification by a loop** if the inverse loop glues an inverse image from it. -/
theorem isLoopFrame_of_reglued {σ : discOver k A ⟶ E.tot}
    (hσ : σ ≫ E.proj = seriesDisc hV hs (le_preimage_paramTuple hx φ))
    {σ' : puncturedDiscOver k A ⟶ (E.pullback (graphsComplementι (paramTuple (oneTuple x) φ))).tot}
    (h₁ : σ' ≫ E.pullbackFst _ = puncturedDiscInclusion k A ≫ σ)
    (h₂ : σ' ≫ (E.pullback _).proj = paramOff hV hs hx φ) {g : LoopGroup k H A}
    {ν : discOver k A ⟶ E'.tot}
    (h₃ : (lift σ' (loopSection k H A g⁻¹) ≫ (E.pullback _).act) ≫ m.hom =
      puncturedDiscInclusion k A ≫ ν) {u : ArcGroup k H A}
    (hu : ν ≫ e.hom = lift (discOverMap (CommAlgCat.ofHom φ) ≫ τ.hom) (arcMap u) ≫ P.act) :
    IsLoopFrame τ ⟨φ, E, regluedOff e m rfl⟩ (ArcGroup.toLoopGroup k H A u * g) σ where
  comp_proj := hσ
  comp_eq := by
    let c := ArcGroup.toLoopGroup k H A u
    have hinv (g : LoopGroup k H A) : loopSection k H A g⁻¹ = (loopSection k H A g)⁻¹ :=
      map_inv (MonoidHom.mk' (loopSection k H A) (loopSection_mul k H A)) g
    have h₄ : (lift σ' (loopSection k H A (c * g)⁻¹) ≫ (E.pullback _).act) ≫ m.hom =
        lift (puncturedDiscInclusion k A ≫ ν) (loopSection k H A c)⁻¹ ≫ E'.act := by
      rw [← h₃, act_lift_mapOver, act_lift_mapOver, ← GrpObj.RightAction.act_mul, ← hinv,
        ← loopSection_mul, mul_inv_rev]
    have h₅ : (lift σ' (loopSection k H A (c * g)⁻¹) ≫ (E.pullback _).act) ≫ m.hom ≫ e.hom =
        puncturedDiscInclusion k A ≫ discOverMap (CommAlgCat.ofHom φ) ≫ τ.hom := by
      have h : puncturedDiscInclusion k A ≫ arcMap u = loopSection k H A c :=
        (loopSection_toLoopGroup k H A u).symm
      rw [← Category.assoc, h₄, act_lift_mapOver, Category.assoc, hu, comp_lift_assoc,
        ← GrpObj.RightAction.act_mul, h, mul_inv_cancel, GrpObj.RightAction.act_one_point]
    have h₆ : sourceFrame τ ⟨φ, E, regluedOff e m rfl⟩ =
        lift (puncturedDiscInclusion k A ≫ σ) (loopSection k H A (c * g)⁻¹) ≫ E.act :=
      (comp_regluedOff e m (g := offToBase (oneTuple x) φ) rfl
        ((offFrame_fst τ ⟨φ, E, regluedOff e m rfl⟩).trans h₅.symm)
        ((offFrame_proj τ _).trans ((act_lift_proj _ _ _).trans h₂).symm)).trans
          ((act_lift_mapOver (MapOver.ofPullback E _) _ _).trans
            (congrArg (fun t ↦ lift t _ ≫ E.act) h₁))
    rw [h₆, ← GrpObj.RightAction.act_mul, hinv, inv_mul_cancel, GrpObj.RightAction.act_one_point]

end Frame

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k F))} {x : specOver (.of k F) ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V}

/-- **A bundle with a frame over an algebraically closed field is a fibre of a versal bundle**, with
its frame to finite order. -/
theorem exists_versal_mapOver (hH : IsReductive k H) (L : StackLine (bunStack X (hopfGroup k H)))
    (N : ℕ) (σ : DiscFrame hV hs hx E) :
    ∃ c : FramedPoint hV hs (squareRootGerbeProj L), c.IsVersal N ∧
      Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)) ∧
      ∃ (φ : BunPoint.algebra ((squareRootGerbeProj L).obj c.point) ⟶ .of k F)
        (e : MapOver (X ◁ algHomEquivSpec φ.hom) E
          (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))),
        paramTuple (oneTuple c.position) φ.hom ⟨⟩ = x ∧ jetι N (.of k F) ≫ σ.hom ≫ e.hom =
          jetι N (.of k F) ≫ discOverMap φ ≫ c.frame.hom := by
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj (bunPoint (.of k F) E)) :=
    inferInstanceAs (IsLocalRing F)
  obtain ⟨e, he⟩ := SquareRootPoint.exists_span_eq_top
    (R := (bunStack X (hopfGroup k H)).p.obj (bunPoint (.of k F) E))
    (M := L.module (bunPoint (.of k F) E))
  obtain ⟨c, hc, hsm, ⟨f⟩⟩ := FramedPoint.exists_isVersal_hom hH N (L := L)
    ⟨.ofGenerator (bunPoint (.of k F) E) e he, x, hx, σ⟩ (Field.toIsField F)
    (@IsAlgClosed.of_ringEquiv F _ F (Field.toIsField F).toField (RingEquiv.refl F) _)
  exact ⟨c, hc, hsm, _, _, f.position_comp, f.frame_comp⟩

/-- **A bundle is the source of a modification of a versal bundle** by a given loop, up to a change
of its frame by the conjugate of an arc. -/
theorem exists_versal_source [Algebra.FinitePresentation k H] (hH : IsReductive k H)
    (L : StackLine (bunStack X (hopfGroup k H))) (σ : DiscFrame hV hs hx E)
    {ρ : MatrixRealisation k H} {N : ℕ} {g : LoopGroup k H F} (hg : HasLevel ρ N g) :
    ∃ c : FramedPoint hV hs (squareRootGerbeProj L), c.IsVersal (2 * N) ∧
      Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)) ∧
      ∃ (φ : BunPoint.algebra ((squareRootGerbeProj L).obj c.point) →ₐ[k] F)
        (off : MapOver (graphsComplementι (paramTuple (oneTuple c.position) φ))
          ((BunPoint.torsor ((squareRootGerbeProj L).obj c.point)).pullback
            (offToBase (oneTuple c.position) φ)) E) (u b : ArcGroup k H F),
        algHomEquivSpec φ ≫ c.position = x ∧
          ArcGroup.toLoopGroup k H F b = g⁻¹ * ArcGroup.toLoopGroup k H F u * g ∧
          IsLoopFrame (A := .of k F) c.frame ⟨φ, E, off⟩ g (lift σ.hom (arcMap b) ≫ E.act) := by
  let A : CommAlgCat.{u} k := .of k F
  let C : DiscCover (X ⊗ specOver A) :=
    { off := graphsComplement (oneTuple x)
      disc := discOver k A
      punctured := puncturedDiscOver k A
      offι := graphsComplementι (oneTuple x)
      discι := seriesDisc hV hs hx
      toOff := puncturedOff hV hs hx
      toDisc := puncturedDiscInclusion k A
      isPullback := (isPullback_puncturedOff hV hs hx).1
      hasGlueCharts := (isPullback_puncturedOff hV hs hx).2 }
  have : CompactSpace (X ⊗ specOver A).left :=
    inferInstanceAs (CompactSpace (X ⊗ testScheme A).left)
  -- the inverse loop glues a fibre of a versal bundle
  obtain ⟨S⟩ := C.nonempty_glued (P := E.pullback C.offι)
    (τ := lift (C.puncturedFrame E σ.hom_proj) (loopSection k H A g⁻¹) ≫ (E.pullback C.offι).act)
    ((act_lift_proj _ _ _).trans (C.puncturedFrame_proj E σ.hom_proj))
  obtain ⟨c, hc, hsm, φ, e, hpos, hframe⟩ := exists_versal_mapOver hH L (2 * N)
    (E := S.torsor) (hx := hx) ⟨S.frame, S.frame_proj⟩
  subst hpos
  obtain ⟨v, w, hv, hw⟩ :=
    c.frame.exists_twist_conj (A := A) e rfl ⟨S.frame, S.frame_proj⟩ hg hframe
  replace hw : ArcGroup.toLoopGroup k H F w = g⁻¹ * ArcGroup.toLoopGroup k H F v * g := hw
  have h := isLoopFrame_of_reglued c.frame e S.off σ.hom_proj (IsPullback.lift_fst _ _ _ _)
    (C.puncturedFrame_proj E σ.hom_proj) S.comp_off hv
  have h₁ : ArcGroup.toLoopGroup k H F v * g * ArcGroup.toLoopGroup k H F w⁻¹ = g := by
    rw [map_inv, hw]
    group
  refine ⟨c, hc, hsm, φ.hom, regluedOff e S.off rfl, v⁻¹, w⁻¹, rfl, ?_, ?_⟩
  · rw [map_inv, hw, map_inv]
    group
  · exact (congrArg (IsLoopFrame (A := A) c.frame _ · _) h₁).mp (h.act w⁻¹)

end SatakeTheory.HeckeSlices

end
