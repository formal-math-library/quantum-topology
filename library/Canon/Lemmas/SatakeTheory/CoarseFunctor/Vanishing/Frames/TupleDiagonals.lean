import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.RestrictionToTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleLabels
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphBaseChange

/-!
# Diagonals and maps of families of tuples

Over the sets of entries of tuples of points of a curve there is the prestack of the tuples with a
map to `W` from their neighbourhood.  The diagonal of a map of labels gives the tuple of the images
of the labels, and restricts the map to its neighbourhood.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.isRestriction_spreadDiagonal`: a diagonal restricts the map to `W`.
* `SatakeTheory.CoarseFunctor.map_relabel_comp_tuplesSpreadIso`: the diagonals are the maps of the
  families of tuples.
* `SatakeTheory.CoarseFunctor.SubsetFamily.joinLabels`: two tuples as one.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat InfinityCat.mappingFibration
  DerivedGeometry LanglandsSpectral LanglandsStatement FurtherNotions SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ι κ : Type u}

/-- Triples of points in the graphs of tuples agree if their points, their arrows of algebras and
their points of the curve do. -/
theorem tupleTriples_hom_ext {K M : SSet.{u + 1}} {σ : K ⟶ (tuplesDeRham X ι).points}
    {a b : M ⟶ arrowTriples σ (incidenceDeRham X ι).hom}
    (h₁ : a ≫ triplePoint σ _ = b ≫ triplePoint σ _)
    (h₂ : a ≫ tripleArrow σ _ ≫ (ihom Δ[1]).map (tuplesDeRham X ι).proj =
      b ≫ tripleArrow σ _ ≫ (ihom Δ[1]).map (tuplesDeRham X ι).proj)
    (h₃ : a ≫ tripleEnd σ _ ≫ (incidencePoint X ι).left =
      b ≫ tripleEnd σ _ ≫ (incidencePoint X ι).left) : a = b := by
  have h : a ≫ tripleArrow σ _ = b ≫ tripleArrow σ _ := by
    refine (isDiscreteLeftFibration_nerveElements _ _ :
      IsDiscreteLeftFibration (tuplesDeRham X ι).proj).arrows_hom_ext ?_ ?_
    · have e (c : M ⟶ arrowTriples σ (incidenceDeRham X ι).hom) :
          (c ≫ tripleArrow σ _) ≫ source _ = (c ≫ triplePoint σ _) ≫ σ :=
        (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (triplePoint_comp σ _).symm).trans
          (Category.assoc _ _ _).symm)
      exact (e a).trans ((congrArg (· ≫ σ) h₁).trans (e b).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  have := mono_toPullback_incidencePoint X ι
  refine triples_ext h₁ h ((cancel_mono (toPullback (incidencePoint X ι)).left).1
    (pullback.hom_ext ?_ ?_))
  · have e (c : M ⟶ arrowTriples σ (incidenceDeRham X ι).hom) :
        ((c ≫ tripleEnd σ _) ≫ (toPullback (incidencePoint X ι)).left) ≫ pullback.fst _ _ =
          c ≫ tripleEnd σ _ ≫ (incidencePoint X ι).left :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _))
    exact (e a).trans (h₃.trans (e b).symm)
  · have e (c : M ⟶ arrowTriples σ (incidenceDeRham X ι).hom) :
        ((c ≫ tripleEnd σ _) ≫ (toPullback (incidencePoint X ι)).left) ≫ pullback.snd _ _ =
          (c ≫ tripleArrow σ _) ≫ target _ :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (tripleArrow_comp σ _).symm).trans
          (Category.assoc _ _ _).symm)))
    exact (e a).trans ((congrArg (· ≫ target _) h).trans (e b).symm)

section Values

variable [Finite ι] [Nonempty ι] {T : Over (tuplesDeRham X ι).points}
  (f : T ⟶ mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι))

/-- The values at points in the graphs of the sets of entries of tuples. -/
theorem graphValues_spreadRange
    (h : (f.left ≫ Prestack.Hom.points (spreadRange X W ι)) ≫
      Prestack.Hom.points (ranSpreadProj X W) = T.hom ≫ Prestack.Hom.points (tupleRange X ι)) :
    graphValues (f.left ≫ Prestack.Hom.points (spreadRange X W ι)) h =
      pushTriples (isDiscreteLeftFibration_tupleRange X ι) (incidencePullback X ι) T.hom ≫
        adjunctMap f ≫ pullback.fst _ _ := by
  refine (congrArg (· ≫ pullback.fst _ _) (adjunctMap_pushBase (isDiscreteLeftFibration_tupleRange
    X ι) (incidencePullback X ι) (targetRange X W ι) f)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))

end Values

section Triples

variable {T T' : Over (animatedAlgebras k)} {N : Over T.left} {N' : Over T'.left}
  {s : T'.left ⟶ T.left} (hs : IsDiscreteLeftFibration s) (g : (Over.pullback s).obj N ⟶ N')
  {K : SSet.{u + 1}} (τ : K ⟶ T'.left)

/-- The arrows of algebras of lifted arrows. -/
theorem pushTriples_map (hT : s ≫ T.hom = T'.hom) :
    pushTriples hs g τ ≫ tripleArrow τ _ ≫ (ihom Δ[1]).map T'.hom =
      tripleArrow (τ ≫ s) _ ≫ (ihom Δ[1]).map T.hom := by
  rw [← hT, Functor.map_comp, ← Category.assoc, ← Category.assoc, pushTriples_arrow]

end Triples

/-- The point of the curve of an incidence over the Ran space, as one over tuples. -/
theorem incidencePullback_incidencePoint [Finite ι] [Nonempty ι] :
    (incidencePullback X ι).left ≫ (incidencePoint X ι).left =
      pullback.fst _ _ ≫ (ranIncidencePoint X).left := by
  rw [← incidenceRange_ranIncidencePoint]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ranIncidencePoint X).left)
    (isPullback_incidenceRange X ι).isoPullback_inv_fst)

section Diagonal

variable [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] (φ : ι → κ)

variable (X W) in
/-- **Restriction to other labels restricts the points of `W_Ran`.** -/
theorem isRestriction_spreadDiagonal :
    IsRestriction (Prestack.Hom.points (spreadRange X W κ))
      (Prestack.Hom.points (spreadDiagonal X W φ) ≫ Prestack.Hom.points (spreadRange X W ι)) where
  exists_triples {τ τ'} h h' := by
    let M := mappingFibration (incidenceDeRham X κ) (targetOverTuples X W κ)
    let d := Prestack.Hom.points (tuplesDiagonal X φ)
    let D : (Over.map d).obj M ⟶ mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι) :=
      mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ) (incidenceRestrict X φ)
        (targetRestrict X W φ)
    obtain rfl : τ = M.hom ≫ Prestack.Hom.points (tupleRange X κ) :=
      h.symm.trans (isPullback_spreadRange X W κ).w
    obtain rfl : τ' = (M.hom ≫ d) ≫ Prestack.Hom.points (tupleRange X ι) :=
      h'.symm.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (isPullback_spreadRange X W ι).w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Over.w D)))))
    let a₁ := pushTriples (T := (Prestack.ranSpace X).obj) (T' := (tuplesDeRham X ι).obj)
      (isDiscreteLeftFibration_tupleRange X ι) (incidencePullback X ι) (M.hom ≫ d)
    let a₂ := pushTriples (T := (tuplesDeRham X ι).obj) (T' := (tuplesDeRham X κ).obj)
      (isDiscreteLeftFibration_tuplesDiagonal X φ) (incidenceRestrict X φ) M.hom
    let b := pushTriples (T := (Prestack.ranSpace X).obj) (T' := (tuplesDeRham X κ).obj)
      (isDiscreteLeftFibration_tupleRange X κ) (incidencePullback X κ) M.hom
    let g : (Over.map (Prestack.Hom.points (tupleRange X κ))).obj (incidenceDeRham X κ) ⟶
      ranIncidence X := Over.homMk (incidenceRange X κ) (isPullback_incidenceRange X κ).w
    let c := alongTriples _ g M.hom _ rfl
    have c₁ : c ≫ triplePoint _ _ = triplePoint _ _ := by
      simp only [c, alongTriples, triplesAlong, triplePoint, pullback.lift_fst_assoc,
        pullback.lift_fst, Category.assoc]
    have c₂ : c ≫ tripleArrow _ _ ≫ (ihom Δ[1]).map (Prestack.ranSpace X).proj =
        tripleArrow _ _ ≫ (ihom Δ[1]).map (tuplesDeRham X κ).proj := by
      rw [← Prestack.Hom.points_proj (tupleRange X κ), Functor.map_comp]
      simp only [c, alongTriples, triplesAlong, tripleArrow, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, Category.assoc]
    have c₃ : c ≫ tripleEnd _ _ ≫ (ranIncidencePoint X).left =
        tripleEnd _ _ ≫ (incidencePoint X κ).left := by
      rw [← incidenceRange_ranIncidencePoint]
      simp only [c, alongTriples, triplesAlong, tripleEnd, pullback.lift_snd_assoc, Category.assoc]
      rfl
    have hb : c ≫ b = 𝟙 _ := by
      refine tupleTriples_hom_ext ?_ ?_ ?_
      · rw [Category.assoc, pushTriples_point, c₁, Category.id_comp]
      · rw [Category.id_comp, Category.assoc]
        exact (congrArg (c ≫ ·) (pushTriples_map _ _ _
          (Prestack.Hom.points_proj (tupleRange X κ)))).trans c₂
      · rw [Category.id_comp, Category.assoc]
        exact (congrArg (c ≫ ·) (pushTriples_end _ _ _ incidencePullback_incidencePoint)).trans c₃
    have hv : graphValues _ h = b ≫ adjunctMap (𝟙 M) ≫ pullback.fst _ _ :=
      graphValues_spreadRange (𝟙 M) h
    have hv' : graphValues _ h' = a₁ ≫ a₂ ≫ adjunctMap (𝟙 M) ≫ pullback.fst _ _ := by
      refine (graphValues_spreadRange D h').trans (congrArg (a₁ ≫ ·) ?_)
      have e : (Over.map d).map (𝟙 M) ≫ D = D :=
        (congrArg (· ≫ D) ((Over.map d).map_id M)).trans (Category.id_comp D)
      refine (congrArg (· ≫ pullback.fst _ _) ((congrArg adjunctMap e).symm.trans
        (adjunctMap_pushBase _ _ _ (𝟙 M)))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (a₂ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
    refine ⟨a₁ ≫ a₂ ≫ c, ?_, ?_, ?_, hv'.trans ?_⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (a₂ ≫ ·) c₁).trans (pushTriples_point _ _ _)))).trans (pushTriples_point _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (a₂ ≫ ·) c₂).trans (pushTriples_map _ _ _ ?_)))).trans
          (pushTriples_map _ _ _ ?_))
      · exact Prestack.Hom.points_proj (tuplesDiagonal X φ)
      · exact Prestack.Hom.points_proj (tupleRange X ι)
    · refine (Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (a₂ ≫ ·) c₃).trans (pushTriples_end _ _ _
          (incidenceRestrict_incidencePoint X φ))))).trans
            (pushTriples_end _ _ _ incidencePullback_incidencePoint))
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (a₁ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (a₂ ≫ ·) (congrArg (c ≫ ·) hv))))).symm
      exact (congrArg (a₁ ≫ a₂ ≫ ·) ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) hb.symm).trans (Category.assoc _ _ _))))

/-- **The diagonals** are the maps of the families of tuples. -/
theorem map_relabel_comp_tuplesSpreadIso :
    (spreads X W).map (SubsetFamily.relabel φ) ≫ (tuplesSpreadIso X W ι).hom =
      (tuplesSpreadIso X W κ).hom ≫ spreadDiagonal X W φ := by
  suffices h : (tuplesSpreadIso X W κ).inv ≫ (spreads X W).map (SubsetFamily.relabel φ) =
      spreadDiagonal X W φ ≫ (tuplesSpreadIso X W ι).inv by
    rw [← Iso.inv_comp_eq, reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
  have e (ι : Type u) [Finite ι] [Nonempty ι] : Prestack.Hom.points (tuplesSpreadIso X W ι).inv ≫
      Prestack.Hom.points (spreadOver.toRan X W _) = Prestack.Hom.points (spreadRange X W ι) :=
    congrArg Prestack.Hom.points (tuplesSpreadIso_inv_toRan X W ι)
  refine spreadOver.hom_ext_of_isRestriction W (f := Prestack.Hom.points (spreadRange X W κ))
    ?_ ?_ ?_
  · exact Eq.mp (congrArg (IsRestriction · _) (e κ)) (spreadOver.isRestriction_shrink W
      (SubsetFamily.relabel (X := X) φ).index (SubsetFamily.relabel (X := X) φ).subset_le
        (Prestack.Hom.points (tuplesSpreadIso X W κ).inv))
  · exact Eq.mpr (congrArg (IsRestriction _) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (e ι)))) (isRestriction_spreadDiagonal X W φ)
  · have h : spreadDiagonal X W φ ≫ spreadProj X W ι = spreadProj X W κ ≫ tuplesDiagonal X φ :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
        (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
          (incidenceRestrict X φ) (targetRestrict X W φ))))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOver.shrink_toBase W _
      (SubsetFamily.relabel φ).subset_le)).trans ((Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ _) (tuplesSpreadIso_inv_toBase X W κ)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (tuplesDiagonal_tuplesMarks X φ).symm).trans ?_)))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (tuplesSpreadIso_inv_toBase X W ι).symm).trans (Category.assoc _ _ _).symm)

end Diagonal

namespace SubsetFamily

variable {Q I J : Type u} [Finite I] [Nonempty I] [Finite J] [Nonempty J] [Finite Q] [Nonempty Q]

open FramedFamily

/-- Isomorphisms of families keep the subsets. -/
theorem iso_comp_toSubsets {A B : SubsetFamily X} (e : A ≅ B) :
    e.hom ≫ toSubsets B = toSubsets A := by
  refine comp_toSubsets ?_
  ext R n
  refine Subtype.ext ((e.hom.subset_le R n).antisymm ?_)
  have h := e.inv.subset_le R (e.hom.index.app R n)
  have h' : e.inv.index.app R (e.hom.index.app R n) = n :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.index e.hom_inv_id) R) n
  rw [h'] at h
  exact h

/-- Two tuples as one. -/
def joinLabels (ε : J ⊕ Q ≃ I) : union (.tuples X J) (.tuples X Q) ≅ .tuples X I where
  hom :=
    { index :=
        { app R := ↾fun p => Sum.elim p.1 p.2 ∘ ε.symm
          naturality R R' f := by
            ext p
            refine funext fun i => ?_
            change Sum.elim _ _ (ε.symm i) = (Prestack.algebraPoints X).map f
              (Sum.elim p.1 p.2 (ε.symm i))
            cases ε.symm i <;> rfl }
      subset_le R p := by
        rintro _ ⟨i, rfl⟩
        change Sum.elim p.1 p.2 (ε.symm i) ∈ _
        rcases ε.symm i with j | j
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩ }
  inv := union.lift (relabel (ε ∘ Sum.inl)) (relabel (ε ∘ Sum.inr))
  hom_inv_id := by
    refine Hom.ext ?_
    ext R p
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg (Sum.elim p.1 p.2) (ε.symm_apply_apply (.inl j))
    · exact congrArg (Sum.elim p.1 p.2) (ε.symm_apply_apply (.inr j))
  inv_hom_id := by
    refine Hom.ext ?_
    ext R y
    refine funext fun i => ?_
    change Sum.elim (y ∘ ε ∘ Sum.inl) (y ∘ ε ∘ Sum.inr) (ε.symm i) = y i
    obtain ⟨j | j, rfl⟩ := ε.surjective i
    · exact congrArg (Sum.elim _ _) (ε.symm_apply_apply (.inl j))
    · exact congrArg (Sum.elim _ _) (ε.symm_apply_apply (.inr j))

end SubsetFamily

end SatakeTheory.CoarseFunctor

end
