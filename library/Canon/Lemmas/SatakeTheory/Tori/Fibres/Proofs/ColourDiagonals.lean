import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourAction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedPoints

/-!
# Change of labels of one Hecke colour

Quasi-coherent sheaves on the prestack spread over a power of the curve are the representations over
a Hecke colour with one cluster of labels.  Transport along a map of these labels is pullback of
sheaves along the diagonal of the spread prestack.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.isTransportedMap_colourSpread_diagonal`: transport of points.
* `SatakeTheory.carries_spreadDiagonal`: transport of representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsSpectral (operationPoints PartTransport exists_partTransport)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.SpectralFibration (dgOperations)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The condition that the graphs of a family of tuples count along a homotopy is one on its
ends. -/
theorem SeesGraph.of_ends {ι : Type u} {M : SSet.{u + 1}}
    {P : M ⊗ Δ[1] ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    {τ : M ⊗ Δ[1] ⟶ (tuplesDeRham X ι).points}
    (h : τ ≫ (tuplesDeRham X ι).proj = (P ≫ dgPointTuples X W) ≫ heckeTuples.toAlgebras X)
    (h₀ : SeesGraph (ι₀ ≫ P) (ι₀ ≫ τ)) (h₁ : SeesGraph (ι₁ ≫ P) (ι₁ ≫ τ)) : SeesGraph P τ := by
  refine .of_vertices h fun v => ?_
  have hv : v = (v ≫ fst _ _) ≫ ι₀ ∨ v = (v ≫ fst _ _) ≫ ι₁ := by
    obtain hv | hv := prod_stdSimplex_one_vertex (SSet.yonedaEquiv v)
    · exact .inl (SSet.yonedaEquiv.injective hv)
    · exact .inr (SSet.yonedaEquiv.injective hv)
  obtain hv | hv := hv <;> rw [hv, Category.assoc, Category.assoc]
  · exact h₀.comp (v ≫ fst _ _)
  · exact h₁.comp (v ≫ fst _ _)

section Transport

variable {ι κ : Type u} {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
  {x y : SubOperation FactorisationOperad.toFinPtd σ} {f : x ⟶ y}
  (hx : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).cluster i j)
  (hy : ∀ i j, (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).cluster i j)
  (hsx : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).isHecke = true)
  (hsy : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).isHecke = true)
  (ex : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj x)).Label ≃ ι)
  (ey : (FactorisationOperation.colour ((SubOperation.toOperation σ).obj y)).Label ≃ κ) {φ : κ → ι}
  (h : ∀ i, ex (FactorisationOperation.labelMap ((SubOperation.toOperation σ).map f) i) =
    φ (ey i))

include h in
/-- Transport restricts the tuple along the map of labels. -/
theorem target_colourTuple_diagonal
    (t : PartTransport (colourOperations X W) (colourAlgebras X W) f) :
    t.target ≫ colourTuple X W hy ey =
      colourTuple X W hx ex ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  have hm := mono_labelledTuples X (sameCluster_besideModule hy) (besideLabels ey)
  refine (cancel_mono (labelledTuples X (sameCluster_besideModule hy) (besideLabels ey))).1 ?_
  have key := labelledTuples_transport X (sameCluster_besideModule hx) (besideLabels ex)
    (sameCluster_besideModule hy) (besideModule.map ((SubOperation.toOperation σ).map f))
    (colourTuple X W hx ex) (t.path ≫ spectralPoint X W ≫ dgPointTuples X W)
    (by rw [colourTuple_labelledTuples, reassoc_of% t.ι₀_path]) ?_
  · rw [Category.assoc, Category.assoc, colourTuple_labelledTuples,
      tuplesDiagonal_labelledTuples, ← reassoc_of% t.ι₁_path, key]
    refine congrArg (fun l => _ ≫ labelledTuples X _ l) (funext fun i => ?_)
    exact (congrArg ex (ColourOperation.labelEquiv_outputSlotLabel
      (besideOperation.map ((SubOperation.toOperation σ).map f)) i)).trans (h _)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      refine Eq.trans (b := t.path ≫ spectralPoint X W ≫ dgOperations X W) ?_ ?_
      · simp only [Category.assoc]
        rfl
      · rw [spectralPoint_operations, ← Category.assoc, t.path_toOperation, Category.assoc,
          LanglandsTheory.Hecke.partEdge_toOperation, yonedaEquiv_symm_comp]
        exact congrArg (fun a => snd _ _ ≫ SSet.yonedaEquiv.symm a) (nerveMap_app_mk₁ _ _)
    · rw [lift_snd, Category.assoc]
      exact path_toAlgebras hx ex t

include h in
/-- **Transport between Hecke colours** restricts the points of the spread prestack to the diagonal
of the map of labels. -/
theorem isTransportedMap_colourSpread_diagonal :
    IsTransportedMap (colourAlgebras X W) f (Prestack.dgPoints.algebra (spreadPrestack X W κ))
      (colourSpread X W hx hsx ex ≫ Prestack.dgPointsMap (spreadDiagonal X W φ))
      (colourSpread X W hy hsy ey) := by
  obtain ⟨t⟩ := exists_partTransport (LanglandsSpectral.leftFibrations_dgPointsOver X W) f
  let τ := colourTuple X W hx ex ≫ Prestack.Hom.points (tuplesDiagonal X φ)
  have hstart := (seesGraph_colourTuple X W hx hsx ex (𝟙 _)).diagonal φ
  have e₀ : ι₀ ≫ t.path ≫ spectralPoint X W = (𝟙 _ ≫ pullback.snd _ _) ≫ spectralPoint X W := by
    rw [reassoc_of% t.ι₀_path, Category.id_comp]
  have e₀' : ι₀ ≫ fst _ _ ≫ τ = (𝟙 _ ≫ colourTuple X W hx ex) ≫
      Prestack.Hom.points (tuplesDiagonal X φ) :=
    (ι₀_fst_assoc _ _).trans (by rw [Category.id_comp])
  have hend := seesGraph_colourTuple X W hy hsy ey t.target
  have e₁ : ι₁ ≫ t.path ≫ spectralPoint X W =
      (t.target ≫ pullback.snd _ _) ≫ spectralPoint X W := by
    rw [reassoc_of% t.ι₁_path, Category.assoc]
  have e₁' : ι₁ ≫ fst _ _ ≫ τ = t.target ≫ colourTuple X W hy ey :=
    (ι₁_fst_assoc _ _).trans (target_colourTuple_diagonal hx hy ex ey h t).symm
  have h₀ : SeesGraph (ι₀ ≫ t.path ≫ spectralPoint X W) (ι₀ ≫ fst _ _ ≫ τ) := by
    rw [e₀, e₀']
    exact hstart
  have h₁ : SeesGraph (ι₁ ≫ t.path ≫ spectralPoint X W) (ι₁ ≫ fst _ _ ≫ τ) := by
    rw [e₁, e₁']
    exact hend
  have hsee : SeesGraph (t.path ≫ spectralPoint X W) (fst _ _ ≫ τ) := by
    refine .of_ends ?_ h₀ h₁
    have hd : τ ≫ (tuplesDeRham X κ).proj = colourTuple X W hx ex ≫ (tuplesDeRham X ι).proj :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj _))
    exact (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) hd).trans
      ((path_toAlgebras hx ex t).symm.trans (by simp only [Category.assoc])))
  refine ⟨t, spreadPoint (t.path ≫ spectralPoint X W) (fst _ _ ≫ τ) hsee, ?_, ?_, ?_⟩
  · rw [spreadPoint_algebra, Category.assoc]
    exact (congrArg (t.path ≫ ·) (spectralPoint_algebras X W)).trans t.path_base
  · refine (spreadPoint_comp _ _ hsee ι₀ h₀).symm.trans ((spreadPoint_congr _ hstart e₀ e₀').trans
      ((spreadPoint_diagonal _ φ).trans (congrArg (· ≫ _)
        ((comp_colourSpread X W hx hsx ex (𝟙 _)).trans (Category.id_comp _)))))
  · exact (spreadPoint_comp _ _ hsee ι₁ h₁).symm.trans ((spreadPoint_congr _ _ e₁ e₁').trans
      (comp_colourSpread X W hy hsy ey t.target))

end Transport

/-- **Transport along a map of labels of one Hecke colour** is pullback of sheaves along the
diagonal of the spread prestack. -/
theorem carries_spreadDiagonal [CharZero k] {m n : ℕ} {f : oneColour.{u} m true ⟶ oneColour n true}
    (hf : positionMap FactorisationOperad.toFinPtd f (0 : Fin 1) = some (0 : Fin 1))
    {φ : Labels.{u} m → Labels.{u} n}
    (hφ : ∀ j, oneLabels n true (f.label (0 : Fin 1) (0 : Fin 1) hf j) = φ (oneLabels m true j))
    {K : SSet.{u + 1}} {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (V ≫ Prestack.underlyingPullback (spreadDiagonal X W φ)) N) :
    Carries (representationFamily.proj X W) f (V ≫ fromSpreadSheaves X W m)
      (N ≫ fromSpreadSheaves X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  obtain ⟨R, hR, hRv⟩ := exists_vertexSections_of_one (π := FactorisationOperad.toFinPtd)
    (X := oneColour.{u} m true) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} m)))
    (colourPoints.toDgPoints X W m) (colourPoints.toDgPoints_algebra X W m)
    (j' := colourPoints.toDgPoints X W m) (colourPoints.toDgPoints_algebra X W m)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colourPoints.toDgPoints X W m)
      (toParts_toIdentity _ _)).trans (Category.id_comp _)))
  obtain ⟨x, pr, t, ht⟩ := exists_isUniversalTransformation
    (isCoCartesianFibration_moduleFamilyProj k) h
  refine carries_fromSpreadSheaves (a' := V ≫ R) (r := 1) (i₀ := fun _ => (0 : Fin 1)) ?_
    (Subsingleton.strictMono _) (fun i => ?_) (fun _ => {
      space := _
      base := Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} m))
      map := colourPoints.toDgPoints X W m
      map_base := colourPoints.toDgPoints_algebra X W m
      sections := V
      valueAt_eq := (Category.assoc _ _ _).trans (congrArg (V ≫ ·) hRv) })
    (g := fun _ => Prestack.dgPointsMap (spreadDiagonal X W φ))
    (fun _ => Prestack.dgPointsMap_algebra _) (fun _ => ?_) (x := x) (pr := pr) (t := t) ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (V ≫ ·) ((congrArg (· ≫ (fibre _ _).ι) hR).symm.trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _))
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hf⟩
  · have := isTransportedMap_colourSpread_diagonal (X := X) (W := W) (f := toInput hf)
      (cluster_oneOperation n true) (cluster_oneOperation m true) rfl rfl (oneLabels n true)
      (oneLabels m true) hφ
    exact (congrArg (IsTransportedMap (colourAlgebras X W) (toInput hf) _ _)
      (colourSpread_oneOperation X W m)).mp this
  · have e : (V ≫ (underlying _).ι) ≫ LanglandsSpectral.sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap (spreadDiagonal X W φ)) (Prestack.dgPointsMap_algebra _) =
        (V ≫ Prestack.underlyingPullback (spreadDiagonal X W φ)) ≫ (underlying _).ι := by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).trans (congrArg (V ≫ ·) ((congrArg (_ ≫ ·)
        (LanglandsTheory.sectionsPullback_dgPointsMap _)).trans (Subcomplex.lift_ι _ _).symm))
    exact (congrArg (fun F => IsUniversalTransformation F _ _ _ x pr t)
      (funext fun _ : Fin 1 => e)).mpr ht

end SatakeTheory

end
