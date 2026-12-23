import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.InfinityCat.MappingBaseChangePullback
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportTriples
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationTriples
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.Squares

/-!
# Triples at colours and triples of the factorisation operad

A triple of a tuple, an arrow and a point that counts over a colour gives a triple of the
factorisation operad.  Over the algebras this is a homotopy equivalence: its inverse forgets the
change of operation of the arrow.

## Main results

* `SatakeTheory.exists_colourTriples`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

section precomp

variable {A B S T W W₀ : SSet.{u}}

/-- A map that is invertible up to homotopies over `A` gives a weak equivalence on maps into the
pullback of a family over `A`. -/
theorem isWeakEquivalence_precomp_of_isPullback {t : W ⟶ W₀} {p' : W ⟶ B} {a : B ⟶ A} {p : W₀ ⟶ A}
    (sq : IsPullback t p' p a) {π : T ⟶ B} {πS : S ⟶ B} (i : S ⟶ T) (hi : i ≫ π = πS) (j : T ⟶ S)
    (hj : j ≫ πS ≫ a = π ≫ a)
    (H : T ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = j ≫ i) (h₁ : ι₁ ≫ H = 𝟙 T) (hH : H ≫ π ≫ a = fst _ _ ≫ π ≫ a)
    (G : S ⊗ Δ[1] ⟶ S) (g₀ : ι₀ ≫ G = i ≫ j) (g₁ : ι₁ ≫ G = 𝟙 S)
    (hG : G ≫ πS ≫ a = fst _ _ ≫ πS ≫ a) :
    HigherCat.IsWeakEquivalence (mapOver.precomp i hi p') := by
  have hia : i ≫ π ≫ a = πS ≫ a := by rw [← hi, Category.assoc]
  have key : HigherCat.IsWeakEquivalence (mapOver.precomp i hia p) := by
    obtain ⟨K⟩ := exists_homotopy_precomp p (by rw [Category.assoc, hia, hj]) (Category.id_comp _)
      H h₀ h₁ hH
    obtain ⟨L⟩ := exists_homotopy_precomp p (by rw [Category.assoc, hj, hia]) (Category.id_comp _)
      G g₀ g₁ hG
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (mapOver.precomp j hj p) ?_ ?_
    · rw [precomp_comp, ← precomp_id p (𝟙 T) (Category.id_comp _) rfl]
      exact HigherCat.HomotopyClass.mk_eq_of_homotopy K
    · rw [precomp_comp, ← precomp_id p (𝟙 S) (Category.id_comp _) rfl]
      exact HigherCat.HomotopyClass.mk_eq_of_homotopy L
  refine (HigherCat.isWeakEquivalence_of_isIso (mapOverIsoOfIsPullback sq πS).hom).of_comp_right ?_
  rw [mapOverIsoOfIsPullback_precomp sq i hi]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp key

end precomp

section along

variable {S S' K M Q Z : SSet.{u}}

/-- The homotopy of a family of arrows followed by a map. -/
theorem toHomotopy_comp_ihom_map (g : M ⟶ (ihom Δ[1]).obj Z) (z : Z ⟶ Q) :
    toHomotopy (g ≫ (ihom Δ[1]).map z) = toHomotopy g ≫ z := by
  rw [toHomotopy, toHomotopy, MonoidalClosed.uncurry_natural_right, Category.assoc]

variable (s : S' ⟶ S) {N : Over S} {N₁ : Over S'} (g : (Over.map s).obj N₁ ⟶ N) (σ : K ⟶ S')

/-- The point of a triple along a map of bases. -/
theorem alongTriples_point :
    mappingFibration.alongTriples s g σ (σ ≫ s) rfl ≫ triplePoint (σ ≫ s) N.hom =
      triplePoint σ N₁.hom :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))

/-- The arrow of a triple along a map of bases. -/
theorem alongTriples_arrow :
    mappingFibration.alongTriples s g σ (σ ≫ s) rfl ≫ tripleArrow (σ ≫ s) N.hom =
      tripleArrow σ N₁.hom ≫ (ihom (Δ[1] : SSet.{u})).map s :=
  (pullback.lift_fst_assoc _ _ _ _).trans (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans (Category.assoc _ _ _).symm)

/-- The end of a triple along a map of bases. -/
theorem alongTriples_end :
    mappingFibration.alongTriples s g σ (σ ≫ s) rfl ≫ tripleEnd (σ ≫ s) N.hom =
      tripleEnd σ N₁.hom ≫ g.left :=
  pullback.lift_snd _ _ _

end along

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K : SSet.{u + 1}}
  (σ : K ⟶ (colourTuples X).left)

/-- The operations of the chains at colours, in the factorisation operad. -/
theorem colourBaseToFactorisation_fst : colourBaseToFactorisation (k := k) ≫ fst _ _ =
    fst _ _ ≫ nerveMap (KeptOperation.toKept _) :=
  lift_fst _ _

/-- The algebras of the chains at colours stay. -/
theorem colourBaseToFactorisation_snd : colourBaseToFactorisation (k := k) ≫ snd _ _ = snd _ _ :=
  lift_snd _ _

variable {X} in
/-- An operation at colours with an algebra, in the factorisation operad. -/
theorem lift_colourBaseToFactorisation {M : SSet.{u + 1}} (a : M ⟶ (colourTuples X).left)
    (b : M ⟶ animatedAlgebras k) :
    lift (a ≫ (colourTuples X).hom ≫ fst _ _) b ≫ colourBaseToFactorisation =
      lift (a ≫ colourTuples.toOperationTuples X ≫ (operationTuples X).hom ≫ fst _ _) b := by
  rw [reassoc_of% (isPullback_colourTuples_toOperationTuples X).w]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, colourBaseToFactorisation_fst, lift_fst_assoc]
  · refine (Category.assoc _ _ _).trans ?_
    rw [colourBaseToFactorisation_snd, lift_snd, lift_snd]

/-- Triples at colours as triples of the factorisation operad. -/
abbrev colourTriplesMap : arrowTriples σ (colourSupport X).hom ⟶
    LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) :=
  mappingFibration.alongTriples (colourTuples.toOperationTuples X)
    (colourSupportToOperationIncidence X) σ (σ ≫ colourTuples.toOperationTuples X) rfl

/-- **Triples at colours without the change of operation**: the arrow of a triple of the
factorisation operad keeps its algebras and point and becomes constant on operations, so it is one
at colours. -/
theorem exists_colourTriples :
    ∃ j : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⟶
        arrowTriples σ (colourSupport X).hom,
      j ≫ triplePoint σ _ = triplePoint _ _ ∧
      toHomotopy (j ≫ tripleArrow σ _) ≫ (colourTuples X).hom =
        lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
          (LanglandsSpectral.tripleAlgebras _) ∧
      j ≫ tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left ≫
          LanglandsSpectral.incidencePoints X =
        tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X := by
  let s := colourTuples.toOperationTuples X
  have sq := isPullback_colourTuples_toOperationTuples X
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := LanglandsSpectral.exists_transfer (σ ≫ s) (σ ≫ s) (𝟙 K)
    (Category.id_comp _) (fun v => ⟨eqToHom (by rw [Category.id_comp]), .of_eqToHom _⟩)
  rw [Category.comp_id] at hR₁
  let h : LanglandsSpectral.Triples (σ ≫ s) ⊗ Δ[1] ⟶ (colourTuples X).left :=
    sq.lift (toHomotopy (R ≫ tripleArrow _ _))
      (lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras _)) (by
      rw [hR₂]
      simpa only [Category.assoc, Category.id_comp] using
        (lift_colourBaseToFactorisation (fst _ _ ≫ triplePoint _ _ ≫ σ)
          (LanglandsSpectral.tripleAlgebras (σ ≫ s))).symm)
  have h₁ : h ≫ s = toHomotopy (R ≫ tripleArrow _ _) := sq.lift_fst _ _ _
  have h₂ : h ≫ (colourTuples X).hom =
      lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras _) := sq.lift_snd _ _ _
  have h₀ : triplePoint _ _ ≫ σ = toArrows h ≫ source _ := by
    rw [comp_source, toHomotopy_toArrows]
    apply sq.hom_ext
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) h₁)).symm
      rw [← comp_source, Category.assoc R, ← triplePoint_comp, ← Category.assoc R, hR₁]
      exact Category.assoc _ _ _
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) h₂)).symm
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, ι₀_fst_assoc]
      · simp only [Category.assoc, lift_snd]
        rw [reassoc_of% (LanglandsSpectral.tripleArrow_start (σ ≫ s))]
        exact (congrArg (fun f => triplePoint _ _ ≫ σ ≫ f)
          (colourTuples.toOperationTuples_toAlgebras X)).symm
  let A := isPullback_colourSupportToOperationIncidence X
  let w := A.lift (R ≫ tripleEnd _ _) (toArrows h ≫ target _) (by
    rw [Category.assoc R, ← tripleArrow_comp, ← Category.assoc R, comp_target, comp_target,
      toHomotopy_toArrows, Category.assoc]
    exact congrArg (ι₁ ≫ ·) h₁.symm)
  refine ⟨triplesLift σ _ (triplePoint _ _) (toArrows h) w h₀ (A.lift_snd _ _ _).symm,
    triplesLift_point _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [triplesLift_arrow, toHomotopy_toArrows, h₂]
  · rw [triplesLift_end_assoc, ← hR₃]
    exact (A.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

variable {X σ} in
/-- Such triples keep the algebra of their end. -/
theorem colourTriples_algebras
    {j : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⟶
      arrowTriples σ (colourSupport X).hom}
    (h₂ : toHomotopy (j ≫ tripleArrow σ _) ≫ (colourTuples X).hom =
      lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras _)) :
    j ≫ arrowTriples.hom σ _ ≫ (colourTuples X).hom ≫ snd _ _ =
      arrowTriples.hom _ _ ≫ operationTuples.toAlgebras X := by
  have e : j ≫ arrowTriples.hom σ (colourSupport X).hom =
      ι₁ ≫ toHomotopy (j ≫ tripleArrow σ _) := by
    rw [← comp_target, Category.assoc j, tripleArrow_comp]
  rw [← Category.assoc j, e, Category.assoc, ← Category.assoc (toHomotopy _), h₂, lift_snd,
    ← Category.assoc ι₁, ← LanglandsSpectral.tripleEnd_hom]

variable {X σ} in
/-- Back to triples of the factorisation operad this forgets the change of operation, which is
homotopic to the identity over the algebras. -/
theorem exists_homotopy_colourTriples_along
    {j : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⟶
      arrowTriples σ (colourSupport X).hom}
    (h₁ : j ≫ triplePoint σ _ = triplePoint _ _)
    (h₂ : toHomotopy (j ≫ tripleArrow σ _) ≫ (colourTuples X).hom =
      lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras _))
    (h₃ : j ≫ tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left ≫
      LanglandsSpectral.incidencePoints X = tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X) :
    ∃ H : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⊗ Δ[1] ⟶
        LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X),
      ι₀ ≫ H = j ≫ colourTriplesMap X σ ∧ ι₁ ≫ H = 𝟙 _ ∧
      H ≫ arrowTriples.hom _ _ ≫ operationTuples.toAlgebras X =
        fst _ _ ≫ arrowTriples.hom _ _ ≫ operationTuples.toAlgebras X := by
  let s := colourTuples.toOperationTuples X
  have hp := alongTriples_point s (colourSupportToOperationIncidence X) σ
  have ha := alongTriples_arrow s (colourSupportToOperationIncidence X) σ
  have he := alongTriples_end s (colourSupportToOperationIncidence X) σ
  have hR₁ : (j ≫ colourTriplesMap X σ) ≫ triplePoint (σ ≫ s) _ = triplePoint (σ ≫ s) _ := by
    rw [Category.assoc, hp, h₁]
  have hR₂ : toHomotopy ((j ≫ colourTriplesMap X σ) ≫ tripleArrow (σ ≫ s) _) ≫
      (operationTuples X).hom =
        lift (fst _ _ ≫ (triplePoint (σ ≫ s) _ ≫ σ ≫ s) ≫ (operationTuples X).hom ≫ fst _ _)
          (LanglandsSpectral.tripleAlgebras (σ ≫ s)) := by
    rw [Category.assoc, ha, ← Category.assoc, toHomotopy_comp_ihom_map, Category.assoc]
    refine (congrArg (_ ≫ ·) (isPullback_colourTuples_toOperationTuples X).w).trans ?_
    rw [← Category.assoc, h₂]
    simpa only [Category.assoc] using lift_colourBaseToFactorisation
      (fst _ _ ≫ triplePoint _ _ ≫ σ) (LanglandsSpectral.tripleAlgebras (σ ≫ s))
  have hR₃ : (j ≫ colourTriplesMap X σ) ≫ tripleEnd (σ ≫ s) _ ≫
      LanglandsSpectral.incidencePoints X =
        tripleEnd (σ ≫ s) _ ≫ LanglandsSpectral.incidencePoints X := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (j ≫ ·) ?_) h₃)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ LanglandsSpectral.incidencePoints X) he).trans (Category.assoc _ _ _))
  obtain ⟨H, hH₀, hH₁, hH⟩ := LanglandsSpectral.exists_transfer_homotopy (σ ≫ s)
    (j ≫ colourTriplesMap X σ) hR₁ hR₂ hR₃
  exact ⟨H, hH₀, hH₁, by simpa only [Category.assoc] using hH⟩

/-- The operations of the chains at colours, among Hecke actions. -/
theorem colourBaseToHecke_fst : colourBaseToHecke (k := k) ≫ fst _ _ =
    fst _ _ ≫ nerveMap (KeptOperation.toWhole _) :=
  lift_fst _ _

/-- The algebras of the chains at colours stay. -/
theorem colourBaseToHecke_snd : colourBaseToHecke (k := k) ≫ snd _ _ = snd _ _ :=
  lift_snd _ _

variable {X} in
/-- An operation at colours with an algebra, among Hecke actions. -/
theorem lift_colourBaseToHecke {M : SSet.{u + 1}} (a : M ⟶ (colourTuples X).left)
    (b : M ⟶ animatedAlgebras k) :
    lift (a ≫ (colourTuples X).hom ≫ fst _ _) b ≫ colourBaseToHecke =
      lift (a ≫ colourTuples.toHecke X ≫ (heckeTuples X).hom ≫ fst _ _) b := by
  rw [reassoc_of% (isPullback_colourTuples_toHecke X).w]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, colourBaseToHecke_fst, lift_fst_assoc]
  · refine (Category.assoc _ _ _).trans ?_
    rw [colourBaseToHecke_snd, lift_snd, lift_snd]

/-- The points of the curve of the points that count at colours. -/
theorem colourSupportToHecke_supportPoints :
    colourSupportToHecke X ≫ LanglandsTheory.SpectralFibration.supportPoints X =
      (colourSupportToOperationIncidence X).left ≫ LanglandsSpectral.incidencePoints X := by
  have e₁ : colourSupportToHecke X ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap _ :=
    pullback.lift_snd _ _ _
  have e₂ : (colourSupportToOperationIncidence X).left ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap _ := pullback.lift_snd _ _ _
  let p := nerveMap (heckeSupportProperty X).ι ≫
    nerveMap (LanglandsTheory.SpectralFibration.pairPointFunctor X)
  let q := nerveMap (operationIncidenceProperty X).ι ≫
    nerveMap (LanglandsSpectral.pairPointFunctor X)
  refine (congrArg (colourSupportToHecke X ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) e₁).trans (Eq.trans ?_
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) e₂)).symm.trans
        (congrArg ((colourSupportToOperationIncidence X).left ≫ ·) (Category.assoc _ _ _).symm)))))
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- The points that count at colours, over the tuples of Hecke actions. -/
abbrev colourSupportHom :
    (Over.map (colourTuples.toHecke X)).obj (colourSupport X) ⟶ heckeSupport X :=
  Over.homMk (U := (Over.map (colourTuples.toHecke X)).obj (colourSupport X))
    (colourSupportToHecke X) (isPullback_colourSupportToHecke X).w

/-- Triples at colours as triples of Hecke actions. -/
abbrev colourTriplesToHecke : arrowTriples σ (colourSupport X).hom ⟶
    LanglandsTheory.SpectralFibration.Triples (σ ≫ colourTuples.toHecke X) :=
  mappingFibration.alongTriples (colourTuples.toHecke X)
    (colourSupportHom X) σ (σ ≫ colourTuples.toHecke X) rfl

/-- The lifts of the arrows out of a tuple at colours are these arrows. -/
theorem triplesLift_colourTriplesToHecke :
    mappingFibration.triplesLift (colourTuples.isDiscreteLeftFibration_toHecke X)
        (heckeSupportToColourSupport X) σ (σ ≫ colourTuples.toHecke X) rfl ≫
      colourTriplesToHecke X σ = 𝟙 _ := by
  let t := colourTuples.toHecke X
  have ht := colourTuples.isDiscreteLeftFibration_toHecke X
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, alongTriples_point, Category.id_comp]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  · rw [Category.assoc, alongTriples_arrow, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom Δ[1]).map t)
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht.arrowsLift_map).trans ?_)
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, alongTriples_end, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colourSupportToHecke X)
      (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (heckeSupportToColourSupport_toHecke X)).trans ?_)
    exact pullback.lift_fst _ _ _

/-- The arrows out of a tuple at colours stay at colours, so the triples agree. -/
instance isIso_colourTriplesToHecke : IsIso (colourTriplesToHecke X σ) :=
  have := mappingFibration.isIso_triplesLift (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) σ (σ ≫ colourTuples.toHecke X) rfl
  IsIso.of_isIso_fac_left (triplesLift_colourTriplesToHecke X σ)

variable {X σ} in
/-- Going to triples of the factorisation operad and back forgets the change of operation of a
triple at colours, which is homotopic to the identity over the algebras. -/
theorem exists_homotopy_along_colourTriples
    {j : LanglandsSpectral.Triples (σ ≫ colourTuples.toOperationTuples X) ⟶
      arrowTriples σ (colourSupport X).hom}
    (h₁ : j ≫ triplePoint σ _ = triplePoint _ _)
    (h₂ : toHomotopy (j ≫ tripleArrow σ _) ≫ (colourTuples X).hom =
      lift (fst _ _ ≫ triplePoint _ _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras _))
    (h₃ : j ≫ tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left ≫
      LanglandsSpectral.incidencePoints X = tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X) :
    ∃ G : arrowTriples σ (colourSupport X).hom ⊗ Δ[1] ⟶ arrowTriples σ (colourSupport X).hom,
      ι₀ ≫ G = colourTriplesMap X σ ≫ j ∧ ι₁ ≫ G = 𝟙 _ ∧
      G ≫ arrowTriples.hom σ _ ≫ (colourTuples X).hom ≫ snd _ _ =
        fst _ _ ≫ arrowTriples.hom σ _ ≫ (colourTuples X).hom ≫ snd _ _ := by
  let s := colourTuples.toOperationTuples X
  let t := colourTuples.toHecke X
  let a := colourTriplesToHecke X σ
  let θ := inv a
  let c := colourTriplesMap X σ
  have hp : c ≫ triplePoint (σ ≫ s) _ = triplePoint σ _ :=
    alongTriples_point s (colourSupportToOperationIncidence X) σ
  have ha : c ≫ tripleArrow (σ ≫ s) _ = tripleArrow σ _ ≫ (ihom Δ[1]).map s :=
    alongTriples_arrow s (colourSupportToOperationIncidence X) σ
  have he : c ≫ tripleEnd (σ ≫ s) _ = tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left :=
    alongTriples_end s (colourSupportToOperationIncidence X) σ
  have hp' : a ≫ triplePoint (σ ≫ t) _ = triplePoint σ _ :=
    alongTriples_point t (colourSupportHom X) σ
  have ha' : a ≫ tripleArrow (σ ≫ t) _ = tripleArrow σ _ ≫ (ihom Δ[1]).map t :=
    alongTriples_arrow t (colourSupportHom X) σ
  have he' : a ≫ tripleEnd (σ ≫ t) _ = tripleEnd σ _ ≫ colourSupportToHecke X :=
    alongTriples_end t (colourSupportHom X) σ
  let R := θ ≫ (c ≫ j) ≫ a
  have hθ : θ ≫ a = 𝟙 _ := IsIso.inv_hom_id a
  have hθp : (θ ≫ c) ≫ triplePoint (σ ≫ s) _ = triplePoint (σ ≫ t) _ := by
    rw [Category.assoc, hp, ← hp', ← Category.assoc, hθ, Category.id_comp]
  have hRa : ∀ {Z : SSet.{u + 1}} (f : _ ⟶ Z), R ≫ f = (θ ≫ c) ≫ j ≫ a ≫ f := fun f => by
    simp only [R, Category.assoc]
  have hR₁ : R ≫ triplePoint (σ ≫ t) _ = triplePoint (σ ≫ t) _ := by
    rw [hRa, hp', h₁, hθp]
  have hR₂ : toHomotopy (R ≫ tripleArrow (σ ≫ t) _) ≫ (heckeTuples X).hom =
        lift (fst _ _ ≫ (triplePoint (σ ≫ t) _ ≫ σ ≫ t) ≫ (heckeTuples X).hom ≫ fst _ _)
          (LanglandsTheory.SpectralFibration.tripleAlgebras (σ ≫ t)) := by
    rw [hRa, ha', ← Category.assoc j, toHomotopy_comp, toHomotopy_comp_ihom_map, Category.assoc,
      Category.assoc]
    refine (congrArg (fun f => ((θ ≫ c) ▷ Δ[1]) ≫ toHomotopy (j ≫ tripleArrow σ _) ≫ f)
      (isPullback_colourTuples_toHecke X).w).trans ?_
    rw [← Category.assoc (toHomotopy _), h₂]
    have e : lift (fst _ _ ≫ triplePoint (σ ≫ s) _ ≫ σ ≫ (colourTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras (σ ≫ s)) ≫ colourBaseToHecke =
          lift (fst _ _ ≫ triplePoint (σ ≫ s) _ ≫ σ ≫ t ≫ (heckeTuples X).hom ≫ fst _ _)
            (LanglandsSpectral.tripleAlgebras (σ ≫ s)) := by
      simpa only [Category.assoc] using lift_colourBaseToHecke
        (fst _ _ ≫ triplePoint (σ ≫ s) _ ≫ σ) (LanglandsSpectral.tripleAlgebras (σ ≫ s))
    refine (congrArg (((θ ≫ c) ▷ Δ[1]) ≫ ·) e).trans ((comp_lift _ _ _).trans ?_)
    refine congrArg₂ lift ?_ ?_
    · refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      rw [← hθp]
      simp only [Category.assoc]
    · have e₁ : (θ ≫ c) ≫ tripleArrow (σ ≫ s) _ = (θ ≫ tripleArrow σ _) ≫ (ihom Δ[1]).map s := by
        rw [Category.assoc, ha, Category.assoc θ]
      have e₂ : tripleArrow (σ ≫ t) _ = (θ ≫ tripleArrow σ _) ≫ (ihom Δ[1]).map t := by
        rw [Category.assoc θ, ← ha', ← Category.assoc, hθ, Category.id_comp]
      rw [← Category.assoc, ← toHomotopy_comp, e₁, toHomotopy_comp_ihom_map,
        LanglandsTheory.SpectralFibration.tripleAlgebras, e₂, toHomotopy_comp_ihom_map,
        Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((colourTuples.toOperationTuples_toAlgebras X).trans
        (colourTuples.toHecke_toAlgebras X).symm)
  have hR₃ : R ≫ tripleEnd (σ ≫ t) _ ≫ LanglandsTheory.SpectralFibration.supportPoints X =
        tripleEnd (σ ≫ t) _ ≫ LanglandsTheory.SpectralFibration.supportPoints X := by
    have e₁ : a ≫ tripleEnd (σ ≫ t) _ ≫ LanglandsTheory.SpectralFibration.supportPoints X =
        tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left ≫
          LanglandsSpectral.incidencePoints X := by
      rw [← Category.assoc, he', Category.assoc, colourSupportToHecke_supportPoints]
    have e₂ : c ≫ tripleEnd (σ ≫ s) _ ≫ LanglandsSpectral.incidencePoints X =
        tripleEnd σ _ ≫ (colourSupportToOperationIncidence X).left ≫
          LanglandsSpectral.incidencePoints X := by
      rw [← Category.assoc, he, Category.assoc]
    rw [hRa, e₁, h₃, Category.assoc θ, e₂, ← e₁, ← Category.assoc θ, hθ, Category.id_comp]
  obtain ⟨Φ, h₀, h₁, hΦ, -, -⟩ := LanglandsTheory.SpectralFibration.exists_transfer_homotopy (σ ≫ t)
    R hR₁ hR₂ hR₃
  have hθ' : a ≫ θ = 𝟙 _ := IsIso.hom_inv_id a
  refine ⟨(a ▷ Δ[1]) ≫ Φ ≫ θ, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% h₀]
    simp only [R, Category.assoc, hθ', Category.comp_id]
    rw [reassoc_of% hθ']
  · rw [ι₁_comp_assoc, reassoc_of% h₁, hθ']
  · have e : a ≫ tripleEnd (σ ≫ t) _ ≫ (heckeSupport X).hom ≫ (heckeTuples X).hom ≫ snd _ _ =
        arrowTriples.hom σ _ ≫ (colourTuples X).hom ≫ snd _ _ := by
      rw [← Category.assoc, he', Category.assoc, ← colourTuples.toHecke_toAlgebras]
      exact (congrArg (tripleEnd σ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ heckeTuples.toAlgebras X) (isPullback_colourSupportToHecke X).w).trans
          (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm
    have e' : θ ≫ arrowTriples.hom σ _ ≫ (colourTuples X).hom ≫ snd _ _ =
        tripleEnd (σ ≫ t) _ ≫ (heckeSupport X).hom ≫ (heckeTuples X).hom ≫ snd _ _ := by
      rw [← e, ← Category.assoc, hθ, Category.id_comp]
    rw [Category.assoc, Category.assoc, e', hΦ, whiskerRight_fst_assoc, e]

end SatakeTheory

end
