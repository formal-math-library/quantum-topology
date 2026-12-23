import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.Replacement

/-!
# Stable equivalences of orthogonal spectra are the `π_*`-isomorphisms

A map `f` of orthogonal spectra induces bijections `[-, E]` in the level homotopy category for every
Ω-spectrum `E` exactly when it is bijective on all stable homotopy groups.

## Main results

* `OrthogonalSpectrum.stableEquivalences_iff_bijective_naiveMap`
* `OrthogonalSpectrum.genuineEquivalences_iff_bijective_naiveMap`
-/

open CategoryTheory ComplementaryLemmas.OrthogonalPairing MatrixGroupSpectrum

noncomputable section

namespace CategoryTheory.Localization

variable {C D : Type*} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] {A Q : C ⥤ C}

/-- Let `Q` be a functor with a zigzag `𝟭 ← A → Q`, the first map of which lies in `W`. If `Q`
preserves `W` and sends `f` into `W`, and if `A E → Q E` lies in `W`, then maps to `E` in the
localization at `W` extend uniquely along `f`. -/
theorem bijective_map_comp_of_replacement (α : A ⟶ 𝟭 C) (κ : A ⟶ Q) (hα : ∀ X, W (α.app X))
    (hQ : W ≤ W.inverseImage Q) {X Y E : C} (f : X ⟶ Y) (hf : W (Q.map f)) (hE : W (κ.app E)) :
    Function.Bijective fun g : L.obj Y ⟶ L.obj E => L.map f ≫ g := by
  have hF : W.IsInvertedBy (Q ⋙ L) := fun _ _ g hg => inverts L W _ (hQ g hg)
  have (X : C) : IsIso ((Functor.whiskerRight α L).app X) := inverts L W _ (hα X)
  have : IsIso (Functor.whiskerRight α L) := NatIso.isIso_of_isIso_app _
  let τ : L ⟶ Q ⋙ L := inv (Functor.whiskerRight α L) ≫ Functor.whiskerRight κ L
  let F := lift (Q ⋙ L) hF L
  let ι : 𝟭 D ⟶ F := liftNatTrans L W L (Q ⋙ L) (𝟭 D) F τ
  have : IsIso (ι.app (L.obj E)) := by
    have : IsIso ((Functor.whiskerRight κ L).app E) := inverts L W _ hE
    rw [liftNatTrans_app]
    dsimp only [τ, NatTrans.comp_app]
    infer_instance
  have : IsIso (F.map (L.map f)) :=
    (NatIso.isIso_map_iff (fac (Q ⋙ L) hF L) f).2 (inverts L W _ hf)
  refine ⟨fun g g' h => ?_, fun g => ⟨ι.app _ ≫ inv (F.map (L.map f)) ≫ F.map g ≫
    inv (ι.app (L.obj E)), ?_⟩⟩
  · have h' : F.map g = F.map g' := by
      rw [← cancel_epi (F.map (L.map f)), ← F.map_comp, ← F.map_comp]
      exact congrArg F.map h
    exact (cancel_mono (ι.app (L.obj E))).1
      ((ι.naturality g).trans ((congrArg _ h').trans (ι.naturality g').symm))
  · have h₁ := ι.naturality (L.map f)
    have h₂ := ι.naturality g
    dsimp only [Functor.id_map, Functor.id_obj] at h₁ h₂ ⊢
    rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← h₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end CategoryTheory.Localization

namespace OrthogonalSpectrum

variable {X Y : OrthogonalSpectrum.{0}}

/-- The stable homotopy groups `π_k`, `k ∈ ℤ`, as a functor. -/
def stableGroups : OrthogonalSpectrum.{0} ⥤ ∀ _ : ℤ, AddCommGrpCat where
  obj X := X.naiveHomotopyGroup
  map f k := AddCommGrpCat.ofHom (naiveMap f k)
  map_id X := by
    ext k x
    exact naiveMap_id x
  map_comp f g := by
    ext k x
    exact naiveMap_comp f g x

theorem isIso_stableGroups_map (f : X ⟶ Y) :
    (MorphismProperty.isomorphisms _).inverseImage stableGroups f ↔
      ∀ k, Function.Bijective (naiveMap f k) :=
  (isIso_pi_iff _).trans (forall_congr' fun _ => ConcreteCategory.isIso_iff_bijective _)

theorem bijective_naiveMap_of_isWeakHomotopyEquiv {f : X ⟶ Y}
    (hf : levelWeakHomotopyEquivalences f) : ∀ k, Function.Bijective (naiveMap f k) :=
  (bijective_naiveMap_iff f).2
    ⟨fun d n y => ⟨0, (isLevelBijective_of_isWeakHomotopyEquiv hf d n).2 y⟩,
      fun d n _ _ h => ⟨0, (isLevelBijective_of_isWeakHomotopyEquiv hf d n).1 h⟩⟩

/-- A class of maps with the two-out-of-three property that contains the maps `X ← {(r, x)} → QX`
contains `Qf` exactly when it contains `f`. -/
theorem omegaReplacement_map_iff (S : MorphismProperty OrthogonalSpectrum.{0})
    [S.HasTwoOutOfThreeProperty] (h₁ : ∀ X, S (ofWhisker.app X))
    (h₂ : ∀ X, S (whiskerToOmega.app X)) (f : X ⟶ Y) : S (omegaReplacement.map f) ↔ S f := by
  rw [← S.precomp_iff _ _ (h₂ X), ← NatTrans.naturality, S.postcomp_iff _ _ (h₂ Y),
    ← S.postcomp_iff _ _ (h₁ Y), NatTrans.naturality, S.precomp_iff _ _ (h₁ X)]
  rfl

theorem bijective_naiveMap_omegaReplacement_map (f : X ⟶ Y) :
    (∀ k, Function.Bijective (naiveMap (omegaReplacement.map f) k)) ↔
      ∀ k, Function.Bijective (naiveMap f k) := by
  rw [← isIso_stableGroups_map, ← isIso_stableGroups_map]
  exact omegaReplacement_map_iff _
    (fun X => (isIso_stableGroups_map _).2
      (bijective_naiveMap_of_isWeakHomotopyEquiv (isWeakHomotopyEquiv_ofWhisker X)))
    (fun X => (isIso_stableGroups_map _).2 (bijective_naiveMap_whiskerToOmega X)) f

/-- The functor `Q` sends the maps that are bijective on stable homotopy groups to level
equivalences. -/
theorem levelWeakHomotopyEquivalences_omegaReplacement_map {f : X ⟶ Y}
    (hf : ∀ k, Function.Bijective (naiveMap f k)) :
    levelWeakHomotopyEquivalences (omegaReplacement.map f) :=
  isWeakHomotopyEquiv_of_bijective_naiveMap _ (isWeakHomotopyEquiv_omegaReplacement X · 1)
    (isWeakHomotopyEquiv_omegaReplacement Y · 1) ((bijective_naiveMap_omegaReplacement_map f).2 hf)

/-- For an Ω-spectrum `E`, the map `{(r, x)} → QE` is a level equivalence. -/
theorem levelWeakHomotopyEquivalences_whiskerToOmega {E : OrthogonalSpectrum.{0}}
    (hE : ∀ n, (E.adjointStructureMap n 1).IsWeakHomotopyEquiv) :
    levelWeakHomotopyEquivalences (whiskerToOmega.app E) := by
  refine isWeakHomotopyEquiv_of_bijective_naiveMap _ (fun n => ?_)
    (isWeakHomotopyEquiv_omegaReplacement E · 1) (bijective_naiveMap_whiskerToOmega E)
  have h := DeltaGeneratedQuillen.isPiBijective_comp (isWeakHomotopyEquiv_ofWhisker E n) (hE n)
  exact DeltaGeneratedQuillen.isPiBijective_of_postcomp
    (isWeakHomotopyEquiv_loopsPostcomp (isWeakHomotopyEquiv_ofWhisker E (n + 1)) rfl) h

/-- The stable equivalences of orthogonal spectra are the maps that are bijective on all stable
homotopy groups. -/
theorem stableEquivalences_iff_bijective_naiveMap (f : X ⟶ Y) :
    stableEquivalences f ↔ ∀ k, Function.Bijective (naiveMap f k) := by
  have key {X Y : OrthogonalSpectrum.{0}} {f : X ⟶ Y}
      (hf : ∀ k, Function.Bijective (naiveMap f k)) : stableEquivalences f := fun E hE =>
    Localization.bijective_map_comp_of_replacement _ levelWeakHomotopyEquivalences ofWhisker
      whiskerToOmega isWeakHomotopyEquiv_ofWhisker (fun _ _ _ hg =>
        levelWeakHomotopyEquivalences_omegaReplacement_map
          (bijective_naiveMap_of_isWeakHomotopyEquiv hg)) f
      (levelWeakHomotopyEquivalences_omegaReplacement_map hf)
      (levelWeakHomotopyEquivalences_whiskerToOmega (hE · 1))
  refine ⟨fun hf => (bijective_naiveMap_omegaReplacement_map f).1 ?_, key⟩
  let L := (levelWeakHomotopyEquivalences : MorphismProperty OrthogonalSpectrum.{0}).Q
  let P : ObjectProperty _ := fun Z => ∃ E : OrthogonalSpectrum.{0},
    (∀ n m, (E.adjointStructureMap n m).IsWeakHomotopyEquiv) ∧ L.obj E = Z
  have hP {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) :
      P.isLocal.inverseImage L f ↔ stableEquivalences f :=
    ⟨fun h E hE => h _ ⟨E, hE, rfl⟩, fun h Z ⟨E, hE, e⟩ => e ▸ h E hE⟩
  have h := (omegaReplacement_map_iff (P.isLocal.inverseImage L)
    (fun X => (hP _).2 (key (bijective_naiveMap_of_isWeakHomotopyEquiv
      (isWeakHomotopyEquiv_ofWhisker X))))
    (fun X => (hP _).2 (key (bijective_naiveMap_whiskerToOmega X))) f).2 ((hP f).2 hf)
  have := (P.isLocal_iff_isIso _ ⟨_, isWeakHomotopyEquiv_omegaReplacement X, rfl⟩
    ⟨_, isWeakHomotopyEquiv_omegaReplacement Y, rfl⟩).1 h
  have hG : levelWeakHomotopyEquivalences.IsInvertedBy stableGroups := fun _ _ _ hg =>
    (isIso_stableGroups_map _).2 (bijective_naiveMap_of_isWeakHomotopyEquiv hg)
  exact (isIso_stableGroups_map _).1 ((NatIso.isIso_map_iff
    (Localization.fac stableGroups hG L) _).1 (inferInstanceAs
      (IsIso ((Localization.lift stableGroups hG L).map (L.map (omegaReplacement.map f))))))

/-- The equivalences of orthogonal `G`-spectra, for a finite group `G`, are the maps that are
bijective on all stable homotopy groups of the geometric fixed points under all subgroups. -/
theorem genuineEquivalences_iff_bijective_naiveMap {G : Type*} [Group G] [Finite G]
    {X Y : GSpectrum.{0} G} (f : X ⟶ Y) :
    genuineEquivalences G f ↔ ∀ (H : Subgroup G) (k : ℤ),
      Function.Bijective (naiveMap ((geometricFixedPointsAt H).map f) k) :=
  forall_congr' fun _ => stableEquivalences_iff_bijective_naiveMap _

end OrthogonalSpectrum
