import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.AlgebraicTopology.Spectrum.ExternalSmash

/-!
# Symmetry of the external smash product

For prespectra `X` over `U` and `Y` over `U'`, the exchange `x ∧ y ↦ y ∧ x` identifies the
prespectrum `V × W ↦ X V ∧ Y W` with `W × V ↦ Y W ∧ X V`, along the exchange `U × U' → U' × U` of
the factors. Hence maps from `Y ∧ X` to a prespectrum `Z` over `U' × U` correspond to maps from
`X ∧ Y` to the pull-back of `Z`.

## Main definitions

* `CoordinateFree.Prespectrum.exchangeSpace`: the exchange `X V ∧ Y W ≃ₜ Y W ∧ X V`.
* `CoordinateFree.Prespectrum.exchangeHomEquiv`: the bijection of maps.

## Main results

* `CoordinateFree.Prespectrum.exists_exchangeHomEquiv`: the bijection for spectra, with its values.
-/

universe u

open CategoryTheory OnePoint Topology WithLp

noncomputable section

namespace CoordinateFree

variable {U U' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

open IndexingSet

namespace Prespectrum

variable {A : IndexingSet U}

/-- The identification of the spaces at equal levels. -/
def move (X : Prespectrum.{u, u} A) {V V' : A} (h : V = V') : X.space V ≃ₜ X.space V' := by
  subst h
  exact Homeomorph.refl _

theorem move_base (X : Prespectrum.{u, u} A) {V V' : A} (h : V = V') :
    X.move h (X.base V) = X.base V' := by
  subst h
  rfl

theorem move_move (X : Prespectrum.{u, u} A) {V V' V'' : A} (h : V = V') (h' : V' = V'')
    (x : X.space V) : X.move h' (X.move h x) = X.move (h.trans h') x := by
  subst h h'
  rfl

theorem move_structureMap (X : Prespectrum.{u, u} A) {V V' W W' : A} (hV : V = V') (hW : W = W')
    (h : V.1 ≤ W.1) (h' : V'.1 ≤ W'.1) (x : X.space V) (a : ↥(W.1 ⊓ V.1ᗮ))
    (a' : ↥(W'.1 ⊓ V'.1ᗮ)) (ha : a.1 = a'.1) :
    X.move hW (X.structureMap V W h (x, OnePoint.some a)) =
      X.structureMap V' W' h' (X.move hV x, OnePoint.some a') := by
  subst hV hW
  exact congrArg (fun c => X.structureMap V W h (x, OnePoint.some c)) (Subtype.ext ha)

theorem map_move {X Y : Prespectrum.{u, u} A} (f : X ⟶ Y) {V V' : A} (h : V = V')
    (x : X.space V) : f.map V' (X.move h x) = Y.move h (f.map V x) := by
  subst h
  rfl

end Prespectrum

/-- The exchange `U × U' → U' × U` of the factors. -/
abbrev exchange (U U' : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] : WithLp 2 (U × U') →ₗᵢ[ℝ] WithLp 2 (U' × U) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ U U').toLinearIsometry

namespace IndexingSet

/-- The rectangle `W × V` of a rectangle `V × W`. -/
def exchangeRectangle (P : rectangles U U') : rectangles U' U :=
  ⟨P.1.map (exchange U U').toLinearMap, by
    obtain ⟨_, V, hV, W, hW, rfl⟩ := P
    refine ⟨W, hW, V, hV, le_antisymm ?_ fun z hz => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz.2, hz.1⟩
    · exact ⟨toLp 2 (z.snd, z.fst), ⟨hz.2, hz.1⟩, rfl⟩⟩

theorem left_exchangeRectangle (P : rectangles U U') : right P = left (exchangeRectangle P) :=
  Subtype.ext <| by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩

theorem right_exchangeRectangle (P : rectangles U U') : left P = right (exchangeRectangle P) :=
  Subtype.ext <| by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩

theorem exchangeRectangle_exchangeRectangle (P : rectangles U U') :
    exchangeRectangle (exchangeRectangle P) = P :=
  Subtype.ext <| by
    refine le_antisymm ?_ fun z hz => ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hz

end IndexingSet

namespace Prespectrum

/-- The exchange of the factors of a smash product. -/
def smashComm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    Smash x₀ y₀ ≃ₜ Smash y₀ x₀ :=
  have hc {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y)
      (f : Smash x₀ y₀ → Smash y₀ x₀) (hf : ∀ x y, f (smashMk x₀ y₀ x y) = smashMk y₀ x₀ y x) :
      Continuous f :=
    (continuous_smash_prod (K := PUnit.{u + 1}) x₀ y₀ (fun p => f p.1) fun _ g h =>
      (continuous_smashMk_comp y₀ x₀ (h.continuous.comp continuous_fst)
        (g.continuous.comp continuous_fst)).congr fun _ => (hf _ _).symm).comp
      (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
  have hr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (z z' : X × Y)
      (hz : (TopCat.kSmashSetoid (X := TopCat.of X) (Y := TopCat.of Y) x₀ y₀).r z z') :
      smashMk y₀ x₀ z.2 z.1 = smashMk y₀ x₀ z'.2 z'.1 :=
    hz.elim (fun h => h ▸ rfl) fun h =>
      (smashMk_eq_base h.1.symm).trans (smashMk_eq_base h.2.symm).symm
  { toFun := Quotient.lift (fun z : X × Y => smashMk y₀ x₀ z.2 z.1) hr
    invFun := Quotient.lift (fun z : Y × X => smashMk x₀ y₀ z.2 z.1) hr
    left_inv := fun q => Quotient.inductionOn q fun _ => rfl
    right_inv := fun q => Quotient.inductionOn q fun _ => rfl
    continuous_toFun := hc x₀ y₀ _ fun _ _ => rfl
    continuous_invFun := hc y₀ x₀ _ fun _ _ => rfl }

variable (X : Prespectrum.{u, u} (univ : IndexingSet U))
  (Y : Prespectrum.{u, u} (univ : IndexingSet U'))

/-- The exchange of the factors of `X V ∧ Y W`, read at equal levels. -/
def exchangeAt {V V' : (univ : IndexingSet U)} {W W' : (univ : IndexingSet U')} (hV : V = V')
    (hW : W = W') : Smash (X.base V) (Y.base W) ≃ₜ Smash (Y.base W') (X.base V') := by
  subst hV hW
  exact smashComm _ _

theorem exchangeAt_smashMk {V V' : (univ : IndexingSet U)} {W W' : (univ : IndexingSet U')}
    (hV : V = V') (hW : W = W') (x : X.space V) (y : Y.space W) :
    exchangeAt X Y hV hW (smashMk _ _ x y) = smashMk _ _ (Y.move hW y) (X.move hV x) := by
  subst hV hW
  rfl

/-- The exchange `X V ∧ Y W → Y W ∧ X V` at a rectangle. -/
abbrev exchangeSpace (P : rectangles U U') :
    (smash X Y).space P ≃ₜ (smash Y X).space (exchangeRectangle P) :=
  exchangeAt X Y (right_exchangeRectangle P) (left_exchangeRectangle P)

/-- The sphere of the complement of two rectangles, exchanged. -/
abbrev exchangeSphere (P P' : rectangles U U') :
    OnePoint ↥(P'.1 ⊓ P.1ᗮ) ≃ₜ
      OnePoint ↥((exchangeRectangle P').1 ⊓ (exchangeRectangle P).1ᗮ) :=
  sphereHomeomorph (exchange U U') ⟨P.1, IndexingSet.finiteDimensional P⟩
    ⟨P'.1, IndexingSet.finiteDimensional P'⟩

theorem exchangeSpace_structureMap (P P' : rectangles U U') (h : P.1 ≤ P'.1)
    (q : (smash X Y).space P) (c : OnePoint ↥(P'.1 ⊓ P.1ᗮ)) :
    exchangeSpace X Y P' ((smash X Y).structureMap P P' h (q, c)) =
      (smash Y X).structureMap (exchangeRectangle P) (exchangeRectangle P') (Submodule.map_mono h)
        (exchangeSpace X Y P q, exchangeSphere P P' c) := by
  induction q using Quotient.inductionOn with
  | h xy =>
    obtain ⟨x, y⟩ := xy
    refine Eq.trans ?_ (congrArg (fun q => (smash Y X).structureMap _ _ _ (q, _))
      (exchangeAt_smashMk X Y _ _ x y)).symm
    refine (exchangeAt_smashMk X Y _ _ _ _).trans ?_
    induction c using OnePoint.rec with
    | infty =>
      exact (congrArg₂ (smashMk _ _)
        ((congrArg (Y.move _) (Y.structureMap_infty _ _ _ _)).trans (Y.move_base _))
        ((congrArg (X.move _) (X.structureMap_infty _ _ _ _)).trans (X.move_base _))).trans
          ((smash Y X).structureMap_infty _ _ (Submodule.map_mono h) _).symm
    | coe z =>
      exact congrArg₂ (smashMk _ _)
        (Y.move_structureMap _ _ (right_mono h) (left_mono (Submodule.map_mono h)) y _ _ rfl)
        (X.move_structureMap _ _ (left_mono h) (right_mono (Submodule.map_mono h)) x _ _ rfl)

theorem exchangeSpace_base (P : rectangles U U') :
    exchangeSpace X Y P ((smash X Y).base P) = (smash Y X).base (exchangeRectangle P) :=
  (exchangeAt_smashMk X Y _ _ _ _).trans
    (congrArg₂ (smashMk _ _) (Y.move_base _) (X.move_base _))

theorem move_smashMk {P P' : rectangles U U'} (h : P = P') (x : X.space (left P))
    (y : Y.space (right P)) :
    (smash X Y).move h (smashMk _ _ x y) =
      smashMk _ _ (X.move (congrArg left h) x) (Y.move (congrArg right h) y) := by
  subst h
  rfl

theorem exchangeSpace_exchangeSpace (P : rectangles U U') (q : (smash X Y).space P) :
    exchangeSpace Y X (exchangeRectangle P) (exchangeSpace X Y P q) =
      (smash X Y).move (exchangeRectangle_exchangeRectangle P).symm q := by
  induction q using Quotient.inductionOn with
  | h xy =>
    refine (congrArg (exchangeSpace Y X _) (exchangeAt_smashMk X Y _ _ xy.1 xy.2)).trans ?_
    refine (exchangeAt_smashMk Y X _ _ _ _).trans ?_
    refine Eq.trans ?_ (move_smashMk X Y _ xy.1 xy.2).symm
    exact congrArg₂ (smashMk _ _) (move_move X _ _ _) (move_move Y _ _ _)

variable {X Y} {Z : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (U' × U)))}

/-- A pairing `Y W ∧ X V → Z (W × V)`, precomposed with the exchange of the factors. -/
def exchangeHom (f : smash Y X ⟶ (restrictIndexingSet (rectangles U' U)).obj Z) :
    smash X Y ⟶ (restrictIndexingSet (rectangles U U')).obj (Z.pullback (exchange U U')) where
  map P := ⟨fun q => f.map (exchangeRectangle P) (exchangeSpace X Y P q),
    (f.map _).continuous.comp (exchangeSpace X Y P).continuous⟩
  map_base P := (congrArg (f.map _) (exchangeSpace_base X Y P)).trans (f.map_base _)
  map_structureMap P P' h p :=
    (congrArg (f.map _) (exchangeSpace_structureMap X Y P P' h p.1 p.2)).trans
      (f.map_structureMap _ _ _ _)

/-- The inverse of `exchangeHom`. -/
def exchangeHomInv
    (g : smash X Y ⟶ (restrictIndexingSet (rectangles U U')).obj (Z.pullback (exchange U U'))) :
    smash Y X ⟶ (restrictIndexingSet (rectangles U' U)).obj Z where
  map Q := ⟨fun q => ((restrictIndexingSet (rectangles U' U)).obj Z).move
      (exchangeRectangle_exchangeRectangle Q) (g.map (exchangeRectangle Q) (exchangeSpace Y X Q q)),
    (Homeomorph.continuous _).comp ((g.map _).continuous.comp (exchangeSpace Y X Q).continuous)⟩
  map_base Q := by
    let R := (restrictIndexingSet (rectangles U' U)).obj Z
    have hQ := exchangeRectangle_exchangeRectangle Q
    exact (congrArg (fun q => R.move hQ (g.map (exchangeRectangle Q) q))
      (exchangeSpace_base Y X Q)).trans
        ((congrArg (R.move hQ) (g.map_base _)).trans (R.move_base hQ))
  map_structureMap Q Q' h p := by
    let R := (restrictIndexingSet (rectangles U' U)).obj Z
    have hQ := exchangeRectangle_exchangeRectangle Q
    have hQ' := exchangeRectangle_exchangeRectangle Q'
    have h₁ : (exchangeRectangle Q).1 ≤ (exchangeRectangle Q').1 := Submodule.map_mono h
    have h₂ : (exchangeRectangle (exchangeRectangle Q)).1 ≤
        (exchangeRectangle (exchangeRectangle Q')).1 := Submodule.map_mono h₁
    obtain ⟨q, c⟩ := p
    refine (congrArg (fun q => R.move hQ' (g.map (exchangeRectangle Q') q))
      (exchangeSpace_structureMap Y X Q Q' h q c)).trans ?_
    refine (congrArg (R.move hQ') (g.map_structureMap _ _ h₁ _)).trans ?_
    induction c using OnePoint.rec with
    | infty =>
      exact (congrArg (R.move hQ') (R.structureMap_infty _ _ h₂ _)).trans
        ((R.move_base hQ').trans (R.structureMap_infty Q Q' h _).symm)
    | coe a => exact R.move_structureMap hQ hQ' h₂ h _ _ a rfl

/-- Pairings `Y W ∧ X V → Z (W × V)` are pairings `X V ∧ Y W → Z (W × V)`. -/
def exchangeHomEquiv :
    (smash Y X ⟶ (restrictIndexingSet (rectangles U' U)).obj Z) ≃
      (smash X Y ⟶ (restrictIndexingSet (rectangles U U')).obj (Z.pullback (exchange U U'))) where
  toFun := exchangeHom
  invFun := exchangeHomInv
  left_inv f := Hom.ext <| funext fun Q => ContinuousMap.ext fun q => by
    let R := (restrictIndexingSet (rectangles U' U)).obj Z
    have hQ := exchangeRectangle_exchangeRectangle Q
    refine (congrArg (fun q => R.move hQ (f.map _ q))
      (exchangeSpace_exchangeSpace Y X Q q)).trans ?_
    refine (map_move f hQ _).symm.trans (congrArg (f.map Q) ?_)
    exact move_move _ hQ.symm hQ q
  right_inv g := Hom.ext <| funext fun P => ContinuousMap.ext fun q => by
    let R := (restrictIndexingSet (rectangles U' U)).obj Z
    let R' := (restrictIndexingSet (rectangles U U')).obj (Z.pullback (exchange U U'))
    have hP := exchangeRectangle_exchangeRectangle P
    have hm {P' : rectangles U U'} (h : P = P') (h' : exchangeRectangle P' = exchangeRectangle P)
        (z : R'.space P) : R.move h' (R'.move h z) = z := by
      subst h
      rfl
    refine (congrArg (fun q => R.move (exchangeRectangle_exchangeRectangle _)
      (g.map (exchangeRectangle (exchangeRectangle P)) q))
        (exchangeSpace_exchangeSpace X Y P q)).trans ?_
    exact (congrArg (R.move _) (map_move g hP.symm q)).trans (hm hP.symm _ _)

/-- Pairings of spectra are symmetric: the maps from `(Y ∧ X)ᵖʳᵉ` to `Z` correspond to the maps from
`(X ∧ Y)ᵖʳᵉ` to the pull-back of `Z` along the exchange, by `x ∧ y ↦ f (y ∧ x)`. -/
theorem exists_exchangeHomEquiv (X : Spectrum.{u, u} (univ : IndexingSet U))
    (Y : Spectrum.{u, u} (univ : IndexingSet U'))
    (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U' × U)))) :
    ∃ e : ((externalSmashFunctor U' U).obj (Y.obj, X.obj) ⟶
        ((Spectrum.restrictIndexingSetEquivalence (rectangles U' U)).functor.obj Z).obj) ≃
          ((externalSmashFunctor U U').obj (X.obj, Y.obj) ⟶
            ((Spectrum.restrictIndexingSetEquivalence (rectangles U U')).functor.obj
              ((Spectrum.pullback (exchange U U')).obj Z)).obj),
      ∀ f P x y, (e f).map P (smashMk _ _ x y) = f.map (exchangeRectangle P)
        (smashMk _ _ (Y.obj.move (left_exchangeRectangle P) y)
          (X.obj.move (right_exchangeRectangle P) x)) :=
  ⟨exchangeHomEquiv, fun f _ x y =>
    congrArg (f.map _) (exchangeAt_smashMk X.obj Y.obj _ _ x y)⟩

end Prespectrum

end CoordinateFree
