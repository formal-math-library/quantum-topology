import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Semipurity.OperatorTransport
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Differential operators along an open immersion

For an open immersion `j : V ⟶ Y` of schemes over `k`, the differential operators of `V` are the
restriction of those of `Y`: the operators on an open `W` of `V` are those of `Y` on the image of
`W`, by conjugation with the pullback of functions.

## Main definitions

* `ClassicalLanglands.sectionsAlgEquiv`: pullback of functions between corresponding opens.
* `ClassicalLanglands.pullOperators`, `ClassicalLanglands.pushOperators`: conjugation.
* `ClassicalLanglands.openOperatorsIso`: `D_V ≅ D_Y|_V`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

/-- Pullback of functions from an open inside the image to its preimage is bijective. -/
theorem bijective_pullbackSections {W : Y.left.Opens} {W' : V.left.Opens}
    (hW : W ≤ j.left.opensRange) (h : W' = j.left ⁻¹ᵁ W) :
    Function.Bijective (pullbackSections j h.le) := by
  subst h
  have := j.left.isIso_app W hW
  have e := ConcreteCategory.bijective_of_isIso (j.left.app W)
  rw [j.left.app_eq_appLE] at e
  exact e

/-- The functions on an open inside the image and on its preimage are the same. -/
def sectionsAlgEquiv {W : Y.left.Opens} {W' : V.left.Opens} (hW : W ≤ j.left.opensRange)
    (h : W' = j.left ⁻¹ᵁ W) : Γ(Y.left, W) ≃ₐ[k] Γ(V.left, W') :=
  AlgEquiv.ofBijective (pullbackSections j h.le) (bijective_pullbackSections j hW h)

theorem restrict_sectionsAlgEquiv {W T : Y.left.Opens} {W' T' : V.left.Opens}
    (hW : W ≤ j.left.opensRange) (h : W' = j.left ⁻¹ᵁ W) (hT : T ≤ j.left.opensRange)
    (h' : T' = j.left ⁻¹ᵁ T) (hTW : T ≤ W) (hTW' : T' ≤ W') (s : Γ(Y.left, W)) :
    restrictSections V hTW' (sectionsAlgEquiv j hW h s) =
      sectionsAlgEquiv j hT h' (restrictSections Y hTW s) :=
  (restrict_pullbackSections j h.le hTW' s).trans (pullbackSections_restrict j h'.le hTW s)

theorem restrict_sectionsAlgEquiv_symm {W T : Y.left.Opens} {W' T' : V.left.Opens}
    (hW : W ≤ j.left.opensRange) (h : W' = j.left ⁻¹ᵁ W) (hT : T ≤ j.left.opensRange)
    (h' : T' = j.left ⁻¹ᵁ T) (hTW : T ≤ W) (hTW' : T' ≤ W') (s : Γ(V.left, W')) :
    restrictSections Y hTW ((sectionsAlgEquiv j hW h).symm s) =
      (sectionsAlgEquiv j hT h').symm (restrictSections V hTW' s) := by
  refine (sectionsAlgEquiv j hT h').injective ?_
  rw [AlgEquiv.apply_symm_apply, ← restrict_sectionsAlgEquiv j hW h hT h' hTW hTW',
    AlgEquiv.apply_symm_apply]

/-- An open and the preimage of its image. -/
theorem eq_preimage_image (W : V.left.Opens) : W = j.left ⁻¹ᵁ (j.left ''ᵁ W) :=
  (j.left.preimage_image_eq W).symm

/-- Conjugation by compatible isomorphisms keeps compatibility with restriction. -/
theorem conj_restrict {A A' B B' : Type u} [AddCommGroup A] [Module k A] [AddCommGroup A']
    [Module k A'] [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B'] (e : A ≃ₗ[k] B)
    (e' : A' ≃ₗ[k] B') (rA : A → A') (rB : B → B') (hr : ∀ a, rB (e a) = e' (rA a))
    (P : Module.End k A) (P' : Module.End k A') (hP : ∀ a, rA (P a) = P' (rA a)) (b : B) :
    rB (e.conj P b) = e'.conj P' (rB b) := by
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply, hr a]
  simp [hr, hP]

variable {V₀ : V.left.Opens} {U : Y.left.Opens}

/-- An operator of `Y` on the image of `T`, as an endomorphism of the functions on `T`. -/
def pullEnd (h : j.left ''ᵁ V₀ ≤ U) (P : differentialOperatorsOn Y U)
    (T : {T : V.left.Opens // T ≤ V₀}) : Module.End k Γ(V.left, T.1) :=
  (sectionsAlgEquiv j (j.left.image_le_opensRange T.1)
      (eq_preimage_image j T.1)).toLinearEquiv.conjAlgEquiv k
    (P.1 ⟨j.left ''ᵁ T.1, (j.left.image_mono T.2).trans h⟩)

theorem isLocalOperator_pullEnd (h : j.left ''ᵁ V₀ ≤ U) (P : differentialOperatorsOn Y U) :
    IsLocalOperator V V₀ (pullEnd j h P) := by
  refine ⟨fun W T hTW s => ?_, fun x hx => ?_⟩
  · exact conj_restrict (k := k) _ _ (restrictSections Y (j.left.image_mono hTW))
      (restrictSections V hTW) (fun a => restrict_sectionsAlgEquiv j
        (j.left.image_le_opensRange W.1)
        (eq_preimage_image j W.1) (j.left.image_le_opensRange T.1) (eq_preimage_image j T.1)
        (j.left.image_mono hTW) hTW a)
      (P.1 ⟨j.left ''ᵁ W.1, (j.left.image_mono W.2).trans h⟩)
      (P.1 ⟨j.left ''ᵁ T.1, (j.left.image_mono T.2).trans h⟩)
      (fun a => P.2.1 ⟨j.left ''ᵁ W.1, (j.left.image_mono W.2).trans h⟩
        ⟨j.left ''ᵁ T.1, (j.left.image_mono T.2).trans h⟩ (j.left.image_mono hTW) a) s
  · obtain ⟨W, hW, n, hn⟩ := P.2.2 (j.left x) (h ⟨x, hx, rfl⟩)
    refine ⟨j.left ⁻¹ᵁ W, hW, n, fun T hT => ?_⟩
    exact (hn ⟨_, (j.left.image_mono T.2).trans h⟩
      ((j.left.image_mono hT).trans (j.left.image_preimage_le W))).conj
        (sectionsAlgEquiv j (j.left.image_le_opensRange T.1) (eq_preimage_image j T.1)).symm

/-- The operators of `Y` on an open containing the image of `V₀`, as operators of `V` on `V₀`. -/
def pullOperators (h : j.left ''ᵁ V₀ ≤ U) :
    differentialOperatorsOn Y U →ₐ[k] differentialOperatorsOn V V₀ where
  toFun P := ⟨pullEnd j h P, isLocalOperator_pullEnd j h P⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun _ => AlgEquiv.commutes _ c)

theorem pullOperators_apply (h : j.left ''ᵁ V₀ ≤ U)
    (P : differentialOperatorsOn Y U) {W : Y.left.Opens} (hWU : W ≤ U)
    (hW : W ≤ j.left.opensRange) (T : {T : V.left.Opens // T ≤ V₀}) (hT : T.1 = j.left ⁻¹ᵁ W)
    (s : Γ(Y.left, W)) :
    (pullOperators j h P).1 T (sectionsAlgEquiv j hW hT s) =
      sectionsAlgEquiv j hW hT (P.1 ⟨W, hWU⟩ s) := by
  obtain rfl : W = j.left ''ᵁ T.1 := by
    rw [hT, j.left.image_preimage_eq_opensRange_inf, inf_eq_right.2 hW]
  exact congrArg (fun t => sectionsAlgEquiv j hW hT (P.1 ⟨j.left ''ᵁ T.1, hWU⟩ t))
    ((sectionsAlgEquiv j hW hT).symm_apply_apply s)

/-- An operator of `V` on the preimage of `W`, as an endomorphism of the functions on `W`. -/
def pushEnd (hU : U ≤ j.left.opensRange) (h : j.left ⁻¹ᵁ U ≤ V₀)
    (P : differentialOperatorsOn V V₀) (W : {W : Y.left.Opens // W ≤ U}) :
    Module.End k Γ(Y.left, W.1) :=
  (sectionsAlgEquiv j (W.2.trans hU) rfl).toLinearEquiv.symm.conjAlgEquiv k
    (P.1 ⟨j.left ⁻¹ᵁ W.1, (j.left.preimage_mono W.2).trans h⟩)

theorem isLocalOperator_pushEnd (hU : U ≤ j.left.opensRange) (h : j.left ⁻¹ᵁ U ≤ V₀)
    (P : differentialOperatorsOn V V₀) : IsLocalOperator Y U (pushEnd j hU h P) := by
  refine ⟨fun W T hTW s => ?_, fun x hx => ?_⟩
  · exact conj_restrict (k := k) _ _ (restrictSections V (j.left.preimage_mono hTW))
      (restrictSections Y hTW) (fun a => restrict_sectionsAlgEquiv_symm j (W.2.trans hU) rfl
        (T.2.trans hU) rfl hTW (j.left.preimage_mono hTW) a)
      (P.1 ⟨j.left ⁻¹ᵁ W.1, (j.left.preimage_mono W.2).trans h⟩)
      (P.1 ⟨j.left ⁻¹ᵁ T.1, (j.left.preimage_mono T.2).trans h⟩)
      (fun a => P.2.1 ⟨j.left ⁻¹ᵁ W.1, (j.left.preimage_mono W.2).trans h⟩
        ⟨j.left ⁻¹ᵁ T.1, (j.left.preimage_mono T.2).trans h⟩ (j.left.preimage_mono hTW) a) s
  · obtain ⟨y, rfl⟩ := hU hx
    obtain ⟨W, hW, n, hn⟩ := P.2.2 y (h hx)
    refine ⟨j.left ''ᵁ W, ⟨y, hW, rfl⟩, n, fun T hT => ?_⟩
    exact (hn ⟨_, (j.left.preimage_mono T.2).trans h⟩
      ((j.left.preimage_mono hT).trans (j.left.preimage_image_eq W).le)).conj
        (sectionsAlgEquiv j (T.2.trans hU) rfl)

/-- The operators of `V` on an open containing the preimage of `U`, as operators of `Y` on `U`
inside the image. -/
def pushOperators (hU : U ≤ j.left.opensRange) (h : j.left ⁻¹ᵁ U ≤ V₀) :
    differentialOperatorsOn V V₀ →ₐ[k] differentialOperatorsOn Y U where
  toFun P := ⟨pushEnd j hU h P, isLocalOperator_pushEnd j hU h P⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun _ => AlgEquiv.commutes _ c)

theorem pushOperators_apply (hU : U ≤ j.left.opensRange) (h : j.left ⁻¹ᵁ U ≤ V₀)
    (P : differentialOperatorsOn V V₀) (W : {W : Y.left.Opens // W ≤ U}) (s : Γ(Y.left, W.1)) :
    sectionsAlgEquiv j (W.2.trans hU) rfl ((pushOperators j hU h P).1 W s) =
      P.1 ⟨j.left ⁻¹ᵁ W.1, (j.left.preimage_mono W.2).trans h⟩
        (sectionsAlgEquiv j (W.2.trans hU) rfl s) :=
  (sectionsAlgEquiv j (W.2.trans hU) rfl).apply_symm_apply _

/-- The pushed operator on any presentation of the preimage. -/
theorem pushOperators_apply' (hU : U ≤ j.left.opensRange) (h : j.left ⁻¹ᵁ U ≤ V₀)
    (P : differentialOperatorsOn V V₀) (W : {W : Y.left.Opens // W ≤ U})
    (T : {T : V.left.Opens // T ≤ V₀}) (hT : T.1 = j.left ⁻¹ᵁ W.1) (s : Γ(Y.left, W.1)) :
    sectionsAlgEquiv j (W.2.trans hU) hT ((pushOperators j hU h P).1 W s) =
      P.1 T (sectionsAlgEquiv j (W.2.trans hU) hT s) := by
  obtain ⟨T, hTV⟩ := T
  change T = _ at hT
  subst hT
  exact pushOperators_apply j hU h P W s

theorem pullOperators_pushOperators (hU : U ≤ j.left.opensRange) (h : j.left ''ᵁ V₀ ≤ U)
    (h' : j.left ⁻¹ᵁ U ≤ V₀) (P : differentialOperatorsOn V V₀) :
    pullOperators j h (pushOperators j hU h' P) = P := by
  refine Subtype.ext (funext fun T => LinearMap.ext fun s => ?_)
  have hW : j.left ''ᵁ T.1 ≤ U := (j.left.image_mono T.2).trans h
  obtain ⟨s, rfl⟩ := (sectionsAlgEquiv j (hW.trans hU) (eq_preimage_image j T.1)).surjective s
  exact (pullOperators_apply j h _ hW (hW.trans hU) T (eq_preimage_image j T.1) s).trans
    (pushOperators_apply' j hU h' P ⟨_, hW⟩ T (eq_preimage_image j T.1) s)

theorem pushOperators_pullOperators (hU : U ≤ j.left.opensRange) (h : j.left ''ᵁ V₀ ≤ U)
    (h' : j.left ⁻¹ᵁ U ≤ V₀) (P : differentialOperatorsOn Y U) :
    pushOperators j hU h' (pullOperators j h P) = P := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  refine (sectionsAlgEquiv j (W.2.trans hU) rfl).injective ?_
  exact (pushOperators_apply j hU h' _ W s).trans
    (pullOperators_apply j h P W.2 (W.2.trans hU)
      ⟨j.left ⁻¹ᵁ W.1, (j.left.preimage_mono W.2).trans h'⟩ rfl s)

/-- The operators of `V` on an open are those of `Y` on its image. -/
def openOperatorsEquiv (V₀ : V.left.Opens) :
    differentialOperatorsOn Y (j.left ''ᵁ V₀) ≃ₐ[k] differentialOperatorsOn V V₀ :=
  AlgEquiv.ofAlgHom (pullOperators j le_rfl)
    (pushOperators j (j.left.image_le_opensRange V₀) (j.left.preimage_image_eq V₀).le)
    (AlgHom.ext fun P => pullOperators_pushOperators j _ _ _ P)
    (AlgHom.ext fun P => pushOperators_pullOperators j _ _ _ P)

/-- Taking images of opens along an open immersion is continuous. -/
instance : j.left.opensFunctor.IsContinuous (Opens.grothendieckTopology V.left)
    (Opens.grothendieckTopology Y.left) :=
  j.left.isOpenEmbedding.functor_isContinuous

/-- An isomorphism of subalgebras as an isomorphism of rings. -/
def subalgebraIso {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {S : Subalgebra k A} {T : Subalgebra k B} (e : S ≃ₐ[k] T) : RingCat.of S ≅ RingCat.of T :=
  e.toRingEquiv.toRingCatIso

/-- **The sheaf of differential operators of an open subscheme is the restriction of that of the
scheme.** -/
def openOperatorsIso : (j.left.opensFunctor.sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology V.left) (Opens.grothendieckTopology Y.left)).obj
      (differentialOperatorSheaf Y) ≅ differentialOperatorSheaf V :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents
      (fun W => subalgebraIso (openOperatorsEquiv j W.unop)) fun _ => rfl)

end SatakeTheory.RankOne.ClassicalLanglands
