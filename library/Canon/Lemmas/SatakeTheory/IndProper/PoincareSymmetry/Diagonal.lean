import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.BaseChange

/-!
# The unit of the diagonal and traces

For a smooth map `f` the counit of the diagonal and base change give a natural map
`M ⟶ f^! f_* M`, non-zero at direct images of points. With it a map `T : p_* p^! U ⟶ U` gives an
endomorphism of the constant object `p^! U`. This endomorphism is invertible if and only if `T`
kills no point, and then composition followed by `T` is a non-degenerate pairing.

## Main results

* `SatakeTheory.TraceOperations.exists_diagonalUnit`
* `SatakeTheory.TraceOperations.hasTrace_of_isIntegral`: one point suffices on an integral variety.
* `SatakeTheory.TraceOperations.exists_trace_nondegenerate`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X Y : SmoothVariety k}

/-- **The unit of the diagonal.** A smooth map has a natural `M ⟶ f^! f_* M`, non-zero at the
non-zero direct images of points. -/
theorem exists_diagonalUnit (f : X ⟶ Y) (n : ℕ)
    [hf : SmoothOfRelativeDimension n (toSchemeHom f)] :
    ∃ η : 𝟭 (H X) ⟶ O.push f ⋙ O.pull f, ∀ (x : point ⟶ X) (K : H point), ¬ IsZero K →
      η.app ((O.push x).obj K) ≠ 0 := by
  have : Smooth (toSchemeHom f) := SmoothOfRelativeDimension.smooth n _
  let p₁ := pullbackFst f f
  let p₂ := pullbackSnd f f
  obtain ⟨Δ, hΔ₁, hΔ₂⟩ := exists_lift f f (𝟙 X) (𝟙 X) rfl
  have hΔ := isClosedImmersion_of_comp_eq_id hΔ₁
  let adj := O.closedAdj Δ hΔ
  let e₁ : O.pull p₁ ⋙ O.pull Δ ≅ 𝟭 _ :=
    (O.nonempty_pullComp_eq Δ p₁ hΔ₁).some ≪≫ (O.pull_id X).some
  let e₂ : O.push Δ ⋙ O.push p₂ ≅ 𝟭 _ :=
    (O.nonempty_pushComp_eq Δ p₂ hΔ₂).some ≪≫ (O.push_id X).some
  let e : 𝟭 (H X) ≅ O.pull p₁ ⋙ O.pull Δ ⋙ O.push Δ ⋙ O.push p₂ :=
    e₁.symm ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (O.pull p₁ ⋙ O.pull Δ) e₂.symm
  let e' : O.pull p₁ ⋙ O.push p₂ ≅ O.push f ⋙ O.pull f :=
    (O.nonempty_baseChange p₁ p₂ f f n (isPullback_pullbackVariety f f)).some.symm
  refine ⟨Adjunction.diagonalUnit adj e e', fun x K hK => ?_⟩
  -- the fibre of the first projection over the point
  let a := pullbackSnd p₁ x
  let x' := pullbackFst p₁ x
  have : IsClosedImmersion (toSchemeHom (x' ≫ p₂)) :=
    MorphismProperty.of_isPullback
      ((isPullback_pullbackVariety p₁ x).paste_horiz (isPullback_pullbackVariety f f).flip).flip
      (show IsClosedImmersion (toSchemeHom (x ≫ f)) from inferInstance)
  have : (O.push x' ⋙ O.push p₂).Faithful :=
    have := (O.pushFullyFaithful (x' ≫ p₂)).faithful
    Functor.Faithful.of_iso (O.pushComp x' p₂ inferInstance).some.symm
  have := (O.pushFullyFaithful x').full
  obtain ⟨x'', hx''⟩ := exists_lift p₁ x (x ≫ Δ) (𝟙 point)
    (by rw [Category.assoc, hΔ₁, Category.comp_id, Category.id_comp])
  have hx''c := isClosedImmersion_of_comp_eq_id hx''.2
  let eM : (O.pull Δ).obj ((O.pull p₁).obj ((O.push x).obj K)) ≅ (O.push x).obj K := e₁.app _
  refine Adjunction.diagonalUnit_app_ne_zero adj e e' (O.push x')
    (A₁ := (O.push x'').obj K) (A₂ := (O.pull a).obj K)
    ((O.nonempty_pushComp_eq x'' x' hx''.1).some.app K ≪≫
      ((O.pushComp x Δ inferInstance).some.app K).symm ≪≫ (O.push Δ).mapIso eM.symm)
    ((O.nonempty_baseChange_closed a x' x p₁
      (isPullback_pullbackVariety p₁ x).flip).some.app K).symm fun h => hK ?_
  exact (((O.pull x).map_isZero (h.of_iso eM.symm))).of_iso
    ((asIso (O.closedAdj x inferInstance).unit).app K)

theorem not_isZero_unitObject : ¬ IsZero O.unitObject :=
  fun h => O.id_unitObject_ne_zero (h.eq_of_src _ _)

/-- A non-zero endomorphism of the unit object is invertible. -/
theorem isIso_of_ne_zero_unitObject (g : O.unitObject ⟶ O.unitObject) (hg : g ≠ 0) : IsIso g := by
  have := O.isIso_of_ne_zero 0 (g⟦(0 : ℤ)⟧' ) fun h =>
    hg ((shiftFunctor (H point) (0 : ℤ)).map_injective (h.trans (Functor.map_zero _ _ _).symm))
  exact isIso_of_reflects_iso g (shiftFunctor (H point) (0 : ℤ))

/-- A non-zero map between copies of the unit object is invertible. -/
theorem isIso_of_iso_unitObject {A B : H point} (a : A ≅ O.unitObject) (b : B ≅ O.unitObject)
    (g : A ⟶ B) (hg : g ≠ 0) : IsIso g := by
  have := O.isIso_of_ne_zero_unitObject (a.inv ≫ g ≫ b.hom) fun h => hg (by
    rwa [← cancel_mono b.hom, ← cancel_epi a.inv, zero_comp, comp_zero])
  have h : g = a.hom ≫ (a.inv ≫ g ≫ b.hom) ≫ b.inv := by simp
  rw [h]
  infer_instance

/-- Inverse images carry constant objects to constant objects. -/
theorem nonempty_pull_constant (f : X ⟶ Y) :
    Nonempty ((O.pull f).obj (O.constant Y) ≅ O.constant X) :=
  ⟨(O.nonempty_pullComp_eq f (toPoint Y) (eq_toPoint _)).some.app O.unitObject⟩

/-- The fibre of the constant object is the unit object. -/
theorem nonempty_pull_constant_point (x : point ⟶ X) :
    Nonempty ((O.pull x).obj (O.constant X) ≅ O.unitObject) :=
  ⟨((O.nonempty_pullComp_eq x (toPoint X) (eq_toPoint _)).some ≪≫
    eqToIso (congrArg O.pull (eq_toPoint (𝟙 point)).symm) ≪≫
      (O.pull_id point).some).app O.unitObject⟩

/-- The direct image to the point of an object on a point is that object. -/
theorem nonempty_push_toPoint_push (x : point ⟶ X) (K : H point) :
    Nonempty ((O.push (toPoint X)).obj ((O.push x).obj K) ≅ K) :=
  ⟨((O.nonempty_pushComp_eq x (toPoint X)
    ((eq_toPoint _).trans (eq_toPoint (𝟙 point)).symm)).some ≪≫ (O.push_id point).some).app K⟩

/-- There is a non-zero map from a point to an object whose fibre there is the unit object. -/
theorem exists_point_hom_ne_zero (x : point ⟶ X) {B : H X}
    (b : (O.pull x).obj B ≅ O.unitObject) :
    ∃ c : (O.push x).obj O.unitObject ⟶ B, c ≠ 0 := by
  let adj := O.closedAdj x inferInstance
  refine ⟨(adj.homEquiv _ _).symm b.inv, fun h => O.id_unitObject_ne_zero ?_⟩
  have h' : b.inv = adj.homEquiv _ _ (0 : (O.push x).obj O.unitObject ⟶ B) := by
    rw [← h, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h'
  rw [← b.inv_hom_id, h', zero_comp]

/-- Two non-zero maps from a point to an object whose fibre there is the unit object differ by an
automorphism. -/
theorem exists_comp_eq_of_ne_zero (x : point ⟶ X) {B : H X}
    (b : (O.pull x).obj B ≅ O.unitObject) {c c' : (O.push x).obj O.unitObject ⟶ B}
    (hc : c ≠ 0) (hc' : c' ≠ 0) :
    ∃ g : O.unitObject ≅ O.unitObject, (O.push x).map g.hom ≫ c = c' := by
  let adj := O.closedAdj x inferInstance
  have h : ∀ c : (O.push x).obj O.unitObject ⟶ B, c ≠ 0 → IsIso (adj.homEquiv _ _ c) :=
    fun c hc => O.isIso_of_iso_unitObject (Iso.refl _) b _ fun h0 => hc <| by
      apply (adj.homEquiv _ _).injective
      rw [h0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have := h c hc
  have := h c' hc'
  refine ⟨asIso (adj.homEquiv _ _ c') ≪≫ (asIso (adj.homEquiv _ _ c)).symm, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

section Trace

variable (η : 𝟭 (H X) ⟶ O.push (toPoint X) ⋙ O.pull (toPoint X))
  (T : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject)

/-- The endomorphism of the constant object given by a candidate trace. -/
def traceEndo : O.constant X ⟶ O.constant X :=
  η.app (O.constant X) ≫ (O.pull (toPoint X)).map T

theorem comp_traceEndo {M : H X} (y : M ⟶ O.constant X) :
    y ≫ O.traceEndo η T = η.app M ≫
      (O.pull (toPoint X)).map ((O.push (toPoint X)).map y ≫ T) := by
  rw [traceEndo, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (η.naturality y)

theorem comp_traceEndo_eq_zero_iff
    (hη : ∀ (x : point ⟶ X) (K : H point), ¬ IsZero K → η.app ((O.push x).obj K) ≠ 0)
    (x : point ⟶ X) (c : (O.push x).obj O.unitObject ⟶ O.constant X) :
    c ≫ O.traceEndo η T = 0 ↔ (O.push (toPoint X)).map c ≫ T = 0 := by
  rw [comp_traceEndo]
  refine ⟨fun h => by_contra fun hne => hη x _ O.not_isZero_unitObject ?_, fun h => by
    rw [h, Functor.map_zero, comp_zero]⟩
  have := O.isIso_of_iso_unitObject (O.nonempty_push_toPoint_push x O.unitObject).some
    (Iso.refl _) _ hne
  exact (cancel_mono ((O.pull (toPoint X)).map ((O.push (toPoint X)).map c ≫ T))).1
    (h.trans zero_comp.symm)

end Trace

/-- **One point suffices.** On an integral variety a map `p_* p^! U ⟶ U` which is non-zero on
one point class is a trace. -/
theorem hasTrace_of_isIntegral [IsIntegral X.obj.left] (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint X))]
    (T : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject) (x : point ⟶ X)
    (c : (O.push x).obj O.unitObject ⟶ O.constant X)
    (h : (O.push (toPoint X)).map c ≫ T ≠ 0) : O.HasTrace X := by
  obtain ⟨η, hη⟩ := O.exists_diagonalUnit (toPoint X) d
  have hθ : O.traceEndo η T ≠ 0 := fun h0 =>
    h ((O.comp_traceEndo_eq_zero_iff η T hη x c).1 (by rw [h0, comp_zero]))
  have := O.isIso_of_isIntegral X ‹_› _ hθ
  exact ⟨T, fun x' c' hc' h' => hc' ((cancel_mono (O.traceEndo η T)).1
    (((O.comp_traceEndo_eq_zero_iff η T hη x' c').2 h').trans zero_comp.symm))⟩

/-- The endomorphism given by a trace is invertible. -/
theorem isIso_traceEndo (η : 𝟭 (H X) ⟶ O.push (toPoint X) ⋙ O.pull (toPoint X))
    (hη : ∀ (x : point ⟶ X) (K : H point), ¬ IsZero K → η.app ((O.push x).obj K) ≠ 0)
    (T : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject)
    (hT : ∀ (x : point ⟶ X) (c : (O.push x).obj O.unitObject ⟶ O.constant X), c ≠ 0 →
      (O.push (toPoint X)).map c ≫ T ≠ 0) : IsIso (O.traceEndo η T) := by
  refine O.isIso_of_point _ fun x => ?_
  obtain ⟨b⟩ := O.nonempty_pull_constant_point x
  obtain ⟨c, hc⟩ := O.exists_point_hom_ne_zero x b
  refine O.isIso_of_iso_unitObject b b _ fun h0 =>
    hT x c hc ((O.comp_traceEndo_eq_zero_iff η T hη x c).1 ?_)
  apply ((O.closedAdj x inferInstance).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, h0, comp_zero, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- **A trace gives a non-degenerate pairing.** A non-zero map `y` to the constant object has a
composite with some map from the shifted constant object on which the trace does not vanish. -/
theorem exists_trace_nondegenerate (hX : O.HasTrace X) (d : ℕ)
    [hd : SmoothOfRelativeDimension d (toSchemeHom (toPoint X))] :
    ∃ T : (O.push (toPoint X)).obj (O.constant X) ⟶ O.unitObject,
      ∀ {M : H X} (y : M ⟶ O.constant X), y ≠ 0 →
        ∃ x : (O.smoothPull (toPoint X) d).obj O.unitObject ⟶ M,
          (O.smoothAdj (toPoint X) d hd).homEquiv _ _ (x ≫ y) ≫ T ≠ 0 := by
  obtain ⟨T, hT⟩ := hX
  obtain ⟨η, hη⟩ := O.exists_diagonalUnit (toPoint X) d
  have := O.isIso_traceEndo η hη T hT
  refine ⟨T, fun {M} y hy => ?_⟩
  have hψ : (O.push (toPoint X)).map y ≫ T ≠ 0 := fun h0 =>
    hy ((cancel_mono (O.traceEndo η T)).1 (by
      rw [comp_traceEndo, h0, Functor.map_zero, comp_zero, zero_comp]))
  obtain ⟨ξ, hξ⟩ := O.exists_comp_ne_zero _ hψ
  refine ⟨((O.smoothAdj (toPoint X) d hd).homEquiv _ _).symm ξ, ?_⟩
  rwa [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc]

end SatakeTheory.TraceOperations
