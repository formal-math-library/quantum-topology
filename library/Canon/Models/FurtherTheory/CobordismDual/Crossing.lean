/-
The dual of the complex of a crossing is the complex of the crossing with the other strand on top.
-/
import Canon.Models.FurtherTheory.CobordismDual.Projector
import Canon.Models.FurtherTheory.CobordismDual.ReadAlong

/-!
# The dual of a crossing

The bracket of a crossing read with falling differentials has as its dual the bracket of the
crossing with the other strand on top, moved down by one in both degrees.  So the dual of the grid
of a cabled crossing is the grid with the other strands on top, moved down by `m * m`.

## Main results

* `FurtherTheory.CobordismDual.nonempty_dualComplex_readAlong_cabledCrossing_iso`: this isomorphism.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Limits Opposite

/-- Complexes that are zero outside two neighbouring degrees are isomorphic when their
differentials between these degrees are. -/
theorem nonempty_iso_of_isZero {V : Type*} [Category V] [Preadditive V] {K L : CochainComplex V ℤ}
    {p q : ℤ} (hpq : p + 1 = q) (hK : ∀ i, i ≠ p → i ≠ q → IsZero (K.X i))
    (hL : ∀ i, i ≠ p → i ≠ q → IsZero (L.X i)) (e₀ : K.X p ≅ L.X p) (e₁ : K.X q ≅ L.X q)
    (h : e₀.hom ≫ L.d p q = K.d p q ≫ e₁.hom) : Nonempty (K ≅ L) := by
  have hne : q ≠ p := by omega
  let e : ∀ i, K.X i ≅ L.X i := fun i =>
    if h₀ : i = p then h₀ ▸ e₀ else if h₁ : i = q then h₁ ▸ e₁ else (hK i h₀ h₁).iso (hL i h₀ h₁)
  have hp : e p = e₀ := dif_pos rfl
  have hq : e q = e₁ := (dif_neg hne).trans (dif_pos rfl)
  refine ⟨HomologicalComplex.Hom.isoOfComponents e fun i j hij => ?_⟩
  by_cases hi : i = p
  · subst hi
    obtain rfl : q = j := hpq.symm.trans hij
    rw [hp, hq, h]
  · by_cases hj : j = q
    · exact absurd (by have : i + 1 = j := hij; omega) hi
    · by_cases hj' : i = q
      · exact (hL j (by have : i + 1 = j := hij; omega) hj).eq_of_tgt _ _
      · exact (hK i hi hj').eq_of_src _ _

variable {R : Type} [CommRing R]

/-- The smoothings of a crossing are those of the crossing with the other strand on top, in the
other order. -/
theorem crossingSmoothing_not_not (ov b : Bool) :
    crossingSmoothing (!ov) (!b) = crossingSmoothing ov b := by
  have h : (crossingSmoothing (!ov) (!b)).pair = (crossingSmoothing ov b).pair := by
    revert ov b
    decide
  unfold crossingSmoothing at h ⊢
  simp only [Smoothing.mk.injEq, heq_eq_eq, and_true]
  exact h

/-- Connected surfaces of genus `0` between the same smoothings are the same. -/
theorem heq_of_connected {k : ℕ} {O₁ O₂ O₁' O₂' : Smoothing k} (h₁ : O₁ = O₁') (h₂ : O₂ = O₂')
    {C : Cobordism O₁ O₂} {C' : Cobordism O₁' O₂'} (hC : ∀ x y, C.rel.r x y ∧ C.genus x = 0)
    (hC' : ∀ x y, C'.rel.r x y ∧ C'.genus x = 0) (h : C.closed = C'.closed) : HEq C C' := by
  subst h₁ h₂
  exact heq_of_eq (Cobordism.ext' (fun x y => iff_of_true (hC x y).1 (hC' x y).1)
    (fun x => (hC x x).2.trans (hC' x x).2.symm) h)

/-- **The saddle of a crossing upside down** is the saddle of the crossing with the other strand on
top. -/
theorem reflect_crossingCob (ov : Bool) :
    HEq (reflect (crossingCob (!ov) false true)) (crossingCob ov false true) := by
  have h : ∀ ov, ∀ x y, (crossingCob ov false true).rel.r x y ∧
      (crossingCob ov false true).genus x = 0 := by decide
  exact heq_of_connected (crossingSmoothing_not_not ov false) (crossingSmoothing_not_not ov true)
    (fun x y => h (!ov) (swapPort _ _ x) (swapPort _ _ y)) (h ov) rfl

/-- Equal cobordisms between smoothings with two names have equal classes. -/
theorem heq_homMk {k : ℕ} {O₁ O₂ O₁' O₂' : Smoothing k} (h₁ : O₁ = O₁') (h₂ : O₂ = O₂')
    {C : Cobordism O₁ O₂} {C' : Cobordism O₁' O₂'} (h : HEq C C') :
    HEq (Cob3Dotl.homMk R (DottedCobordism.ofCobordism C))
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism C')) := by
  subst h₁ h₂
  rw [eq_of_heq h]

/-- The smoothings of a crossing and of the crossing with the other strand on top, shifted. -/
theorem dualObj_crossing (ov b : Bool) (m m' : ℤ) (h : -m = m' + -1) :
    dualObj (ShiftedDotted.of R (crossingSmoothing (!ov) (!b)) m) =
      (ShiftedDotted.shiftBy R 4 (-1)).obj (ShiftedDotted.of R (crossingSmoothing ov b) m') :=
  ShiftedDotted.eq_of_obj_eq (congrArg (Cob3Dotl.of R) (crossingSmoothing_not_not ov b)) h

/-- The dual of the differential of a crossing is the differential of the crossing with the other
strand on top. -/
theorem dualMap_bracketSaddle (ov : Bool) :
    dualMap (bracketSaddle R (!ov)) ≫ eqToHom (dualObj_crossing ov true 0 1 (by simp)) =
      eqToHom (dualObj_crossing ov false 1 0 (by simp)) ≫
        (ShiftedDotted.shiftBy R 4 (-1)).map (bracketSaddle R ov) :=
  ShiftedDotted.eqToHom_square _ _ _ _ ((heq_of_eq (dualHom_homMk _)).trans
    (heq_homMk (crossingSmoothing_not_not ov false) (crossingSmoothing_not_not ov true)
      (reflect_crossingCob ov)))

/-- The differential of a complex in the degrees `0` and `1`, between any names of them. -/
theorem double_d_eq {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V] {X₀ X₁ : V}
    (f : X₀ ⟶ X₁) (h : (ComplexShape.up ℤ).Rel 0 1) {a b : ℤ} (ha : a = 0) (hb : b = 1) :
    (HomologicalComplex.double f h).d a b =
      ((HomologicalComplex.double f h).XIsoOfEq ha ≪≫ HomologicalComplex.doubleXIso₀ f h).hom ≫ f ≫
        ((HomologicalComplex.double f h).XIsoOfEq hb ≪≫
          HomologicalComplex.doubleXIso₁ f h zero_ne_one).inv := by
  subst ha hb
  rw [HomologicalComplex.double_d f h zero_ne_one]
  simp

/-- A square between the values of a contravariant and of a covariant functor, carried along
isomorphisms of the arguments. -/
theorem transported_square {A B V : Type*} [Category A] [Category B] [Category V] (D : Aᵒᵖ ⥤ V)
    (Φ : B ⥤ V) {K₀ K₁ S₀ S₁ : A} {L₀ L₁ T₀ T₁ : B} {u₀ : K₀ ≅ S₀} {u₁ : K₁ ≅ S₁} {w₀ : L₀ ≅ T₀}
    {w₁ : L₁ ≅ T₁} {f : S₀ ⟶ S₁} {g : T₀ ⟶ T₁} {d : K₀ ⟶ K₁} {d' : L₀ ⟶ L₁}
    (hd : d = u₀.hom ≫ f ≫ u₁.inv) (hd' : d' = w₀.hom ≫ g ≫ w₁.inv)
    (θ₀ : D.obj (op S₁) ≅ Φ.obj T₀) (θ₁ : D.obj (op S₀) ≅ Φ.obj T₁)
    (h : D.map f.op ≫ θ₁.hom = θ₀.hom ≫ Φ.map g) :
    (D.mapIso u₁.symm.op ≪≫ θ₀ ≪≫ Φ.mapIso w₀.symm).hom ≫ Φ.map d' =
      D.map d.op ≫ (D.mapIso u₀.symm.op ≪≫ θ₁ ≪≫ Φ.mapIso w₁.symm).hom := by
  subst hd hd'
  have h' : D.map u₀.hom.op ≫ D.map u₀.inv.op = 𝟙 _ := by
    rw [← D.map_comp, ← op_comp, Iso.inv_hom_id, op_id, D.map_id]
  simp [reassoc_of% h, reassoc_of% h']

/-- **The dual of the complex of a crossing**, read with falling differentials, is the complex of
the crossing with the other strand on top, moved down by one in both degrees. -/
theorem nonempty_dualComplex_readAlong_crossingBracket_iso (hd : StepsByOne (ComplexShape.down ℤ))
    (ov : Bool) : Nonempty ((dualComplex (readAlong hd (crossingBracket R (!ov))) :
        CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ) ≅
      shiftedComplex (ShiftedDotted.shiftBy R 4 (-1)) (-1) (Or.inl rfl)
        (crossingBracket R ov)) := by
  have hn : (ComplexShape.down ℤ).next 0 = -1 := by simp
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  let E := Mat_.embedding (ShiftedDotted R 4)
  let Φ := ShiftedDotted.shiftBy R 4 (-1)
  let D := dualMat 4 R
  let f := E.map (bracketSaddle R (!ov))
  let g := E.map (bracketSaddle R ov)
  have := additive_mapMat Φ
  let u₀ := (HomologicalComplex.double f h01).XIsoOfEq
    (show (ComplexShape.down ℤ).next 0 * 0 = 0 by simp) ≪≫ HomologicalComplex.doubleXIso₀ f h01
  let u₁ := (HomologicalComplex.double f h01).XIsoOfEq
    (show (ComplexShape.down ℤ).next 0 * -1 = 1 by simp) ≪≫
      HomologicalComplex.doubleXIso₁ f h01 zero_ne_one
  let w₀ := (HomologicalComplex.double g h01).XIsoOfEq (show -1 - -1 = (0 : ℤ) by simp) ≪≫
    HomologicalComplex.doubleXIso₀ g h01
  let w₁ := (HomologicalComplex.double g h01).XIsoOfEq (show 0 - -1 = (1 : ℤ) by simp) ≪≫
    HomologicalComplex.doubleXIso₁ g h01 zero_ne_one
  refine nonempty_iso_of_isZero (p := -1) (q := 0) (by simp) (fun i h h' => isZero_dualMat
      (HomologicalComplex.isZero_double_X f h01 _ ?_ ?_))
    (fun i h h' => Functor.map_isZero Φ.mapMat_
      (HomologicalComplex.isZero_double_X g h01 _ ?_ ?_))
    (D.mapIso u₁.symm.op ≪≫
      E.mapIso (eqToIso (dualObj_crossing ov false 1 0 (by simp))) ≪≫ Φ.mapMat_.mapIso w₀.symm)
    (D.mapIso u₀.symm.op ≪≫
      E.mapIso (eqToIso (dualObj_crossing ov true 0 1 (by simp))) ≪≫ Φ.mapMat_.mapIso w₁.symm) ?_
  · rw [hn]
    omega
  · rw [hn]
    omega
  · omega
  · omega
  · have h : D.map f.op ≫ E.map (eqToHom (dualObj_crossing ov true 0 1 (by simp))) =
        E.map (eqToHom (dualObj_crossing ov false 1 0 (by simp))) ≫ Φ.mapMat_.map g :=
      (E.map_comp _ _).symm.trans ((congrArg E.map (dualMap_bracketSaddle ov)).trans
        (E.map_comp _ _))
    exact transported_square D Φ.mapMat_ (double_d_eq f h01 _ _) (double_d_eq g h01 _ _)
      (E.mapIso (eqToIso (dualObj_crossing ov false 1 0 (by simp))))
      (E.mapIso (eqToIso (dualObj_crossing ov true 0 1 (by simp)))) h

/-- The complex of a crossing read along `c` is bounded above. -/
theorem boundedAbove_readAlong_crossingBracket {c : ComplexShape ℤ} (hc : StepsByOne c)
    (ov : Bool) : boundedAbove (readAlong hc (crossingBracket R ov)) := by
  refine ⟨1, fun p hp => HomologicalComplex.isZero_double_X
    ((Mat_.embedding (ShiftedDotted R 4)).map (bracketSaddle R ov))
    (show (ComplexShape.up ℤ).Rel 0 1 by simp) _ ?_ ?_⟩ <;>
  rcases hc with rfl | rfl <;> simp <;> omega

/-- **The dual of the grid of a cabled crossing**, read with falling differentials, is the grid with
the other strands on top, moved down by `m * m` in both degrees. -/
theorem nonempty_dualComplex_readAlong_cabledCrossing_iso (hd : StepsByOne (ComplexShape.down ℤ))
    (m : ℕ) (ov : Bool) : Nonempty ((dualComplex (readAlong hd (cabledCrossing R m (!ov))) :
        CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ) ≅
      shiftedComplex (ShiftedDotted.shiftBy R (4 * m) (-(m * m))) (-(m * m)) (Or.inl rfl)
        (cabledCrossing R m ov)) := by
  let D := gridArcs m
  have hD := isDrawable_gridArcs m
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  have hb := fun _ : Fin m ×ₗ Fin m => boundedAbove_readAlong_crossingBracket (R := R) hd (!ov)
  obtain ⟨e₁⟩ := nonempty_readAlong_boundedAboveOperation_iso hF hd
    (fun _ => crossingBracket R (!ov)) (fun _ => boundedAbove_crossingBracket R (!ov)) hb
  obtain ⟨e₂⟩ := nonempty_dualComplex_aboveComplexOp_iso D hD hd (Or.inl rfl)
    (fun _ => readAlong hd (crossingBracket R (!ov))) hb
  obtain ⟨e₃⟩ := nonempty_dualComplex_readAlong_crossingBracket_iso (R := R) hd ov
  obtain ⟨e₄⟩ := nonempty_boundedAboveOperation_shift
    (fun _ : Fin m ×ₗ Fin m => ShiftedDotted.shiftBy R 4 (-1))
    (ShiftedDotted.shiftBy R (4 * m) (∑ _ : Fin m ×ₗ Fin m, -1))
    (D.shiftedDotOpShiftIso hD fun _ => -1) hF hF (Or.inl rfl) (fun _ => -1)
    (fun _ => crossingBracket R ov) (fun _ => boundedAbove_crossingBracket R ov)
  have hs : ∑ _ : Fin m ×ₗ Fin m, (-1 : ℤ) = -(m * m) := by
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin m ×ₗ Fin m) = m * m from
      (Fintype.card_prod _ _).trans (by simp)]
    simp
  rw [hs] at e₄
  exact ⟨(dualComplexIso e₁).symm ≪≫ e₂.symm ≪≫
    boundedAboveMapIso _ _ hF (Or.inl rfl) (fun _ => e₃) ≪≫ e₄⟩

end CobordismDual

end FurtherTheory
