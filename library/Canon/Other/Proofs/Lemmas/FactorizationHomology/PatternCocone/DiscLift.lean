import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.SheetCoordinates

/-!
# Round discs over families of points

When the shadow is fully faithful on fundamental groupoids, every class of paths of families lifts
to one between chosen small round discs, functorially, and every family of discs is naturally
joined to the round ones over its shadow.

## Main definitions

* `Canon.GluingPattern.baseDiscs`: the chosen round discs over a family.
* `Canon.GluingPattern.discLift`, `Canon.GluingPattern.discLiftUnit`: the lifts of path classes.

## Main results

* `Canon.GluingPattern.discLift_map`: the lift is the only class with that shadow.
-/

open CategoryTheory Set Topology Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The class of a path. -/
abbrev pathHom {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) :
    (FundamentalGroupoid.mk a : FundamentalGroupoid X) ⟶ ⟨b⟩ :=
  Path.Homotopic.Quotient.mk p

theorem pathHom_trans {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b) (q : Path b c) :
    pathHom (p.trans q) = pathHom p ≫ pathHom q :=
  rfl

theorem pathHom_eq {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (h : p.Homotopic q) : pathHom p = pathHom q :=
  Path.Homotopic.Quotient.eq.2 h

theorem pathHom_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X} (p : Path a b) (ha : a' = a)
    (hb : b' = b) :
    pathHom (p.cast ha hb) = eqToHom (congrArg FundamentalGroupoid.mk ha) ≫ pathHom p ≫
      eqToHom (congrArg FundamentalGroupoid.mk hb.symm) := by
  subst ha hb
  simp

/-- Families with the same points and positively proportional framings are joined straight. -/
def PointFamily.scalePath (a b : P.PointFamily r) (hp : ∀ i, b.point i = a.point i)
    (hf : ∀ i, ∃ t : ℝ, 0 < t ∧ b.framing i = t * a.framing i) : Path a b :=
  (PointFamily.scaleHomotopy P (ContinuousMap.const Unit a) (ContinuousMap.const Unit b)
    (fun _ => hp) fun _ => hf).evalAt ()

theorem PointFamily.scalePath_apply (a b : P.PointFamily r) (hp : ∀ i, b.point i = a.point i)
    (hf : ∀ i, ∃ t : ℝ, 0 < t ∧ b.framing i = t * a.framing i) (s : I) (i : Fin r) :
    (PointFamily.scalePath P a b hp hf s).1 i =
      (a.point i, ((1 - (s : ℝ) : ℝ) : ℂ) * a.framing i + ((s : ℝ) : ℂ) * b.framing i) :=
  rfl

/-- The coordinates of the chosen round discs over a family. -/
def baseCoords (c : P.PointFamily (r + 1)) : P.DiscCoords c :=
  ⟨(fun i => P.develop (c.point i),
      fun i => (Real.log (P.room c / 16) : ℂ) + ((log (c.framing i)).im : ℂ) * Complex.I), fun i =>
    ⟨mem_ball_self (by linarith [(P.isRoom_room c).pos]), by
      simpa using Real.log_lt_log (by linarith [(P.isRoom_room c).pos])
        (show P.room c / 16 < P.room c / 8 by linarith [(P.isRoom_room c).pos])⟩⟩

/-- The chosen round discs over a family. -/
def baseDiscs (c : P.PointFamily (r + 1)) : DiscEmbeddings P.orientation (r + 1) :=
  P.coordDiscs c (P.baseCoords c)

theorem exp_log_add_arg_mul_I {R : ℝ} (hR : 0 < R) {v : ℂ} (hv : v ≠ 0) :
    exp ((Real.log R : ℂ) + (arg v : ℂ) * Complex.I) = ((R / ‖v‖ : ℝ) : ℂ) * v := by
  have h := norm_mul_exp_arg_mul_I v
  have hn : ((‖v‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  rw [exp_add, ← ofReal_exp, Real.exp_log hR, ofReal_div, div_mul_eq_mul_div, eq_div_iff hn]
  calc _ = (R : ℂ) * (((‖v‖ : ℝ) : ℂ) * exp ((arg v : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [h]

theorem centres_baseDiscs (c : P.PointFamily (r + 1)) (i : Fin (r + 1)) :
    (P.baseDiscs c).centres i = c.point i :=
  (P.centres_coordDiscs _ i).trans (P.developChart_symm_develop c i)

theorem exists_framing_shadow_baseDiscs (c : P.PointFamily (r + 1)) (i : Fin (r + 1)) :
    ∃ t : ℝ, 0 < t ∧ c.framing i = t * (P.shadow (r + 1) (P.baseDiscs c)).framing i := by
  obtain ⟨t, ht, h⟩ := (P.isRound_coordDiscs (P.baseCoords c)).exists_shadow_framing i
  have hR : 0 < P.room c / 16 := by linarith [(P.isRoom_room c).pos]
  have hn : 0 < ‖c.framing i‖ := norm_pos_iff.2 (c.2.2 i)
  refine ⟨(t * (P.room c / 16 / ‖c.framing i‖))⁻¹, inv_pos.2 (mul_pos ht (div_pos hR hn)), ?_⟩
  rw [show P.baseDiscs c = P.coordDiscs c (P.baseCoords c) from rfl, h,
    show (P.baseCoords c).1.2 i = (Real.log (P.room c / 16) : ℂ) +
      ((log (c.framing i)).im : ℂ) * Complex.I from rfl, log_im, exp_log_add_arg_mul_I hR (c.2.2 i),
          ← mul_assoc,
    ← mul_assoc, ← ofReal_mul, ← ofReal_mul,
    show (t * (P.room c / 16 / ‖c.framing i‖))⁻¹ * t * (P.room c / 16 / ‖c.framing i‖) = 1 by
      field_simp [ht.ne', hR.ne', hn.ne']
      exact div_self (P.isRoom_room c).pos.ne']
  simp

/-- The shadow of the chosen discs is the family up to lengths of framings. -/
def baseScale (c : P.PointFamily (r + 1)) : Path (P.shadow (r + 1) (P.baseDiscs c)) c :=
  PointFamily.scalePath P _ _ (fun i => (P.centres_baseDiscs c i).symm)
    (P.exists_framing_shadow_baseDiscs c)

/-- The shadow of the chosen discs is isomorphic to the family. -/
def baseScaleIso (c : P.PointFamily (r + 1)) :
    (FundamentalGroupoid.map (P.shadow (r + 1))).obj ⟨P.baseDiscs c⟩ ≅ ⟨c⟩ :=
  (Groupoid.isoEquivHom _ _).symm (pathHom (P.baseScale c))

variable [(FundamentalGroupoid.map (P.shadow (r + 1))).Faithful]
  [(FundamentalGroupoid.map (P.shadow (r + 1))).Full]

/-- The lift of path classes of families to the chosen round discs. -/
def discLift : FundamentalGroupoid (P.PointFamily (r + 1)) ⥤
    FundamentalGroupoid (DiscEmbeddings P.orientation (r + 1)) where
  obj c := ⟨P.baseDiscs c.as⟩
  map {c c'} q := (FundamentalGroupoid.map (P.shadow (r + 1))).preimage
    ((P.baseScaleIso c.as).hom ≫ q ≫ (P.baseScaleIso c'.as).inv)
  map_id c := (FundamentalGroupoid.map (P.shadow (r + 1))).map_injective (by
    rw [Functor.map_preimage, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id])
  map_comp {a b c} p q := (FundamentalGroupoid.map (P.shadow (r + 1))).map_injective (by
    simp only [Functor.map_preimage, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc])

/-- The lift is the only class with its shadow. -/
theorem discLift_map {c c' : P.PointFamily (r + 1)}
    (q : (FundamentalGroupoid.mk c : FundamentalGroupoid _) ⟶ ⟨c'⟩)
    (L : (FundamentalGroupoid.mk (P.baseDiscs c) : FundamentalGroupoid _) ⟶ ⟨P.baseDiscs c'⟩)
    (h : (FundamentalGroupoid.map (P.shadow (r + 1))).map L ≫ (P.baseScaleIso c').hom =
      (P.baseScaleIso c).hom ≫ q) :
    (P.discLift (r := r)).map q = L := by
  refine (FundamentalGroupoid.map (P.shadow (r + 1))).map_injective ?_
  show (FundamentalGroupoid.map (P.shadow (r + 1))).map
    ((FundamentalGroupoid.map (P.shadow (r + 1))).preimage
      (X := ⟨P.baseDiscs c⟩) (Y := ⟨P.baseDiscs c'⟩)
      ((P.baseScaleIso c).hom ≫ q ≫ (P.baseScaleIso c').inv)) = _
  rw [Functor.map_preimage, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  rfl

/-- Every family of discs is joined naturally to the chosen ones over its shadow. -/
def discLiftUnit : 𝟭 (FundamentalGroupoid (DiscEmbeddings P.orientation (r + 1))) ≅
    FundamentalGroupoid.map (P.shadow (r + 1)) ⋙ P.discLift :=
  NatIso.ofComponents
    (fun e => (FundamentalGroupoid.map (P.shadow (r + 1))).preimageIso
      (P.baseScaleIso (P.shadow _ e.as)).symm)
    fun {e e'} p => (FundamentalGroupoid.map (P.shadow (r + 1))).map_injective (by
      set F := FundamentalGroupoid.map (P.shadow (r + 1))
      show F.map (p ≫ F.preimage (Y := ⟨P.baseDiscs (P.shadow (r + 1) e'.as)⟩)
          (P.baseScaleIso (P.shadow (r + 1) e'.as)).inv) =
        F.map (F.preimage (Y := ⟨P.baseDiscs (P.shadow (r + 1) e.as)⟩)
            (P.baseScaleIso (P.shadow (r + 1) e.as)).inv ≫
          F.preimage ((P.baseScaleIso (P.shadow (r + 1) e.as)).hom ≫ F.map p ≫
            (P.baseScaleIso (P.shadow (r + 1) e'.as)).inv))
      rw [Functor.map_comp, Functor.map_comp]
      erw [Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
      exact (Iso.inv_hom_id_assoc _ _).symm)

end Canon.GluingPattern

end
