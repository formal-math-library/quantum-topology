/-
A bistellar flip inside a triangulated space.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Sides
import Canon.Lemmas.SpineCalculus.Moves.OfGluing

/-!
# Flipped triangulations

The tetrahedra after a bistellar flip at `P` are mapped into the space by their weights: the
change of weights of the flip back, followed by the maps of the old tetrahedra. Kept tetrahedra
and outer sides of the patch keep their maps exactly. The result is a triangulation of the same
space, and the new tetrahedra form in it a patch at `Pᶜ`, at which it can be flipped back. With `P`
of two, three, one or four names this is a 2–3, 3–2, 1–4 or 4–1 move.

## Main definitions

* `SpineCalculus.Flip.Patch.flipped`: the triangulation after the flip.
* `SpineCalculus.Flip.Patch.reverse`: the patch at which it is flipped back.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus.Flip

/-- The change of weights depends only on the set of names. -/
theorem shift_congr {P P' : Finset (Fin 5)} (h : P = P') (hP : Pᶜ.Nonempty) (hP' : P'ᶜ.Nonempty)
    (u : Fin 5 → ℝ) : shift hP u = shift hP' u := by
  subst h
  rfl

namespace Patch

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {P : Finset (Fin 5)}
  (X : Patch T P) (ord : ↥Pᶜ → Perm (Fin 4)) (hI : ∀ t a, ¬ T.ideal t a) (hP : P.Nonempty)
  (hQ : Pᶜ.Nonempty)

/-- The weights before the flip of a point of a new tetrahedron. -/
def backWeights (q : ↥Pᶜ) (x : stdSimplex ℝ (Fin 4)) : FlipPoint P :=
  ⟨shift (P := Pᶜ) (by rwa [compl_compl]) (weight q (ord q) x), by
    simpa only [compl_compl] using
      isFlipPoint_shift (P := Pᶜ) (by rwa [compl_compl]) (isFlipPoint_weight q.2 (ord q) x)⟩

/-- The weights after the flip of a point of an old tetrahedron. -/
def fwdWeights (p : ↥P) (x : stdSimplex ℝ (Fin 4)) : FlipPoint Pᶜ :=
  ⟨shift hQ (weight p (X.order p) x), isFlipPoint_shift hQ (isFlipPoint_weight p.2 _ x)⟩

/-- The map of a tetrahedron after the flip into the space. -/
def flipMap : X.NewTet → stdSimplex ℝ (Fin 4) → M
  | .inl t, x => point T hI t.1 x
  | .inr q, x => landing X.order (fun p => point T hI (X.tet p)) (backWeights ord hP q x)

/-- The maps after the flip are continuous. -/
theorem continuous_flipMap : ∀ y, Continuous (X.flipMap ord hI hP y)
  | .inl t => continuous_point T hI t.1
  | .inr q => (continuous_landing (X.agree_point hI) fun p => continuous_point T hI (X.tet p)).comp
      (((continuous_shift _).comp (continuous_weight (q : Fin 5) (ord q))).subtype_mk _)

variable {X ord}

/-- A point of an outer side stays where it is. -/
theorem flipMap_corresp {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) (z : stdSimplex ℝ (Fin 4)) (hz : (z : Fin 4 → ℝ) x.2 = 0) :
    X.flipMap ord hI hP y.1 (renamePoint φ z) = point T hI x.1 z := by
  cases h with
  | keep t a => rw [renamePoint_one]; rfl
  | flip p q =>
    refine landing_weight (X.agree_point hI) _ p z ?_
    have hw := weight_corr (coe_ne p q) (X.order p) (ord q) z (renamePoint _ z) hz
      (renamePoint_apply_apply _ z)
    show shift (P := Pᶜ) _ _ = _
    rw [hw]
    refine shift_eq_self _ (isFlipPoint_weight p.2 _ z).1.1 (q := p) ?_ (weight_self _ _ _)
    simp

variable (X ord)

/-- The maps after the flip respect the gluing. -/
theorem flipMap_glued (w w' : Σ _ : X.NewTet, stdSimplex ℝ (Fin 4))
    (h : (X.flipGluing ord).Glued w w') :
    X.flipMap ord hI hP w.1 w.2 = X.flipMap ord hI hP w'.1 w'.2 := by
  obtain ⟨y, u⟩ := w
  obtain ⟨y', u'⟩ := w'
  obtain ⟨a, ha, hy', hu'⟩ := h
  dsimp only at ha hy' hu' ⊢
  have hg : X.GlueTo ord (y, a) ((X.flipGluing ord).partner (y, a))
      ((X.flipGluing ord).vertexMap (y, a)) := X.glueTo_partnerData ord (y, a)
  obtain rfl := eq_renamePoint hu'
  subst hy'
  revert hg
  generalize hz : (X.flipGluing ord).partner (y, a) = z
  generalize (X.flipGluing ord).vertexMap (y, a) = ρ
  intro hg
  cases hg with
  | inner q r hne =>
    refine congrArg (landing X.order fun p => point T hI (X.tet p)) (Subtype.ext ?_)
    refine congrArg (shift (P := Pᶜ) _) (weight_corr (Subtype.coe_injective.ne hne) _ _ u _ ha
      (renamePoint_apply_apply _ u)).symm
  | @outer x y₀ y₁ φ ψ h₀ h₁ =>
    have hx0 : (renamePoint φ.symm u : Fin 4 → ℝ) x.2 = 0 := by
      show (u : Fin 4 → ℝ) (φ.symm.symm x.2) = 0
      rw [Equiv.symm_symm, h₀.apex]
      exact ha
    have hu : u = renamePoint φ (renamePoint φ.symm u) := eq_renamePoint fun b => by
      show (u : Fin 4 → ℝ) (φ b) = (u : Fin 4 → ℝ) (φ.symm.symm b)
      rfl
    have hn : (renamePoint (T.gluingPerm x.1 x.2) (renamePoint φ.symm u) : Fin 4 → ℝ)
        (T.neighbourSide x.1 x.2).2 = 0 := by
      rw [← gluingPerm_apply_self, renamePoint_apply_apply, hx0]
    rw [← show renamePoint ψ (renamePoint (T.gluingPerm x.1 x.2) (renamePoint φ.symm u)) =
        renamePoint (ψ * T.gluingPerm x.1 x.2 * φ⁻¹) u from
      (renamePoint_renamePoint _ _ _).trans (renamePoint_renamePoint _ _ _),
      flipMap_corresp hI hP h₁ _ hn]
    conv_lhs => rw [hu]
    show X.flipMap ord hI hP (y, a).1 _ = _
    rw [flipMap_corresp hI hP h₀ _ hx0]
    exact point_neighbourSide T hI _ _ _ _ hx0 (renamePoint_apply_apply _ _)

/-- The map of a new tetrahedron into the glued space after the flip. -/
def newPiece (q : ↥Pᶜ) (x : stdSimplex ℝ (Fin 4)) : (X.flipGluing ord).space :=
  Quot.mk _ ⟨.inr q, x⟩

/-- The new tetrahedra agree on their common sides. -/
theorem agree_newPiece : Agree ord (X.newPiece ord) := by
  intro q r hne x y hx hy
  obtain ⟨h1, h2⟩ := X.flipGluing_eq ord (.inner q r hne)
  exact Quot.sound ⟨_, hx, congrArg Prod.fst h1, fun c => by rw [h2]; exact hy c⟩

open Classical in
/-- Where a point before the flip lies in the glued space after it. -/
def fwdPiece (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : (X.flipGluing ord).space :=
  if h : t ∈ Set.range X.tet then landing ord (X.newPiece ord) (X.fwdWeights hQ h.choose x)
  else Quot.mk _ ⟨.inl ⟨t, h⟩, x⟩

/-- A point of an old tetrahedron of the patch is read on its weights. -/
theorem fwdPiece_tet (p : ↥P) (x : stdSimplex ℝ (Fin 4)) :
    X.fwdPiece ord hQ (X.tet p) x = landing ord (X.newPiece ord) (X.fwdWeights hQ p x) := by
  have h : X.tet p ∈ Set.range X.tet := ⟨p, rfl⟩
  rw [fwdPiece, dif_pos h, X.tet_injective h.choose_spec]

/-- A point outside the patch stays. -/
theorem fwdPiece_keep (t : {t : T.Tet // t ∉ Set.range X.tet}) (x : stdSimplex ℝ (Fin 4)) :
    X.fwdPiece ord hQ t x = Quot.mk _ ⟨.inl t, x⟩ :=
  dif_neg t.2

variable {X ord} in
/-- A point of an outer side lies in the side that takes its place. -/
theorem fwdPiece_corresp {x : T.Tet × Fin 4} {y : X.NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : X.Corresp ord x y φ) (z : stdSimplex ℝ (Fin 4)) (hz : (z : Fin 4 → ℝ) x.2 = 0) :
    X.fwdPiece ord hQ x.1 z = Quot.mk _ ⟨y.1, renamePoint φ z⟩ := by
  cases h with
  | keep t a => rw [renamePoint_one]; exact X.fwdPiece_keep ord hQ t z
  | flip p q =>
    rw [fwdPiece_tet]
    refine landing_weight (X.agree_newPiece ord) _ q _ ?_
    rw [weight_corr (coe_ne p q) (X.order p) (ord q) z (renamePoint _ z) hz
      (renamePoint_apply_apply _ z)]
    refine shift_eq_self hQ (isFlipPoint_weight p.2 _ z).1.1 (mem_compl.1 q.2) ?_
    rw [← name_place (X.order p) (coe_ne p q).symm, weight_name]
    exact hz

/-- The places after the flip respect the old gluing. -/
theorem fwdPiece_glueStep (a b : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t))
    (h : GlueStep T.side T.perm T.ideal a b) :
    X.fwdPiece ord hQ a.1 ⟨a.2.1, a.2.2.1⟩ = X.fwdPiece ord hQ b.1 ⟨b.2.1, b.2.2.1⟩ := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨t, z, hz⟩ := a
  obtain ⟨t', z', hz'⟩ := b
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h3
  have hb : (⟨z', hz'.1⟩ : stdSimplex ℝ (Fin 4)) = renamePoint (T.perm f) ⟨z, hz.1⟩ :=
    Subtype.ext h4
  rw [hb]
  replace h2 : ((⟨z, hz.1⟩ : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) (T.side (f, false)).2 = 0 := h2
  generalize (⟨z, hz.1⟩ : stdSimplex ℝ (Fin 4)) = u at h2 ⊢
  by_cases hin : X.IsInner (T.side (f, false))
  · obtain ⟨p, q, hne, he⟩ := hin
    obtain ⟨g1, g2⟩ := X.glue p q hne
    have hn := T.neighbourSide_side_false f
    have hp := T.gluingPerm_side_false f
    rw [he] at hn hp h2 ⊢
    dsimp only at hn hp h2 ⊢
    rw [g1] at hn
    rw [g2] at hp
    rw [← hn, fwdPiece_tet, fwdPiece_tet]
    refine congrArg (landing ord (X.newPiece ord)) (Subtype.ext (congrArg (shift hQ) ?_))
    exact (weight_corr (Subtype.coe_injective.ne hne) _ _ _ _ h2
      fun c => by rw [hp]; exact renamePoint_apply_apply _ _ c).symm
  · obtain ⟨y, φ, h₀⟩ := exists_corresp (ord := ord) hin
    obtain ⟨y', ψ, h₁⟩ := exists_corresp (ord := ord) h₀.not_isInner_neighbour
    obtain ⟨g1, g2⟩ := X.flipGluing_eq ord (.outer h₀ h₁)
    rw [T.neighbourSide_side_false f] at h₁
    rw [T.gluingPerm_side_false f] at g2
    have hzn : (renamePoint (T.perm f) u : Fin 4 → ℝ) (T.side (f, true)).2 = 0 := by
      rw [← T.perm_apex, renamePoint_apply_apply]
      exact h2
    rw [fwdPiece_corresp hQ h₀ _ h2, fwdPiece_corresp hQ h₁ _ hzn]
    refine Quot.sound ⟨y.2, ?_, congrArg Prod.fst g1, fun c => ?_⟩
    · show (renamePoint φ _ : Fin 4 → ℝ) y.2 = 0
      rw [← h₀.apex, renamePoint_apply_apply]
      exact h2
    · rw [g2]
      obtain ⟨d, rfl⟩ := φ.surjective c
      simp [Perm.mul_apply]

include hQ in
/-- The maps after the flip give a bijection from the glued space. -/
theorem flipMap_bijective :
    Function.Bijective (Quot.lift (fun w => X.flipMap ord hI hP w.1 w.2)
      (X.flipMap_glued ord hI hP) : (X.flipGluing ord).space → M) := by
  let G : M → (X.flipGluing ord).space := fun m => Quot.lift
    (fun a : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t) =>
      X.fwdPiece ord hQ a.1 ⟨a.2.1, a.2.2.1⟩)
    (X.fwdPiece_glueStep ord hQ) (T.homeo.symm m)
  have hG : ∀ t x, G (point T hI t x) = X.fwdPiece ord hQ t x := fun t x => by
    exact congrArg (Quot.lift _ (X.fwdPiece_glueStep ord hQ)) (T.homeo.symm_apply_apply _)
  refine Function.bijective_iff_has_inverse.2 ⟨G, ?_, fun m => ?_⟩
  · rintro ⟨t | q, x⟩
    · exact (hG t x).trans (X.fwdPiece_keep ord hQ t x)
    · show G (landing X.order (fun p => point T hI (X.tet p)) (backWeights ord hP q x)) = _
      obtain ⟨p, hp, hp0⟩ := (backWeights ord hP q x).2.2
      rw [landing_eq (X.agree_point hI) _ ⟨p, hp⟩ hp0, hG, fwdPiece_tet]
      refine landing_weight (X.agree_newPiece ord) _ q x ?_
      show shift hQ (weight p _ (piece p _ _ hp0)) = _
      rw [weight_piece, shift_congr (compl_compl P).symm hQ (by rwa [compl_compl])]
      exact shift_shift _ _ (isFlipPoint_weight q.2 (ord q) x)
  · obtain ⟨⟨t, z, hz⟩, hm⟩ := Quot.exists_rep (T.homeo.symm m)
    have hm' : point T hI t ⟨z, hz.1⟩ = m := by
      show T.homeo (Quot.mk _ _) = m
      exact (congrArg T.homeo hm).trans (T.homeo.apply_symm_apply m)
    rw [← hm', hG]
    by_cases ht : t ∈ Set.range X.tet
    · obtain ⟨p, rfl⟩ := ht
      rw [fwdPiece_tet]
      obtain ⟨q, hq, hq0⟩ := (X.fwdWeights hQ p ⟨z, hz.1⟩).2.2
      rw [landing_eq (X.agree_newPiece ord) _ ⟨q, hq⟩ hq0]
      refine landing_weight (X.agree_point hI) _ p _ ?_
      show shift (P := Pᶜ) _ (weight q _ (piece q _ _ hq0)) = _
      rw [weight_piece]
      exact shift_shift hQ _ (isFlipPoint_weight p.2 _ _)
    · exact congrArg (fun u => Quot.lift (fun w => X.flipMap ord hI hP w.1 w.2)
        (X.flipMap_glued ord hI hP) u) (X.fwdPiece_keep ord hQ ⟨t, ht⟩ ⟨z, hz.1⟩)

variable [T2Space M]

/-- The triangulation after the bistellar flip of a patch. -/
@[reducible]
def flipped : GluedTetrahedra M :=
  letI : Fintype X.NewTet := Fintype.ofFinite _
  triangulationOfGluing (X.flipGluing ord) (X.continuous_flipMap ord hI hP)
    (X.flipMap_glued ord hI hP) (X.flipMap_bijective ord hI hP hQ)

/-- The flipped triangulation has no ideal vertex. -/
theorem not_ideal_flipped (t : X.NewTet) (a : Fin 4) : ¬ (X.flipped ord hI hP hQ).ideal t a :=
  id

/-- The gluing of the flipped triangulation. -/
theorem glue_flipped {y y' : X.NewTet × Fin 4} {ρ : Perm (Fin 4)} (h : X.GlueTo ord y y' ρ) :
    (X.flipped ord hI hP hQ).neighbourSide y.1 y.2 = y' ∧
      (X.flipped ord hI hP hQ).gluingPerm y.1 y.2 = ρ := by
  let _ : Fintype X.NewTet := Fintype.ofFinite _
  obtain ⟨h1, h2⟩ := X.flipGluing_eq ord h
  exact ⟨(neighbourSide_triangulationOfGluing _ _).trans h1,
    (gluingPerm_triangulationOfGluing _ _).trans h2⟩

/-- The new tetrahedra form a patch at `Pᶜ`, at which the flip is undone. -/
@[reducible]
def reverse : Patch (X.flipped ord hI hP hQ) Pᶜ where
  tet := Sum.inr
  tet_injective := Sum.inr_injective
  order := ord
  glue q r h := X.glue_flipped ord hI hP hQ (.inner q r h)

end Patch

end SpineCalculus.Flip

end
