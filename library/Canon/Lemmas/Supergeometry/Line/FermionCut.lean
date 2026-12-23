import Canon.Lemmas.Supergeometry.Fock.PointChains
import Canon.Lemmas.Supergeometry.Line.FermionSpinors
import Canon.Lemmas.Supergeometry.Line.FermionVacua

/-!
# Spinors that are inserted at a cut

## Main results

* `Supermanifold.LineBordism.glue_vacuum`: spinors that are inserted at a cut before gluing are
  paired with the harmonic spinors on the closed components that arise.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism MovingFrame

variable {S S' : Supermanifold.{0}} (hS : S.IsPoint)

/-- The chain of a spinor in terms of frames at the points of the core. -/
theorem LineObject.CoreFrames.spinorChain_eq {Y : LineObject S} [Fintype Y.core.space]
    (P : Y.CoreFrames) (a : Y.Spinor) (s : (⊤ : Opens S.space)) : Y.spinorChain hS s.1 a =
      ∑ y, ((Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * P.coeff a y : ℝ) • .of ((P.frame y).piece s) := by
  have : Subsingleton (Fin (-1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨e, he, he'⟩ := Fock.Chain.exists_basis (LineObject.bijective_piece hS P.point_frame s)
  refine (e.sum_repr _).symm.trans (Finset.sum_congr rfl fun y _ => congrArg₂ (· • ·) ?_ (he y))
  exact (he' _ y).trans (coeff_spinorChain hS (b := ⟨(P.frame y).2.1 s, (P.frame y).2.2 s⟩)
    (P.point_frame y s) (P.isMultipleAt a y s) _)

theorem LineObject.CoreFrames.targetChain_sum {Y : LineObject S} [Fintype Y.core.space]
    (P : Y.CoreFrames) (a : Y.Spinor) (s : (⊤ : Opens S.space)) :
    ((Y.refl.pieces s.1).copies (-1)).targetChain (∑ y,
      ((Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * P.coeff a y : ℝ) • .of ((P.frame y).toPoint s)) =
        Y.spinorChain hS s.1 a := by
  rw [map_sum, P.spinorChain_eq hS]
  refine Finset.sum_congr rfl fun y _ => (map_smul _ _ _).trans (congrArg _ ?_)
  refine (Fock.Chain.map_of _ _ _).trans (congrArg Fock.Chain.of ?_)
  exact target_toPoint ((P.frame y).isImage_self (outgoing_refl_comp Y)) s

/-- The spinors on an object come from chains of points of its spin double cover. -/
theorem LineObject.CoreFrames.exists_chain {Y : LineObject S} (P : Y.CoreFrames) (a : Y.Spinor)
    (s : (⊤ : Opens S.space)) : ∃ c : Fock.Chain ((Y.points s.1).copies (-1)).Point,
      ((Y.refl.pieces s.1).copies (-1)).targetChain c = Y.spinorChain hS s.1 a ∧
        ∀ y, Fock.Chain.coeff ((P.frame y).toPoint s) c =
          (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * P.coeff a y := by
  have := Y.finite_core hS
  have := Fintype.ofFinite Y.core.space
  obtain ⟨b, hb, hb'⟩ := Fock.Chain.exists_basis (P.bijective_toPoint hS s)
  let v (y : Y.core.space) : ℝ := (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * P.coeff a y
  refine ⟨b.equivFun.symm v, (congrArg _ ?_).trans (P.targetChain_sum hS a s), fun y =>
    (hb' _ y).symm.trans (congrFun (b.equivFun.apply_symm_apply v) y)⟩
  exact (b.equivFun_symm_apply v).trans (Finset.sum_congr rfl fun y _ => congrArg _ (hb y))

/-- At the points of an object the functional of a spinor has twice the coefficients of its
restriction as values. -/
theorem LineObject.CoreFrames.vanishingEquiv_toPoint {Y Y₀ Y₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} (P : Y.CoreFrames) {i : Germ (range Y.incl) B.core}
    (hi : IsIsometricGerm (.id S) Y.toLineFamily B.family i) {a : B.closedSpinors} {a' : Y.Spinor}
    (h : (i.comp Y.inclGerm).IsPullback a.1 a'.1) (s : (⊤ : Opens S.space)) (y : Y.core.space) :
    (B.vanishingEquiv hS s.1 a).1 (.of (Fock.copy (-1) (spinMap hi s.1) ((P.frame y).toPoint s))) =
      2 * P.coeff a' y := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have hY := isIsometricGerm_ofSubset (Y := Y.toLineFamily) (core_refl Y).subset
  have hi' : IsIsometricGerm (.id S) _ _ (i.comp (.ofSubset (core_refl Y).subset)) := hi.comp hY
  have hq := exists_image_top hi' (P.frame y) s
  obtain ⟨q, hq⟩ := hq
  let f : B.fibreSpinors 1 s.1 := spinorEquiv (n := -1) ((2⁻¹ : ℝ) • (B.vanishingEquiv hS s.1 a).1)
  have hf (b : B.FibreFrame s.1) : b.1.HasCoefficient a.1 (f.1 (0, b)) := by
    obtain ⟨r, hr⟩ := Frame.exists_hasCoefficient (b := b.1) hS.2.1 a.2.1 trivial
    refine (congrArg (Frame.HasCoefficient b.1 a.1) ?_).mp hr
    refine Eq.symm ((congrArg (2⁻¹ * ·) (vanishingEquiv_toPiece hS hr (0 : Fin 1))).trans ?_)
    rw [inv_mul_cancel_left₀ two_ne_zero]
  have hv : 2⁻¹ * (B.vanishingEquiv hS s.1 a).1 (.of (q.piece s)) = P.coeff a' y :=
    (congrArg (fun f : Dual ℝ (Fock.Chain (B.Pieces (-1) s.1)) => f (.of (q.piece s)))
      (LinearEquiv.symm_apply_apply _ ((2⁻¹ : ℝ) • (B.vanishingEquiv hS s.1 a).1))).symm.trans
        ((hasValues_of_isPullback hS.2.1 hf h).apply_eq hS P hq)
  rw [← hv, mul_inv_cancel_left₀ two_ne_zero]
  refine congrArg (fun x => (B.vanishingEquiv hS s.1 a).1 (.of x)) (Eq.trans
    (congrArg (Sigma.mk (P.frame y).1) ?_) (hq.map_piece hi' s s.2))
  exact spinMap_spinMap (g := .id S) hi hY s.1 ((P.frame y).component s)

namespace LineBordism

open Fock (Chain)

variable {Y₀ Y₁ Y₂ : LineObject S} {B : LineBordism Y₀ Y₁} {s : S.space}

/-- The multiplication by a spinor on the outgoing object is the action of a chain of ends. -/
theorem glue_spinor {l₁ : Germ B.core B.core} {l₂ : Germ Y₁.refl.core B.core} (l : IsGluing l₁ l₂)
    (hl : l₁ = .id _) {a : Y₁.Spinor} {c : Chain ((Y₁.points s).copies (-1)).Point}
    (hc : ((Y₁.refl.pieces s).copies (-1)).targetChain c = Y₁.spinorChain hS s a)
    (z : B.Fock (-1) s) : (((flatCliffordTwist (-1)).glue l).onSections).app ⊤ (Y₁.fockSpinor hS s a)
      ((B.fockSystem (-1)).global hS s z) = (B.fockSystem (-1)).global hS s
        (((B.pieces s).copies (-1)).pieces.isEnds.act (((B.pieces s).copies (-1)).targetEnds c) z) := by
  refine (LocalSystem.Product.mul_global hS _ _ _).trans
    (congrArg ((B.fockSystem (-1)).global hS s) ?_)
  refine (congrArg (fun c => l.fock (-1) s (Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ c)) z)
    hc.symm).trans (((l.pieces s).copies (-1)).glue_targetChain ?_ c z)
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (spinMap_id _ hl s x)

/-- The same for the incoming object, up to the grading. -/
theorem glue_spinor_right {r₁ : Germ Y₀.refl.core B.core} {r₂ : Germ B.core B.core}
    (r : IsGluing r₁ r₂) (hr : r₂ = .id _) {a : Y₀.Spinor}
    {c : Chain ((Y₀.points s).copies (-1)).Point}
    (hc : ((Y₀.refl.pieces s).copies (-1)).targetChain c = Y₀.spinorChain hS s a)
    (z : B.Fock (-1) s) : (((flatCliffordTwist (-1)).glue r).onSections).app ⊤
      ((B.fockSystem (-1)).global hS s z) (Y₀.fockSpinor hS s a) = (B.fockSystem (-1)).global hS s
        (((B.pieces s).copies (-1)).pieces.isEnds.act (((B.pieces s).copies (-1)).sourceEnds c)
          (((B.pieces s).copies (-1)).pieces.parity z)) := by
  refine (LocalSystem.Product.mul_global hS _ _ _).trans
    (congrArg ((B.fockSystem (-1)).global hS s) ?_)
  refine (congrArg (fun c => r.fock (-1) s z (Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ c)))
    hc.symm).trans (((r.pieces s).copies (-1)).glue_sourceChain ?_ c z)
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (spinMap_id _ hr s x)

/-- The anticommutators of spinors. -/
theorem glue_spinor_add_swap {Y : LineObject S} {m₁ m₂ : Germ Y.refl.core Y.refl.core}
    (m : IsGluing m₁ m₂) (hm : m₁ = .id _) {a a' : Y.Spinor}
    {c c' : Chain ((Y.points s).copies (-1)).Point}
    (hc : ((Y.refl.pieces s).copies (-1)).targetChain c = Y.spinorChain hS s a)
    (hc' : ((Y.refl.pieces s).copies (-1)).targetChain c' = Y.spinorChain hS s a')
    {f : Dual ℝ (Chain ((Y.points s).copies (-1)).Point)}
    (hf : ∀ q, f (.of q) = -2 * ((Y.points s).copies (-1)).sign q * Chain.coeff q c') :
    (((flatCliffordTwist (-1)).glue m).onSections).app ⊤ (Y.fockSpinor hS s a) (Y.fockSpinor hS s a') +
      (((flatCliffordTwist (-1)).glue m).onSections).app ⊤ (Y.fockSpinor hS s a') (Y.fockSpinor hS s a) =
        f c • (Y.refl.fockSystem (-1)).global hS s (fockOne (-1) Y s) := by
  have h := ((m.pieces s).copies (-1)).glue_targetChain_add_swap (by
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (spinMap_id _ hm s x)) hf c
  rw [hc, hc', add_comm] at h
  refine (congrArg₂ (· + ·) (LocalSystem.Product.mul_global hS _ _ _)
    (LocalSystem.Product.mul_global hS _ _ _)).trans ((map_add _ _ _).symm.trans ?_)
  exact (congrArg ((Y.refl.fockSystem (-1)).global hS s) h).trans (map_smul _ _ _)

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {D : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core D.core} {g₂ : Germ B₂.core D.core}

attribute [local instance] Fock.sumNeg in
/-- The functional of a spinor on a glued bordism, at the points where it is cut. -/
theorem vanishingEquiv_targetChain (g : IsGluing g₁ g₂) (P : Y₁.CoreFrames) {a : D.closedSpinors}
    {a' : Y₁.Spinor} (h : (g₁.comp (B₁.outgoing.comp Y₁.inclGerm)).IsPullback a.1 a'.1)
    {s : (⊤ : Opens S.space)} {c : Chain ((Y₁.points s.1).copies (-1)).Point}
    (hc : ∀ y, Chain.coeff ((P.frame y).toPoint s) c =
      (Y₁.direction ⟨Y₁.incl y, y, rfl⟩ : ℤ) * P.coeff a' y) (q) :
    (D.vanishingEquiv hS s.1 a).1 (Chain.map _ ((g.pieces s.1).copies (-1)).right_neg
      (((B₁.pieces s.1).copies (-1)).targetChain (.of q))) =
        -2 * ((Y₁.points s.1).copies (-1)).sign q * Chain.coeff q c := by
  let F := (D.vanishingEquiv hS s.1 a).1 ∘ₗ Chain.map _ ((g.pieces s.1).copies (-1)).right_neg ∘ₗ
    ((B₁.pieces s.1).copies (-1)).targetChain
  have key (y : Y₁.core.space) : F (.of ((P.frame y).toPoint s)) =
      -2 * ((Y₁.points s.1).copies (-1)).sign ((P.frame y).toPoint s) *
        Chain.coeff ((P.frame y).toPoint s) c := by
    have hi : IsIsometricGerm (.id S) _ _ (g₁.comp B₁.outgoing) :=
      g.1.1.comp B₁.isIsometric_outgoing
    have h₁ := P.vanishingEquiv_toPoint hS hi ((Germ.comp_assoc _ _ _).symm ▸ h) s y
    have h₂ : Chain.map _ ((g.pieces s.1).copies (-1)).right_neg
        (((B₁.pieces s.1).copies (-1)).targetChain (.of ((P.frame y).toPoint s))) =
          .of (Fock.copy (-1) (spinMap hi s.1) ((P.frame y).toPoint s)) :=
      (congrArg _ (Chain.map_of _ _ _)).trans ((Chain.map_of _ _ _).trans (congrArg Chain.of
        (congrArg (Sigma.mk _) (spinMap_spinMap (g := .id S) g.1.1 B₁.isIsometric_outgoing s.1
          ((P.frame y).toPoint s).2))))
    refine (congrArg (D.vanishingEquiv hS s.1 a).1 h₂).trans (h₁.trans ?_)
    rw [hc, sign_toPoint (P.point_frame y s)]
    rcases Int.units_eq_one_or (Y₁.direction ⟨Y₁.incl y, y, rfl⟩) with h | h <;> simp [h]
  obtain ⟨y | y, rfl⟩ := (P.bijective_toPoint hS s).2 q
  · exact key y
  · have hn : ((Y₁.points s.1).copies (-1)).sign (-(P.frame y).toPoint s) = _ :=
      ((Y₁.refl.pieces s.1).copies (-1)).isEnds.sign_neg (.inr ((P.frame y).toPoint s))
    refine (congrArg F (Chain.of_neg _)).trans ((map_neg F _).trans ((congrArg Neg.neg
      (key y)).trans ?_))
    rw [Sum.elim_inr, Chain.coeff_neg, hn]
    exact (mul_neg _ _).symm

variable (B) in
theorem vacuum_zero (s : S.space) (h : Module.rank ℝ B.closedSpinors = (0 : ℕ)) :
    B.vacuum hS s h (.constOfIsEmpty ℝ _ _ 1) =
      (B.fockSystem (-1)).global hS s (Fock.Pieces.toSpace _ 1) :=
  congrArg ((B.fockSystem (-1)).global hS s)
    ((Fock.Pieces.ofForm_const _ h 1).trans (one_smul ℝ _))

/-- Spinors that are inserted at the cut before gluing are paired with the harmonic spinors on the
closed components that arise. -/
theorem glue_vacuum (g : IsGluing g₁ g₂) {l₁ : Germ B₁.core B₁.core}
    {l₂ : Germ Y₁.refl.core B₁.core} (l : IsGluing l₁ l₂) (hl : l₁ = .id _)
    {m₁ m₂ : Germ Y₁.refl.core Y₁.refl.core} (m : IsGluing m₁ m₂) (hm : m₁ = .id _)
    (s : (⊤ : Opens S.space)) {k : ℕ} (h₁ : Module.rank ℝ B₁.closedSpinors = (0 : ℕ))
    (h₂ : Module.rank ℝ B₂.closedSpinors = (0 : ℕ)) (hk : Module.rank ℝ D.closedSpinors = k)
    (b : Fin k → Y₁.Spinor) {d : D.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ}
    (hd : ∀ (a : Fin k → D.closedSpinors) (a' : Fin k → Y₁.Spinor) (M : Matrix (Fin k) (Fin k) ℝ),
      (∀ i, (g₁.comp (B₁.outgoing.comp Y₁.inclGerm)).IsPullback (a i).1 (a' i).1) →
      (∀ i j, (((flatCliffordTwist (-1)).glue m).onSections).app ⊤ (Y₁.fockSpinor hS s (b i))
          (Y₁.fockSpinor hS s (a' j)) + (((flatCliffordTwist (-1)).glue m).onSections).app ⊤
            (Y₁.fockSpinor hS s (a' j)) (Y₁.fockSpinor hS s (b i)) =
              M i j • (Y₁.refl.fockSystem (-1)).global hS s.1 (fockOne (-1) Y₁ s)) →
          d a = M.det) :
    (((flatCliffordTwist (-1)).glue g).onSections).app ⊤
      (B₂.vacuum hS s h₂ (.constOfIsEmpty ℝ _ _ 1)) ((List.ofFn b).foldr
        (fun x y => (((flatCliffordTwist (-1)).glue l).onSections).app ⊤ (Y₁.fockSpinor hS s x) y)
          (B₁.vacuum hS s h₁ (.constOfIsEmpty ℝ _ _ 1))) = D.vacuum hS s hk d := by
  obtain ⟨P⟩ := Y₁.nonempty_coreFrames hS
  choose c hc hc' using fun x => P.exists_chain hS x s
  let u x := ((B₁.pieces s.1).copies (-1)).targetEnds (c x)
  have hf : (List.ofFn b).foldr (fun x y =>
      (((flatCliffordTwist (-1)).glue l).onSections).app ⊤ (Y₁.fockSpinor hS s x) y)
        (B₁.vacuum hS s h₁ (.constOfIsEmpty ℝ _ _ 1)) = (B₁.fockSystem (-1)).global hS s.1
          ((List.ofFn fun i => u (b i)).foldr (fun u z =>
            ((B₁.pieces s.1).copies (-1)).pieces.isEnds.act u z) (Fock.Pieces.toSpace _ 1)) := by
    refine (congrArg (List.foldr _ · _) (B₁.vacuum_zero hS s.1 h₁)).trans ?_
    refine (List.foldr_hom ((B₁.fockSystem (-1)).global hS s.1)
      (g₁ := fun x z => ((B₁.pieces s.1).copies (-1)).pieces.isEnds.act (u x) z) fun x z =>
        glue_spinor hS l hl (hc x) z).trans (congrArg ((B₁.fockSystem (-1)).global hS s.1) ?_)
    exact (List.foldr_map (f := u) (g := fun u z =>
      ((B₁.pieces s.1).copies (-1)).pieces.isEnds.act u z)).symm.trans
        (congrArg (List.foldr _ _) List.map_ofFn)
  refine (congrArg₂ (fun x y => (((flatCliffordTwist (-1)).glue g).onSections).app ⊤ x y)
    (B₂.vacuum_zero hS s.1 h₂) hf).trans ((LocalSystem.Product.mul_global hS _ _ _).trans
      (congrArg ((D.fockSystem (-1)).global hS s.1)
        (((g.pieces s.1).copies (-1)).glue_foldr_act _ fun a => ?_)))
  choose a' ha' using fun i => Y₁.exists_isPullback_spinor (g₁.comp B₁.outgoing)
    (U := ⊤) (fun _ _ => trivial) (a i).2.1.1
  replace ha' i : (g₁.comp (B₁.outgoing.comp Y₁.inclGerm)).IsPullback (a i).1 (a' i).1 :=
    Germ.comp_assoc _ _ _ ▸ ha' i
  refine (hd a a' (.of fun i j => (D.vanishingEquiv hS s.1 (a j)).1 (Chain.map _
    ((g.pieces s.1).copies (-1)).right_neg (((B₁.pieces s.1).copies (-1)).targetChain (c (b i)))))
      ha' fun i j => ?_).trans ((Matrix.det_transpose _).symm.trans (congrArg Matrix.det
        (Matrix.ext fun i j => ?_)))
  · exact glue_spinor_add_swap hS m hm (hc (b i)) (hc (a' j)) (f := (D.vanishingEquiv hS s.1 (a j)).1 ∘ₗ
      Chain.map _ ((g.pieces s.1).copies (-1)).right_neg ∘ₗ
        ((B₁.pieces s.1).copies (-1)).targetChain)
          (vanishingEquiv_targetChain hS g P (ha' j) (hc' (a' j)))
  · exact congrArg (fun x => (D.vanishingEquiv hS s.1 (a i)).1 (Chain.map _
      ((g.pieces s.1).copies (-1)).right_neg x))
        (((B₁.pieces s.1).copies (-1)).fst_pair_targetEnds (c (b j))).symm


end LineBordism

end Supermanifold

end
