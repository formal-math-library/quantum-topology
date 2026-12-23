import Canon.Lemmas.Supergeometry.Line.EndAction
import Canon.Lemmas.Supergeometry.Line.FockAction
import Canon.Lemmas.Supergeometry.Line.VanishingSpinors

/-!
# The Fock modules of the free fermions

Over a point the twist of degree `-1` takes an object to the Clifford algebra of the spinors on its
core, and a bordism to its Fock module.

## Main definitions

* `Supermanifold.LineObject.CoreFrames Y`: frames at the points of the core of the object `Y`.

## Main results

* `Supermanifold.LineBordism.isBoundaryValue_iff`: the boundary values of harmonic spinors, in terms
  of the components of the spin double cover.
* `Supermanifold.FreeFermions.exists_isFockModule`: the twist of degree `-1`.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over MovingFrame

variable {S : Supermanifold.{0}}

/-- Frames at the points of the core of an object over a point, with the coefficients of the spinors
on the core. -/
structure LineObject.CoreFrames (Y : LineObject S) where
  /-- The frames. -/
  frame : Y.core.space → Y.refl.MovingFrame (-1 : ℤ).natAbs ⊤
  point_frame : ∀ y s, ((frame y).2.1 s).point.1 = Y.incl y
  /-- The coefficients of a spinor in the frames. -/
  coeff : Y.Spinor ≃ₗ[ℝ] (Y.core.space → ℝ)
  isMultipleAt : ∀ a y s, IsMultipleAt a.1 (Y.incl.pullback _ ((frame y).2.1 s).2.1.1.coords.odd) y
    ((((frame y).2.1 s).1 : ℤ) * coeff a y)

theorem LineObject.nonempty_coreFrames (hS : S.IsPoint) (Y : LineObject S) :
    Nonempty Y.CoreFrames := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  let s : (⊤ : Opens S.space) := ⟨hS.2.2.some.default, trivial⟩
  obtain ⟨p, hp⟩ := LineObject.exists_frames hS Y (0 : Fin 1)
  have h := Y.exists_coordinates hS (c := fun y => ((p y).2.1 s).2.1.1)
    (fun y => ((p y).2.1 s).2.1.2) fun y => hp y s ▸ ((p y).2.1 s).2.2.2
  obtain ⟨r, hr, -⟩ := h
  refine ⟨p, hp, r.trans (.piCongrRight fun y => DistribMulAction.toLinearEquiv ℝ ℝ
    ((p y).2.1 s).1), fun a y t => ?_⟩
  obtain rfl := Subsingleton.elim s t
  refine (congrArg (IsMultipleAt _ _ y) ?_).mp (hr a y)
  change _ = ((((p y).2.1 s).1 : ℤ) : ℝ) * ((((p y).2.1 s).1 : ℤ) • r a y)
  rw [zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]

/-- The frames belong to all points of the spin double cover of the core, one in each pair. -/
theorem LineObject.CoreFrames.bijective_toPoint (hS : S.IsPoint) {Y : LineObject S}
    (P : Y.CoreFrames) (s : (⊤ : Opens S.space)) : Function.Bijective
      (Sum.elim (fun y => (P.frame y).toPoint s) fun y => -(P.frame y).toPoint s) := by
  have := Y.finite_core hS
  have : Subsingleton (Fin (-1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  have hi := isIsometricGerm_ofSubset (Y := Y.toLineFamily) (core_refl Y).subset
  have hy y : (Spin.map hi ((P.frame y).2.1 s).toSpin).point.1 = Y.incl y :=
    (congrArg Subtype.val ((P.frame y).2.1 s).point_toSpin).trans (P.point_frame y s)
  refine Fock.bijective_sigma (LineFamily.bijective_mk (b := fun y =>
    ⟨Spin.map hi ((P.frame y).2.1 s).toSpin, Frame.proj_toSpin ((P.frame y).2.2 s)⟩)
      ⟨fun y z e => ?_, fun x => ?_⟩) fun y => (P.frame y).1
  · exact Y.isEmbedding_incl.1.injective ((hy y).symm.trans ((congrArg Subtype.val e).trans (hy z)))
  · exact x.2.imp fun y e => Subtype.ext ((hy y).trans e)

namespace LineBordism

variable {Y Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {s : (⊤ : Opens S.space)}

/-- The values of a harmonic spinor at an end are its coefficients in the images of the frames. -/
theorem HasValues.apply_eq (hS : S.IsPoint) (P : Y.CoreFrames) {f : B.fibreSpinors 1 s.1}
    {i : Germ Y.refl.core B.core} {a : Y.Spinor} (h : HasValues f i a) {y : Y.core.space}
    {q : B.MovingFrame (-1 : ℤ).natAbs ⊤} (hq : IsImage (.id S) i (P.frame y) q) :
    (spinorEquiv (n := -1)).symm f (.of (q.piece s)) = P.coeff a y := by
  let p := (P.frame y).2.1 s
  have hp : p.point.1 = Y.incl y := P.point_frame y s
  have h₁ := (Y.existsUnique_isMultipleAt hS p.2.1.2 (hp ▸ p.2.2.2) a).unique
    (h y p ⟨q.2.1 s, q.2.2 s⟩ hp (hq.2 s s rfl)) (P.isMultipleAt a y s)
  have h₂ := congrFun (congrArg Subtype.val ((spinorEquiv (n := -1)).apply_symm_apply f))
    (q.1, ⟨q.2.1 s, q.2.2 s⟩)
  exact h₂.trans ((congrArg (fun i => f.1 (i, ⟨q.2.1 s, q.2.2 s⟩))
    (Subsingleton.elim (α := Fin 1) _ _)).trans
      (mul_left_cancel₀ (Int.cast_ne_zero.2 p.1.ne_zero) h₁))

theorem exists_image_top [Subsingleton S.space] {i : Germ Y.refl.core B.core}
    (hi : IsIsometricGerm (.id S) Y.refl.family B.family i) {k : ℕ} (p : Y.refl.MovingFrame k ⊤)
    (s : (⊤ : Opens S.space)) : ∃ q : B.MovingFrame k ⊤, IsImage (.id S) i p q := by
  have h := exists_image hi p s
  obtain ⟨N, hN, q, hs, hq⟩ := h
  obtain rfl : N = ⊤ := top_unique fun t _ => Subsingleton.elim s.1 t ▸ hs
  exact ⟨q, hq⟩

variable (hS : S.IsPoint) (P₀ : Y₀.CoreFrames) (P₁ : Y₁.CoreFrames)

include hS

/-- The boundary values of harmonic spinors are those of the functionals on the components of the
spin double cover. -/
theorem isBoundaryValue_iff {a₁ : Y₁.Spinor} {a₀ : Y₀.Spinor} :
    B.IsBoundaryValue a₁ a₀ ↔ ∃ f : Dual ℝ (Fock.Chain (B.Pieces (-1) s.1)),
      (∀ y, f (.of (((B.pieces s.1).copies (-1)).source ((P₀.frame y).toPoint s))) =
        P₀.coeff a₀ y) ∧ ∀ y, f (.of (((B.pieces s.1).copies (-1)).target
          ((P₁.frame y).toPoint s))) = P₁.coeff a₁ y := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have k₀ {f : B.fibreSpinors 1 s.1} {a₀ : Y₀.Spinor}
      (h : HasValues f (B.incoming.comp (.ofSubset (core_refl Y₀).subset)) a₀) (y) :
      (spinorEquiv (n := -1)).symm f (.of (((B.pieces s.1).copies (-1)).source
        ((P₀.frame y).toPoint s))) = P₀.coeff a₀ y := by
    obtain ⟨q, hq⟩ := exists_image_top (B := B) (B.isIsometric_incoming.comp
      (isIsometricGerm_ofSubset (Y := Y₀.toLineFamily) (core_refl Y₀).subset)) (P₀.frame y) s
    exact source_toPoint hq s ▸ h.apply_eq hS P₀ hq
  have k₁ {f : B.fibreSpinors 1 s.1} {a₁ : Y₁.Spinor}
      (h : HasValues f (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) a₁) (y) :
      (spinorEquiv (n := -1)).symm f (.of (((B.pieces s.1).copies (-1)).target
        ((P₁.frame y).toPoint s))) = P₁.coeff a₁ y := by
    obtain ⟨q, hq⟩ := exists_image_top (B := B) (B.isIsometric_outgoing.comp
      (isIsometricGerm_ofSubset (Y := Y₁.toLineFamily) (core_refl Y₁).subset)) (P₁.frame y) s
    exact target_toPoint hq s ▸ h.apply_eq hS P₁ hq
  refine ⟨fun h => ?_, fun ⟨f, hf₀, hf₁⟩ => ?_⟩
  · obtain ⟨f, hf₁, hf₀⟩ := h.exists_hasValues hS s.1
    exact ⟨_, k₀ hf₀, k₁ hf₁⟩
  · have h := exists_isBoundaryValue hS (spinorEquiv (n := -1) f)
    obtain ⟨b₁, b₀, h, hb₁, hb₀⟩ := h
    obtain rfl : b₀ = a₀ := P₀.coeff.injective (funext fun y => (k₀ hb₀ y).symm.trans
      ((congrArg (fun f : Dual ℝ _ => f _) (LinearEquiv.symm_apply_apply _ f)).trans (hf₀ y)))
    obtain rfl : b₁ = a₁ := P₁.coeff.injective (funext fun y => (k₁ hb₁ y).symm.trans
      ((congrArg (fun f : Dual ℝ _ => f _) (LinearEquiv.symm_apply_apply _ f)).trans (hf₁ y)))
    exact h

/-- The spinors on both ends of a bordism, as chains of points of their spin double covers. -/
theorem exists_endEquiv [Fintype Y₀.core.space] [Fintype Y₁.core.space] :
    ∃ C : (Y₁.Spinor × Y₀.Spinor) ≃ₗ[ℝ] Fock.Chain ((B.pieces s.1).copies (-1)).pieces.End,
      (∀ a, C a = ∑ y, ((Y₁.direction ⟨_, y, rfl⟩ : ℤ) * P₁.coeff a.1 y : ℝ) •
        .of (.inr ((P₁.frame y).toPoint s)) + ∑ y, ((Y₀.direction ⟨_, y, rfl⟩ : ℤ) *
          P₀.coeff a.2 y : ℝ) • .of (.inl ((P₀.frame y).toPoint s))) ∧
        ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ ↔
          (((B.pieces s.1).copies (-1)).pieces.isEnds.pair (C (a₁, -a₀))).1 = 0 := by
  let E := ((B.pieces s.1).copies (-1)).pieces
  let e : Y₀.core.space ⊕ Y₁.core.space → E.End :=
    Sum.map (fun y => (P₀.frame y).toPoint s) fun y => (P₁.frame y).toPoint s
  have he : Function.Bijective (Sum.elim e fun i => -e i) :=
    Fock.bijective_sumMap (P₀.bijective_toPoint hS s) (P₁.bijective_toPoint hS s)
  obtain ⟨b, hb, hb'⟩ := Fock.Chain.exists_basis he
  let ε : Y₀.core.space ⊕ Y₁.core.space → ℤˣ :=
    Sum.elim (fun y => Y₀.direction ⟨_, y, rfl⟩) fun y => Y₁.direction ⟨_, y, rfl⟩
  let R := ((LinearEquiv.prodComm ℝ _ _).trans (P₀.coeff.prodCongr P₁.coeff)).trans
    (LinearEquiv.sumArrowLequivProdArrow Y₀.core.space Y₁.core.space ℝ ℝ).symm
  let C := (R.trans (.piCongrRight fun i => DistribMulAction.toLinearEquiv ℝ ℝ (ε i))).trans
    b.equivFun.symm
  have hC a i : b.repr (C a) i = (ε i : ℤ) * R a i :=
    (congrFun (b.equivFun.apply_symm_apply _) i).trans (zsmul_eq_mul _ _)
  refine ⟨C, fun a => ?_, fun a₁ a₀ => ?_⟩
  · refine (b.sum_repr (C a)).symm.trans ((Fintype.sum_sum_type _).trans ((add_comm _ _).trans ?_))
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => congrArg₂ (· • ·) (hC _ _) (hb _))
      (Finset.sum_congr rfl fun y _ => congrArg₂ (· • ·) (hC _ _) (hb _))
  have hu (u : ℤˣ) (x : ℝ) : ((u : ℤ) : ℝ) * ((u : ℤ) * x) = x := by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hτ i : E.sign (e i) * Fock.Chain.coeff (e i) (C (a₁, -a₀)) =
      -Sum.elim (P₀.coeff a₀) (P₁.coeff a₁) i := by
    refine (congrArg (_ * ·) ((hb' _ i).symm.trans (hC _ i))).trans ?_
    rcases i with y | y
    · have e₁ : E.sign (e (.inl y)) = -(((-1 : ℤ).sign : ℝ) * Y₀.direction ⟨_, y, rfl⟩) :=
        congrArg Neg.neg (sign_toPoint (P₀.point_frame y s))
      have e₂ : R (a₁, -a₀) (.inl y) = -P₀.coeff a₀ y := congrFun (map_neg P₀.coeff a₀) y
      rw [e₁, e₂]
      simpa [ε] using hu (Y₀.direction ⟨_, y, rfl⟩) (P₀.coeff a₀ y)
    · have e₁ : E.sign (e (.inr y)) = ((-1 : ℤ).sign : ℝ) * Y₁.direction ⟨_, y, rfl⟩ :=
        sign_toPoint (P₁.point_frame y s)
      have e₂ : R (a₁, -a₀) (.inr y) = P₁.coeff a₁ y := rfl
      rw [e₁, e₂]
      simpa [ε] using hu (Y₁.direction ⟨_, y, rfl⟩) (P₁.coeff a₁ y)
  rw [isBoundaryValue_iff (s := s) hS P₀ P₁, Fock.IsEnds.fst_pair_eq_zero_iff]
  refine ⟨fun ⟨f, hf₀, hf₁⟩ => ?_, fun ⟨f, hf⟩ => ⟨(-2⁻¹ : ℝ) • f, fun y => ?_, fun y => ?_⟩⟩
  · have hf i : ((-2 : ℝ) • f) (.of (E.piece (e i))) =
        2 * E.sign (e i) * Fock.Chain.coeff (e i) (C (a₁, -a₀)) := by
      have hf : f (.of (E.piece (e i))) = Sum.elim (P₀.coeff a₀) (P₁.coeff a₁) i := by
        rcases i with y | y
        exacts [hf₀ y, hf₁ y]
      refine (congrArg (-2 * ·) hf).trans ?_
      linear_combination -2 * hτ i
    refine ⟨(-2 : ℝ) • f, fun i => ?_⟩
    obtain ⟨i | i, rfl⟩ := he.2 i
    · exact hf i
    · change ((-2 : ℝ) • f) (.of (E.piece (-e i))) =
        2 * E.sign (-e i) * Fock.Chain.coeff (-e i) (C (a₁, -a₀))
      rw [E.isEnds.map_neg, E.isEnds.sign_neg, Fock.Chain.of_neg, Fock.Chain.coeff_neg, map_neg, hf,
        LinearMap.neg_apply, mul_neg]
  · refine (congrArg (-2⁻¹ * ·) (hf (e (.inl y)))).trans ?_
    have := hτ (.inl y)
    rw [Sum.elim_inl] at this
    linear_combination -this
  · refine (congrArg (-2⁻¹ * ·) (hf (e (.inr y)))).trans ?_
    have := hτ (.inr y)
    rw [Sum.elim_inr] at this
    linear_combination -this

end LineBordism

variable {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}

variable (T) in
/-- The sections on a bordism are a bimodule over the algebras of its ends. -/
theorem LineTwist.isBimodule {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁) :
    IsBimodule ((T.glue (.reflRight (refl A₀))).app ⊤) (T.one A₀)
      ((T.glue (.reflRight (refl A₁))).app ⊤) (T.one A₁) ((T.glue (.reflRight B)).app ⊤)
        ((T.glue (.reflLeft B)).app ⊤) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun a b x => (T.glue_reflRight_assoc B a b x).symm,
    fun x a b => (T.glue_reflLeft_assoc B x a b).symm, fun a x b =>
      T.glue_assoc (.reflLeft B) (.reflRight B) (.reflRight B) (.reflLeft B) (Germ.id_comp _) rfl
        (Germ.id_comp _).symm ⊤ b x a⟩
  · exact (congrArg (fun e => (T.glue (.reflRight B)).app ⊤ e x)
      ((T.obj (refl A₁)).restrict_refl ⊤ _).symm).trans (T.one_glue (.reflRight B) rfl ⊤ x)
  · exact (congrArg ((T.glue (.reflLeft B)).app ⊤ x)
      ((T.obj (refl A₀)).restrict_refl ⊤ _).symm).trans (T.glue_one (.reflLeft B) rfl ⊤ x)

namespace FreeFermions

theorem isFockModule_of_coreFrames (hS : S.IsPoint) (F : FreeFermions (-1) T)
    {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁) (P₀ : A₀.1.CoreFrames)
    (P₁ : A₁.1.CoreFrames) {j₀ : A₀.1.Spinor →ₗ[ℝ] (T.obj (refl A₀)).sections ⊤}
    (h₀ : A₀.1.IsCliffordAlgebra ((T.glue (.reflRight (refl A₀))).app ⊤) (T.one A₀) j₀)
    (hj₀ : ∀ a, j₀ a = ∑ᶠ y, ((A₀.1.direction ⟨A₀.1.incl y, y, rfl⟩ : ℤ) * P₀.coeff a y) •
      F.insert (refl A₀) [P₀.frame y]) {j₁ : A₁.1.Spinor →ₗ[ℝ] (T.obj (refl A₁)).sections ⊤}
    (h₁ : A₁.1.IsCliffordAlgebra ((T.glue (.reflRight (refl A₁))).app ⊤) (T.one A₁) j₁)
    (hj₁ : ∀ a, j₁ a = ∑ᶠ y, ((A₁.1.direction ⟨A₁.1.incl y, y, rfl⟩ : ℤ) * P₁.coeff a y) •
      F.insert (refl A₁) [P₁.frame y]) {s : (⊤ : Opens S.space)}
    {Φ : B.Fock (-1) s.1 ≃ₗ[ℝ] (T.obj B).sections ⊤} (hΦ : ∀ L, Φ (wedge L s) = F.insert B L)
    (e : B.closedSpinors ≃ₗ[ℝ] Fock.vanishing ((B.pieces s.1).copies (-1)).pieces.piece) {k : ℕ}
    (hk : Module.rank ℝ B.closedSpinors = k) :
    B.IsFockModule ((T.glue (.reflRight (refl A₀))).app ⊤) (T.one A₀) j₀
      ((T.glue (.reflRight (refl A₁))).app ⊤) (T.one A₁) j₁ ((T.glue (.reflRight B)).app ⊤)
        ((T.glue (.reflLeft B)).app ⊤) (Φ.toLinearMap ∘ₗ Fock.Pieces.ofForm e hk) := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have := A₀.1.finite_core hS
  have := A₁.1.finite_core hS
  have := Fintype.ofFinite A₀.1.core.space
  have := Fintype.ofFinite A₁.1.core.space
  have hC := exists_endEquiv (B := B.toLineBordism) (s := s) hS P₀ P₁
  obtain ⟨C, hC, hB⟩ := hC
  let A := ((B.pieces s.1).copies (-1)).pieces
  refine isFockModule_of_act (A := A) (C := C) (Φ := Φ) (fun a z => ?_) h₀ h₁ (T.isBimodule B) hB e
    hk
  rw [hC, hj₁, hj₀, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact F.map_act B (Φ := Φ.toLinearMap) hΦ P₀.point_frame P₁.point_frame _ _ z

/-- Over a point the twist of degree `-1` takes a bordism to its Fock module. -/
theorem exists_isFockModule (hS : S.IsPoint) (F : FreeFermions (-1) T) :
    ∃ j : ∀ A : LineObject.ToPoint S, A.1.Spinor →ₗ[ℝ] (T.obj (refl A)).sections ⊤,
      ∀ {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁), ∃ k v,
        B.IsFockModule ((T.glue (.reflRight (refl A₀))).app ⊤) (T.one A₀) (j A₀)
          ((T.glue (.reflRight (refl A₁))).app ⊤) (T.one A₁) (j A₁)
            ((T.glue (.reflRight B)).app ⊤) ((T.glue (.reflLeft B)).app ⊤) (k := k) v := by
  let P (A : LineObject.ToPoint S) := (A.1.nonempty_coreFrames hS).some
  choose j hj hj' using fun A : LineObject.ToPoint S =>
    F.exists_isCliffordAlgebra hS (m := .reflRight (refl A)) rfl (P A).point_frame
  refine ⟨j, fun {A₀ A₁} B => ?_⟩
  obtain ⟨Φ, hΦ⟩ := F.exists_fockEquiv B hS ⟨hS.2.2.some.default, trivial⟩
  let e := B.toLineBordism.vanishingEquiv hS hS.2.2.some.default
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 (Module.rank_lt_aleph0 ℝ
    (Fock.vanishing ((B.pieces hS.2.2.some.default).copies (-1)).pieces.piece))
  exact ⟨k, _, isFockModule_of_coreFrames hS F B (P A₀) (P A₁) (hj A₀)
    (fun a => hj' A₀ a _ ((P A₀).isMultipleAt a)) (hj A₁)
      (fun a => hj' A₁ a _ ((P A₁).isMultipleAt a)) hΦ e (e.rank_eq.trans hk)⟩

end FreeFermions

end Supermanifold

end
