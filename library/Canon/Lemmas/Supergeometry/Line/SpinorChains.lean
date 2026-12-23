import Canon.Lemmas.FurtherNotions.FermionTwist.PointSpinors
import Canon.Lemmas.Supergeometry.Line.FermionFockModule

/-!
# Spinors on an object as chains

-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism

variable {S S' : Supermanifold.{0}} {f : Hom S' S}

/-- A frame has an image under the germ of an isometry. -/
theorem LineFamily.Frame.exists_isImage {Y' : LineFamily S'} {Y : LineFamily S}
    {A' : Set Y'.total.space} {A : Set Y.total.space} {φ : Germ A' A}
    (hφ : IsIsometricGerm f Y' Y φ) (b : Y'.Frame A') : ∃ c : Y.Frame A, IsImage φ b c :=
  (surjective_toSpin (Spin.map hφ b.toSpin)).imp fun _ h => (isImage_iff hφ).2 h.symm

namespace LineObject

variable {Y : LineObject S} {Y' : LineObject S'}

/-- The restriction of a spinor to the core of an object has the same coefficient in a frame. -/
theorem isMultipleAt_of_isImage (hS' : S'.IsPoint) {φ : LineBordism.Map f Y'.refl Y.refl}
    {U : Opens Y.total.space} {ψ : Y.total.functions U} {a : Y'.Spinor}
    (ha : (φ.onSource.germ.comp Y'.inclGerm).IsPullback ψ a.1) {b : Y'.refl.family.Frame Y'.refl.core}
    {c : Y.refl.family.Frame Y.refl.core} (h : Frame.IsImage φ.onFamily b c) {r : ℝ}
    (hr : c.HasCoefficient ψ r) {y : Y'.core.space} (hy : b.point.1 = Y'.incl y) :
    IsMultipleAt a.1 (Y'.incl.pullback _ b.2.1.1.coords.odd) y ((b.1 : ℤ) * r) := by
  have : Subsingleton S'.space := hS'.2.2.elim fun _ => inferInstance
  refine h.isMultipleAt hS'.2.1 (g := Y'.incl) (fun t => (core_refl Y').superset ⟨t, rfl⟩)
    (hg' := ⟨fun _ _ => trivial, ?_⟩) ?_ hr hy
  · rintro _ ⟨x, -, rfl⟩
    exact (core_refl Y').superset ⟨x.1, rfl⟩
  · have e : (Y.refl.incoming.comp φ.onSource.germ).comp Y'.inclGerm = _ :=
      (congrArg (Germ.comp · _) φ.incoming_comp).trans ((Germ.comp_assoc _ _ _).trans
        (congrArg φ.onFamily.comp (Germ.ofSubset_comp_mk (core_refl Y').superset _)))
    exact e ▸ (Germ.comp_assoc _ _ _).symm ▸
      (Germ.isPullback_ofSubset_comp (core_refl Y).superset).2 ha

/-- The coefficients of a spinor in the frames are those of a functional on the components of the
spin double cover. -/
theorem exists_coefficients (hS : S.IsPoint) (a : Y.Spinor) (s : S.space) :
    ∃ F : Dual ℝ (Fock.Chain (Y.refl.Pieces (-1) s)), ∀ i (b : Y.refl.FibreFrame s) y,
      b.1.point.1 = Y.incl y → IsMultipleAt a.1 (Y.incl.pullback _ b.1.2.1.1.coords.odd) y
        ((b.1.1 : ℤ) * F (.of (toPiece (i, b)))) := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨U, hU, ψ, hψ, ha⟩ := Y.exists_mem_harmonicSpinors hS a
  obtain ⟨f, hf⟩ := exists_fibreSpinor (B := Y.refl) hS.2.1 ((core_refl Y).subset.trans hU) hψ 1 s
  refine ⟨(spinorEquiv (n := -1)).symm f, fun i b y hy => ?_⟩
  have e := congrFun (congrArg Subtype.val ((spinorEquiv (n := -1)).apply_symm_apply f)) (i, b)
  refine (congrArg (fun r => IsMultipleAt a.1 _ y ((b.1.1 : ℤ) * r)) e).mpr ?_
  exact isMultipleAt_of_isImage hS (φ := .id Y.refl) ((Germ.id_comp _).symm ▸ ha)
    (Frame.isImage_id_iff.2 rfl) (hf i b) hy

/-- Two frames at a point of the core belong to the same component or to the two components above
it. -/
theorem toPiece_eq_or {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {s : S.space}
    (i j : Fin (-1 : ℤ).natAbs) {b c : B.FibreFrame s} (h : b.1.point = c.1.point) :
    toPiece (n := -1) (i, b) = toPiece (j, c) ∨ toPiece (n := -1) (i, b) = -toPiece (j, c) := by
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  refine (Frame.isImage_id_or h).imp (fun e => toPiece_congr (Frame.isImage_id_iff.1 e)) fun e => ?_
  exact toPiece_neg ((Frame.isImage_id_iff.1 e).trans (Frame.toSpin_neg c.1))

/-- The coefficient of a spinor in a frame is determined. -/
theorem eq_of_isMultipleAt (hS : S.IsPoint) {a : Y.Spinor} {b : Y.refl.family.Frame Y.refl.core} {y}
    (hy : b.point.1 = Y.incl y) {r r' : ℝ}
    (h : IsMultipleAt a.1 (Y.incl.pullback _ b.2.1.1.coords.odd) y ((b.1 : ℤ) * r))
    (h' : IsMultipleAt a.1 (Y.incl.pullback _ b.2.1.1.coords.odd) y ((b.1 : ℤ) * r')) : r = r' :=
  mul_left_cancel₀ (Int.cast_ne_zero.2 b.1.ne_zero)
    ((Y.existsUnique_isMultipleAt hS b.2.1.2 (hy ▸ b.2.2.2) a).unique h h')

variable (Y) in
theorem exists_spinorChain (hS : S.IsPoint) (s : S.space) :
    ∃ E : Y.Spinor →ₗ[ℝ] Fock.Chain (Y.refl.Pieces (-1) s), ∀ a i (b : Y.refl.FibreFrame s) y r,
      b.1.point.1 = Y.incl y → IsMultipleAt a.1 (Y.incl.pullback _ b.1.2.1.1.coords.odd) y
        ((b.1.1 : ℤ) * r) → Fock.Chain.coeff (toPiece (i, b)) (E a) =
          (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * r := by
  have := Y.finite_core hS
  have := Fintype.ofFinite Y.core.space
  have : Subsingleton (Fin (-1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨P⟩ := LineObject.nonempty_coreFrames hS Y
  let t : (⊤ : Opens S.space) := ⟨s, trivial⟩
  obtain ⟨e, -, he⟩ := Fock.Chain.exists_basis (bijective_piece hS P.point_frame t)
  let ε (y : Y.core.space) : ℤˣ := Y.direction ⟨Y.incl y, y, rfl⟩
  refine ⟨e.equivFun.symm.toLinearMap ∘ₗ (LinearEquiv.piCongrRight fun y =>
    DistribMulAction.toLinearEquiv ℝ ℝ (ε y)).toLinearMap ∘ₗ P.coeff.toLinearMap,
      fun a i b y r hy hr => ?_⟩
  obtain ⟨F, hF⟩ := exists_coefficients hS a s
  obtain rfl := eq_of_isMultipleAt hS hy (hF i b y hy) hr
  let c : Y.refl.FibreFrame s := ⟨(P.frame y).2.1 t, (P.frame y).2.2 t⟩
  have hc := eq_of_isMultipleAt hS (P.point_frame y t) (P.isMultipleAt a y t)
    (hF (P.frame y).1 c y (P.point_frame y t))
  have k : ∀ v : Y.core.space → ℝ, Fock.Chain.coeff ((P.frame y).piece t) (e.equivFun.symm v) = v y :=
    fun v => (he _ y).symm.trans (congrFun (e.equivFun.apply_symm_apply v) y)
  have key := (k fun y => ε y • P.coeff a y).trans ((zsmul_eq_mul (P.coeff a y) _).trans
    (congrArg (((ε y : ℤ) : ℝ) * ·) hc))
  rcases toPiece_eq_or i (P.frame y).1 (c := c) (Subtype.ext (hy.trans (P.point_frame y t).symm)) with
    h | h
  · exact h ▸ key
  · rw [h, Fock.Chain.coeff_neg, Fock.Chain.of_neg, map_neg, mul_neg]
    exact congrArg Neg.neg key

variable (Y) in
/-- The spinors on the core of an object over a point, as chains of points of its spin double
cover. -/
def spinorChain (hS : S.IsPoint) (s : S.space) :
    Y.Spinor →ₗ[ℝ] Fock.Chain (Y.refl.Pieces (-1) s) :=
  (Y.exists_spinorChain hS s).choose

theorem coeff_spinorChain (hS : S.IsPoint) {s : S.space} {a : Y.Spinor} {b : Y.refl.FibreFrame s}
    {y : Y.core.space} {r : ℝ} (hy : b.1.point.1 = Y.incl y)
    (h : IsMultipleAt a.1 (Y.incl.pullback _ b.1.2.1.1.coords.odd) y ((b.1.1 : ℤ) * r)) (i) :
    Fock.Chain.coeff (toPiece (i, b)) (Y.spinorChain hS s a) =
      (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * r :=
  (Y.exists_spinorChain hS s).choose_spec a i b y r hy h

/-- A map of identity bordisms on the points of the core. -/
theorem onSource_toFun (φ : LineBordism.Map f Y'.refl Y.refl) {b : Y'.refl.family.Frame Y'.refl.core}
    {c : Y.refl.family.Frame Y.refl.core} (h : Frame.IsImage φ.onFamily b c) {y' : Y'.core.space}
    {y : Y.core.space} (hy' : b.point.1 = Y'.incl y') (hy : c.point.1 = Y.incl y) :
    φ.onSource.germ.toFun ⟨Y'.incl y', y', rfl⟩ = ⟨Y.incl y, y, rfl⟩ := by
  let x : range Y'.incl := ⟨Y'.incl y', y', rfl⟩
  have e := congrArg (Germ.toFun · x) φ.incoming_comp
  have h₁ := ((Frame.isImage_iff_germSign φ.isIsometric).1 h).1
  have h₂ : b.point = Y'.refl.incoming.toFun x := Subtype.ext hy'
  simp only [Germ.toFun_comp, ← h₂, h₁] at e
  exact Subtype.ext ((congrArg Subtype.val e).trans hy)

/-- Restrictions of the same function to the cores of two objects have the same coefficients. -/
theorem coeff_spinorChain_map (hS' : S'.IsPoint) (hS : S.IsPoint)
    (φ : LineBordism.Map f Y'.refl Y.refl) (t : S'.space) {U : Opens Y.total.space}
    {b : Y.total.functions U} {a : Y.Spinor} {a' : Y'.Spinor} (ha : Y.inclGerm.IsPullback b a.1)
    (ha' : (φ.onSource.germ.comp Y'.inclGerm).IsPullback b a'.1) (x : Y'.refl.Pieces (-1) t) :
    Fock.Chain.coeff (((φ.pieces t).copies (-1)).onPiece x) (Y.spinorChain hS (f t) a) =
      Fock.Chain.coeff x (Y'.spinorChain hS' t a') := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨⟨i, b'⟩, rfl⟩ := surjective_toPiece x
  obtain ⟨c, hc⟩ := Frame.exists_isImage φ.isIsometric b'.1
  let c' : Y.refl.FibreFrame (f t) := ⟨c, Subsingleton.elim _ _⟩
  have e : ((φ.pieces t).copies (-1)).onPiece (toPiece (i, b')) = toPiece (i, c') :=
    congrArg (Sigma.mk i) (congrArg ConnectedComponents.mk
      (Subtype.ext ((Frame.isImage_iff φ.isIsometric).1 hc)))
  obtain ⟨y', hy'⟩ := (core_refl Y').subset b'.1.point.2
  obtain ⟨y, hy⟩ := (core_refl Y).subset c.point.2
  obtain ⟨V, hV, ψ, hψ, h⟩ := Y.exists_mem_harmonicSpinors hS a
  obtain ⟨F, hF⟩ := exists_fibreSpinor (B := Y.refl) hS.2.1 ((core_refl Y).subset.trans hV) hψ 1 (f t)
  have h' := FurtherNotions.isPullback_of_isPullback φ.onSource ha ha' h
  have k := coeff_spinorChain hS (a := a) (b := c') hy.symm (isMultipleAt_of_isImage hS
    (φ := .id Y.refl) ((Germ.id_comp _).symm ▸ h) (Frame.isImage_id_iff.2 rfl) (hF i c') hy.symm) i
  have k' := coeff_spinorChain hS' hy'.symm
    (isMultipleAt_of_isImage hS' h' hc (hF i c') hy'.symm) i
  rw [← onSource_toFun φ hc hy'.symm hy.symm, φ.onSource.direction_toFun] at k
  exact (congrArg (fun x => Fock.Chain.coeff (X := Y.refl.Pieces (-1) (f t)) x _) e).trans
    (k.trans k'.symm)

end LineObject

end Supermanifold

end
