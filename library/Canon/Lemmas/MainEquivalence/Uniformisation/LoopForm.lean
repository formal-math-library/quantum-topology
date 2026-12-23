import Canon.Lemmas.MainEquivalence.Uniformisation.LoopValue
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.Lemmas.MainEquivalence.Uniformisation.TangentLoop

/-!
# The linear form of a covector at a point of a curve

A covector of a bundle on a curve with a section on the disc at a point `x` has a value on the loops
`1 + ε v` that change the bundle at `x`.  This is a linear form on the tangent vectors of the group
with values in Laurent series, which vanishes on those with values in power series.  If a loop `g`
changes the bundle and the form vanishes on the conjugates by `g` of the power series, the covector
becomes one of the new bundle, whose form is conjugate to the old one.

## Main definitions and results

* `ClassicalLanglands.Glueing.loopForm`: the linear form.
* `ClassicalLanglands.Glueing.loopForm_smul`, `ClassicalLanglands.Glueing.loopForm_integral`
* `ClassicalLanglands.Glueing.Agree.loopForm_eq`: **the form after a change by a loop.**
* `ClassicalLanglands.Glueing.loopForm_moveArc`: the form in another frame on the disc.
* `ClassicalLanglands.Glueing.exists_agree`, `ClassicalLanglands.Glueing.exists_covector_move`:
  **the covector after a change by a loop.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra LaurentSeries
open LanglandsStatement (hopfGroup)
open scoped MonObj PowerSeries LaurentSeries

namespace ClassicalLanglands

theorem loopSection_inv {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (A : CommAlgCat.{u} k) (g : LoopGroup k H A) :
    loopSection k H A g⁻¹ = (loopSection k H A g)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((loopSection_mul k H A g⁻¹ g).symm.trans
    ((congrArg _ (inv_mul_cancel g)).trans algHomEquivSpec_one))

/-- The loops of the conjugate tangent vectors. -/
theorem loopSection_tangentAdjoint {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {A : CommAlgCat.{u} k} (g : LoopGroup k H A) (v : tangentSpace k H A⸨X⸩) :
    loopSection k H (dualNumbers A) (tangentLoop (tangentAdjoint g⁻¹ v)) =
      (puncturedDiscOverMap (toDualNumbers A) ≫ loopSection k H A g)⁻¹ *
        loopSection k H (dualNumbers A) (tangentLoop v) *
          (puncturedDiscOverMap (toDualNumbers A) ≫ loopSection k H A g) := by
  refine (congrArg _ (tangentLoop_tangentAdjoint g⁻¹ v)).trans ?_
  rw [map_inv, inv_inv, puncturedDiscOverMap_loopSection]
  exact (loopSection_mul k H _ _ _).trans (congrArg (· * _)
    ((loopSection_mul k H _ _ _).trans (congrArg (· * _) (loopSection_inv _ _))))

/-- All sections on the disc that are trivial at `ε = 0` come from tangent vectors. -/
theorem exists_tangentArc_eq_disc {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {A : CommAlgCat.{u} k} {d : discOver k (dualNumbers A) ⟶ hopfGroup k H}
    (hd : discOverMap (ofDualNumbers A) ≫ d = 1) :
    ∃ v : tangentSpace k H A⟦X⟧, algHomEquivSpec (tangentArc v).val.ofConv = d := by
  let f : H →ₐ[k] (DualNumber A)⟦X⟧ := algHomEquivSpec.symm d
  have hf : algHomEquivSpec f = d := algHomEquivSpec.apply_symm_apply d
  obtain ⟨v, hv⟩ := exists_tangentArc_eq (a := Points.ofAlgHom k H f)
    (Points.toAlgHom_injective (algHomEquivSpec.injective
      (((algHomEquivSpec_comp _ f).trans (congrArg (_ ≫ ·) hf)).trans
        (hd.trans algHomEquivSpec_one.symm))))
  exact ⟨v, by rw [hv]; exact hf⟩

namespace Glueing

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {P : OffPoint (hopfGroup k H) (pointCover ht)}

theorem map_loopSection_tangentLoop (v : tangentSpace k H P.algebra⸨X⸩) :
    (pointCover ht).meet.map (ofDualNumbers P.algebra).op ≫
      loopSection k H (dualNumbers P.algebra) (tangentLoop v) = 1 := by
  exact (puncturedDiscOverMap_loopSection (k := k) (H := H) _ _).trans
    ((congrArg _ (map_tangentLoop v)).trans algHomEquivSpec_one)

variable [Algebra.FiniteType k H] (E : Glueing P)
  (φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun)

/-- **The linear form of a covector**: its values on the loops `1 + ε v`. -/
def loopForm : tangentSpace k H P.algebra⸨X⸩ →+ P.algebra :=
  AddMonoidHom.mk' (fun v => loopValue φ (loopSection k H (dualNumbers P.algebra) (tangentLoop v))
    (map_loopSection_tangentLoop v)) fun v w => by
    have h : loopSection k H (dualNumbers P.algebra) (tangentLoop (v + w)) =
        loopSection k H _ (tangentLoop v) * loopSection k H _ (tangentLoop w) :=
      (congrArg _ (tangentLoop_add v w)).trans (loopSection_mul k H _ _ _)
    exact (loopValue_congr φ h _ (h ▸ map_loopSection_tangentLoop (v + w))).trans
      (loopValue_mul φ _ _ _)

/-- The form is linear. -/
theorem loopForm_smul (c : P.algebra) (v : tangentSpace k H P.algebra⸨X⸩) :
    E.loopForm φ ((HahnSeries.C c : P.algebra⸨X⸩) • v) = c * E.loopForm φ v := by
  refine loopValue_map φ (s := scaleDual c) ?_ ?_ (fun z => ?_) ?_ _ _
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => TrivSqZeroExt.map_inl _ a)
  · exact extensionMap_fst _ _
  · exact TrivSqZeroExt.snd_map _ z
  · exact (puncturedDiscOverMap_loopSection (k := k) (H := H) _ _).trans
      (congrArg _ (map_scaleDual_tangentLoop c v))

/-- The form vanishes on power series. -/
theorem loopForm_integral (v : tangentSpace k H P.algebra⟦X⟧) : E.loopForm φ (integral v) = 0 :=
  loopValue_toDisc φ ((loopSection_toLoopGroup k H _ (tangentArc v)).symm.trans
    (congrArg _ (tangentLoop_integral v).symm)) _

section Change

variable {g : LoopGroup k H P.algebra}

variable {E : Glueing (P.move (loopSection k H P.algebra g))}
  {φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun} {E' : Glueing P}
  {φ' : Covector (X := bunStack X (hopfGroup k H)) E'.toBun}

/-- **The form after a change by a loop** is conjugate to the form before. -/
theorem Agree.loopForm_eq (h : Agree φ E' φ') (v : tangentSpace k H P.algebra⸨X⸩) :
    E'.loopForm φ' v = E.loopForm φ (tangentAdjoint g⁻¹ v) := by
  have w := map_loopSection_tangentLoop (ht := ht) (P := P) (tangentAdjoint g⁻¹ v)
  have e := loopSection_tangentAdjoint g v
  exact (h.loopValue_eq (map_loopSection_tangentLoop v) (e ▸ w)).trans
    (loopValue_congr φ e.symm _ _)

variable (E φ) in
/-- A covector is regular on the bundle before the change if its form vanishes on the conjugates of
power series. -/
theorem isRegular_of_loopForm
    (h : ∀ v, E.loopForm φ (tangentAdjoint g⁻¹ (integral v)) = 0) : IsRegular φ := by
  intro d γ w hd hγ
  obtain ⟨v, rfl⟩ := exists_tangentArc_eq_disc hd
  refine Eq.trans (loopValue_congr φ ?_ _ (map_loopSection_tangentLoop _)) (h v)
  have hγ' : γ = (puncturedDiscOverMap (toDualNumbers P.algebra) ≫ loopSection k H P.algebra g)⁻¹ *
      (puncturedDiscInclusion k (dualNumbers P.algebra) ≫
        algHomEquivSpec (tangentArc v).val.ofConv) *
          (puncturedDiscOverMap (toDualNumbers P.algebra) ≫ loopSection k H P.algebra g) := hγ
  rw [hγ', ← loopSection_toLoopGroup, ← tangentLoop_integral]
  exact (loopSection_tangentAdjoint g (integral v)).symm

/-- The bundle with its section on the disc moved by an arc. -/
def moveArc (E : Glueing P) (a : ArcGroup k H P.algebra) :
    Glueing (P.move (loopSection k H P.algebra (ArcGroup.toLoopGroup k H P.algebra a))) :=
  E.reframe (algHomEquivSpec a.val.ofConv) (loopSection_toLoopGroup k H P.algebra a).symm

/-- **The form in another frame on the disc.** -/
theorem loopForm_moveArc {E : Glueing P} (φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun)
    (a : ArcGroup k H P.algebra) (v : tangentSpace k H P.algebra⸨X⸩) :
    (E.moveArc a).loopForm φ v = E.loopForm φ
      (tangentAdjoint (ArcGroup.toLoopGroup k H P.algebra a) v) := by
  let g := ArcGroup.toLoopGroup k H P.algebra a
  have h0 : Agree (E := E.moveArc a) φ E φ :=
    agree_reframe (E := E) φ (loopSection_toLoopGroup k H P.algebra a).symm
  have h := h0.loopForm_eq (tangentAdjoint g v)
  have e : tangentAdjoint g⁻¹ (tangentAdjoint g v) = v := by
    rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, inv_mul_cancel, tangentAdjoint_one]
    rfl
  exact (congrArg ((E.moveArc a).loopForm φ) e).symm.trans h.symm

end Change

section Smooth

variable [Algebra.Smooth k H]

omit [Algebra.FiniteType k H] in
variable (ht H) in
/-- Sections on the disc lift along square-zero extensions. -/
theorem liftsFrames_pointCover : (pointCover ht).LiftsFrames (hopfGroup k H) :=
  fun _ _ p hp h0 T _ hs => exists_lift_frame ht hp ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun a ha b hb => Ideal.mem_bot.2 (h0 a b ha hb)⟩ T hs

/-- **The covector of the bundle before the change by a loop.** -/
theorem exists_agree {g : LoopGroup k H P.algebra}
    {E : Glueing (P.move (loopSection k H P.algebra g))}
    {φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun} (E' : Glueing P)
    (h : ∀ v, E.loopForm φ (tangentAdjoint g⁻¹ (integral v)) = 0) :
    ∃! φ' : Covector (X := bunStack X (hopfGroup k H)) E'.toBun, Agree φ E' φ' :=
  (E.isRegular_of_loopForm φ h).existsUnique_agree E' (liftsFrames_pointCover ht H)

/-- **The covector of the bundle after the change by a loop.** -/
theorem exists_covector_move {g : LoopGroup k H P.algebra} {E : Glueing P}
    {φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun}
    (F : Glueing (P.move (loopSection k H P.algebra g)))
    (h : ∀ v, E.loopForm φ (tangentAdjoint g (integral v)) = 0) :
    ∃ φ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun,
      ∀ v, F.loopForm φ' v = E.loopForm φ (tangentAdjoint g v) := by
  let Q := (P.move (loopSection k H P.algebra g)).move (loopSection k H P.algebra g⁻¹)
  have key (p : (pointCover ht).meet.obj (op P.algebra) ⟶ P.torsor.tot)
      (hp : p ≫ P.torsor.proj = (pointCover ht).toOff.app (op P.algebra)) (e : p = P.point) :
      ∃ (E₂ : Glueing (⟨P.algebra, P.torsor, p, hp⟩ : OffPoint (hopfGroup k H) (pointCover ht)))
        (φ₂ : Covector (X := bunStack X (hopfGroup k H)) E₂.toBun),
        ∀ v, E₂.loopForm φ₂ v = E.loopForm φ v := by
    subst e
    exact ⟨E, φ, fun _ => rfl⟩
  have hg : loopSection k H P.algebra g * loopSection k H P.algebra g⁻¹ = 1 :=
    (loopSection_mul k H _ _ _).symm.trans
      ((congrArg _ (mul_inv_cancel g)).trans algHomEquivSpec_one)
  obtain ⟨E₂, φ₂, h₂⟩ := key Q.point Q.point_proj ((P.torsor.action.act_mul _ _ _).symm.trans
    ((congrArg (fun z => lift P.point z ≫ P.torsor.act) hg).trans
      (P.torsor.action.act_one_point _)))
  obtain ⟨φ', hφ', -⟩ := exists_agree (P := P.move (loopSection k H P.algebra g)) (g := g⁻¹)
    (E := E₂) (φ := φ₂) F fun v => (h₂ _).trans ((congrArg (fun z => E.loopForm φ
      (tangentAdjoint z (integral v))) (inv_inv g)).trans (h v))
  exact ⟨φ', fun v => (hφ'.loopForm_eq v).trans ((h₂ _).trans (congrArg (fun z => E.loopForm φ
    (tangentAdjoint z v)) (inv_inv g)))⟩

end Smooth

end Glueing

end ClassicalLanglands

end
