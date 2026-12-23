import Canon.Lemmas.ClassicalLanglands.BunG.Charts.RealisationCohomology
import Canon.Lemmas.MainEquivalence.Push.TypeDegree

/-!
# The degree of a line in a constant family

Two charts of a scheme move along isomorphisms, and with them the Euler characteristics of lines.
So a line on a curve `X` has on `X × Spec k`, and then on the fibres of `X × S`, its degree on `X`.

## Main results

* `ClassicalLanglands.Picard.hasLineDegree_pullback_fst`: the degree on `X × Spec k`.
* `AlgebraicGeometry.Scheme.Modules.HasLineDegree.hasFibreDegree`: the degree on the fibres.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {Y Z : Scheme.{u}}

/-- Two charts, moved along an isomorphism. -/
def TwoChartCurve.Model.ofIso {C : TwoChartCurve k} (M : C.Model R Y) (s : Z ⟶ Y) [IsIso s] :
    C.Model R Z where
  U₀ := s ⁻¹ᵁ M.U₀
  U₁ := s ⁻¹ᵁ M.U₁
  isAffineOpen₀ := M.isAffineOpen₀.preimage s
  isAffineOpen₁ := M.isAffineOpen₁.preimage s
  isAffineOpen := M.isAffineOpen.preimage s
  sup_eq_top := (congrArg (s ⁻¹ᵁ ·) M.sup_eq_top :)
  e₀ := M.e₀.trans (asIso (s.app M.U₀)).commRingCatIsoToRingEquiv
  e₁ := M.e₁.trans (asIso (s.app M.U₁)).commRingCatIsoToRingEquiv
  e := M.e.trans (asIso (s.app (M.U₀ ⊓ M.U₁))).commRingCatIsoToRingEquiv
  map_e₀ a := (ConcreteCategory.congr_hom (s.naturality (homOfLE inf_le_left).op)
    (M.e₀ a)).symm.trans (congrArg (s.app (M.U₀ ⊓ M.U₁)) (M.map_e₀ a))
  map_e₁ a := (ConcreteCategory.congr_hom (s.naturality (homOfLE inf_le_right).op)
    (M.e₁ a)).symm.trans (congrArg (s.app (M.U₀ ⊓ M.U₁)) (M.map_e₁ a))

/-- Functions of the base move along maps of schemes. -/
theorem app_baseFunctions (q : Y ⟶ Spec (.of R)) (s : Z ⟶ Y) (U : Y.Opens) (r : R) :
    s.app U (baseFunctions q U r) = baseFunctions (s ≫ q) (s ⁻¹ᵁ U) r :=
  ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·)
    ((congrArg (q.appLE ⊤ U le_top ≫ ·) s.app_eq_appLE).trans
      (Scheme.Hom.appLE_comp_appLE s q ⊤ U _ le_top le_rfl))) r

/-- The inverse image along an isomorphism is the direct image along its inverse. -/
theorem nonempty_pullback_iso_pushforward {p : Y ⟶ Z} {s : Z ⟶ Y} (h : s ≫ p = 𝟙 Z)
    (h' : p ≫ s = 𝟙 Y) : Nonempty (Scheme.Modules.pullback p ≅ Scheme.Modules.pushforward s) :=
  ⟨(Scheme.Modules.pullbackPushforwardAdjunction p).leftAdjointUniq
    (CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward s) (Scheme.Modules.pushforward p)
      ((Scheme.Modules.pushforwardId Z).symm ≪≫ Scheme.Modules.pushforwardCongr h.symm ≪≫
        (Scheme.Modules.pushforwardComp s p).symm)
      (Scheme.Modules.pushforwardComp p s ≪≫ Scheme.Modules.pushforwardCongr h' ≪≫
        Scheme.Modules.pushforwardId Y)).toAdjunction⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : X.left.Modules} {d : ℤ}

/-- A line on a curve has on the product with the point the same degree. -/
theorem hasLineDegree_pullback_fst (hL : L.HasLineDegree X.hom d) :
    ((Scheme.Modules.pullback (fst X (specOver k k)).left).obj L).HasLineDegree
      (snd X (specOver k k)).left d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨-, -, hL', -⟩ := id hL
  have : IsIso (fst X (specOver k k)) := BunG.IsRealisation.isIso_fst_point
  let s : X ⟶ X ⊗ specOver k k := inv (fst X (specOver k k))
  have : IsIso s.left := inferInstanceAs (IsIso ((Over.forget _).map s))
  have hs : s.left ≫ (snd X (specOver k k)).left = X.hom := by
    rw [← Over.w (s ≫ snd X (specOver k k))]
    exact ((congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)).symm
  obtain ⟨i⟩ := nonempty_pullback_iso_pushforward
    (congrArg (·.left) (IsIso.inv_hom_id (fst X (specOver k k))))
    (congrArg (·.left) (IsIso.hom_inv_id (fst X (specOver k k))))
  have h₀ (r : k) : (C.model k).e₀ (r ⊗ₜ 1) = _ :=
    (C.model_e₀_tmul r 1).trans (by rw [map_one, mul_one])
  have h₁ (r : k) : (C.model k).e₁ (r ⊗ₜ 1) = _ :=
    (C.model_e₁_tmul r 1).trans (by rw [map_one, mul_one])
  rw [← hs] at hL
  have h := (((C.model k).ofIso s.left).hasDegree_iff_euler_eq
    (fun r => (congrArg (s.left.app _) (h₀ r)).trans (app_baseFunctions _ _ _ r))
    (fun r => (congrArg (s.left.app _) (h₁ r)).trans (app_baseFunctions _ _ _ r)) hL').1 hL
  exact (((C.model k).hasDegree_iff_euler_eq h₀ h₁ ((hL'.pullback _).of_iso (i.app L))).2 h).of_iso
    (i.app L).symm

/-- **The degree of a line on a curve** is its degree on the fibres of a constant family. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.HasLineDegree.hasFibreDegree
    (hL : L.HasLineDegree X.hom d) (S : Over (Spec (CommRingCat.of k))) :
    HasFibreDegree ((Scheme.Modules.pullback (fst X S).left).obj L) d := by
  let t : S ⟶ specOver k k := Over.homMk S.hom
    ((congrArg (S.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _))
  have h := (MainEquivalence.hasFibreDegree_of_hasLineDegree
    (hasLineDegree_pullback_fst hL)).pullback t
  have e : (X ◁ t).left ≫ (fst X (specOver k k)).left = (fst X S).left :=
    congrArg (·.left) (whiskerLeft_fst X t)
  have i := (Scheme.Modules.pullbackComp (X ◁ t).left (fst X (specOver k k)).left).app L
  have i' := (Scheme.Modules.pullbackCongr e).app L
  exact h.of_iso (i ≪≫ i')

end ClassicalLanglands.Picard

end
