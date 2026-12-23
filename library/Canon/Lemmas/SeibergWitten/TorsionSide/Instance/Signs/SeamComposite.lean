/-
Fields of cut manifolds composed of outward fields of the pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Split
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamField

/-!
# Composite fields

A field of a cut manifold is composed of outward fields of the pieces when it is their image
below height `-1` of the ends and, near the middle tori, has no component along the seam against
the sense of the nearer piece and turns through the first circle of the first side.  The field of
a gluing is of this kind, so composites of a splitting and of the glued field of its head piece
are composites of the refinement.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.seamChart`: a seam in the coordinates of its first side.
* `SeibergWitten.TorsionSide.TorusCut.IsSeamComposite`: the composed fields.

## Main results

* `SeibergWitten.TorsionSide.TorusSplit.isSeamComposite_refl`: an uncut manifold.
* `SeibergWitten.TorsionSide.TorusCut.IsSeamComposite.refine`: composites refine.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The field turning the first circle of a thickened torus. -/
def firstTurn (p : Torus × ℝ) : TangentSpace endModel p :=
  (((circleDirection p.1.1 : EuclideanSpace ℝ (Fin 1)), 0), 0)

/-- The turning field of a seam is the field turning the first circle, cut off. -/
theorem seamDirection_eq_smul (p : Torus × ℝ) : seamDirection p = seamBump p.2 • firstTurn p :=
  rfl

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} (C : TorusCut M P)

/-- A seam in the coordinates of its first side. -/
def seamChart (k : Fin C.numSeams) : Torus × ℝ → M.carrier :=
  C.incl (C.side (k, false)).1 ∘ (P _).torusEnd (C.side (k, false)).2

theorem isLocalDiffeomorph_seamChart (k : Fin C.numSeams) :
    IsLocalDiffeomorph endModel (𝓡 3) ∞ (C.seamChart k) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier ((P _).isLocalDiffeomorph_torusEnd _ p)
    (C.isLocalDiffeomorph_incl _ _)

theorem injective_seamChart (k : Fin C.numSeams) : Injective (C.seamChart k) :=
  (C.isOpenEmbedding_incl _).injective.comp ((P _).isOpenEmbedding_torusEnd _).injective

/-- A field composed of outward fields of the pieces along the seams. -/
structure IsSeamComposite (Q : ∀ a, (P a).OutwardField) (W : M.Field) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M.carrier)
  /-- It has no zero. -/
  ne_zero : ∀ x, W x ≠ 0
  /-- Below height `-1` it is the field of the piece. -/
  apply_incl : ∀ a z, (∀ i, z ∉ (P a).torusEnd i '' {p | -1 < p.2}) →
    W (C.incl a z) = mfderiv (𝓡 3) (𝓡 3) (C.incl a) z ((Q a).toFun z)
  /-- Near a middle torus it points out of the nearer piece or along the first circle. -/
  apply_seamChart : ∀ k p, |p.2| ≤ 1 → ∃ A B : ℝ, 0 ≤ B ∧ A * p.2 ≤ 0 ∧
    (1 / 2 ≤ |p.2| → A ≠ 0) ∧
    W (C.seamChart k p) =
      mfderiv endModel (𝓡 3) (C.seamChart k) p (A • endDirection p + B • firstTurn p)

end TorusCut

namespace TorusSplit

/-- An uncut manifold without ends: the field itself is the composite. -/
theorem isSeamComposite_refl (E : TorusManifold) (h : E.numEnds = 0)
    (Q : ∀ a, (TorusManifold.headed E Empty.elim a).OutwardField) :
    ((refl E).toCut h).IsSeamComposite Q (Q none).toFun where
  contMDiff := (Q none).contMDiff
  ne_zero := (Q none).ne_zero
  apply_incl a z _ := by
    rcases a with _ | a
    · exact (DFunLike.congr_fun mfderiv_id _).symm
    · exact a.elim
  apply_seamChart k := k.elim0

end TorusSplit

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- The image of a point of the first factor off the high parts of its ends is off those of the
glued manifold. -/
theorem incl₁_notMem_high {y : E₁.carrier}
    (hy : ∀ i, y ∉ E₁.torusEnd i '' {p | -1 < p.2}) (j : Fin M.numEnds) :
    f.incl₁ y ∉ M.torusEnd j '' {p | -1 < p.2} := by
  rintro ⟨p, hp, e⟩
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · rw [← f.incl₁_torusEnd i p] at e
    exact hy i ⟨p, hp, f.isOpenEmbedding_incl₁.injective e⟩
  · rw [← f.incl₂_torusEnd i p] at e
    obtain ⟨k, q, -, hw⟩ := f.exists_seam_of_incl_eq e.symm
    exact i.2 ⟨k, (E₂.torusEnd_inj hw).1⟩

/-- The same for the second factor. -/
theorem incl₂_notMem_high {z : E₂.carrier}
    (hz : ∀ i, z ∉ E₂.torusEnd i '' {p | -1 < p.2}) (j : Fin M.numEnds) :
    f.incl₂ z ∉ M.torusEnd j '' {p | -1 < p.2} :=
  f.symm.incl₁_notMem_high hz j

/-- A seam is off the ends of the glued manifold. -/
theorem seamChart_notMem_high (k : Fin f.numSeams) (p : Torus × ℝ) (j : Fin M.numEnds) :
    f.seamChart k p ∉ M.torusEnd j '' {p | -1 < p.2} := by
  rintro ⟨q, -, e⟩
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · rw [← f.incl₁_torusEnd i q] at e
    exact i.2 ⟨k, ((E₁.torusEnd_inj (f.isOpenEmbedding_incl₁.injective e)).1).symm⟩
  · rw [← f.incl₂_torusEnd i q] at e
    obtain ⟨l, p', -, hw⟩ := f.exists_seam_of_incl_eq e.symm
    exact i.2 ⟨l, (E₂.torusEnd_inj hw).1⟩

end TorusGluing

namespace TorusCut.IsSeamComposite

variable {E A B M : TorusManifold} {κ : Type} {T : κ → TorusManifold}
  {S : TorusSplit E (TorusManifold.headed M T)} {f : TorusGluing A B M} {hE : E.numEnds = 0}

/-- **Composites refine**: a composite with the field of a gluing at the head is a composite with
the fields of the factors. -/
theorem refine {Q : ∀ b, (TorusManifold.headed A (Sum.elim (fun _ : Unit => B) T) b).OutwardField}
    {Q' : ∀ b, (TorusManifold.headed M T b).OutwardField} {h₁ : (Q none).bound ≤ -1}
    {h₂ : (Q (some (.inl ()))).bound ≤ -1}
    (hnone : Q' none = f.seamField (Q none) (Q (some (.inl ()))) h₁ h₂)
    (hsome : ∀ j, Q' (some j) = Q (some (.inr j))) {W : E.Field}
    (hW : (S.toCut hE).IsSeamComposite Q' W) :
    ((S.refine f.split).toCut hE).IsSeamComposite Q W where
  contMDiff := hW.contMDiff
  ne_zero := hW.ne_zero
  apply_incl a z hz := by
    have hS := (S.isLocalDiffeomorph_incl none).mdifferentiable (by simp)
    rcases a with _ | ⟨⟨⟩ | j⟩
    · refine (hW.apply_incl none (f.incl₁ z) (f.incl₁_notMem_high hz)).trans ?_
      have e : ((S.refine f.split).toCut hE).incl none = (S.incl none).comp f.incl₁ := rfl
      rw [hnone, f.seamField_incl₁ _ _ h₁ h₂ fun k => hz _, e]
      exact (DFunLike.congr_fun (mfderiv_comp z (hS (f.incl₁ z))
        ((f.isLocalDiffeomorph_incl₁ z).mdifferentiableAt (by simp))) _).symm
    · refine (hW.apply_incl none (f.incl₂ z) (f.incl₂_notMem_high hz)).trans ?_
      have e : ((S.refine f.split).toCut hE).incl (some (.inl ())) =
          (S.incl none).comp f.incl₂ := rfl
      rw [hnone, f.seamField_incl₂ _ _ h₁ h₂ fun k => hz _, e]
      exact (DFunLike.congr_fun (mfderiv_comp z (hS (f.incl₂ z))
        ((f.isLocalDiffeomorph_incl₂ z).mdifferentiableAt (by simp))) _).symm
    · exact (hW.apply_incl (some j) z hz).trans (by rw [hsome]; rfl)
  apply_seamChart k p hp := by
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · have e : ((S.refine f.split).toCut hE).seamChart (finSumFinEquiv (.inl k)) =
          S.incl none ∘ f.seamChart k :=
        funext fun q => S.point_side_refine_inl f.split k false q
      refine ⟨Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2),
        seamBump p.2, seamBump.nonneg, ?_, fun ht => ?_, ?_⟩
      · rcases le_total p.2 0 with h0 | h0
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2
            (Real.smoothTransition.monotone (by linarith))) h0
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2
            (Real.smoothTransition.monotone (by linarith))) h0
      · rcases le_abs.1 ht with ht | ht
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
          norm_num
        · rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.zero_of_nonpos (by linarith)]
          norm_num
      · rw [e]
        refine (hW.apply_incl none (f.seamChart k p) (f.seamChart_notMem_high k p)).trans ?_
        rw [mfderiv_comp p ((S.isLocalDiffeomorph_incl none).mdifferentiable (by simp) _)
          ((f.isLocalDiffeomorph_seamChart k p).mdifferentiableAt (by simp)), hnone]
        refine Eq.trans (congrArg _ (f.seamFun_seamChart _ _ h₁ h₂ k hp)) ?_
        rfl
    · have e : ((S.refine f.split).toCut hE).seamChart (finSumFinEquiv (.inr k)) =
          (S.toCut hE).seamChart k :=
        funext fun q => S.point_side_refine_inr f.split k false q
      obtain ⟨A', B', h⟩ := hW.apply_seamChart k p hp
      exact ⟨A', B', by rw [e]; exact h⟩

end TorusCut.IsSeamComposite

end SeibergWitten.TorsionSide

end
