/-
The boundary of a manifold that is mapped to another one.
-/
import Canon.Lemmas.ComplementaryLemmas.OrientedFaceMaps
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Oriented faces of a manifold over another one

## Main results

* `Manifold.isOrientedFace_of_comp`: a face is lifted along a map that preserves orientation.
* `Manifold.isOrientedFace_of_line`: the face at the end of a line.
-/

open Set Function Topology Module ComplementaryLemmas
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The orientation of the line, as a vector space, in which the positive numbers are positive. -/
private abbrev posLine : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
  ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- A basis of the line is positive exactly when its vector is. -/
theorem orientation_line_iff (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) :
    b.orientation = posLine ↔ 0 < b (Fin.cast (finrank_self ℝ).symm 0) := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.det_apply,
    Matrix.det_fin_one, Basis.toMatrix_apply, Basis.singleton_repr]
  rfl

/-- A vector that goes up the line comes first in the product of the line with an oriented space,
and a vector that goes down comes first after the orientation of the space is reversed. -/
theorem orientation_line_prod_iff {oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    (h : finrank ℝ V + 1 = finrank ℝ (ℝ × V)) {b : Basis (Fin (finrank ℝ V)) ℝ V}
    {c : Basis (Fin (finrank ℝ (ℝ × V))) ℝ (ℝ × V)} {a : ℝ} {u : V}
    (h0 : c (Fin.cast h 0) = (a, u))
    (hc : ∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = (0, b i)) :
    (0 < a → (b.orientation = oV ↔ c.orientation = posLine.prod oV)) ∧
      (a < 0 → (b.orientation = -oV ↔ c.orientation = posLine.prod oV)) := by
  have key : ∀ ha : a ≠ 0, ∃ bF : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ,
      bF (Fin.cast (finrank_self ℝ).symm 0) = a ∧
        ∀ oV' : _root_.Orientation ℝ V (Fin (finrank ℝ V)),
          (b.orientation = oV' ↔ c.orientation = bF.orientation.prod oV') := by
    intro ha
    have h1 : (FiniteDimensional.basisSingleton (Fin 1) (finrank_self ℝ) a ha).reindex
        (finCongr (finrank_self ℝ).symm) (Fin.cast (finrank_self ℝ).symm 0) = a := by simp
    exact ⟨_, h1, fun oV' => OrientedFace.orientation_inr_iff (finrank_self ℝ) h oV' rfl
      (h0.trans (Prod.ext h1.symm rfl)) hc⟩
  constructor
  · intro ha
    obtain ⟨bF, hbF, h1⟩ := key ha.ne'
    rw [h1, (orientation_line_iff bF).2 (hbF ▸ ha)]
  · intro ha
    obtain ⟨bF, hbF, h1⟩ := key ha.ne
    have h2 : bF.orientation = -posLine := (OrientedFace.orientation_eq_neg_iff _ _).2 fun h2 =>
      ((orientation_line_iff bF).1 h2).not_gt (hbF ▸ ha)
    rw [h1, h2, _root_.Orientation.prod_neg_neg]

/-- Over a product of the line with an oriented space, a vector that goes up the line comes first,
and a vector that goes down comes first after the orientation of the space is reversed. -/
theorem orientation_iff_of_line {V F F₁ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] {oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {o : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    {o₁ : _root_.Orientation ℝ F₁ (Fin (finrank ℝ F₁))} {L : F₁ →L[ℝ] F} {M : ℝ × V →L[ℝ] F}
    (hL : CarriesOrientation o₁ o L) (hM : CarriesOrientation (posLine.prod oV) o M)
    (h : finrank ℝ V + 1 = finrank ℝ F₁) {b : Basis (Fin (finrank ℝ V)) ℝ V}
    {c : Basis (Fin (finrank ℝ F₁)) ℝ F₁} {a : ℝ} {u : V} (h0 : L (c (Fin.cast h 0)) = M (a, u))
    (hc : ∀ i : Fin (finrank ℝ V), L (c (Fin.cast h i.succ)) = M (0, b i)) :
    (0 < a → (b.orientation = oV ↔ c.orientation = o₁)) ∧
      (a < 0 → (b.orientation = -oV ↔ c.orientation = o₁)) := by
  obtain ⟨C, hC, hCo⟩ := hL
  obtain ⟨A, hA, hAo⟩ := hM
  let c' := ((c.map C).reindex (finCongr C.finrank_eq)).map A.symm
  have hd := h.trans (C.finrank_eq.trans A.finrank_eq.symm)
  have hc' : ∀ (i : Fin (finrank ℝ V + 1)) (q : ℝ × V), L (c (Fin.cast h i)) = M q →
      c'.reindex (finCongr A.finrank_eq.symm) (Fin.cast hd i) = q := fun i q hq => by
    have h1 : A.symm (C (c (Fin.cast h i))) = q := by rw [hC, hq, ← hA, A.symm_apply_apply]
    rw [← h1, Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.map_apply]
    rfl
  have h1 := orientation_line_prod_iff (oV := oV) hd (hc' 0 _ h0) fun i => hc' i.succ _ (hc i)
  have h2 := (OrientedFace.orientation_map_symm_iff A.finrank_eq A _ _).trans
    ((Eq.congr_right (hAo.trans hCo.symm)).trans
      (OrientedFace.orientation_map_iff C.finrank_eq C c o₁))
  exact ⟨fun ha => (h1.1 ha).trans h2, fun ha => (h1.2 ha).trans h2⟩

end LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {W₁ : Type*} [TopologicalSpace W₁]
  [ChartedSpace H₁ W₁] [IsManifold J₁ 1 W₁] {oW : Orientation J W} {oW₁ : Orientation J₁ W₁}
  {π : W₁ → W} {j : N → W₁}

/-- **A face is lifted** along a map that preserves orientation. -/
theorem isOrientedFace_of_comp [FiniteDimensional ℝ E₁]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (hπ : ContMDiff J₁ J ∞ π) (ho : oW₁.Preserves oW π) (hd : finrank ℝ E₁ = finrank ℝ E')
    (hj : ContMDiff I J₁ ∞ j) (hb : ∀ x, J₁.IsBoundaryPoint (j x))
    (h : IsOrientedFace I oN univ (π ∘ j) oW) : IsOrientedFace I oN univ j oW₁ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨-, hb', hinj, hd', hor⟩ := h
  have hchain : ∀ x, mfderivWithin I J (π ∘ j) univ x =
      (mfderiv J₁ J π (j x)).comp (mfderivWithin I J₁ j univ x) := fun x => by
    rw [mfderivWithin_univ, mfderivWithin_univ]
    exact mfderiv_comp x (hπ.mdifferentiableAt hn) (hj.mdifferentiableAt hn)
  refine ⟨hj.contMDiffOn, fun x _ => hb x, fun x hx => ?_, hd'.trans hd.symm,
    fun x hx b c hc0 hci => ?_⟩
  · have h1 := hinj x hx
    rw [hchain] at h1
    exact Injective.of_comp h1
  · obtain ⟨C, hC, hCo⟩ := ho (j x)
    let c' := (c.map C).reindex (finCongr hd)
    have hc' : ∀ i, c' (Fin.cast hd' i) =
        mfderiv J₁ J π (j x) (c (Fin.cast (hd'.trans hd.symm) i)) := fun i => by
      rw [← hC, Basis.reindex_apply, Basis.map_apply]
      rfl
    refine (hor x hx b c' ?_ fun i => ?_).trans
      ((Eq.congr_right hCo.symm).trans (OrientedFace.orientation_map_iff hd C c _))
    · rw [hc']
      exact hc0.map_mfderiv (hπ.mdifferentiableAt hn) ((funext hC : ⇑C = _) ▸ C.bijective) (hb' hx)
    · rw [hc', hci, hchain]
      rfl

/-- **The face at the end of a line.**  The manifold `N` times the line is mapped to `W`, and the
vectors that point out of `W₁` go up the line, or they all go down. -/
theorem isOrientedFace_of_line [FiniteDimensional ℝ E] [IsManifold I 1 N] {oN : Orientation I N}
    (hπ : ContMDiff J₁ J ∞ π) (ho : oW₁.Preserves oW π) (hd : finrank ℝ E + 1 = finrank ℝ E₁)
    (hj : ContMDiff I J₁ ∞ j) (hb : ∀ x, J₁.IsBoundaryPoint (j x)) {β : ℝ × N → W}
    (hβ : MDifferentiable (𝓘(ℝ, ℝ).prod I) J β) (hβj : ∀ x, β (0, x) = π (j x))
    (hβo : ∀ x, (lineOrientation.prod oN).PreservesAt oW β ((0 : ℝ), x)) (P : ℝ → Prop)
    (hout : ∀ x v, IsOutwardPointing J₁ (j x) v → ∃ (a : ℝ) (u : E), P a ∧
      (mfderiv J₁ J π (j x) v : E') = mfderiv (𝓘(ℝ, ℝ).prod I) J β ((0 : ℝ), x) (a, u)) :
    ((∀ a, P a → 0 < a) → IsOrientedFace I oN.toFun univ j oW₁) ∧
      ((∀ a, P a → a < 0) → IsOrientedFace I (-oN).toFun univ j oW₁) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hD : ∀ x (w : E), (mfderiv J₁ J π (j x) (mfderivWithin I J₁ j univ x w) : E') =
      mfderiv (𝓘(ℝ, ℝ).prod I) J β ((0 : ℝ), x) ((0 : ℝ), w) := fun x w => by
    have h1 := mfderiv_comp x (hπ.mdifferentiableAt hn) (hj.mdifferentiableAt hn)
    have h2 := (hβ ((0 : ℝ), x)).hasMFDerivAt.comp x
      ((hasMFDerivAt_const (0 : ℝ) x).prodMk (hasMFDerivAt_id (I := I) x))
    rw [show π ∘ j = β ∘ fun x => ((0 : ℝ), id x) from funext fun x => (hβj x).symm] at h1
    rw [mfderivWithin_univ]
    exact (DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun h2.mfderiv w)
  have hβo' : ∀ x, CarriesOrientation (E := ℝ × E) (E' := E')
      ((lineOrientation.prod oN).toFun ((0 : ℝ), x)) (oW.toFun (π (j x)))
      (mfderiv (𝓘(ℝ, ℝ).prod I) J β ((0 : ℝ), x)) := fun x => by
    have h : ∀ z, z = π (j x) → (oW.toFun z : _root_.Orientation ℝ E' _) = oW.toFun (π (j x)) := by
      rintro _ rfl
      rfl
    exact h _ (hβj x) ▸ hβo x
  have key : ∀ x (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (c : Basis (Fin (finrank ℝ E₁)) ℝ (TangentSpace J₁ (j x))),
      IsOutwardPointing J₁ (j x) (c (Fin.cast hd 0)) →
      (∀ i : Fin (finrank ℝ E), c (Fin.cast hd i.succ) = mfderivWithin I J₁ j univ x (b i)) →
      ∃ a, P a ∧ (0 < a → (b.orientation = oN.toFun x ↔ c.orientation = oW₁.toFun (j x))) ∧
        (a < 0 → (b.orientation = -oN.toFun x ↔ c.orientation = oW₁.toFun (j x))) := by
    intro x b c hc0 hci
    obtain ⟨a, u, ha, hau⟩ := hout x _ hc0
    exact ⟨a, ha, orientation_iff_of_line (V := E) (F := E') (F₁ := E₁) (ho (j x)) (hβo' x) hd hau
      fun i => (congrArg _ (hci i)).trans (hD x _)⟩
  have hinj : ∀ x ∈ univ, Injective (mfderivWithin I J₁ j univ x) := fun x _ v w hvw => by
    obtain ⟨A, hA, -⟩ := hβo' x
    have h1 := (hD x v).symm.trans ((congrArg (mfderiv J₁ J π (j x)) hvw).trans (hD x w))
    exact congrArg Prod.snd (A.injective ((hA _).trans (h1.trans (hA _).symm)))
  exact ⟨fun hP => ⟨hj.contMDiffOn, fun x _ => hb x, hinj, hd, fun x _ b c hc0 hci =>
      let ⟨a, ha, h, _⟩ := key x b c hc0 hci
      h (hP a ha)⟩,
    fun hP => ⟨hj.contMDiffOn, fun x _ => hb x, hinj, hd, fun x _ b c hc0 hci =>
      let ⟨a, ha, _, h⟩ := key x b c hc0 hci
      h (hP a ha)⟩⟩

end Manifold

end
