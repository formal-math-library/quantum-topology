/-
Flags with a cut over the invariant subspaces of finitely many models.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AffineSystem
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutFlagsCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceBundle

/-!
# Flags with a cut over invariant subspaces

A frame from a model carries the cut of the model to an invariant subspace and the operator of
the model to the operator on the subspace and modulo it, so it carries the flags of the model
with that cut to those of the subspace.  The frames from one model are solutions of linear
equations in the projector, so they are rational on pieces, and the flags with a cut over the
subspaces of finitely many models of equal fibres have the product of the Euler characteristics.

## Main definitions

* `SkeinStructure.PlaneCurve.IsCutFrame`: a frame from a model.

## Main results

* `SkeinStructure.PlaneCurve.exists_isCutFrame`: frames from the equivalences below and above.
* `SkeinStructure.PlaneCurve.subspaceChi_fibreFlags_of_isCutFrame`.
* `SkeinStructure.PlaneCurve.subspaceChi_cutFlags_member`: the product formula.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type}

/-- A frame from the model `(M, U₀)` to `(a, U)`: it carries `U₀` to `U` and `M` to `a` on the
subspace and modulo it. -/
def IsCutFrame (a : End ℂ (ι → ℂ)) (U : Submodule ℂ (ι → ℂ)) (M : End ℂ (ι → ℂ))
    (U₀ : Submodule ℂ (ι → ℂ)) (g : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ) : Prop :=
  U₀.map g.toLinearMap = U ∧ (∀ v ∈ U₀, a (g v) = g (M v)) ∧ ∀ v, a (g v) - g (M v) ∈ U

/-- Frames exist when the subspaces and the quotients are conjugate. -/
theorem exists_isCutFrame [Finite ι] {a M : End ℂ (ι → ℂ)} {U U₀ : Submodule ℂ (ι → ℂ)}
    (hU : U ≤ U.comap a) (hU₀ : U₀ ≤ U₀.comap M) (eU : U₀ ≃ₗ[ℂ] U)
    (heU : ∀ v, eU (M.restrict hU₀ v) = a.restrict hU (eU v))
    (eQ : ((ι → ℂ) ⧸ U₀) ≃ₗ[ℂ] (ι → ℂ) ⧸ U)
    (heQ : ∀ v, eQ (U₀.mapQ U₀ M hU₀ v) = U.mapQ U a hU (eQ v)) :
    ∃ g, IsCutFrame a U M U₀ g := by
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨C₀, hC₀⟩ := U₀.exists_isCompl
  let π := U₀.projectionOnto C₀ hC₀
  let T : End ℂ (ι → ℂ) := U.subtype ∘ₗ eU.toLinearMap ∘ₗ π + s ∘ₗ eQ.toLinearMap ∘ₗ U₀.mkQ
  have hsq : ∀ w, U.mkQ (s w) = w := fun w => LinearMap.congr_fun hs w
  have hin : ∀ (v : ι → ℂ) (hv : v ∈ U₀), T v = eU ⟨v, hv⟩ := fun v hv => by
    have h1 : π v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hC₀ ⟨v, hv⟩
    simp [T, h1, (Submodule.Quotient.mk_eq_zero U₀).2 hv]
  have hmod : ∀ v, U.mkQ (T v) = eQ (U₀.mkQ v) := fun v => by
    have h0 : U.mkQ (eU (π v) : ι → ℂ) = 0 := (Submodule.Quotient.mk_eq_zero U).2 (eU (π v)).2
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, map_add, Submodule.coe_subtype,
      LinearEquiv.coe_coe, h0, zero_add, hsq]
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    have h := hmod v
    rw [hv, map_zero, eq_comm, eQ.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h
    rw [hin v h] at hv
    simpa using eU.map_eq_zero_iff.1 (Subtype.ext hv : eU ⟨v, h⟩ = 0)
  refine ⟨LinearEquiv.ofInjectiveEndo T hinj, ?_, fun v hv => ?_, fun v => ?_⟩
  · refine le_antisymm ?_ fun u hu => ⟨eU.symm ⟨u, hu⟩, (eU.symm ⟨u, hu⟩).2, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      show T v ∈ U
      rw [hin v hv]
      exact (eU ⟨v, hv⟩).2
    · show T (eU.symm ⟨u, hu⟩) = u
      rw [hin _ (eU.symm ⟨u, hu⟩).2]
      exact congrArg Subtype.val (eU.apply_symm_apply ⟨u, hu⟩)
  · show a (T v) = T (M v)
    rw [hin v hv, hin (M v) (hU₀ hv)]
    exact (congrArg Subtype.val (heU ⟨v, hv⟩)).symm
  · show a (T v) - T (M v) ∈ U
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h := heQ (U₀.mkQ v)
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply] at h
    rw [← Submodule.mkQ_apply U₀, ← hmod, ← Submodule.mkQ_apply U₀, ← hmod] at h
    simpa using h.symm

variable {m : ℕ} {strict : Bool} {d : Fin (m + 1) → ℕ} {r : Fin (m + 1)}
  {a M : End ℂ (ι → ℂ)} {U U₀ : Submodule ℂ (ι → ℂ)} {g : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ}

/-- A frame carries the conditions of invariance to those of the subspace. -/
theorem map_le_cutBound_iff (hg : IsCutFrame a U M U₀ g) {F : Fin (m + 1) → Submodule ℂ (ι → ℂ)}
    (hF : Monotone F) (hr : F r = U₀) (i : Fin (m + 1)) :
    ((F i).map g.toLinearMap).map a ≤ cutBound strict (fun j => (F j).map g.toLinearMap) i ↔
      (F i).map M ≤ cutBound strict F i := by
  have hmap : cutBound strict (fun j => (F j).map g.toLinearMap) i =
      (cutBound strict F i).map g.toLinearMap := by
    simp only [cutBound]
    split_ifs <;> simp only [Submodule.map_iSup]
  rw [hmap]
  by_cases hir : i ≤ r
  · have h : ((F i).map g.toLinearMap).map a = ((F i).map M).map g.toLinearMap := by
      ext x
      simp only [Submodule.mem_map, exists_exists_and_eq_and, LinearEquiv.coe_coe]
      exact exists_congr fun v => and_congr_right fun hv => by
        rw [hg.2.1 v (hr ▸ hF hir hv)]
    rw [h, Submodule.map_le_map_iff_of_injective g.injective]
  · push Not at hir
    have hU₀L : U₀ ≤ cutBound strict F i := by
      simp only [cutBound]
      split_ifs
      exacts [hr ▸ le_iSup₂_of_le r hir le_rfl, hr ▸ hF hir.le]
    have hUL : U ≤ (cutBound strict F i).map g.toLinearMap :=
      hg.1 ▸ Submodule.map_mono hU₀L
    rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    show (∀ v : ι → ℂ, v ∈ F i → a (g v) ∈ (cutBound strict F i).map g.toLinearMap) ↔
      ∀ v : ι → ℂ, v ∈ F i → M v ∈ cutBound strict F i
    refine forall₂_congr fun v _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h' := Submodule.sub_mem _ h (hUL (hg.2.2 v))
      rw [sub_sub_cancel] at h'
      obtain ⟨w, hw, hwe⟩ := h'
      exact g.injective hwe ▸ hw
    · simpa using Submodule.add_mem _ (hUL (hg.2.2 v))
        (Submodule.mem_map_of_mem (f := g.toLinearMap) h)

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **A frame carries the flags of the model to those of the subspace.** -/
theorem fibreFlags_eq_image (hg : IsCutFrame a U M U₀ g) :
    fibreFlags strict d r a U =
      (fun P => P.map (tupleEquiv (Fin (m + 1)) g).toLinearMap) ''
        fibreFlags strict d r M U₀ := by
  ext P
  constructor
  · rintro ⟨⟨F, rfl, h1, h2, h3, h4, -⟩, hPU⟩
    rw [flagMember_tupleSubspace] at hPU
    let F₀ := fun i => (F i).map g.symm.toLinearMap
    have hback : (fun j => (F₀ j).map g.toLinearMap) = F := funext fun j => by
      simp only [F₀, ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]
    have hr : F₀ r = U₀ := by
      simp only [F₀, hPU, ← hg.1, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
    have hmono : Monotone F₀ := fun i j hij => Submodule.map_mono (h1 hij)
    refine ⟨tupleSubspace F₀, ⟨⟨F₀, rfl, hmono, ?_, fun i => ?_, fun i => ?_,
      by rw [LinearMap.ker_zero]; exact le_top⟩, ?_⟩, ?_⟩
    · simp only [F₀, h2, Submodule.map_top, LinearMap.range_eq_top]
      exact g.symm.surjective
    · exact (g.symm.finrank_map_eq _).trans (h3 i)
    · refine (map_le_cutBound_iff hg hmono hr i).1 ?_
      rw [hback]
      exact (congrArg (fun W => W.map a) (congrFun hback i)).le.trans (h4 i)
    · rw [flagMember_tupleSubspace, hr]
    · show (tupleSubspace F₀).map _ = _
      rw [show (tupleEquiv (Fin (m + 1)) g).toLinearMap = eachFactor _ g.toLinearMap from rfl,
        map_eachFactor_tupleSubspace, hback]
  · rintro ⟨_, ⟨⟨F, rfl, h1, h2, h3, h4, -⟩, hr⟩, rfl⟩
    rw [flagMember_tupleSubspace] at hr
    refine ⟨⟨_, map_eachFactor_tupleSubspace g.toLinearMap F,
      fun i j hij => Submodule.map_mono (h1 hij), ?_, fun i => (g.finrank_map_eq _).trans (h3 i),
      fun i => (map_le_cutBound_iff hg h1 hr i).2 (h4 i),
      by rw [LinearMap.ker_zero]; exact le_top⟩, ?_⟩
    · rw [h2, Submodule.map_top, LinearMap.range_eq_top]
      exact g.surjective
    · show flagMember r ((tupleSubspace F).map _) = U
      rw [show (tupleEquiv (Fin (m + 1)) g).toLinearMap = eachFactor _ g.toLinearMap from rfl,
        map_eachFactor_tupleSubspace, flagMember_tupleSubspace, hr, hg.1]

/-- The flags over a subspace with a frame have the Euler characteristic of those of the model. -/
theorem subspaceChi_fibreFlags_of_isCutFrame (hg : IsCutFrame a U M U₀ g) :
    subspaceChi (fibreFlags strict d r a U) = subspaceChi (fibreFlags strict d r M U₀) := by
  rw [fibreFlags_eq_image hg,
    subspaceChi_image_linearEquiv _ (isConstructible_fibreFlags strict d r M U₀)]

/-- The flags with a cut over the subspaces with rational frames from one model. -/
theorem subspaceChi_cutFlags_member_of_frames {η : Dual ℂ (ι → ℂ)}
    {X : Set (Submodule ℂ (ι → ℂ))} (hX : IsConstructible (subspaceCoord '' X))
    (hker : ∀ U ∈ X, U ≤ LinearMap.ker η) (γ : Submodule ℂ (ι → ℂ) → (ι → ℂ) ≃ₗ[ℂ] ι → ℂ)
    (hγ : ∀ U ∈ X, IsCutFrame a U M U₀ (γ U))
    (hrat : ∀ i k, ∃ φ, IsRationalOn φ (subspaceCoord '' X) ∧
      ∀ U ∈ X, φ (subspaceCoord U) = LinearMap.toMatrix' (γ U).toLinearMap i k) :
    subspaceChi {P ∈ cutFlags strict d r a η | flagMember r P ∈ X} =
      subspaceChi (fibreFlags strict d r M U₀) * subspaceChi X := by
  classical
  set Over := {P ∈ cutFlags strict d r a η | flagMember r P ∈ X}
  have hbundle := isConstructible_and_chi_bundle hX (isConstructible_fibreFlags strict d r M U₀)
    (fun U => tupleEquiv (Fin (m + 1)) (γ U)) fun u v => by
      obtain ⟨φ, hφ, hφe⟩ := hrat u.2 v.2
      refine ⟨fun x => if u.1 = v.1 then φ x else 0, ?_, fun W hW => ?_⟩
      · by_cases h : u.1 = v.1 <;> simp only [h, if_true, if_false]
        exacts [hφ, IsRationalOn.const 0 _]
      · rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe,
          show tupleEquiv (Fin (m + 1)) (γ W) (Pi.single v 1) u =
            γ W (fun i => Pi.single (M := fun _ => ℂ) v 1 (u.1, i)) u.2 from rfl]
        split_ifs with h
        · dsimp only
          rw [hφe W hW, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
          rw [show (fun i => Pi.single (M := fun _ => ℂ) v 1 (u.1, i)) = Pi.single v.2 1 from
            funext fun i => by
              obtain ⟨q, k⟩ := v
              by_cases hik : i = k <;> simp_all]
        · have h' : ∀ i, (u.1, i) ≠ v := fun i e => h (congrArg Prod.fst e :)
          rw [show (fun i => Pi.single (M := fun _ => ℂ) v 1 (u.1, i)) = 0 from funext fun i => by
            simp [h' i], map_zero, Pi.zero_apply]
  set Q := {P | ∃ W ∈ X, ∃ P₀ ∈ fibreFlags strict d r M U₀,
    P = pairSubspace W (P₀.map (tupleEquiv (Fin (m + 1)) (γ W)).toLinearMap)}
  have hQ : Q = (fun P => pairSubspace (flagMember r P) P) '' Over := by
    ext R
    constructor
    · rintro ⟨W, hW, P₀, hP₀, rfl⟩
      have h : P₀.map (tupleEquiv (Fin (m + 1)) (γ W)).toLinearMap ∈
          fibreFlags strict d r a W :=
        fibreFlags_eq_image (hγ W hW) ▸ ⟨P₀, hP₀, rfl⟩
      obtain ⟨⟨F, hF, h1, h2, h3, h4, -⟩, hW'⟩ := h
      refine ⟨_, ⟨⟨F, hF, h1, h2, h3, h4, ?_⟩, hW'.symm ▸ hW⟩, ?_⟩
      · rw [hF, flagMember_tupleSubspace] at hW'
        exact hW' ▸ hker W hW
      · simp only [hW']
    · rintro ⟨P, ⟨⟨F, rfl, h1, h2, h3, h4, -⟩, hPX⟩, rfl⟩
      obtain ⟨P₀, hP₀, hP⟩ := (fibreFlags_eq_image (strict := strict) (d := d) (r := r)
        (hγ _ hPX)).le (show tupleSubspace F ∈ fibreFlags strict d r a
          (flagMember r (tupleSubspace F)) from
            ⟨⟨F, rfl, h1, h2, h3, h4, by rw [LinearMap.ker_zero]; exact le_top⟩, rfl⟩)
      exact ⟨_, hPX, P₀, hP₀, congrArg (pairSubspace _) hP.symm⟩
  rw [mul_comm, subspaceChi, subspaceChi, subspaceChi, ← hbundle.2, hQ]
  have hOver : IsConstructible (subspaceCoord '' Over) :=
    isConstructible_cutFlags_member strict d r a η hX
  let f : ((Fin (m + 1) × ι) × (Fin (m + 1) × ι) × Bool → ℝ) →
      (ι ⊕ Fin (m + 1) × ι) × (ι ⊕ Fin (m + 1) × ι) × Bool → ℝ := fun x =>
    matrixCoord (fromBlocks (componentMatrix r x) 0 0 (toMatrix x))
  let s : (Fin (m + 1) × ι) × (Fin (m + 1) × ι) × Bool →
      (ι ⊕ Fin (m + 1) × ι) × (ι ⊕ Fin (m + 1) × ι) × Bool :=
    fun t => (.inr t.1, .inr t.2.1, t.2.2)
  have hf : IsRegularOn f (subspaceCoord '' Over) := by
    refine isRegularOn_matrixCoord fun p q => ?_
    rcases p with i | i <;> rcases q with k | k
    exacts [isRationalOn_componentMatrix r i k, IsRationalOn.const _ _, IsRationalOn.const _ _,
      isRationalOn_toMatrix id _ i k]
  have hval : ∀ P ∈ Over, f (subspaceCoord P) =
      subspaceCoord (pairSubspace (flagMember r P) P) := by
    rintro _ ⟨⟨F, rfl, -⟩, -⟩
    rw [subspaceCoord_pairSubspace, flagMember_tupleSubspace]
    simp only [f, componentMatrix_subspaceCoord]
  have hleft : ∀ x, (fun t => f x (s t)) = x := fun x => by
    funext t
    exact congrFun (matrixCoord_toMatrix x) t
  refine chi_eq_of_bijOn hOver (hQ ▸ hbundle.1) f (fun y t => y (s t)) hf
    (isRegularOn_coordMap s _) ⟨fun x _ => hleft x, ?_⟩ ?_ ?_
  · rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    rw [← hval P hP]
    exact congrArg f (hleft _)
  · rintro _ ⟨P, hP, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, (hval P hP).symm⟩
  · rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    rw [← hval P hP]
    exact ⟨P, hP, (hleft _).symm⟩

/-- A frame from a model is an invertible solution of three linear equations in the projector
of the subspace. -/
theorem isCutFrame_iff_matrix (hdim : finrank ℂ U = finrank ℂ U₀) :
    IsCutFrame a U M U₀ g ↔
      (1 - toMatrix (subspaceCoord U)) * LinearMap.toMatrix' g.toLinearMap *
          toMatrix (subspaceCoord U₀) = 0 ∧
      LinearMap.toMatrix' a * LinearMap.toMatrix' g.toLinearMap * toMatrix (subspaceCoord U₀) =
          LinearMap.toMatrix' g.toLinearMap *
            (LinearMap.toMatrix' M * toMatrix (subspaceCoord U₀)) ∧
      (1 - toMatrix (subspaceCoord U)) * LinearMap.toMatrix' a *
          LinearMap.toMatrix' g.toLinearMap =
        (1 - toMatrix (subspaceCoord U)) * LinearMap.toMatrix' g.toLinearMap *
          LinearMap.toMatrix' M := by
  have hfix : ∀ W : Submodule ℂ (ι → ℂ), ∀ v, toMatrix (subspaceCoord W) *ᵥ v = v ↔ v ∈ W :=
    toMatrix_subspaceCoord_mulVec_eq_self_iff
  have he : ∀ v, g v = LinearMap.toMatrix' g.toLinearMap *ᵥ v := fun v => by
    rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  have ha : ∀ v, a v = LinearMap.toMatrix' a *ᵥ v := fun v =>
    (LinearMap.toMatrix'_mulVec a v).symm
  have hM : ∀ v, M v = LinearMap.toMatrix' M *ᵥ v := fun v =>
    (LinearMap.toMatrix'_mulVec M v).symm
  have h0 : (1 - toMatrix (subspaceCoord U)) * LinearMap.toMatrix' g.toLinearMap *
      toMatrix (subspaceCoord U₀) = 0 ↔ U₀.map g.toLinearMap ≤ U := by
    rw [show ∀ A : Matrix ι ι ℂ, A = 0 ↔ ∀ v, A *ᵥ v = 0 from fun A =>
      ⟨fun h v => by rw [h, Matrix.zero_mulVec], fun h => Matrix.ext_of_mulVec_single fun j => by
        rw [h, Matrix.zero_mulVec]⟩]
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
      Submodule.map_le_iff_le_comap, ← he, eq_comm (a := g _), hfix]
    exact ⟨fun h v hv => by simpa [(hfix U₀ v).2 hv] using h v,
      fun h v => h (toMatrix_subspaceCoord_mulVec_mem U₀ v)⟩
  refine and_congr ⟨fun h => h0.2 h.le, fun h => Submodule.eq_of_le_of_finrank_eq (h0.1 h) ?_⟩
    (and_congr ⟨fun h => ?_, fun h v hv => ?_⟩ ⟨fun h => ?_, fun h v => ?_⟩)
  · rw [g.finrank_map_eq, hdim]
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    simp only [← Matrix.mulVec_mulVec, ← he, ← ha, ← hM]
    exact h _ (toMatrix_subspaceCoord_mulVec_mem U₀ _)
  · simp only [he, ha, hM]
    rw [← (hfix U₀ v).2 hv]
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc (LinearMap.toMatrix' a), h]
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    have := (hfix U _).2 (h (Pi.single j 1))
    rw [Matrix.mulVec_sub] at this
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← he, ← ha, ← hM]
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact this.symm
  · have := congrArg (fun A : Matrix ι ι ℂ => A *ᵥ v) h
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← he, ← ha,
      ← hM] at this
    rw [← hfix U, Matrix.mulVec_sub]
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this.symm

/-- The subspaces with a frame from one model fall into pieces with rational frames. -/
theorem exists_isCutFrame_pieces {X : Set (Submodule ℂ (ι → ℂ))}
    (hX : IsConstructible (subspaceCoord '' X))
    (hdim : ∀ U ∈ X, finrank ℂ U = finrank ℂ U₀) (a M : End ℂ (ι → ℂ)) :
    ∃ (N : ℕ) (P : Fin N → Set (Submodule ℂ (ι → ℂ)))
      (γ : Fin N → Submodule ℂ (ι → ℂ) → (ι → ℂ) ≃ₗ[ℂ] ι → ℂ),
      (∀ k, IsConstructible (subspaceCoord '' P k)) ∧
      (Pairwise fun k l => Disjoint (P k) (P l)) ∧
      {U ∈ X | ∃ g, IsCutFrame a U M U₀ g} = ⋃ k, P k ∧
      ∀ k, (∀ U ∈ P k, IsCutFrame a U M U₀ (γ k U)) ∧
        ∀ i j, ∃ φ, IsRationalOn φ (subspaceCoord '' P k) ∧
          ∀ U ∈ P k, φ (subspaceCoord U) = LinearMap.toMatrix' (γ k U).toLinearMap i j := by
  classical
  set Y := subspaceCoord '' X
  set P₀ := toMatrix (subspaceCoord U₀)
  set Ta := LinearMap.toMatrix' a
  set TM := LinearMap.toMatrix' M
  let G : (ι × ι → ℂ) → Matrix ι ι ℂ := fun g => Matrix.of fun i j => g (i, j)
  let φ : Fin 3 × ι × ι → (ι × ι × Bool → ℝ) → (ι × ι → ℂ) → ℂ := fun t x g =>
    if t.1 = 0 then ((1 - toMatrix x) * G g * P₀) t.2.1 t.2.2
    else if t.1 = 1 then
      (Ta * G g * P₀) t.2.1 t.2.2 - ((1 : Matrix ι ι ℂ) * G g * (TM * P₀)) t.2.1 t.2.2
    else ((1 - toMatrix x) * Ta * G g * (1 : Matrix ι ι ℂ)) t.2.1 t.2.2 -
      ((1 - toMatrix x) * G g * TM) t.2.1 t.2.2
  have hlin : ∀ (A : (ι × ι × Bool → ℝ) → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) i j,
      (∀ p q, IsRationalOn (fun x => A x p q) Y) →
        IsAffineOn (fun x g => (A x * G g * B) i j) Y := fun A B i j hA => by
    simp only [Matrix.mul_apply, Finset.sum_mul, G, Matrix.of_apply]
    refine IsAffineOn.sum _ fun l _ => IsAffineOn.sum _ fun k _ => ?_
    have h := (isAffineOn_unknown (k, l) Y).rational_mul
      ((hA i k).mul (IsRationalOn.const (B l j) Y))
    convert h using 2 with x g
    exact funext fun g => by ring
  have hone : ∀ p q, IsRationalOn (fun x : ι × ι × Bool → ℝ => (1 - toMatrix x) p q) Y :=
    fun p q => (IsRationalOn.const ((1 : Matrix ι ι ℂ) p q) Y).sub (isRationalOn_toMatrix id _ p q)
  have hφ : ∀ t, IsAffineOn (φ t) Y := fun t => by
    simp only [φ]
    split_ifs
    · exact hlin _ P₀ _ _ hone
    · exact (hlin (fun _ => Ta) P₀ _ _ fun p q => IsRationalOn.const _ _).sub
        (hlin (fun _ => 1) (TM * P₀) _ _ fun p q => IsRationalOn.const _ _)
    · exact (hlin (fun x => (1 - toMatrix x) * Ta) 1 _ _
        (IsRationalOn.matrix_mul hone fun p q => IsRationalOn.const _ _)).sub
        (hlin _ TM _ _ hone)
  obtain ⟨N, S, g, hS, hSd, hSU, hgrat, hgsol⟩ :=
    exists_rational_affine_solution_pieces hX hφ
      (Matrix.of fun i j => MvPolynomial.X (i, j) : Matrix ι ι (MvPolynomial (ι × ι) ℂ)).det
  have hdet : ∀ g : ι × ι → ℂ, MvPolynomial.eval g
      (Matrix.of fun i j => MvPolynomial.X (i, j) : Matrix ι ι (MvPolynomial (ι × ι) ℂ)).det =
        (G g).det := fun g => by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [G]
  -- the equations say that the matrix is a frame
  have hsol : ∀ U ∈ X, ∀ (g : ι × ι → ℂ) (e : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ),
      LinearMap.toMatrix' e.toLinearMap = G g →
        ((∀ t, φ t (subspaceCoord U) g = 0) ↔ IsCutFrame a U M U₀ e) := fun U hU g e he => by
    rw [isCutFrame_iff_matrix (hdim U hU), he, ← Matrix.ext_iff, ← Matrix.ext_iff,
      ← Matrix.ext_iff]
    simp [φ, Prod.forall, Fin.forall_fin_succ, sub_eq_zero, P₀, Ta, TM]
  have hequiv : ∀ k, ∀ x ∈ S k, IsUnit (G (g k x)).det := fun k x hx =>
    isUnit_iff_ne_zero.2 (hdet (g k x) ▸ (hgsol k x hx).2)
  let γ : Fin N → Submodule ℂ (ι → ℂ) → (ι → ℂ) ≃ₗ[ℂ] ι → ℂ := fun k U =>
    if h : IsUnit (G (g k (subspaceCoord U))).det then
      Matrix.toLinearEquiv' _ ((G (g k (subspaceCoord U))).invertibleOfIsUnitDet h)
    else LinearEquiv.refl ℂ _
  have hγ : ∀ k U, subspaceCoord U ∈ S k →
      LinearMap.toMatrix' (γ k U).toLinearMap = G (g k (subspaceCoord U)) := fun k U hU => by
    have hc := hequiv k _ hU
    simp only [γ, dif_pos hc]
    exact LinearMap.toMatrix'_toLin' _
  have hSY : ∀ k, S k ⊆ Y := fun k x hx => (hSU.ge (mem_iUnion.2 ⟨k, hx⟩)).1
  refine ⟨N, fun k => {U ∈ X | subspaceCoord U ∈ S k}, γ, fun k => ?_, fun k l hkl => ?_, ?_,
    fun k => ⟨fun U hU => (hsol U hU.1 _ _ (hγ k U hU.2)).1 (hgsol k _ hU.2).1, fun i j =>
      ⟨fun x => g k x (i, j), (hgrat k (i, j)).mono ?_, fun U hU => by rw [hγ k U hU.2]; rfl⟩⟩⟩
  · convert hS k using 1
    exact Subset.antisymm (image_subset_iff.2 fun U hU => hU.2) fun x hx => by
      obtain ⟨U, hU, rfl⟩ := hSY k hx
      exact ⟨U, ⟨hU, hx⟩, rfl⟩
  · exact disjoint_left.2 fun U h h' => disjoint_left.1 (hSd hkl) h.2 h'.2
  · ext U
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hU, e, he⟩ => ?_, fun ⟨k, hU, hk⟩ =>
      ⟨hU, _, (hsol U hU _ _ (hγ k U hk)).1 (hgsol k _ hk).1⟩⟩
    let g₀ : ι × ι → ℂ := fun q => LinearMap.toMatrix' e.toLinearMap q.1 q.2
    have hne : (G g₀).det ≠ 0 := fun h0 => by
      have h1 : G g₀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        show LinearMap.toMatrix' e.toLinearMap * _ = 1
        rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
      simpa [h0] using congrArg Matrix.det h1
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hSU.le ⟨⟨U, hU, rfl⟩, g₀, (hsol U hU g₀ e rfl).2 he,
      by rw [hdet]; exact hne⟩)
    exact ⟨k, hU, hk⟩
  · exact image_subset_iff.2 fun U hU => hU.2

/-- **Flags with a cut over the subspaces of finitely many models.** If each subspace of `X` has
a frame from a model and all the models have the fibre value `K`, the flags over `X` have the
value `K` times that of `X`. -/
theorem subspaceChi_cutFlags_member (strict : Bool) (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (U₀ : Submodule ℂ (ι → ℂ))
    (models : Finset (End ℂ (ι → ℂ))) {K : ℤ}
    (hK : ∀ M ∈ models, subspaceChi (fibreFlags strict d r M U₀) = K)
    {X : Set (Submodule ℂ (ι → ℂ))} (hX : IsConstructible (subspaceCoord '' X))
    (hker : ∀ U ∈ X, U ≤ LinearMap.ker η)
    (hmod : ∀ U ∈ X, ∃ M ∈ models, ∃ g, IsCutFrame a U M U₀ g) :
    subspaceChi {P ∈ cutFlags strict d r a η | flagMember r P ∈ X} = K * subspaceChi X := by
  classical
  induction models using Finset.induction_on generalizing X with
  | empty =>
    obtain rfl : X = ∅ := eq_empty_of_forall_notMem fun U hU => by
      obtain ⟨M, hM, -⟩ := hmod U hU
      exact Finset.notMem_empty M hM
    simp [subspaceChi, Constructible.chi_empty]
  | insert M t _ ih =>
    have hdim : ∀ U ∈ X, finrank ℂ U = finrank ℂ U₀ := fun U hU => by
      obtain ⟨M', -, g, hg⟩ := hmod U hU
      rw [← hg.1, g.finrank_map_eq]
    obtain ⟨N, P, γ, hP, hPd, hPX, hPγ⟩ := exists_isCutFrame_pieces hX hdim a M
    set X₁ := {U ∈ X | ∃ g, IsCutFrame a U M U₀ g}
    set X₂ := X \ X₁
    have hX₁ : IsConstructible (subspaceCoord '' X₁) := by
      rw [hPX, image_iUnion]
      simpa using IsConstructible.iUnion_finset Finset.univ fun k _ => hP k
    have hX₂ : IsConstructible (subspaceCoord '' X₂) := by
      rw [image_sdiff subspaceCoord_injective]
      exact hX.diff hX₁
    have h₁ : subspaceChi {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ X₁} =
        K * subspaceChi X₁ := by
      have hsub : ∀ k, ∀ U ∈ P k, U ∈ X := fun k U hU =>
        (hPX.ge (mem_iUnion.2 ⟨k, hU⟩)).1
      rw [show {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ X₁} =
          ⋃ k, {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ P k} by
            rw [hPX]; ext Q; simp, hPX]
      have hone : ∀ (β : Type) [Fintype β] [DecidableEq β]
          (A : Fin N → Set (Submodule ℂ (β → ℂ))),
          (∀ k, IsConstructible (subspaceCoord '' A k)) →
          (Pairwise fun k l => Disjoint (A k) (A l)) →
            subspaceChi (⋃ k, A k) = ∑ k, subspaceChi (A k) := fun β _ _ A hA hAd => by
        rw [subspaceChi, image_iUnion, ← biUnion_univ, ← Finset.coe_univ]
        exact chi_iUnion_finset _ (fun k _ => hA k) fun k _ l _ hkl =>
          (disjoint_image_iff subspaceCoord_injective).2 (hAd hkl)
      rw [hone _ P hP hPd,
        hone _ _ (fun k => isConstructible_cutFlags_member strict d r a η (hP k))
          fun k l hkl => disjoint_left.2 fun Q h h' => disjoint_left.1 (hPd hkl) h.2 h'.2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [subspaceChi_cutFlags_member_of_frames (hP k) (fun U hU => hker U (hsub k U hU)) (γ k)
        (hPγ k).1 (hPγ k).2, hK M (Finset.mem_insert_self M t)]
    have h₂ := ih (fun M' hM' => hK M' (Finset.mem_insert_of_mem hM')) hX₂
      (fun U hU => hker U hU.1) fun U hU => by
        obtain ⟨M', hM', hg⟩ := hmod U hU.1
        rcases Finset.mem_insert.1 hM' with rfl | h
        exacts [absurd ⟨hU.1, hg⟩ hU.2, ⟨M', h, hg⟩]
    have hsplit : X = X₁ ∪ X₂ := (union_sdiff_cancel (fun U hU => hU.1)).symm
    rw [show {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ X} =
        {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ X₁} ∪
          {Q ∈ cutFlags strict d r a η | flagMember r Q ∈ X₂} by
            conv_lhs => rw [hsplit]
            ext Q; simp [and_or_left],
      subspaceChi_union (isConstructible_cutFlags_member strict d r a η hX₁)
        (isConstructible_cutFlags_member strict d r a η hX₂)
        (disjoint_left.2 fun Q h h' => h'.2.2 h.2), h₁, h₂, ← mul_add]
    conv_rhs => rw [hsplit, subspaceChi_union hX₁ hX₂ disjoint_sdiff_self_right]

end SkeinStructure.PlaneCurve

end
