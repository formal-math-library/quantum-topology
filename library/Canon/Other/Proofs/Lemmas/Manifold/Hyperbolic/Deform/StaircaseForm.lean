import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Staircase

/-!
# The closed two-form of a Čech cocycle of degree two

A cocycle of constants on the triple intersections gives a closed two-form on the union, equal to
the derivative of the local primitives that the staircase gives. It is equivariant if the cocycle
and the partition are, it vanishes where the cocycle does, and if it is exact by forms with local
primitives, the cocycle is a coboundary.

## Main results

* `Canon.EquivariantForm.twoForm`
* `Canon.EquivariantForm.IsAdapted.twoForm_eq`
* `Canon.EquivariantForm.IsAdapted.exists_eq_coboundary`
-/

noncomputable section

open Set Topology ContinuousAlternatingMap Filter
open scoped ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon.EquivariantForm

variable {X : Type*} {q m : ℕ} {χ : X → Space → ℝ} {U : X → Set Space} {W : Set Space}

/-- The two-form of a cocycle of degree two. -/
def twoForm (χ : X → Space → ℝ) (c : (Fin 3 → X) → Sl2) : Form 2 :=
  glue χ fun x => step χ (step χ (constForm c)) ![x]

/-- A family of forms is equivariant for a permutation of the indices by an isometry. -/
def IsEquivariantFamily (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (σ : X ≃ X)
    (F : (Fin m → X) → Form q) : Prop :=
  ∀ s : Fin m → X, ∀ v ∈ upperHalf,
    (F (σ ∘ s) (chartMap γ v)).compContinuousLinearMap (fderiv ℝ (chartMap γ) v) =
      (Sl2.adjoint γ).compContinuousAlternatingMap (F s v)

/-- The alternating sum of a function of `m + 1` indices over the omitted one. -/
def alternatingSum (c : (Fin (m + 1) → X) → Sl2) (s : Fin (m + 2) → X) : Sl2 :=
  ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) • c (s ∘ j.succAbove)

/-- A function without alternating sums on the intersections is a cocycle of forms of degree
zero. -/
theorem isCocycle_constForm {c : (Fin (m + 1) → X) → Sl2}
    (hc : ∀ s : Fin (m + 2) → X, ∀ v, (∀ j, v ∈ U (s j)) → alternatingSum c s = 0) :
    IsCocycle U (constForm c) := fun s v hv => by
  ext1 u
  simp only [ContinuousAlternatingMap.sum_apply, constForm]
  exact hc s v hv

section Equivariance

variable {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {σ : X ≃ X}

/-- Constants that the isometry turns by its action on the algebra are an equivariant family. -/
theorem isEquivariantFamily_constForm {c : (Fin m → X) → Sl2}
    (hc : ∀ s, c (σ ∘ s) = Sl2.adjoint γ (c s)) : IsEquivariantFamily γ σ (constForm c) :=
  fun s v _ => by
    ext1 u
    exact hc s

namespace IsAdapted

variable (hA : IsAdapted χ U W)
  (hχ : ∀ x, ∀ v ∈ upperHalf, χ (σ x) (chartMap γ v) = χ x v)

include hA hχ

/-- An average of an equivariant family is equivariant. -/
theorem isEquivariantFamily_homotopy {F : (Fin (m + 1) → X) → Form q}
    (hF : IsEquivariantFamily γ σ F) : IsEquivariantFamily γ σ (homotopy χ F) := fun s v hv => by
  obtain ⟨t, ht⟩ := hA.exists_eventually_glue_eq (q := q) hv
  obtain ⟨t', ht'⟩ := hA.exists_eventually_glue_eq (q := q) (mapsTo_chartMap γ hv)
  classical
  ext1 u
  simp only [compContinuousLinearMap_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, homotopy]
  have hfin : ∀ {w : Space}, w ∈ upperHalf → ∀ G : X → Form q,
      (Function.support fun x => χ x w • G x w).Finite := fun {w} hw G => by
    obtain ⟨N, hN, hfin⟩ := hA.exists_finite w hw
    exact hfin.subset fun x hx => ⟨w, subset_tsupport _ fun h0 => hx (by
      simp only [h0]; exact zero_smul ℝ _), mem_of_mem_nhds hN⟩
  let ev : ∀ _ : Fin q → Space, (Space [⋀^Fin q]→L[ℝ] Sl2) →+ Sl2 := fun u =>
    { toFun := fun a => a u, map_zero' := rfl, map_add' := fun _ _ => rfl }
  show ev _ (glue χ _ (chartMap γ v)) = Sl2.adjoint γ (ev u (glue χ _ v))
  rw [glue, glue, AddMonoidHom.map_finsum _ (hfin (mapsTo_chartMap γ hv) fun y =>
      F (Fin.cons y (σ ∘ s))),
    AddMonoidHom.map_finsum _ (hfin hv fun y => F (Fin.cons y s)),
    show Sl2.adjoint γ (∑ᶠ x, ev u (χ x v • F (Fin.cons x s) v)) =
      ∑ᶠ x, Sl2.adjoint γ (ev u (χ x v • F (Fin.cons x s) v)) from
      (Sl2.adjoint γ).toLinearMap.toAddMonoidHom.map_finsum
        ((hfin hv fun y => F (Fin.cons y s)).subset fun x hx h0 =>
          hx ((congrArg (ev u) h0).trans (_root_.map_zero _)))]
  refine ((finsum_comp_equiv σ).symm.trans (finsum_congr fun x => ?_))
  show χ (σ x) (chartMap γ v) • F (Fin.cons (σ x) (σ ∘ s)) (chartMap γ v) _ =
    Sl2.adjoint γ (χ x v • F (Fin.cons x s) v u)
  have h := congrArg (· u) (hF (Fin.cons x s) v hv)
  simp only [compContinuousLinearMap_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply] at h
  rw [hχ x v hv, map_smul, ← h, Fin.comp_cons]

/-- A step keeps equivariance. -/
theorem isEquivariantFamily_step {F : (Fin (m + 1) → X) → Form q}
    (hs : ∀ s, ContDiffOn ℝ ∞ (F s) upperHalf) (hF : IsEquivariantFamily γ σ F) :
    IsEquivariantFamily γ σ (step χ F) := fun s v hv => by
  have hK : ∀ s w, w ∈ upperHalf → DifferentiableAt ℝ (homotopy χ F s) w := fun s w hw =>
    ((hA.contDiffOn_homotopy hs s).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  rw [step, step, ← extDeriv_pullback (r := ∞) (hK _ _ (mapsTo_chartMap γ hv))
    ((contDiffOn_chartMap γ).contDiffAt (isOpen_upperHalf.mem_nhds hv))
    (by simp; exact WithTop.coe_le_coe.2 le_top),
    ← extDeriv_compContinuousAlternatingMap _ (hK s v hv)]
  exact Filter.EventuallyEq.extDeriv_eq (Filter.mem_of_superset (isOpen_upperHalf.mem_nhds hv)
    fun w hw => hA.isEquivariantFamily_homotopy hχ hF s w hw)

/-- The two-form of an equivariant cocycle is equivariant. -/
theorem twoForm_equivariant {c : (Fin 3 → X) → Sl2} (hc : ∀ s, c (σ ∘ s) = Sl2.adjoint γ (c s))
    {v : Space} (hv : v ∈ upperHalf) (u : Fin 2 → Space) :
    twoForm χ c (chartMap γ v) (fun j => fderiv ℝ (chartMap γ) v (u j)) =
      Sl2.adjoint γ (twoForm χ c v u) := by
  have h1 := hA.isEquivariantFamily_step hχ (fun s => contDiffOn_constForm c s _)
    (isEquivariantFamily_constForm hc)
  have h2 := hA.isEquivariantFamily_step hχ
    (hA.contDiffOn_step fun s => contDiffOn_constForm c s _) h1
  have h3 : IsEquivariantFamily γ σ
      (fun s : Fin 1 → X => step χ (step χ (constForm c)) s) := h2
  have key : homotopy χ (fun s : Fin 1 → X => step χ (step χ (constForm c)) s) ![] =
      twoForm χ c := by
    refine congrArg (glue χ) (funext fun x => ?_)
    congr 1
  have h := congrArg (· u) (hA.isEquivariantFamily_homotopy hχ h3 ![] v hv)
  rw [show (σ ∘ ![] : Fin 0 → X) = ![] from Subsingleton.elim _ _, key] at h
  exact h

end IsAdapted

end Equivariance

namespace IsAdapted

variable (hA : IsAdapted χ U W) {c : (Fin 3 → X) → Sl2}

include hA

/-- The two-form is smooth. -/
theorem contDiffOn_twoForm : ContDiffOn ℝ ∞ (twoForm χ c) upperHalf :=
  hA.contDiffOn_glue fun _ => hA.contDiffOn_step
    (hA.contDiffOn_step fun s => contDiffOn_constForm c s _) _

omit hA in
/-- A step vanishes where the forms of the indices present vanish. -/
theorem step_eq_zero {F : (Fin (m + 1) → X) → Form q} {N : Set Space} (hN : IsOpen N)
    (s : Fin m → X)
    (h : ∀ x, (tsupport (χ x) ∩ N).Nonempty → ∀ w ∈ N, F (Fin.cons x s) w = 0) {v : Space}
    (hv : v ∈ N) : step χ F s v = 0 := by
  have h0 : homotopy χ F s =ᶠ[𝓝 v] fun _ => 0 := Filter.mem_of_superset (hN.mem_nhds hv)
    fun w hw => finsum_eq_zero_of_forall_eq_zero fun x => by
      by_cases hx : χ x w = 0
      · rw [hx]; exact zero_smul ℝ _
      · show χ x w • F (Fin.cons x s) w = 0
        rw [h x ⟨w, subset_tsupport _ hx, hw⟩ w hw, smul_zero]
  rw [step, h0.extDeriv_eq, extDeriv, fderiv_fun_const, Pi.zero_apply,
    ← alternatizeUncurryFinCLM_apply, _root_.map_zero]

omit hA in
/-- The two-form vanishes on an open set near which the cocycle does. -/
theorem twoForm_eq_zero {N : Set Space} (hN : IsOpen N)
    (h : ∀ s : Fin 3 → X, (∀ j, (tsupport (χ (s j)) ∩ N).Nonempty) → c s = 0) {v : Space}
    (hv : v ∈ N) : twoForm χ c v = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases hx : χ x v = 0
  · rw [hx]; exact zero_smul ℝ _
  have h1 : ∀ y, (tsupport (χ y) ∩ N).Nonempty → ∀ w ∈ N,
      step χ (constForm c) (Fin.cons y ![x]) w = 0 := fun y hy w hw =>
    step_eq_zero hN _ (fun z hz w _ => by
      rw [constForm, h (Fin.cons z (Fin.cons y ![x])) (Fin.cases hz (Fin.cases hy
        (Fin.cases (show (tsupport (χ x) ∩ N).Nonempty from ⟨v, subset_tsupport _ hx, hv⟩)
          fun j => j.elim0)))]
      ext1 u
      rfl) hw
  show χ x v • step χ (step χ (constForm c)) ![x] v = 0
  rw [step_eq_zero hN _ h1 hv, smul_zero]

/-- The two-form vanishes at a point of the open set if the cocycle does on the indices there. -/
theorem twoForm_eq_zero_of_mem {v : Space} (hv : v ∈ W)
    (h : ∀ s : Fin 3 → X, (∀ j, v ∈ U (s j)) → c s = 0) : twoForm χ c v = 0 := by
  obtain ⟨N, hN, hfin⟩ := hA.exists_finite v (hA.subset_upperHalf hv)
  set N' := interior N \ ⋃ x ∈ {x | (tsupport (χ x) ∩ N).Nonempty ∧ v ∉ tsupport (χ x)},
    tsupport (χ x)
  have hN' : IsOpen N' := isOpen_interior.sdiff
    ((hfin.subset fun x hx => hx.1).isClosed_biUnion fun x _ => isClosed_tsupport _)
  refine twoForm_eq_zero hN' (fun s hs => h s fun j => ?_)
    ⟨mem_interior_iff_mem_nhds.2 hN, fun hmem => ?_⟩
  · obtain ⟨w, hw, hwN, hwU⟩ := hs j
    refine hA.mem_of_mem_tsupport _ v hv ?_
    by_contra hvs
    exact hwU (mem_biUnion (show s j ∈ {x | (tsupport (χ x) ∩ N).Nonempty ∧ v ∉ tsupport (χ x)}
      from ⟨⟨w, hw, interior_subset hwN⟩, hvs⟩) hw)
  · obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 hmem
    exact hx.2 hx'

variable (hc : ∀ s : Fin 4 → X, ∀ v, (∀ j, v ∈ U (s j)) → alternatingSum c s = 0)

include hc

/-- The second step is a cocycle of two-forms on the single sets. -/
theorem isCocycle_twoStep : IsCocycle U (step χ (step χ (constForm c))) := by
  refine hA.isCocycle_step (hA.isCocycle_step (isCocycle_constForm hc)
    (fun s => contDiffOn_constForm c s _) fun s v _ => extDeriv_constForm c s v)
    (hA.contDiffOn_step fun s => contDiffOn_constForm c s _) fun s v hv => ?_
  exact hA.extDeriv_step (fun s => contDiffOn_constForm c s _) s
    (hA.subset_upperHalf (hA.apply_subset _ (hv 0)))

/-- On the set of an index the two-form is that of the index. -/
theorem twoForm_eq {x : X} {v : Space} (hx : v ∈ U x) :
    twoForm χ c v = step χ (step χ (constForm c)) ![x] v := by
  refine hA.glue_eq (hA.apply_subset x hx) fun y hy => ?_
  have h := hA.isCocycle_twoStep hc ![y, x] v (Fin.cases hy (Fin.cases hx fun j => j.elim0))
  have e0 : (![y, x] : Fin 2 → X) ∘ (0 : Fin 2).succAbove = ![x] := by
    ext i; fin_cases i; rfl
  have e1 : (![y, x] : Fin 2 → X) ∘ (1 : Fin 2).succAbove = ![y] := by
    ext i; fin_cases i; rfl
  rw [Fin.sum_univ_two, e0, e1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, add_neg_eq_zero] at h
  exact h.symm

/-- The two-form is closed on the open set. -/
theorem extDeriv_twoForm {v : Space} (hv : v ∈ W) : extDeriv (twoForm χ c) v = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, v ∈ U x := by
    by_contra hne
    push Not at hne
    have h1 : ∀ x, χ x v = 0 := fun x => by_contra fun hx =>
      hne x (hA.mem_of_mem_tsupport x v hv (subset_tsupport _ hx))
    simpa [h1] using hA.finsum_eq_one v hv
  rw [Filter.EventuallyEq.extDeriv_eq (Filter.mem_of_superset ((hA.isOpen_apply x).mem_nhds hx)
    fun w hw => hA.twoForm_eq hc hw)]
  exact hA.extDeriv_step (hA.contDiffOn_step fun s => contDiffOn_constForm c s _) _
    (hA.subset_upperHalf hv)

/-- A cocycle whose two-form is `dβ` is a coboundary, by the difference of the staircase and
given primitives `g x` of `ζ x - β`: on each intersection of two sets, which is preconnected,
that difference is constant. -/
theorem exists_eq_coboundary (hUc : ∀ x y, IsPreconnected (U x ∩ U y)) {β : Form 1}
    {g : X → Form 0} (hg : ∀ x, ContDiffOn ℝ ∞ (g x) (U x))
    (hgd : ∀ x, ∀ v ∈ U x, extDeriv (g x) v + β v = homotopy χ (step χ (constForm c)) ![x] v) :
    ∃ e : (Fin 2 → X) → Sl2,
      (∀ s : Fin 2 → X, ∀ v, v ∈ U (s 0) → v ∈ U (s 1) →
        e s = (homotopy χ (constForm c) s v - g (s 1) v + g (s 0) v) ![]) ∧
      ∀ s : Fin 3 → X, ∀ v, (∀ j, v ∈ U (s j)) → c s = alternatingSum e s := by
  classical
  set d : (Fin 2 → X) → Form 0 := fun s v => homotopy χ (constForm c) s v - g (s 1) v + g (s 0) v
  have hd : ∀ s, ∀ v ∈ U (s 0) ∩ U (s 1), ∀ w ∈ U (s 0) ∩ U (s 1), d s v ![] = d s w ![] := by
    intro s v hv w hw
    set V := U (s 0) ∩ U (s 1)
    have hV : IsOpen V := (hA.isOpen_apply _).inter (hA.isOpen_apply _)
    have hsub : V ⊆ upperHalf := fun z hz => hA.subset_upperHalf (hA.apply_subset _ hz.1)
    have hK : ContDiffOn ℝ ∞ (homotopy χ (constForm c) s) V :=
      (hA.contDiffOn_homotopy (fun s => contDiffOn_constForm c s _) s).mono hsub
    have h0 : ∀ z ∈ V, HasFDerivAt (fun z => d s z ![]) (0 : Space →L[ℝ] Sl2) z := fun z hz => by
      have dK := (hK.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hz)
      have d1 := ((hg (s 1)).differentiableOn (by simp)).differentiableAt
        ((hA.isOpen_apply _).mem_nhds hz.2)
      have d0 := ((hg (s 0)).differentiableOn (by simp)).differentiableAt
        ((hA.isOpen_apply _).mem_nhds hz.1)
      have hdd : extDeriv (d s) z = 0 := by
        have hsum := hA.sum_homotopy_eq (hA.isCocycle_step (isCocycle_constForm hc)
          (fun s => contDiffOn_constForm c s _) fun s v _ => extDeriv_constForm c s v)
          (s := s) (v := z) (Fin.cases hz.1 (Fin.cases hz.2 fun j => j.elim0))
        have e0 : s ∘ (0 : Fin 2).succAbove = ![s 1] := by ext i; fin_cases i; rfl
        have e1 : s ∘ (1 : Fin 2).succAbove = ![s 0] := by ext i; fin_cases i; rfl
        rw [Fin.sum_univ_two, e0, e1, ← hgd _ z hz.1, ← hgd _ z hz.2, Fin.val_zero, Fin.val_one,
          pow_zero, pow_one, one_smul, neg_one_smul] at hsum
        have hadd : extDeriv (d s) z = extDeriv (homotopy χ (constForm c) s) z -
            extDeriv (g (s 1)) z + extDeriv (g (s 0)) z := by
          simp only [extDeriv, ← alternatizeUncurryFinCLM_apply]
          rw [← _root_.map_sub, ← _root_.map_add]
          exact congrArg _ ((fderiv_fun_add (dK.sub d1) d0).trans (by rw [fderiv_sub dK d1]))
        rw [hadd, show extDeriv (homotopy χ (constForm c) s) z = step χ (constForm c) s z from rfl,
          ← hsum]
        abel
      have hdiff : DifferentiableAt ℝ (d s) z := (dK.sub d1).add d0
      have h1 := hdiff.hasFDerivAt.continuousAlternatingMap_apply_const ![]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      have h2 := congrArg (fun a => a ![u]) hdd
      rw [extDeriv_apply hdiff] at h2
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at h2
      rw [show (Fin.removeNth 0 ![u] : Fin 0 → Space) = ![] from Subsingleton.elim _ _,
        h1.fderiv] at h2
      simpa using h2
    exact hV.is_const_of_fderiv_eq_zero (hUc _ _)
      (fun z hz => (h0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h0 z hz).fderiv) hv hw
  set e : (Fin 2 → X) → Sl2 := fun s =>
    if h : (U (s 0) ∩ U (s 1)).Nonempty then d s h.choose ![] else 0
  have he : ∀ (s : Fin 2 → X) v, v ∈ U (s 0) → v ∈ U (s 1) → e s = d s v ![] := fun s v h0 h1 =>
    (dif_pos (⟨v, h0, h1⟩ : (U (s 0) ∩ U (s 1)).Nonempty)).trans
      (hd s _ (Exists.choose_spec (⟨v, h0, h1⟩ : (U (s 0) ∩ U (s 1)).Nonempty)) v ⟨h0, h1⟩)
  refine ⟨e, he, fun s v hv => ?_⟩
  have hsum := congrArg (fun a => a ![]) (hA.sum_homotopy_eq (isCocycle_constForm hc) hv)
  simp only [ContinuousAlternatingMap.sum_apply] at hsum
  have key : ∀ j : Fin 3, e (s ∘ j.succAbove) = d (s ∘ j.succAbove) v ![] := fun j =>
    he _ v (hv _) (hv _)
  rw [Fin.sum_univ_three] at hsum
  rw [alternatingSum, Fin.sum_univ_three, key 0, key 1, key 2,
    show c s = constForm c s v ![] from rfl, ← hsum]
  simp only [d, Function.comp_apply, show (0 : Fin 3).succAbove 0 = 1 from rfl,
    show (0 : Fin 3).succAbove 1 = 2 from rfl, show (1 : Fin 3).succAbove 0 = 0 from rfl,
    show (1 : Fin 3).succAbove 1 = 2 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
    show (2 : Fin 3).succAbove 1 = 1 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_smul, neg_one_sq, neg_one_smul,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply]
  abel

end IsAdapted

end Canon.EquivariantForm

end
