/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Refine
import Mathlib.Topology.Connected.Clopen

/-!
# Cocycles on a product and their slices

For a cocycle of a finite cover of a product `Y × V` of compact Hausdorff spaces the slices at
two nearby points differ by a cocycle close to zero.  So a coboundary on one slice gives one on
the product with a neighbourhood, and over a connected `V` all slices are coboundaries as soon
as one is.  In degree two this holds after a refinement of the cover.

## Main results

* `AngleCocycle.exists_nhds_isTrivial₁`, `AngleCocycle.exists_nhds_isTrivialRefined₂`: from a
  slice to a neighbourhood.
* `AngleCocycle.isTrivial₁_slice`, `AngleCocycle.isTrivialRefined₂_slice`: over a connected base.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

/-- A cocycle in degree two is a coboundary after a refinement of the cover. -/
def IsTrivialRefined₂ {ι X : Type*} [TopologicalSpace X] (U : ι → Set X)
    (c : ι → ι → ι → X → UnitAddCircle) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (A : κ → Set X) (π : κ → ι), (∀ k, IsOpen (A k)) ∧
    (∀ x, ∃ k, x ∈ A k) ∧ (∀ k, A k ⊆ U (π k)) ∧
    IsTrivial₂ A fun a b d x => c (π a) (π b) (π d) x

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] [CompactSpace Y] [T2Space Y]
  [CompactSpace V] [T2Space V] {ι : Type} {W : ι → Set (Y × V)} (hW : ∀ a, IsOpen (W a))
  (hcov : ∀ q, ∃ a, q ∈ W a)

include hW hcov in
/-- Near a slice a cover of a product is refined by boxes with closed sides. -/
theorem exists_boxes (v₀ : V) :
    ∃ (κ : Type) (_ : Fintype κ) (A : κ → Set Y) (K : Set V) (π : κ → ι), K ∈ 𝓝 v₀ ∧
      IsClosed K ∧ (∀ k, IsOpen (A k)) ∧ (∀ y, ∃ k, y ∈ A k) ∧
      ∀ k, closure (A k) ×ˢ K ⊆ W (π k) := by
  classical
  choose a ha using fun y : Y => hcov (y, v₀)
  have hbox : ∀ y, ∃ C₁ ∈ 𝓝 y, ∃ C₂ ∈ 𝓝 v₀, IsClosed C₁ ∧ IsClosed C₂ ∧
      C₁ ×ˢ C₂ ⊆ W (a y) := fun y => by
    obtain ⟨O₁, O₂, hO₁, hO₂, hy, hv, hsub⟩ := isOpen_prod_iff.1 (hW (a y)) y v₀ (ha y)
    obtain ⟨C₁, hC₁, hc₁, hs₁⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hy)
    obtain ⟨C₂, hC₂, hc₂, hs₂⟩ := exists_mem_nhds_isClosed_subset (hO₂.mem_nhds hv)
    exact ⟨C₁, hC₁, C₂, hC₂, hc₁, hc₂, (prod_mono hs₁ hs₂).trans hsub⟩
  choose C₁ hC₁ C₂ hC₂ hc₁ hc₂ hsub using hbox
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (C₁ y))
    (fun _ => isOpen_interior) fun y _ => mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hC₁ y)⟩
  refine ⟨t, inferInstance, fun k => interior (C₁ k), ⋂ k : t, C₂ k, fun k => a k,
    iInter_mem.2 fun k => hC₂ k, isClosed_iInter fun k => hc₂ k,
    fun _ => isOpen_interior, fun y => ?_, fun k q hq => hsub k
      ⟨(hc₁ k).closure_subset_iff.2 interior_subset hq.1, mem_iInter.1 hq.2 k⟩⟩
  obtain ⟨y', hy', hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact ⟨⟨y', hy'⟩, hy⟩

omit [T2Space Y] in
/-- Finitely many functions on boxes over a neighbourhood vary little near a slice. -/
theorem exists_nhds_forall_near {κ : Type} [Finite κ] {C : κ → Set Y} (hC : ∀ k, IsClosed (C k))
    {K : Set V} {v₀ : V} (hK : K ∈ 𝓝 v₀) {g : κ → Y × V → UnitAddCircle}
    (hg : ∀ k, ContinuousOn (g k) (C k ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ∈ 𝓝 v₀, IsClosed L ∧ L ⊆ K ∧
      ∀ k, ∀ y ∈ C k, ∀ v ∈ L, ∀ v' ∈ L, ‖g k (y, v) - g k (y, v')‖ < ε := by
  let P : κ → V × V → Y → Prop := fun k p y =>
    y ∈ C k → p.1 ∈ K → p.2 ∈ K → ‖g k (y, p.1) - g k (y, p.2)‖ < ε
  have hk : ∀ k, ∀ᶠ p : V × V in 𝓝 (v₀, v₀), ∀ y ∈ C k, P k p y := fun k => by
    refine (hC k).isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    let S : Set ((V × V) × Y) := (K ×ˢ K) ×ˢ C k
    have hc : ContinuousOn (fun z : (V × V) × Y => ‖g k (z.2, z.1.1) - g k (z.2, z.1.2)‖) S :=
      (((hg k).comp (f := fun z : (V × V) × Y => (z.2, z.1.1)) (by fun_prop)
          fun z hz => ⟨hz.2, hz.1.1⟩).sub
        ((hg k).comp (f := fun z : (V × V) × Y => (z.2, z.1.2)) (by fun_prop)
          fun z hz => ⟨hz.2, hz.1.2⟩)).norm
    have hlim := (hc ((v₀, v₀), y) ⟨⟨mem_of_mem_nhds hK, mem_of_mem_nhds hK⟩,
      hy⟩).eventually_lt_const (show ‖g k (y, v₀) - g k (y, v₀)‖ < ε by simpa using hε)
    rw [eventually_nhdsWithin_iff] at hlim
    exact hlim.mono fun z hz hzy h₁ h₂ => hz ⟨⟨h₁, h₂⟩, hzy⟩
  have hall : ∀ᶠ p : V × V in 𝓝 (v₀, v₀), p.1 ∈ K ∧ p.2 ∈ K ∧ ∀ k, ∀ y ∈ C k, P k p y :=
    ((continuous_fst.tendsto (v₀, v₀)).eventually hK).and
      (((continuous_snd.tendsto (v₀, v₀)).eventually hK).and (eventually_all.2 hk))
  rw [nhds_prod_eq] at hall
  obtain ⟨L₀, hL₀, hL⟩ := (eventually_prod_self_iff
    (r := fun v v' => v ∈ K ∧ v' ∈ K ∧ ∀ k, ∀ y ∈ C k, P k (v, v') y)).1 hall
  obtain ⟨L, hL', hLc, hLs⟩ := exists_mem_nhds_isClosed_subset hL₀
  exact ⟨L, hL', hLc, fun v hv => (hL v (hLs hv) v (hLs hv)).1, fun k y hy v hv v' hv' =>
    have h := hL v (hLs hv) v' (hLs hv')
    h.2.2 k y hy hy h.1 h.2.1⟩

include hW hcov in
/-- **Degree one, near a slice.** A cocycle that is a coboundary on a slice near `v₀` is one on
the product with a fixed closed neighbourhood of `v₀`. -/
theorem exists_nhds_isTrivial₁ {z : ι → ι → Y × V → UnitAddCircle} (hz : IsCocycle₁ W z)
    (v₀ : V) : ∃ L ∈ 𝓝 v₀, IsClosed L ∧ ∀ v₁ ∈ L,
      IsTrivial₁ (fun a => (fun y => (y, v₁)) ⁻¹' W a) (fun a b y => z a b (y, v₁)) →
      IsTrivial₁ (fun a => Prod.map id (Subtype.val : L → V) ⁻¹' W a)
        fun a b q => z a b (Prod.map id Subtype.val q) := by
  obtain ⟨κ, hκ, A, K, π, hK, -, hA, hAcov, hbox⟩ := exists_boxes hW hcov v₀
  obtain ⟨L, hL, hLc, hLK, hnear⟩ := exists_nhds_forall_near (κ := κ × κ)
    (C := fun p => closure (A p.1) ∩ closure (A p.2)) (fun _ => isClosed_closure.inter
      isClosed_closure) hK (g := fun p => z (π p.1) (π p.2))
    (fun p => (hz.1 _ _).mono fun q hq => ⟨hbox _ ⟨hq.1.1, hq.2⟩, hbox _ ⟨hq.1.2, hq.2⟩⟩)
    (ε := 1 / 4) (by norm_num)
  refine ⟨L, hL, hLc, fun v₁ hv₁ ⟨f, hf, hfz⟩ => ?_⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc.isCompact
  let j : Y × L → Y × V := Prod.map id Subtype.val
  have hj : Continuous j := continuous_id.prodMap continuous_subtype_val
  let A' : κ → Set (Y × L) := fun k => Prod.fst ⁻¹' A k
  have hA' : ∀ k, IsOpen (A' k) := fun k => (hA k).preimage continuous_fst
  have hA'cov : ∀ q : Y × L, ∃ k, q ∈ A' k := fun q => hAcov q.1
  have hsub : ∀ k, A' k ⊆ j ⁻¹' W (π k) := fun k q hq =>
    hbox k ⟨subset_closure hq, hLK q.2.2⟩
  have hz₁ : ∀ a b, ∀ y : Y, y ∈ A a → y ∈ A b → z (π a) (π b) (y, v₁) = f (π b) y - f (π a) y :=
    fun a b y hya hyb => hfz _ _ y
      ⟨hbox a ⟨subset_closure hya, hLK hv₁⟩, hbox b ⟨subset_closure hyb, hLK hv₁⟩⟩
  have hfc : ∀ k, ContinuousOn (fun q : Y × L => f (π k) q.1) (A' k) := fun k =>
    (hf (π k)).comp continuous_fst.continuousOn fun q hq =>
      hbox k ⟨subset_closure hq, hLK hv₁⟩
  obtain ⟨h, hh, hhz⟩ := isTrivial₁_of_small hA' hA'cov
    (z := fun a b q => z (π a) (π b) (j q) - (f (π b) q.1 - f (π a) q.1))
    ⟨fun a b => (((hz.restrict hj hsub).1 a b).sub
      (((hfc b).mono inter_subset_right).sub ((hfc a).mono inter_subset_left))),
    fun a b d q hq => by
      have e0 := (hz.restrict hj hsub).2 a b d q hq
      dsimp only at e0 ⊢
      rw [← e0]
      abel⟩
    (fun a b q hq => by
      rw [← hz₁ a b q.1 hq.1 hq.2]
      exact hnear (a, b) q.1 ⟨subset_closure hq.1, subset_closure hq.2⟩ q.2 q.2.2 v₁ hv₁)
  refine isTrivial₁_of_refine (fun a => (hW a).preimage hj) hA' hA'cov hsub
    (hz.restrict hj fun a => subset_rfl) ⟨fun k q => h k q + f (π k) q.1,
      fun k => (hh k).add (hfc k), fun a b q hq => ?_⟩
  have e := hhz a b q hq
  rw [sub_eq_iff_eq_add] at e
  dsimp only at e ⊢
  rw [e]
  abel

include hW hcov in
/-- **Degree two, near a slice.** A cocycle that is a coboundary after a refinement on a slice
near `v₀` is one on the product with a fixed closed neighbourhood of `v₀`. -/
theorem exists_nhds_isTrivialRefined₂ {c : ι → ι → ι → Y × V → UnitAddCircle}
    (hc : IsCocycle₂ W c) (v₀ : V) : ∃ L ∈ 𝓝 v₀, IsClosed L ∧ ∀ v₁ ∈ L,
      IsTrivialRefined₂ (fun a => (fun y => (y, v₁)) ⁻¹' W a)
        (fun a b d y => c a b d (y, v₁)) →
      IsTrivialRefined₂ (fun a => Prod.map id (Subtype.val : L → V) ⁻¹' W a)
        fun a b d q => c a b d (Prod.map id Subtype.val q) := by
  obtain ⟨κ, hκ, A, K, π, hK, -, hA, hAcov, hbox⟩ := exists_boxes hW hcov v₀
  obtain ⟨L, hL, hLc, hLK, hnear⟩ := exists_nhds_forall_near (κ := κ × κ × κ)
    (C := fun p => closure (A p.1) ∩ closure (A p.2.1) ∩ closure (A p.2.2))
    (fun _ => (isClosed_closure.inter isClosed_closure).inter isClosed_closure) hK
    (g := fun p => c (π p.1) (π p.2.1) (π p.2.2))
    (fun p => (hc.1 _ _ _).mono fun q hq => ⟨⟨hbox _ ⟨hq.1.1.1, hq.2⟩, hbox _ ⟨hq.1.1.2, hq.2⟩⟩,
      hbox _ ⟨hq.1.2, hq.2⟩⟩) (ε := 1 / 4) (by norm_num)
  refine ⟨L, hL, hLc, fun v₁ hv₁ ⟨κ', hκ', B, π', hB, hBcov, hBW, hB₂⟩ => ?_⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc.isCompact
  let j : Y × L → Y × V := Prod.map id Subtype.val
  have hj : Continuous j := continuous_id.prodMap continuous_subtype_val
  let S : Y → Y × V := fun y => (y, v₁)
  obtain ⟨f, hf, hfc⟩ := isTrivial₂_change_refine (U' := fun p : κ × κ' => A p.1 ∩ B p.2)
    (j := S) (π := fun p => π p.1) (π' := fun p => π' p.2) hc (by fun_prop)
    (fun p y hy => hbox p.1 ⟨subset_closure hy.1, hLK hv₁⟩) (fun p y hy => hBW p.2 hy.2)
    (hB₂.restrict continuous_id fun p y hy => hy.2)
  let A' : κ × κ' → Set (Y × L) := fun p => Prod.fst ⁻¹' (A p.1 ∩ B p.2)
  have hA' : ∀ k, IsOpen (A' k) := fun k => ((hA _).inter (hB _)).preimage continuous_fst
  have hA'cov : ∀ q : Y × L, ∃ k, q ∈ A' k := fun q =>
    ⟨((hAcov q.1).choose, (hBcov q.1).choose), (hAcov q.1).choose_spec, (hBcov q.1).choose_spec⟩
  have hsub : ∀ k, A' k ⊆ j ⁻¹' W (π k.1) := fun k q hq =>
    hbox k.1 ⟨subset_closure hq.1, hLK q.2.2⟩
  have hfc' : ∀ a b, ContinuousOn (fun q : Y × L => f a b q.1) (A' a ∩ A' b) := fun a b =>
    (hf a b).comp continuous_fst.continuousOn fun q hq => ⟨hq.1, hq.2⟩
  obtain ⟨h, hh, hhc⟩ := isTrivial₂_of_small hA' hA'cov
    (c := fun a b d q => c (π a.1) (π b.1) (π d.1) (j q) -
      (f b d q.1 - f a d q.1 + f a b q.1))
    ⟨fun a b d => ((hc.restrict hj hsub).1 a b d).sub
      ((((hfc' b d).mono fun q hq => ⟨hq.1.2, hq.2⟩).sub
        ((hfc' a d).mono fun q hq => ⟨hq.1.1, hq.2⟩)).add
          ((hfc' a b).mono inter_subset_left)),
    fun a b d e q hq => by
      have e0 := (hc.restrict hj hsub).2 a b d e q hq
      dsimp only at e0 ⊢
      linear_combination (norm := abel) e0⟩
    (fun a b d q hq => by
      have e0 := hfc a b d q.1 ⟨⟨hq.1.1, hq.1.2⟩, hq.2⟩
      dsimp only at e0
      rw [← e0]
      exact hnear (a.1, b.1, d.1) q.1 ⟨⟨subset_closure hq.1.1.1, subset_closure hq.1.2.1⟩,
        subset_closure hq.2.1⟩ q.2 q.2.2 v₁ hv₁)
  refine ⟨κ × κ', inferInstance, A', fun p => π p.1, hA', hA'cov, hsub,
    fun a b q => h a b q + f a b q.1, fun a b => (hh a b).add (hfc' a b), fun a b d q hq => ?_⟩
  have e := hhc a b d q hq
  rw [sub_eq_iff_eq_add] at e
  dsimp only at e ⊢
  rw [e]
  abel

include hW hcov in
/-- **Degree one over a connected base.** If one slice of a cocycle is a coboundary, all are. -/
theorem isTrivial₁_slice [PreconnectedSpace V] {z : ι → ι → Y × V → UnitAddCircle}
    (hz : IsCocycle₁ W z) {v₀ : V}
    (h₀ : IsTrivial₁ (fun a => (fun y => (y, v₀)) ⁻¹' W a) fun a b y => z a b (y, v₀)) (v : V) :
    IsTrivial₁ (fun a => (fun y => (y, v)) ⁻¹' W a) fun a b y => z a b (y, v) := by
  set Q : Set V := {v | IsTrivial₁ (fun a => (fun y => (y, v)) ⁻¹' W a) fun a b y => z a b (y, v)}
  have hloc : ∀ w, ∃ L ∈ 𝓝 w, ∀ v₁ ∈ L, v₁ ∈ Q → ∀ v₂ ∈ L, v₂ ∈ Q := fun w => by
    obtain ⟨L, hL, -, h⟩ := exists_nhds_isTrivial₁ hW hcov hz w
    exact ⟨L, hL, fun v₁ h₁ hQ v₂ h₂ => (h v₁ h₁ hQ).restrict
      (j := fun y => (y, (⟨v₂, h₂⟩ : L))) (π := id) (by fun_prop) fun a => subset_rfl⟩
  have hQ : IsClopen Q := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun w hw => ?_⟩, isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · obtain ⟨L, hL, h⟩ := hloc w
      exact mem_of_superset hL fun v₁ h₁ hQ => hw (h v₁ h₁ hQ w (mem_of_mem_nhds hL))
    · obtain ⟨L, hL, h⟩ := hloc w
      exact mem_of_superset hL fun v₂ h₂ => h w (mem_of_mem_nhds hL) hw v₂ h₂
  exact (hQ.eq_univ ⟨v₀, h₀⟩).ge (mem_univ v)

include hW hcov in
/-- **Degree two over a connected base.** If one slice of a cocycle is a coboundary after a
refinement, all are. -/
theorem isTrivialRefined₂_slice [PreconnectedSpace V] {c : ι → ι → ι → Y × V → UnitAddCircle}
    (hc : IsCocycle₂ W c) {v₀ : V}
    (h₀ : IsTrivialRefined₂ (fun a => (fun y => (y, v₀)) ⁻¹' W a)
      fun a b d y => c a b d (y, v₀)) (v : V) :
    IsTrivialRefined₂ (fun a => (fun y => (y, v)) ⁻¹' W a) fun a b d y => c a b d (y, v) := by
  set Q : Set V := {v | IsTrivialRefined₂ (fun a => (fun y => (y, v)) ⁻¹' W a)
    fun a b d y => c a b d (y, v)}
  have hloc : ∀ w, ∃ L ∈ 𝓝 w, ∀ v₁ ∈ L, v₁ ∈ Q → ∀ v₂ ∈ L, v₂ ∈ Q := fun w => by
    obtain ⟨L, hL, -, h⟩ := exists_nhds_isTrivialRefined₂ hW hcov hc w
    refine ⟨L, hL, fun v₁ h₁ hQ v₂ h₂ => ?_⟩
    obtain ⟨κ, hκ, A, π, hA, hAcov, hAW, ht⟩ := h v₁ h₁ hQ
    let s : Y → Y × L := fun y => (y, ⟨v₂, h₂⟩)
    exact ⟨κ, hκ, fun k => s ⁻¹' A k, π, fun k => (hA k).preimage (by fun_prop),
      fun y => hAcov (s y), fun k y hy => hAW k hy,
      ht.restrict (j := s) (π := id) (by fun_prop) fun a => subset_rfl⟩
  have hQ : IsClopen Q := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun w hw => ?_⟩, isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · obtain ⟨L, hL, h⟩ := hloc w
      exact mem_of_superset hL fun v₁ h₁ hQ => hw (h v₁ h₁ hQ w (mem_of_mem_nhds hL))
    · obtain ⟨L, hL, h⟩ := hloc w
      exact mem_of_superset hL fun v₂ h₂ => h w (mem_of_mem_nhds hL) hw v₂ h₂
  exact (hQ.eq_univ ⟨v₀, h₀⟩).ge (mem_univ v)

end AngleCocycle
