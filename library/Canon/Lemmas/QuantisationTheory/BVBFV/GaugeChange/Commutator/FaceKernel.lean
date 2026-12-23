/-
The kernel of the boundary operator along a polynomial family of propagators.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.Faces
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Kernel
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound

/-!
# Collapsing fields of boundary faces

A choice of a form on the boundary for each collapsing subgraph gives a collapsing field, whose
values on a formal functional are linear in the forms.  The kernel of `Ω_pert` is that of the forms
of the boundary faces, and the subgraphs do not see the propagator; so along a polynomial family of
propagators its values are polynomials in the parameter, with collapsing fields as coefficients.

## Main definitions

* `QuantisationTheory.BVBFV.faceKernel`: the collapsing field of forms on the subgraphs.

## Main results

* `QuantisationTheory.BVBFV.listKernelValue_faceKernel_sum`: linearity in the forms.
* `QuantisationTheory.BVBFV.operatorKernel_with_eta`: the kernel for another propagator.
* `QuantisationTheory.BVBFV.exists_operatorKernel_polynomial`: the coefficients along a family.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Kernel

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)

variable {q : ∀ (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point),
  (HalfEdge V G τ S → Option (HalfEdge V G τ S)) → ℕ}

open Classical in
/-- **The collapsing field of forms on the subgraphs**, with fewer than `K` bulk vertices and the
constants of the collapses. -/
def faceKernel (K : ℕ)
    (σ : ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
      (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q k' τ S Pj)]→L[ℝ] ℝ)
    (S : List (G.variables ι).Point) : List (StateRing × List (G.variables ι).Point) :=
  [true, false].flatMap fun inA =>
    if IsOnPart G inA S then
      (List.range K).flatMap fun k' =>
        ((Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).toList.flatMap fun τ =>
          ((Finset.univ.filter (IsCollapsedGraph V G τ S inA)).toList.flatMap fun Pj =>
            (collapsedEntry G oN inA (externalWord V G τ S Pj) _ (σ inA k' τ S Pj)).map fun c =>
              (PowerSeries.X ^ (k' + 1) * (collapseScalar V G inA τ S Pj * c.1), c.2)))
    else []

variable {K : ℕ}
  {σ : ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
    (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q k' τ S Pj)]→L[ℝ] ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It gives constants or composite fields. -/
theorem isWordKernel_faceKernel : IsWordKernel G (faceKernel V G oN K σ) := by
  intro S c hc
  simp only [faceKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', -, τ, -, Q, -, d, hd, rfl⟩ := hc
    split_ifs at hd
    · exact .inr ⟨_, _, _, _, congrArg Prod.snd (List.mem_singleton.1 hd)⟩
    · simp at hd
    · exact .inl (congrArg Prod.snd (List.mem_singleton.1 hd))
    · simp at hd
  · simp at hc

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its coefficients are of orders one to `K`. -/
theorem coeff_faceKernel_eq_zero {S : List (G.variables ι).Point}
    {c : StateRing × List (G.variables ι).Point} (hc : c ∈ faceKernel V G oN K σ S) {j : ℕ}
    (hj : j = 0 ∨ K < j) : PowerSeries.coeff j c.1 = 0 := by
  simp only [faceKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', hk, τ, -, Q, -, d, hd, rfl⟩ := hc
    have hk' : j ≠ k' + 1 := by have := List.mem_range.1 hk; omega
    obtain ⟨x, hx⟩ : ∃ x, collapseScalar V G inA τ S Q * d.1 = PowerSeries.C x := by
      obtain ⟨a, ha⟩ : ∃ a, collapseScalar V G inA τ S Q = PowerSeries.C a := ⟨_, rfl⟩
      rw [ha]
      split_ifs at hd
      · exact ⟨a, by rw [List.mem_singleton.1 hd, mul_one]⟩
      · simp at hd
      · exact ⟨a * _, by rw [List.mem_singleton.1 hd, constantCoefficient, map_mul]⟩
      · simp at hd
    dsimp only
    rw [hx, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    split_ifs
    · omega
    all_goals rfl
  · simp at hc

variable {G}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value of one collapse is linear in its form. -/
theorem exists_linearMap_collapsedEntry (inA : Bool) (J : List ι) (p : ℕ)
    {g : List (G.variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) :
    ∃ L : sideForms n N (bif inA then G.aPart else G.aPartᶜ) p →ₗ[ℝ] StateRing,
      ∀ σ : sideForms n N (bif inA then G.aPart else G.aPartᶜ) p,
        L σ = listKernelValue (collapsedEntry G oN inA J p σ.1) g := by
  by_cases hJ : J ≠ []
  · refine ⟨{
      toFun := fun σ => g [⟨Sum.inr (inA, ⟨J, hJ⟩, p), σ⟩]
      map_add' := fun σ σ' => hg.1 [] [] (Sum.inr (inA, ⟨J, hJ⟩, p)) σ σ'
      map_smul' := fun c σ => hg.2.1 [] [] (Sum.inr (inA, ⟨J, hJ⟩, p)) c σ }, fun σ => ?_⟩
    simp [collapsedEntry, hJ, σ.2, listKernelValue]
    rfl
  by_cases hp : p = n
  · subst hp
    have hfin : p = Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) :=
      finrank_euclideanSpace_fin.symm
    have hC : ∀ r : ℝ, constantCoefficient (r : ℂ) 0 = algebraMap ℝ StateRing r := fun r => by
      refine ext_seriesCoefficient fun K e => ?_
      simp [seriesCoefficient, constantCoefficient, hbarMonomial, PowerSeries.algebraMap_apply]
    refine ⟨{
      toFun := fun σ => algebraMap ℝ StateRing (Manifold.integral (𝓡 p) oN σ.1) * g []
      map_add' := fun σ σ' => by
        rw [Submodule.coe_add, show σ.1 + σ'.1 = fun y => σ.1 y + σ'.1 y from rfl,
          Manifold.integral_add_of_continuousInCharts (𝓡 p) oN σ.2.1.continuousInCharts
            σ'.2.1.continuousInCharts hfin, map_add, add_mul]
      map_smul' := fun c σ => by
        rw [Submodule.coe_smul, Manifold.LocalCohomology.integral_smul_form oN _ _ hfin, map_mul,
          RingHom.id_apply, Algebra.smul_def, mul_assoc] }, fun σ => ?_⟩
    simp only [collapsedEntry, dif_neg hJ, if_true]
    simp [listKernelValue, hC]
  · exact ⟨0, fun σ => by simp [collapsedEntry, hJ, hp, listKernelValue]⟩

variable (G)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The values are linear in the forms.** -/
theorem listKernelValue_faceKernel_sum {m : Type*} (I : Finset m) (w : m → ℝ)
    {α : m → ∀ (_ : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial)
      (S : List (G.variables ι).Point) (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (q k' τ S Pj)]→L[ℝ] ℝ}
    (S : List (G.variables ι).Point)
    (hσ : ∀ inA, IsOnPart G inA S → ∀ k' < K, ∀ τ Pj, IsCollapsedGraph V G τ S inA Pj →
      (∀ i ∈ I, α i inA k' τ S Pj ∈
        sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q k' τ S Pj)) ∧
      σ inA k' τ S Pj = ∑ i ∈ I, w i • α i inA k' τ S Pj)
    {g : List (G.variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) :
    listKernelValue (faceKernel V G oN K σ S) g =
      ∑ i ∈ I, w i • listKernelValue (faceKernel V G oN K (α i) S) g := by
  classical
  have hswap : ∀ {β : Type} (L : List β) (F : β → StateRing) (H : m → β → StateRing),
      (∀ b ∈ L, F b = ∑ i ∈ I, w i • H i b) →
        (L.map F).sum = ∑ i ∈ I, w i • (L.map (H i)).sum := by
    intro β L F H h
    induction L with
    | nil => simp
    | cons b L ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib]
      rw [h b List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
  simp only [faceKernel, listKernelValue_flatMap]
  refine hswap _ _ _ fun inA _ => ?_
  split_ifs with hS
  swap
  · simp
  simp only [listKernelValue_flatMap]
  refine hswap _ _ _ fun k' hk => hswap _ _ _ fun τ _ => hswap _ _ _ fun Pj hPj => ?_
  obtain ⟨hα, hsum⟩ :=
    hσ inA hS k' (List.mem_range.1 hk) τ Pj (Finset.mem_filter.1 (Finset.mem_toList.1 hPj)).2
  obtain ⟨L, hL⟩ :=
    exists_linearMap_collapsedEntry oN inA (externalWord V G τ S Pj) (q k' τ S Pj) hg
  simp only [listKernelValue_map_mul]
  rw [hsum, ← Finset.sum_attach I fun i => w i • α i inA k' τ S Pj,
    ← Finset.sum_attach I fun i => w i • ((PowerSeries.X : StateRing) ^ (k' + 1) *
      (collapseScalar V G inA τ S Pj *
        listKernelValue (collapsedEntry G oN inA _ _ (α i inA k' τ S Pj)) g))]
  let β : I → sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q k' τ S Pj) := fun i =>
    ⟨α i.1 inA k' τ S Pj, hα i.1 i.2⟩
  have hcoe : (∑ i ∈ I.attach, w i.1 • β i : sideForms n N _ _).1 =
      ∑ i ∈ I.attach, w i.1 • α i.1 inA k' τ S Pj := by
    simp [β]
  rw [← hcoe, ← hL, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hL, mul_smul_comm, mul_smul_comm]

end Kernel

section Propagator

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
  (G : GaugeData n P.M P.N) (η : P.PairForm n)

/-- The collapsed graphs do not see the propagator. -/
theorem isCollapsedGraph_with_eta {k : ℕ} {τ : Fin k → V.Monomial}
    {S : List (G.variables ι).Point} (inA : Bool)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    IsCollapsedGraph V { G with eta := η } τ S inA Pj ↔ IsCollapsedGraph V G τ S inA Pj := by
  have hf : ∀ h : HalfEdge V G τ S, HalfEdge.field (G := { G with eta := η }) h = h.field := by
    rintro (h | h) <;> rfl
  refine and_congr (forall_congr' fun h => forall_congr' fun h' => imp_congr_right fun _ =>
    and_congr Iff.rfl ?_) (forall_congr' fun h => imp_congr_right fun _ => ?_)
  · exact and_congr (Iff.of_eq (congrArg₂ (fun f f' : ι ⊕ ι =>
      (∃ i, f = Sum.inl i ∧ f' = Sum.inr i) ∨ ∃ i, f = Sum.inr i ∧ f' = Sum.inl i)
      (hf h) (hf h'))) Iff.rfl
  · exact exists_congr fun i => by rw [hf h]

/-- The external word does not see the propagator. -/
theorem externalWord_with_eta {k : ℕ} {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    externalWord V { G with eta := η } τ S Pj = externalWord V G τ S Pj := by
  have hf : ∀ h : HalfEdge V G τ S, HalfEdge.field (G := { G with eta := η }) h = h.field := by
    rintro (h | h) <;> rfl
  exact List.map_congr_left fun (h : HalfEdge V G τ S) _ =>
    congrArg (fun f : ι ⊕ ι => f.elim id id) (hf h)

/-- The constant of a collapse does not see the propagator. -/
theorem collapseScalar_with_eta {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point) (inA : Bool)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    collapseScalar V { G with eta := η } inA τ S Pj = collapseScalar V G inA τ S Pj := by
  have hf : ∀ h : HalfEdge V G τ S, HalfEdge.field (G := { G with eta := η }) h = h.field := by
    rintro (h | h) <;> rfl
  have hext : ((externalInsertions V { G with eta := η } τ S Pj).map
      fun h => fieldDegree n (HalfEdge.field (G := { G with eta := η }) h)) =
        (externalInsertions V G τ S Pj).map fun h => fieldDegree n h.field :=
    List.map_congr_left fun (h : HalfEdge V G τ S) _ => congrArg (fieldDegree n) (hf h)
  unfold collapseScalar
  simp only [hext, externalWord_with_eta]
  rfl

/-- **The kernel for another propagator** is the field of the forms of its boundary faces. -/
theorem operatorKernel_with_eta (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    (S : List (G.variables ι).Point) :
    operatorKernel V { G with eta := η } oN K S =
      faceKernel V G oN K (q := fun _ τ S Pj => boundaryFaceDegree V G S τ Pj)
        (fun inA _ τ S Pj => boundaryFaceForm V { G with eta := η } S τ Pj oN inA) S := by
  classical
  refine List.flatMap_congr fun inA _ => if_congr Iff.rfl ?_ rfl
  refine List.flatMap_congr fun k' _ => List.flatMap_congr fun τ _ => ?_
  refine Eq.trans ?_ (List.flatMap_congr (l := (@Finset.filter
      (HalfEdge V G τ S → Option (HalfEdge V G τ S)) (IsCollapsedGraph V G τ S inA)
      (fun _ => Classical.propDecidable _) Finset.univ).toList)
    (f := fun Pj => graphEntry V { G with eta := η } oN inA τ S Pj) fun Pj _ => ?_)
  · refine congrArg (fun s : Finset (HalfEdge V G τ S → Option (HalfEdge V G τ S)) =>
      s.toList.flatMap fun Pj => graphEntry V { G with eta := η } oN inA τ S Pj) ?_
    exact @Finset.filter_congr _ _ _ (_) (_) _ fun Pj _ => isCollapsedGraph_with_eta V G η inA Pj
  · unfold graphEntry
    refine congrArg₂ List.map (funext fun c => ?_) ?_
    · exact congrArg (fun z : StateRing => ((PowerSeries.X : StateRing) ^ (k' + 1) * (z * c.1),
        c.2)) (collapseScalar_with_eta V G η τ S inA Pj)
    · exact congrArg (fun J : List ι => collapsedEntry G oN inA J _
        (boundaryFaceForm V { G with eta := η } S τ Pj oN inA)) (externalWord_with_eta V G η Pj)

/-- Each internal edge of a collapsed graph has an end at a bulk vertex. -/
theorem card_internalHeads_le {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {S : List (G.variables ι).Point} {inA : Bool} (hS : IsOnPart G inA S)
    {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hP : IsJoining V G τ S Pj) :
    (internalHeads V G τ S Pj).card ≤ ∑ v, V.arity (τ v) := by
  classical
  have hblock : ∀ b, (blockAt G S b).1 = inA := fun b => by
    obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get b)) (List.get_mem _ _)
    rw [blockAt, hJ]
    rfl
  have hside : ∀ h : HalfEdge V G τ S, h.isLeft = false → h.field.isLeft = !inA := by
    rintro (h | h) hh
    · simp at hh
    · simp only [HalfEdge.field, hblock]
      cases inA <;> simp
  have hbulk : (Finset.univ.filter fun h : HalfEdge V G τ S => h.isLeft = true).card =
      ∑ v, V.arity (τ v) := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp
  rw [← hbulk]
  refine Finset.card_le_card_of_injOn
    (fun h => if h.isLeft = true then h else (Pj h).getD h) (fun h hh => ?_)
    fun h hh g hg e => ?_
  · have hh' : h ∈ internalHeads V G τ S Pj := hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInternalHead,
      Bool.and_eq_true] at hh'
    obtain ⟨hs, hl⟩ := hh'
    obtain ⟨h₂, hh₂⟩ := Option.isSome_iff_exists.1 hs
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hb : h.isLeft = true
    · simp [hb]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, if_false, hh₂, Option.getD_some]
      by_contra hb₂
      simp only [Bool.not_eq_true] at hb₂
      obtain ⟨-, ⟨i, h₁, h₂'⟩ | ⟨i, h₁, h₂'⟩, -⟩ := hP h h₂ hh₂
      all_goals
        have e₁ := hside h hb
        have e₂ := hside h₂ hb₂
        rw [h₁] at e₁
        rw [h₂'] at e₂
        rw [← e₁] at e₂
        simp at e₂
  · have hh' : h ∈ internalHeads V G τ S Pj := hh
    have hg' : g ∈ internalHeads V G τ S Pj := hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInternalHead,
      Bool.and_eq_true] at hh' hg'
    have key : ∀ x y : HalfEdge V G τ S, (Pj x).isSome = true → x.field.isLeft = true →
        y.field.isLeft = true → (Pj x).getD x ≠ y := by
      intro x y hs hl hl' e'
      obtain ⟨x', hx⟩ := Option.isSome_iff_exists.1 hs
      rw [hx, Option.getD_some] at e'
      subst e'
      obtain ⟨-, ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩, -⟩ := hP x x' hx
      · rw [h₂] at hl'
        simp at hl'
      · rw [h₁] at hl
        simp at hl
    dsimp only at e
    split_ifs at e with hb hb' hb'
    · exact e
    · exact absurd e.symm (key g h hg'.1 hg'.2 hh'.2)
    · exact absurd e (key h g hh'.1 hh'.2 hg'.2)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hh'.1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hg'.1
      simp only [hx, hy, Option.getD_some] at e
      exact Option.some.inj (((hP h x hx).1.symm.trans (congrArg Pj e)).trans (hP g y hy).1)

/-- **Along a polynomial family of propagators the values of the kernel are polynomials**, with
collapsing fields as coefficients and a degree bounded in the vertices. -/
theorem exists_operatorKernel_polynomial (hincl : G.incl = P.incl) (hA : IsClopen G.aPart)
    {D : ℕ} {e : Fin D → P.PairForm n} (he : ∀ i, IsSmoothOnTwoPoints P (e i))
    (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ) :
    ∃ κ : ℕ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point),
      (∀ i, IsWordKernel G (κ i)) ∧
      (∀ i S, ∀ c ∈ κ i S, ∀ j, j = 0 ∨ K < j → PowerSeries.coeff j c.1 = 0) ∧
      ∀ S : List (G.variables ι).Point,
        (∀ i, K * maxArity V * D + 1 ≤ i → κ i S = []) ∧
        ∀ g ∈ formalFunctionals (G.variables ι) StateRing, ∀ t : ℝ,
          listKernelValue (operatorKernel V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i }
              oN K S) g =
            ∑ i ∈ Finset.range (K * maxArity V * D + 1), t ^ i • listKernelValue (κ i S) g := by
  classical
  let p : ∀ (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point),
      (HalfEdge V G τ S → Option (HalfEdge V G τ S)) → ℕ :=
    fun _ τ S Pj => boundaryFaceDegree V G S τ Pj
  have hpoly : ∀ (inA : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial)
      (S : List (G.variables ι).Point) (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
      ∃ α : ℕ → (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (p k' τ S Pj)]→L[ℝ] ℝ,
        IsOnPart G inA S → IsCollapsedGraph V G τ S inA Pj →
          (∀ i, α i ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) (p k' τ S Pj)) ∧
          ∀ m', (k' + 1) * maxArity V * D + 1 ≤ m' → ∀ t : ℝ,
            boundaryFaceForm V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } S τ Pj oN inA =
              ∑ i ∈ Finset.range m', t ^ i • α i := by
    intro inA k' τ S Pj
    by_cases h : IsOnPart G inA S ∧ IsCollapsedGraph V G τ S inA Pj
    swap
    · exact ⟨fun _ => 0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
    · exact ⟨fun _ => 0, fun _ _ => ⟨fun _ => Submodule.zero_mem _,
        fun _ _ _ => funext fun y => isEmptyElim y⟩⟩
    let deg : (internalHeads V G τ S Pj → Fin D) → ℕ := fun c => ∑ x, (c x : ℕ)
    let F := fun c : internalHeads V G τ S Pj → Fin D =>
      variedFaceForm (edgeChoice (fun _ => e) c) Pj oN inA (boundaryFaceDegree V G S τ Pj)
    let C : ℝ := if k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj then
      (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position)) *
        internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) else 0
    refine ⟨fun i => C • ∑ c ∈ Finset.univ.filter (fun c => deg c = i), F c, fun _ _ => ⟨fun i =>
      Submodule.smul_mem _ C (Submodule.sum_mem _ fun c _ => variedFaceForm_mem_sideForms hincl
        (isSmoothOnTwoPoints_edgeChoice (fun _ => he) c) h.1 h.2.1 oN hA _), fun m' hm t => ?_⟩⟩
    have hdeg : ∀ c, deg c ∈ Finset.range m' := fun c => Finset.mem_range.2 (by
      have h₁ : deg c ≤ (internalHeads V G τ S Pj).card * D :=
        (Finset.sum_le_sum fun x _ => (c x).2.le).trans_eq (by simp)
      have h₂ : (internalHeads V G τ S Pj).card * D ≤ (k' + 1) * maxArity V * D :=
        Nat.mul_le_mul_right D ((card_internalHeads_le V G h.1 h.2.1).trans (sum_arity_le τ))
      omega)
    rw [boundaryFaceForm_polynomial hincl h.1 h.2.1 he oN y₁ t]
    change C • ∑ c, t ^ deg c • F c = _
    rw [← Finset.sum_fiberwise_of_maps_to (fun c _ => hdeg c) (fun c => t ^ deg c • F c),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [smul_comm (t ^ i) C, Finset.smul_sum (r := t ^ i)]
    exact congrArg _ (Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2])
  choose α hα using hpoly
  refine ⟨fun i S => if i < K * maxArity V * D + 1 then
      faceKernel V G oN K (q := p) (fun inA k' τ S Pj => α inA k' τ S Pj i) S else [],
    fun i S c hc => ?_, fun i S c hc j hj => ?_,
    fun S => ⟨fun i hi => if_neg (not_lt.2 hi), fun g hg t => ?_⟩⟩
  · dsimp only at hc
    split_ifs at hc with h
    · exact isWordKernel_faceKernel V G oN S c hc
    · exact absurd hc List.not_mem_nil
  · dsimp only at hc
    split_ifs at hc with h
    · exact coeff_faceKernel_eq_zero V G oN hc hj
    · exact absurd hc List.not_mem_nil
  rw [operatorKernel_with_eta]
  refine (listKernelValue_faceKernel_sum V G oN (q := p) (Finset.range (K * maxArity V * D + 1))
    (fun i => t ^ i) (α := fun i inA k' τ S Pj => α inA k' τ S Pj i) S ?_ hg).trans
      (Finset.sum_congr rfl fun i hi => by dsimp only; rw [if_pos (Finset.mem_range.1 hi)])
  intro inA hS k' hk τ Pj hPj
  exact ⟨fun i _ => (hα inA k' τ S Pj hS hPj).1 i, (hα inA k' τ S Pj hS hPj).2 _
    (Nat.add_le_add_right (Nat.mul_le_mul_right D (Nat.mul_le_mul_right _ hk)) 1) t⟩

end Propagator

end QuantisationTheory.BVBFV
