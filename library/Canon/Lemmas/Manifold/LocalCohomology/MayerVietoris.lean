/-
Finiteness of cohomology by Mayer-Vietoris.
-/
import Canon.Lemmas.Manifold.LocalCohomology.Forms
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Compact sets with finite cohomology

A compact set `K` is finitely determined when every open `U ⊇ K` contains an open `V ⊇ K` such
that the closed forms on `U` have, modulo the forms exact on `V`, a finite-dimensional image.
For a pointwise condition `P` kept by the exterior derivative the union of two finitely determined
compact sets with finitely determined intersection is finitely determined, by the Mayer-Vietoris
argument; so a finite union of members of an intersection closed class of such sets is one.  If
the whole manifold is finitely determined its cohomology is finite-dimensional.

## Main results

* `Manifold.LocalCohomology.IsFinitelyDetermined.union`
* `Manifold.LocalCohomology.isFinitelyDetermined_biUnion`
* `Manifold.LocalCohomology.finiteDimensional_cohomology`
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

/-- A submodule whose image by `f` is finite-dimensional is spanned by a finite-dimensional part
of itself and its intersection with the kernel of `f`. -/
theorem Submodule.exists_finiteDimensional_sup_ker {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (Z : Submodule K V) (f : V →ₗ[K] W)
    (h : FiniteDimensional K (Z.map f)) :
    ∃ S : Submodule K V, FiniteDimensional K S ∧ S ≤ Z ∧ Z ≤ S ⊔ (Z ⊓ LinearMap.ker f) := by
  set g : Z →ₗ[K] Z.map f := f.restrict fun x hx => Submodule.mem_map_of_mem hx
  have hg : Function.Surjective g := fun w => by
    obtain ⟨x, hx, hxw⟩ := w.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxw⟩
  obtain ⟨σ, hσ⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  refine ⟨LinearMap.range (Z.subtype ∘ₗ σ), inferInstance, ?_, fun x hx => ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact (σ w).2
  · set w : Z.map f := g ⟨x, hx⟩
    have hw : f ((σ w : V)) = f x := congrArg Subtype.val (LinearMap.congr_fun hσ w)
    have h1 : x = (σ w : V) + (x - (σ w : V)) := by abel
    rw [h1]
    exact Submodule.add_mem_sup ⟨w, rfl⟩
      ⟨Z.sub_mem hx (σ w).2, show f (x - (σ w : V)) = 0 by rw [map_sub, hw, sub_self]⟩

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- The closed forms on `U` have, modulo the forms exact on `V`, a finite-dimensional image. -/
def HasFiniteImage (U V : Set M) (q : ℕ) : Prop :=
  FiniteDimensional ℝ ((cocyclesOn P U q).map (coboundariesOn P V q).mkQ)

/-- Every open neighbourhood `U` of `K` contains an open neighbourhood `V` of `K` such that the
closed forms on `U` have finite image modulo the forms exact on `V`. -/
def IsFinitelyDetermined (K : Set M) : Prop :=
  ∀ (q : ℕ) (U : Set M), IsOpen U → K ⊆ U →
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ HasFiniteImage P U V q

variable {P}

/-- The forms closed on an open set are closed on every smaller one. -/
theorem cocyclesOn_anti {U V : Set M} (h : V ⊆ U) (q : ℕ) :
    cocyclesOn P U q ≤ cocyclesOn P V q := fun _ hη =>
  ⟨smoothFormsOn_anti h q hη.1, fun x hx => hη.2 x (h hx)⟩

/-- The image is finite-dimensional as soon as the closed forms lie in the sum of the exact ones
and a finite-dimensional space. -/
theorem hasFiniteImage_of_le_sup {U V : Set M} {q : ℕ}
    (S : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)) [FiniteDimensional ℝ S]
    (h : cocyclesOn P U q ≤ S ⊔ coboundariesOn P V q) : HasFiniteImage P U V q := by
  have h1 : (cocyclesOn P U q).map (coboundariesOn P V q).mkQ ≤
      S.map (coboundariesOn P V q).mkQ := by
    refine (Submodule.map_mono h).trans ?_
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  exact Submodule.finiteDimensional_of_le h1

/-- A set with finitely determined sets arbitrarily close above it is finitely determined. -/
theorem isFinitelyDetermined_of_forall_exists_between {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ IsFinitelyDetermined P K') :
    IsFinitelyDetermined P K := fun q U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨V, hV, hK'V, hVU, hfin⟩ := hK' q U hU hK'U
  exact ⟨V, hV, hKK'.trans hK'V, hVU, hfin⟩

/-- The empty set is finitely determined. -/
theorem isFinitelyDetermined_empty : IsFinitelyDetermined P (∅ : Set M) := fun q U _ _ =>
  ⟨∅, isOpen_empty, subset_rfl, empty_subset U, hasFiniteImage_of_le_sup ⊥ <| by
    rintro η -
    refine Submodule.mem_sup_right ?_
    cases q with
    | zero => exact fun x hx => hx.elim
    | succ q => exact ⟨0, Submodule.zero_mem _, fun x hx => hx.elim⟩⟩

section Union

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- A form smooth on `W` times a smooth function which vanishes near the points of `V` outside
`W`, extended by zero, is smooth on `V`. -/
theorem indicator_fun_smul_mem {W V : Set M} (hW : IsOpen W) {q : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : γ ∈ smoothFormsOn P W q) (hV : V ⊆ interior {x | f x = 0} ∪ W) :
    (fun x => if x ∈ W then f x • γ x else 0) ∈ smoothFormsOn P V q := by
  refine mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_
  rcases hV hx with h0 | hxW
  · refine ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, (P q x).zero_mem, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 h0] with y hy
    have hy' : f y = 0 := hy
    rw [hy', zero_smul, ite_self]
    rfl
  · refine ⟨fun y => f y • γ y, (fun_smul_mem_smoothFormsOn hf hγ x hxW).1,
      (fun_smul_mem_smoothFormsOn hf hγ x hxW).2, ?_⟩
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact if_pos hy

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- Two forms whose difference near the intersection is exact can be changed by exact forms to
agree on the intersection, after shrinking. -/
theorem exists_agreeing (hd : IsStableUnderExtDeriv P) {V₁ V₂ W : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW : IsOpen W) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hV₁f : V₁ ⊆ interior {x | f x = 0} ∪ W)
    (hV₂f : V₂ ⊆ interior {x | f x = 1} ∪ W) (hVW : V₁ ∩ V₂ ⊆ W) {p : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn P V₁ p) (hβ : β ∈ smoothFormsOn P V₂ p)
    (hex : α - β ∈ coboundariesOn P W p) :
    ∃ a b : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      a ∈ smoothFormsOn P V₁ p ∧ (∀ x ∈ V₁, Manifold.extDeriv I a x = Manifold.extDeriv I α x) ∧
      b ∈ smoothFormsOn P V₂ p ∧ (∀ x ∈ V₂, Manifold.extDeriv I b x = Manifold.extDeriv I β x) ∧
      a - α ∈ coboundariesOn P V₁ p ∧ b - β ∈ coboundariesOn P V₂ p ∧
      ∀ x ∈ V₁ ∩ V₂, a x = b x := by
  cases p with
  | zero =>
    exact ⟨α, β, hα, fun x _ => rfl, hβ, fun x _ => rfl, by rw [sub_self]; exact zero_mem _,
      by rw [sub_self]; exact zero_mem _, fun x hx => sub_eq_zero.1 (hex x (hVW hx))⟩
  | succ l =>
    obtain ⟨γ, hγ, hγd⟩ := hex
    have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => f x - 1 := hf.sub contMDiff_const
    set γ₁ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
      fun x => if x ∈ W then f x • γ x else 0 with hγ₁def
    set γ₂ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ :=
      fun x => if x ∈ W then (f x - 1) • γ x else 0 with hγ₂def
    have hγ₁ : γ₁ ∈ smoothFormsOn P V₁ l := indicator_fun_smul_mem hW hf hγ hV₁f
    have hγ₂ : γ₂ ∈ smoothFormsOn P V₂ l := indicator_fun_smul_mem hW hg hγ <| by
      simpa [sub_eq_zero] using hV₂f
    have hd₁ : Manifold.extDeriv I γ₁ ∈ smoothFormsOn P V₁ (l + 1) := fun x hx =>
      ⟨contDiffWithinAt_formInChart_extDeriv hV₁ (fun y hy => (hγ₁ y hy).1) hx,
        hd l V₁ hV₁ γ₁ hγ₁ x hx⟩
    have hd₂ : Manifold.extDeriv I γ₂ ∈ smoothFormsOn P V₂ (l + 1) := fun x hx =>
      ⟨contDiffWithinAt_formInChart_extDeriv hV₂ (fun y hy => (hγ₂ y hy).1) hx,
        hd l V₂ hV₂ γ₂ hγ₂ x hx⟩
    refine ⟨α - Manifold.extDeriv I γ₁, β - Manifold.extDeriv I γ₂,
      Submodule.sub_mem _ hα hd₁, fun x hx => ?_, Submodule.sub_mem _ hβ hd₂, fun x hx => ?_,
      ⟨-γ₁, Submodule.neg_mem _ hγ₁, fun x hx => ?_⟩,
      ⟨-γ₂, Submodule.neg_mem _ hγ₂, fun x hx => ?_⟩, fun x hx => ?_⟩
    · rw [extDeriv_sub_apply hα hd₁ hx,
        extDeriv_extDeriv_apply hV₁ (fun y hy => (hγ₁ y hy).1) hx, sub_zero]
    · rw [extDeriv_sub_apply hβ hd₂ hx,
        extDeriv_extDeriv_apply hV₂ (fun y hy => (hγ₂ y hy).1) hx, sub_zero]
    · rw [← neg_one_smul ℝ γ₁, extDeriv_smul_apply, sub_sub_cancel_left, neg_one_smul]
      rfl
    · rw [← neg_one_smul ℝ γ₂, extDeriv_smul_apply, sub_sub_cancel_left, neg_one_smul]
      rfl
    · have hxW := hVW hx
      have hdiff : Manifold.extDeriv I γ₁ x - Manifold.extDeriv I γ₂ x =
          Manifold.extDeriv I γ x := by
        rw [← extDeriv_sub_apply (U := V₁ ∩ V₂) (smoothFormsOn_anti inter_subset_left l hγ₁)
          (smoothFormsOn_anti inter_subset_right l hγ₂) hx]
        refine extDeriv_congr_of_eqOn hW (fun y hy => ?_) hxW
        show γ₁ y - γ₂ y = γ y
        rw [hγ₁def, hγ₂def]
        simp only [if_pos hy]
        rw [← sub_smul, sub_sub_cancel, one_smul]
      show α x - Manifold.extDeriv I γ₁ x = β x - Manifold.extDeriv I γ₂ x
      rw [sub_eq_sub_iff_sub_eq_sub, hdiff, hγd x hxW]
      rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
open Classical in
/-- Primitives on two open sets whose difference on the intersection is exact glue to a primitive
on the union, after shrinking. -/
theorem exists_glued_primitive (hd : IsStableUnderExtDeriv P) {V₁ V₂ W : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hW : IsOpen W) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hV₁f : V₁ ⊆ interior {x | f x = 0} ∪ W)
    (hV₂f : V₂ ⊆ interior {x | f x = 1} ∪ W) (hVW : V₁ ∩ V₂ ⊆ W) {p : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hα : α ∈ smoothFormsOn P V₁ p) (hαd : ∀ x ∈ V₁, Manifold.extDeriv I α x = η x)
    (hβ : β ∈ smoothFormsOn P V₂ p) (hβd : ∀ x ∈ V₂, Manifold.extDeriv I β x = η x)
    (hex : α - β ∈ coboundariesOn P W p) : η ∈ coboundariesOn P (V₁ ∪ V₂) (p + 1) := by
  -- primitives which agree on the intersection
  obtain ⟨a, b, ha, had, hb, hbd, -, -, hab⟩ :=
    exists_agreeing hd hV₁ hV₂ hW hf hV₁f hV₂f hVW hα hβ hex
  set θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ := fun x => if x ∈ V₁ then a x else b x
    with hθdef
  have hθ₁ : ∀ x ∈ V₁, ∀ᶠ y in 𝓝 x, θ y = a y := fun x hx =>
    eventually_of_mem (hV₁.mem_nhds hx) fun y hy => if_pos hy
  have hθ₂ : ∀ x ∈ V₂, ∀ᶠ y in 𝓝 x, θ y = b y := fun x hx =>
    eventually_of_mem (hV₂.mem_nhds hx) fun y hy => by
      rw [hθdef]
      by_cases h : y ∈ V₁
      · simp only [if_pos h, hab y ⟨h, hy⟩]
      · simp only [if_neg h]
  refine ⟨θ, mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · exact ⟨a, (ha x hx).1, (ha x hx).2, hθ₁ x hx⟩
    · exact ⟨b, (hb x hx).1, (hb x hx).2, hθ₂ x hx⟩
  · rcases hx with hx | hx
    · rw [extDeriv_congr_of_eventuallyEq (hθ₁ x hx), had x hx, hαd x hx]
    · rw [extDeriv_congr_of_eventuallyEq (hθ₂ x hx), hbd x hx, hβd x hx]

omit P in
/-- A smooth cut-off separating two compact sets outside an open neighbourhood of their
intersection. -/
theorem exists_cutoff {K₁ K₂ W : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hW : IsOpen W) (hKW : K₁ ∩ K₂ ⊆ W) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ K₁ ⊆ interior {x | f x = 0} ∪ W ∧
      K₂ ⊆ interior {x | f x = 1} ∪ W ∧
      (interior {x | f x = 0} ∪ W) ∩ (interior {x | f x = 1} ∪ W) ⊆ W := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  have hdisj : Disjoint (K₁ \ W) (K₂ \ W) :=
    disjoint_left.2 fun x hx hx' => hx.2 (hKW ⟨hx.1, hx'.1⟩)
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (hK₁.diff hW).isClosed (hK₂.diff hW).isClosed hdisj
  refine ⟨f, f.contMDiff, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases hxW : x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 ⟨hx, hxW⟩)
  · by_cases hxW : x ∈ W
    · exact Or.inr hxW
    · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf1 ⟨hx, hxW⟩)
  · rintro x ⟨h0 | h, h1 | h'⟩
    · have e0 : f x = 0 := interior_subset (s := {y | f y = 0}) h0
      have e1 : f x = 1 := interior_subset (s := {y | f y = 1}) h1
      exact absurd (e0.symm.trans e1) zero_ne_one
    all_goals assumption

/-- **Mayer-Vietoris.**  The union of two compact finitely determined sets with finitely
determined intersection is finitely determined. -/
theorem IsFinitelyDetermined.union (hd : IsStableUnderExtDeriv P) {K₁ K₂ : Set M}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h₁ : IsFinitelyDetermined P K₁)
    (h₂ : IsFinitelyDetermined P K₂) (h₁₂ : IsFinitelyDetermined P (K₁ ∩ K₂)) :
    IsFinitelyDetermined P (K₁ ∪ K₂) := by
  intro q U hU hKU
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, hfin₁⟩ := h₁ q U hU (subset_union_left.trans hKU)
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, hfin₂⟩ := h₂ q U hU (subset_union_right.trans hKU)
  set Z := cocyclesOn P U q
  set B₁ := coboundariesOn P V₁ q
  set B₂ := coboundariesOn P V₂ q
  have hfd : FiniteDimensional ℝ (Z.map (B₁.mkQ.prod B₂.mkQ)) := by
    have : FiniteDimensional ℝ (Z.map B₁.mkQ) := hfin₁
    have : FiniteDimensional ℝ (Z.map B₂.mkQ) := hfin₂
    have : FiniteDimensional ℝ ((Z.map B₁.mkQ).prod (Z.map B₂.mkQ)) :=
      Module.Finite.iff_fg.2 (Submodule.FG.prod (Module.Finite.iff_fg.1 inferInstance)
        (Module.Finite.iff_fg.1 inferInstance))
    refine Submodule.finiteDimensional_of_le (S₂ := (Z.map B₁.mkQ).prod (Z.map B₂.mkQ)) ?_
    rintro _ ⟨η, hη, rfl⟩
    exact ⟨Submodule.mem_map_of_mem hη, Submodule.mem_map_of_mem hη⟩
  obtain ⟨S, hSfin, -, hZ⟩ := Z.exists_finiteDimensional_sup_ker _ hfd
  set N := Z ⊓ LinearMap.ker (B₁.mkQ.prod B₂.mkQ)
  have hN : ∀ η ∈ N, η ∈ B₁ ∧ η ∈ B₂ := fun η hη => by
    have h : (B₁.mkQ η, B₂.mkQ η) = 0 := hη.2
    exact ⟨(Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h),
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd h)⟩
  cases q with
  | zero =>
    refine ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, union_subset hV₁U hV₂U,
      hasFiniteImage_of_le_sup S (hZ.trans (sup_le_sup_left (fun η hη => ?_) S))⟩
    exact fun x hx => hx.elim ((hN η hη).1 x) ((hN η hη).2 x)
  | succ p =>
    obtain ⟨W, hW, hKW, hWV, hfinW⟩ := h₁₂ p (V₁ ∩ V₂) (hV₁.inter hV₂)
      (inter_subset_inter hKV₁ hKV₂)
    -- primitives chosen linearly
    have hlift : ∀ V : Set M, (∀ η ∈ N, η ∈ coboundariesOn P V (p + 1)) →
        ∃ A : N →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ), ∀ η : N,
          A η ∈ smoothFormsOn P V p ∧ ∀ x ∈ V, Manifold.extDeriv I (A η) x = η.1 x := by
      intro V hV
      let R : Submodule ℝ (((x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) × N) :=
        { carrier := {z | z.1 ∈ smoothFormsOn P V p ∧
            ∀ x ∈ V, Manifold.extDeriv I z.1 x = z.2.1 x}
          zero_mem' := ⟨Submodule.zero_mem _, fun x _ => extDeriv_zero_apply x⟩
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun x hx =>
            (extDeriv_add_apply (differentiableWithinAt_of_mem ha.1 hx)
              (differentiableWithinAt_of_mem hb.1 hx)).trans
              (congrArg₂ (· + ·) (ha.2 x hx) (hb.2 x hx))⟩
          smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ c ha.1, fun x hx =>
            (extDeriv_smul_apply c a.1 x).trans (congrArg (c • ·) (ha.2 x hx))⟩ }
      set π : R →ₗ[ℝ] N := LinearMap.snd ℝ _ _ ∘ₗ R.subtype
      have hπ : Function.Surjective π := fun η => by
        obtain ⟨α, hα, hαd⟩ := hV η.1 η.2
        exact ⟨⟨(α, η), hα, hαd⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
      refine ⟨LinearMap.fst ℝ _ _ ∘ₗ R.subtype ∘ₗ σ, fun η => ?_⟩
      obtain ⟨h, h'⟩ := (σ η).2
      refine ⟨h, fun x hx => (h' x hx).trans ?_⟩
      rw [show ((σ η).1).2 = η from LinearMap.congr_fun hσ η]
    obtain ⟨A₁, hA₁⟩ := hlift V₁ fun η hη => (hN η hη).1
    obtain ⟨A₂, hA₂⟩ := hlift V₂ fun η hη => (hN η hη).2
    set G : N →ₗ[ℝ] _ := (coboundariesOn P W p).mkQ ∘ₗ (A₁ - A₂)
    have hG : FiniteDimensional ℝ ((⊤ : Submodule ℝ N).map G) := by
      have : FiniteDimensional ℝ
          ((cocyclesOn P (V₁ ∩ V₂) p).map (coboundariesOn P W p).mkQ) := hfinW
      refine Submodule.finiteDimensional_of_le
        (S₂ := (cocyclesOn P (V₁ ∩ V₂) p).map (coboundariesOn P W p).mkQ) ?_
      rintro _ ⟨η, -, rfl⟩
      have h1 := smoothFormsOn_anti (P := P) (inter_subset_left : V₁ ∩ V₂ ⊆ V₁) p (hA₁ η).1
      have h2 := smoothFormsOn_anti (P := P) (inter_subset_right : V₁ ∩ V₂ ⊆ V₂) p (hA₂ η).1
      exact Submodule.mem_map_of_mem (f := (coboundariesOn P W p).mkQ)
        ⟨Submodule.sub_mem _ h1 h2, fun x hx =>
          (extDeriv_sub_apply h1 h2 hx).trans
            (sub_eq_zero.2 (((hA₁ η).2 x hx.1).trans ((hA₂ η).2 x hx.2).symm))⟩
    obtain ⟨S', hS'fin, -, hNS⟩ := (⊤ : Submodule ℝ N).exists_finiteDimensional_sup_ker G hG
    -- shrink the neighbourhoods
    obtain ⟨f, hf, hf0, hf1, hfW⟩ := exists_cutoff (I := I) hK₁ hK₂ hW hKW
    set V₁' := V₁ ∩ (interior {x | f x = 0} ∪ W)
    set V₂' := V₂ ∩ (interior {x | f x = 1} ∪ W)
    have hV₁' : IsOpen V₁' := hV₁.inter (isOpen_interior.union hW)
    have hV₂' : IsOpen V₂' := hV₂.inter (isOpen_interior.union hW)
    have hV₁₂ : V₁' ∩ V₂' ⊆ W := fun x hx => hfW ⟨hx.1.2, hx.2.2⟩
    refine ⟨V₁' ∪ V₂', hV₁'.union hV₂', union_subset_union (fun x hx => ⟨hKV₁ hx, hf0 hx⟩)
      (fun x hx => ⟨hKV₂ hx, hf1 hx⟩), union_subset (inter_subset_left.trans hV₁U)
        (inter_subset_left.trans hV₂U), hasFiniteImage_of_le_sup (S ⊔ S'.map N.subtype)
          (hZ.trans (sup_le (le_sup_of_le_left le_sup_left) fun η hη => ?_))⟩
    · obtain ⟨s, hs, n, hn, hsn⟩ := Submodule.mem_sup.1 (hNS (Submodule.mem_top (x := ⟨η, hη⟩)))
      rw [show η = (s : N).1 + n.1 from (congrArg Subtype.val hsn).symm]
      refine Submodule.add_mem_sup (Submodule.mem_sup_right ⟨s, hs, rfl⟩) ?_
      exact exists_glued_primitive hd hV₁' hV₂' hW hf inter_subset_right inter_subset_right
        hV₁₂ (smoothFormsOn_anti inter_subset_left p (hA₁ n).1) (fun x hx => (hA₁ n).2 x hx.1)
        (smoothFormsOn_anti inter_subset_left p (hA₂ n).1) (fun x hx => (hA₂ n).2 x hx.1)
        ((Submodule.Quotient.mk_eq_zero _).1 hn.2)

omit P [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
/-- A property of compact sets which holds for the empty set and the members of an intersection
closed class, and for a union as soon as it holds for the two sets and their intersection, holds
for the finite unions of members of the class. -/
theorem biUnion_induction {Q : Set M → Prop} (h0 : Q ∅)
    (hu : ∀ K₁ K₂, IsCompact K₁ → IsCompact K₂ → Q K₁ → Q K₂ → Q (K₁ ∩ K₂) → Q (K₁ ∪ K₂))
    (𝒞 : Set (Set M)) (hc : ∀ C ∈ 𝒞, IsCompact C) (hi : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞)
    (hQ : ∀ C ∈ 𝒞, Q C) {ι : Type*} (s : Finset ι) (C : ι → Set M) (hC : ∀ i ∈ s, C i ∈ 𝒞) :
    Q (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine hu _ _ (hc _ (hC a (Finset.mem_insert_self a s)))
      (s.finite_toSet.isCompact_biUnion fun i hi => hc _ (hC i (Finset.mem_insert_of_mem hi)))
      (hQ _ (hC a (Finset.mem_insert_self a s)))
      (ih C fun i hi => hC i (Finset.mem_insert_of_mem hi)) ?_
    rw [inter_iUnion₂]
    exact ih _ fun i hi' =>
      hi _ (hC a (Finset.mem_insert_self a s)) _ (hC i (Finset.mem_insert_of_mem hi'))

/-- A finite union of members of a class of compact finitely determined sets which is closed under
intersections is finitely determined. -/
theorem isFinitelyDetermined_biUnion (hd : IsStableUnderExtDeriv P) (𝒞 : Set (Set M))
    (hc : ∀ C ∈ 𝒞, IsCompact C) (hi : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞)
    (hfin : ∀ C ∈ 𝒞, IsFinitelyDetermined P C) {ι : Type*} (s : Finset ι) (C : ι → Set M)
    (hC : ∀ i ∈ s, C i ∈ 𝒞) : IsFinitelyDetermined P (⋃ i ∈ s, C i) :=
  biUnion_induction isFinitelyDetermined_empty
    (fun _ _ h₁ h₂ a b c => IsFinitelyDetermined.union hd h₁ h₂ a b c) 𝒞 hc hi hfin s C hC

end Union

/-- **Finite-dimensional cohomology.**  If the whole manifold is finitely determined, the closed
forms modulo the exact ones form a finite-dimensional space in every degree. -/
theorem finiteDimensional_cohomology (h : IsFinitelyDetermined P (univ : Set M)) (q : ℕ) :
    FiniteDimensional ℝ (cocyclesOn P univ q ⧸
      (coboundariesOn P univ q).comap (cocyclesOn P univ q).subtype) := by
  obtain ⟨V, -, hV, -, hfin⟩ := h q univ isOpen_univ subset_rfl
  rw [univ_subset_iff] at hV
  subst hV
  set Z := cocyclesOn P univ q
  set B := coboundariesOn P univ q
  set f : Z →ₗ[ℝ] _ := B.mkQ ∘ₗ Z.subtype with hf
  have hk : LinearMap.ker f = B.comap Z.subtype := by
    rw [hf, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = Z.map B.mkQ := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
  have : FiniteDimensional ℝ (LinearMap.range f) := by rw [hr]; exact hfin
  rw [← hk]
  exact LinearEquiv.finiteDimensional f.quotKerEquivRange.symm

end Manifold.LocalCohomology
