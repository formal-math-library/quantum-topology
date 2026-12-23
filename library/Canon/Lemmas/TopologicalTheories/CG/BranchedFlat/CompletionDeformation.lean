/-
Deformations lifted to the completion of a covering.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.TwoPieces
import Mathlib.Topology.Homotopy.Lifting

/-!
# Deformations of the completion

A deformation of a part of the base that keeps the branch set, and keeps the complement off it
before the last time, lifts to the completion: lift it along the covering and send the moments at
which it is in the branch set to the points there.  With two open sets this shows that a piece of
the completion is injective on first homology as soon as the base deforms onto it off a set whose
trace deforms, inside the piece, into a simply connected part of the branch set.

Route: open Mayer–Vietoris; no collars upstairs.

## Main results

* `FarTopology.CG.exists_lift_deformation`.
* `FarTopology.CG.injective_map_of_retraction`: the criterion for spaces.
* `FarTopology.CG.injective_map_completion_of_deformations`: the criterion in the completion.
-/

open Set Topology CassonGordon SingularHomology CategoryTheory AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ}

/-- **Lifting a deformation to the completion.**  The lift starts at the identity and rests at
the points where the deformation does. -/
theorem exists_lift_deformation (hp : IsCoveringMap p) (hZ : IsClosed Z) {A : Set X}
    (H : C(I × A, X)) (h0 : ∀ a, H (0, a) = a) (hin : ∀ t (a : A), (a : X) ∈ Z → H (t, a) ∈ Z)
    (hout : ∀ t (a : A), (a : X) ∉ Z → t ≠ 1 → H (t, a) ∉ Z) :
    ∃ L : C(I × ↥(Completion.proj (p := p) ⁻¹' A), Completion p),
      (∀ u, L (0, u) = u) ∧
      (∀ t u, Completion.proj (L (t, u)) = H (t, ⟨Completion.proj u.1, u.2⟩)) ∧
      ∀ u, (∀ t, H (t, ⟨Completion.proj u.1, u.2⟩) = Completion.proj u.1) →
        ∀ t, L (t, u) = u := by
  classical
  set A' := Completion.proj (p := p) ⁻¹' A
  let π : C(↥A', A) := ⟨fun u => ⟨Completion.proj u.1, u.2⟩,
    (Completion.continuous_proj.comp continuous_subtype_val).subtype_mk _⟩
  have hH : Continuous fun q : I × ↥A' => H (q.1, π q.2) := by fun_prop
  let D : Set (I × ↥A') := {q | H (q.1, π q.2) ∉ Z}
  have hD : IsOpen D := hZ.isOpen_compl.preimage hH
  have hoff : ∀ q ∈ D, Completion.proj q.2.1 ∉ Z := fun q hq hz => hq (hin q.1 _ hz)
  have hmul : ∀ (s : I), ∀ q ∈ D, H (s * q.1, π q.2) ∉ Z := fun s q hq => by
    by_cases hs : s * q.1 = 1
    · have h1 : q.1 = 1 := le_antisymm q.1.2.2 (hs ▸ (unitInterval.mul_le_right : s * q.1 ≤ q.1))
      rw [hs, ← h1]
      exact hq
    · exact hout _ _ (hoff q hq) hs
  -- the points of the covering under the set `D`
  have hemb : IsOpenEmbedding (Completion.ofCover (p := p)) :=
    Completion.isOpenEmbedding_ofCover hp.continuous
  let e₀ : E ≃ₜ ↥(range (Completion.ofCover (p := p))) := hemb.isEmbedding.toHomeomorph
  have hmem : ∀ q ∈ D, q.2.1 ∈ range (Completion.ofCover (p := p)) := fun q hq =>
    Completion.exists_ofCover_of_proj_notMem (hoff q hq)
  let f : C(↥D, E) := ⟨fun q => e₀.symm ⟨q.1.2.1, hmem _ q.2⟩,
    e₀.symm.continuous.comp ((by fun_prop : Continuous fun q : ↥D => q.1.2.1).subtype_mk _)⟩
  have hf : ∀ q, Completion.ofCover (f q) = q.1.2.1 := fun q =>
    congrArg Subtype.val (e₀.apply_symm_apply ⟨q.1.2.1, hmem _ q.2⟩)
  let K : C(I × ↥D, ↥Zᶜ) := ⟨fun r => ⟨H (r.1 * r.2.1.1, π r.2.1.2), hmul r.1 r.2.1 r.2.2⟩,
    (H.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hK0 : ∀ q, K (0, q) = p (f q) := fun q => Subtype.ext (by
    show H (0 * q.1.1, π q.1.2) = p (f q)
    rw [zero_mul, h0, ← Completion.proj_ofCover (p := p), hf]
    rfl)
  let M := hp.liftHomotopy K f hK0
  have hM : ∀ r, p (M r) = K r := fun r => congrFun (hp.liftHomotopy_lifts K f hK0) r
  let L₀ : C(↥D, E) := M.comp ⟨fun q => (1, q), by fun_prop⟩
  have hL₀ : ∀ q, (p (L₀ q) : X) = H (q.1.1, π q.1.2) := fun q => by
    refine (congrArg Subtype.val (hM (1, q))).trans ?_
    show H (1 * q.1.1, _) = _
    rw [one_mul]
  let L : I × ↥A' → Completion p := fun q =>
    if h : q ∈ D then Completion.ofCover (L₀ ⟨q, h⟩)
    else Completion.ofBranch ⟨H (q.1, π q.2), not_not.1 h⟩
  have hproj : ∀ q, Completion.proj (L q) = H (q.1, π q.2) := fun q => by
    by_cases h : q ∈ D
    · rw [show L q = Completion.ofCover (L₀ ⟨q, h⟩) from dif_pos h, Completion.proj_ofCover,
        hL₀ ⟨q, h⟩]
    · rw [show L q = _ from dif_neg h, Completion.proj_ofBranch]
  have hc : Continuous L := by
    refine Completion.continuous_iff.2 ⟨hH.congr fun q => (hproj q).symm, fun W hW => ?_⟩
    have hpre : L ⁻¹' (Completion.ofCover '' W) = Subtype.val '' (L₀ ⁻¹' W) := by
      ext q
      refine ⟨fun ⟨a, ha, hq⟩ => ?_, fun ⟨q', hq', e⟩ => ?_⟩
      · by_cases h : q ∈ D
        · rw [show L q = Completion.ofCover (L₀ ⟨q, h⟩) from dif_pos h] at hq
          cases Completion.ofCover_injective hq
          exact ⟨⟨q, h⟩, ha, rfl⟩
        · rw [show L q = _ from dif_neg h] at hq
          exact absurd hq Sum.inl_ne_inr
      · subst e
        exact ⟨_, hq', (dif_pos q'.2 : L q'.1 = _).symm⟩
    rw [hpre]
    exact hD.isOpenMap_subtype_val _ (hW.preimage L₀.continuous)
  have hrest : ∀ t u, (∀ s : I, H (s * t, π u) = Completion.proj u.1) → L (t, u) = u.1 := by
    intro t u hs
    have ht : H (t, π u) = Completion.proj u.1 := by simpa using hs 1
    by_cases h : (t, u) ∈ D
    · have hconst : (fun s => M (s, ⟨(t, u), h⟩)) = fun _ => f ⟨(t, u), h⟩ := by
        refine hp.eq_of_comp_eq (by fun_prop) continuous_const (funext fun s => ?_) 0
          (hp.liftHomotopy_zero K f hK0 _)
        show p (M (s, _)) = p (f _)
        rw [hM, ← hK0]
        refine Subtype.ext ?_
        show H (s * t, π u) = H (0 * t, π u)
        rw [hs, hs]
      rw [show L (t, u) = Completion.ofCover (L₀ ⟨(t, u), h⟩) from dif_pos h,
        show L₀ ⟨(t, u), h⟩ = f ⟨(t, u), h⟩ from congrFun hconst 1]
      exact hf _
    · have hz : Completion.proj u.1 ∈ Z := ht ▸ not_not.1 h
      rw [show L (t, u) = _ from dif_neg h, Completion.eq_ofBranch_of_proj_mem hz]
      exact congrArg Completion.ofBranch (Subtype.ext ht)
  exact ⟨⟨L, hc⟩, fun u => hrest 0 u fun s => by rw [mul_zero, h0]; rfl, fun t u => hproj (t, u),
    fun u hu t => hrest t u fun s => hu _⟩

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V]

/-- **Injectivity on first homology from a retraction.**  If one set of an open cover retracts
to a subspace and the retraction is zero on the first homology of the overlap, the subspace is
injective on first homology. -/
theorem injective_map_of_retraction (f : C(V, Y)) {U₁ U₂ : Set Y} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) (hf : ∀ v, f v ∈ U₁) (r : C(U₁, V))
    (hr : ∀ v, r ⟨f v, hf v⟩ = v)
    (h12 : integralH1.map (r.comp (ContinuousMap.inclusion inter_subset_left :
      C(↥(U₁ ∩ U₂), U₁))) = 0) :
    Function.Injective (integralH1.map f) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  let M₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hsq : IsCoverSquare (U₁ ∩ U₂) U₁ U₂ univ := ⟨hU₁, hU₂, rfl, hcov⟩
  let f₁ : C(V, U₁) := ⟨fun v => ⟨f v, hf v⟩, f.continuous.subtype_mk _⟩
  have h1 : subspaceHomologyIncl M₀ hsq.left_subset 1 (integralH1.map f₁ x) =
      subspaceHomologyIncl M₀ hsq.right_subset 1 0 := by
    rw [map_zero]
    refine (univHomologyEquiv M₀ 1).injective ?_
    rw [map_zero, univHomologyEquiv_incl]
    exact (integralH1.map_comp_apply _ f₁ x).symm.trans hx
  obtain ⟨z, hz, -⟩ := (hsq.incl_eq_incl_iff M₀ 1 _ 0).1 h1
  have h2 : integralH1.map r (integralH1.map f₁ x) = x := by
    rw [← integralH1.map_comp_apply, show r.comp f₁ = ContinuousMap.id V from
      ContinuousMap.ext hr, integralH1.map_id, LinearMap.id_apply]
  have h3 := LinearMap.congr_fun h12 z
  rw [integralH1.map_comp_apply] at h3
  rw [← h2, ← hz]
  exact h3

/-- **The criterion in the completion.**  The base deforms to `A` off a closed set, carrying the
overlap into `S`, and `S` deforms inside `A` into a simply connected part of the branch set. -/
theorem injective_map_completion_of_deformations (hp : IsCoveringMap p) (hZ : IsClosed Z)
    {A S U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (hAU : A ⊆ U₁) (H : C(I × U₁, X)) (h0 : ∀ a, H (0, a) = a)
    (hin : ∀ t (a : U₁), (a : X) ∈ Z → H (t, a) ∈ Z)
    (hout : ∀ t (a : U₁), (a : X) ∉ Z → t ≠ 1 → H (t, a) ∉ Z)
    (hfix : ∀ t (a : U₁), (a : X) ∈ A → H (t, a) = a) (h1 : ∀ a, H (1, a) ∈ A)
    (h1S : ∀ a : U₁, (a : X) ∈ U₂ → H (1, a) ∈ S)
    (G : C(I × S, X)) (g0 : ∀ a, G (0, a) = a) (gin : ∀ t (a : S), (a : X) ∈ Z → G (t, a) ∈ Z)
    (gout : ∀ t (a : S), (a : X) ∉ Z → t ≠ 1 → G (t, a) ∉ Z) (gA : ∀ t a, G (t, a) ∈ A)
    (g1 : ∀ a, G (1, a) ∈ Z) [SimplyConnectedSpace ↥(Z ∩ A)]
    (Φ : C(V, Completion p)) (hΦ : IsEmbedding Φ)
    (hΦA : range Φ = Completion.proj ⁻¹' A) : Function.Injective (integralH1.map Φ) := by
  obtain ⟨L, hL0, hLp, hLfix⟩ := exists_lift_deformation hp hZ H h0 hin hout
  obtain ⟨K, hK0, hKp, -⟩ := exists_lift_deformation hp hZ G g0 gin gout
  let b : range Φ ≃ₜ V := hΦ.toHomeomorph.symm
  have hb : ∀ v h, b ⟨Φ v, h⟩ = v := fun v h => by
    rw [show (⟨Φ v, h⟩ : range Φ) = hΦ.toHomeomorph v from Subtype.ext rfl]
    exact hΦ.toHomeomorph.symm_apply_apply v
  have hmem : ∀ {u : Completion p}, Completion.proj u ∈ A → u ∈ range Φ := fun {u} hu =>
    hΦA.superset hu
  let r : C(↥(Completion.proj (p := p) ⁻¹' U₁), V) :=
    ⟨fun u => b ⟨L (1, u), hmem (by rw [hLp]; exact h1 _)⟩,
      b.continuous.comp ((by fun_prop : Continuous fun u => L (1, u)).subtype_mk _)⟩
  refine injective_map_of_retraction Φ (hU₁.preimage Completion.continuous_proj)
    (hU₂.preimage Completion.continuous_proj) (by rw [← preimage_union, hcov, preimage_univ])
    (fun v => hAU (hΦA.subset (mem_range_self v))) r (fun v => ?_) ?_
  · refine (congrArg b (Subtype.ext ?_)).trans (hb v ⟨v, rfl⟩)
    exact hLfix _ (fun t => hfix t _ (hΦA.subset ⟨v, rfl⟩)) 1
  · -- the overlap goes to the part over `S`, and that into the branch set
    let W : Set (Completion p) := Completion.proj (p := p) ⁻¹' U₁ ∩ Completion.proj (p := p) ⁻¹' U₂
    have hW : ∀ u : ↥W, L (1, ⟨u.1, u.2.1⟩) ∈ Completion.proj (p := p) ⁻¹' S := fun u => by
      rw [mem_preimage, hLp]
      exact h1S _ u.2.2
    have hLc : Continuous fun u : ↥W => L (1, ⟨u.1, u.2.1⟩) := by fun_prop
    let a : C(↥W, ↥(Completion.proj (p := p) ⁻¹' S)) := ⟨fun u => ⟨_, hW u⟩, hLc.subtype_mk hW⟩
    let k : C(I × ↥(Completion.proj (p := p) ⁻¹' S), V) :=
      ⟨fun q => b ⟨K q, hmem (by rw [hKp q.1 q.2]; exact gA _ _)⟩,
        b.continuous.comp (K.continuous.subtype_mk _)⟩
    let k₀ : C(↥(Completion.proj (p := p) ⁻¹' S), V) := k.comp ⟨fun u => (0, u), by fun_prop⟩
    let k₁ : C(↥(Completion.proj (p := p) ⁻¹' S), V) := k.comp ⟨fun u => (1, u), by fun_prop⟩
    let c : C(↥(Completion.proj (p := p) ⁻¹' S), ↥(Z ∩ A)) :=
      ⟨fun u => ⟨G (1, ⟨Completion.proj u.1, u.2⟩), g1 _, gA _ _⟩,
        (G.continuous.comp (continuous_const.prodMk
          ((Completion.continuous_proj.comp continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
    let j : C(↥(Z ∩ A), V) := ⟨fun z => b ⟨Completion.ofBranch ⟨z.1, z.2.1⟩, hmem z.2.2⟩,
      b.continuous.comp ((Completion.continuous_iff.2 ⟨continuous_subtype_val, fun W _ => by
        rw [show (fun z : ↥(Z ∩ A) => Completion.ofBranch (p := p) ⟨z.1, z.2.1⟩) ⁻¹'
          (Completion.ofCover '' W) = ∅ from eq_empty_of_forall_notMem fun z ⟨_, _, h⟩ =>
            Sum.inl_ne_inr h]
        exact isOpen_empty⟩).subtype_mk _)⟩
    have hk₁ : k₁ = j.comp c := ContinuousMap.ext fun u => by
      refine congrArg b (Subtype.ext ?_)
      show K (1, u) = _
      have hz : Completion.proj (K (1, u)) ∈ Z := by rw [hKp]; exact g1 _
      rw [Completion.eq_ofBranch_of_proj_mem hz]
      exact congrArg Completion.ofBranch (Subtype.ext (hKp 1 u))
    have : Subsingleton (integralH1 ↥(Z ∩ A)) :=
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
    have hzero : integralH1.map k₀ = 0 := by
      rw [integralH1.map_eq_of_homotopic (g := k₁)
        ⟨⟨k, fun _ => rfl, fun _ => rfl⟩⟩, hk₁, integralH1.map_comp]
      exact LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, Subsingleton.elim (integralH1.map c x) 0, map_zero,
          LinearMap.zero_apply]
    have hra : r.comp (ContinuousMap.inclusion inter_subset_left) = k₀.comp a :=
      ContinuousMap.ext fun u => congrArg b (Subtype.ext (hK0 (a u)).symm)
    rw [hra, integralH1.map_comp, hzero, LinearMap.zero_comp]

end FarTopology.CG
