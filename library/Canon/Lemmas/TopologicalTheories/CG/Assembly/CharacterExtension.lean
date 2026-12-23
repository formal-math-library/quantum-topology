/-
Extending characters over the handle of a branched trace.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.CharacterExtension
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionDeformation
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceSphere
import Canon.Lemmas.SingularCohomology.Torsion

/-!
# Characters over the handle

Let `P` be the trace of `Q` along a tube of a knot with a slice disc `D` and take a covering of
the complement of the sphere in `P`.  In its completion the part over `Q` is injective on first
homology: off the cocore the handle is pushed radially onto its solid torus, and the solid torus
is shrunk onto the knot, which lies in the disc.  So a character of a space mapped to that part
which kills the classes dying there extends to a cocycle on the whole completion.

## Main results

* `FarTopology.CG.injective_map_trace`.
* `FarTopology.CG.exists_cocycle_extension_of_injective`.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing CassonGordon
  AlgebraicTopology
open SingularHomology (integralH1)
open Knot.IsZeroSurgeryOfLift (chainClass chainImage)
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- **Extension through a piece that is injective on first homology.** -/
theorem exists_cocycle_extension_of_injective {M V P : Type} [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace P] (f : C(M, V)) (g : C(V, P))
    (hg : Injective (integralH1.map g)) [Module.Finite ℤ (integralH1 P)] {p a : ℕ} [NeZero p]
    (χ : integralH1 M →+ ZMod (p ^ a)) (hχ : ∀ x, integralH1.map f x = 0 → χ x = 0) :
    ∃ b, a ≤ b ∧ ∃ aP : singularCochain P (ZMod (p ^ b)) 1,
      aP ∈ singularCocyclesB ℤ P (ZMod (p ^ b)) 1 ∧
      ∀ c, singularChainBoundary M 1 c = 0 →
        Finsupp.linearCombination ℤ aP (chainImage (g.comp f) c) =
          ((p ^ (b - a) * (χ (chainClass c)).val : ℕ) : ZMod (p ^ b)) := by
  obtain ⟨γ, ι, aP, hι, haP, -, hval⟩ := Knot.CassonGordon.exists_cocycle_extension (g.comp f) 0 χ
    fun x hx => hχ x (hg (by rw [← integralH1.map_comp_apply, hx, map_zero]))
  let fst := AddMonoidHom.fst (ZMod (p ^ (a + γ))) ℤ
  refine ⟨a + γ, Nat.le_add_right a γ, fun τ => fst (aP τ),
    mem_singularCocycles_iff.2 ?_, fun c hc => ?_⟩
  · rw [singularCoboundary_comp_addMonoidHom, mem_singularCocycles_iff.1 haP]
    rfl
  · have h := congrArg fst (hval c hc)
    rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
    rw [Finsupp.linearCombination_apply, Nat.add_sub_cancel_left, ← hι]
    refine Eq.trans ?_ h
    simp only [map_zsmul]

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)}

omit [CompactSpace Q] in
/-- **The part over the filling is injective on first homology.** -/
theorem injective_map_trace (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) {D : Set Q} {k : Fin 1 × Circle → Sphere₃}
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t)
    {E V : Type} [TopologicalSpace E] [TopologicalSpace V]
    {p : E → ↥(traceSphere T e D)ᶜ} (hp : IsCoveringMap p)
    (Φ : C(V, Completion p)) (hΦ : IsEmbedding Φ)
    (hΦr : range Φ = Completion.proj ⁻¹' range (inlMap (e ∘ T.circleTubeMap) handleTorus)) :
    Injective (integralH1.map Φ) := by
  classical
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hH := isTopologicalManifold_handle
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l := isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus
  have hr : IsClosedEmbedding r := isClosedEmbedding_inrMap hQ hj hH isEmbedding_handleTorus
  have hlr : ∀ {x y}, l x = r y ↔
      ∃ q, ‖q.2‖ ≤ 1 ∧ e (T.circleTubeMap q) = x ∧ handleTorus q = y := fun {x y} =>
    inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective
  have hcov : ∀ x, x ∈ range l ∨ x ∈ range r := fun x =>
    (GluedSpace.exists_inl_or_inr x).imp (fun ⟨q, hq⟩ => ⟨q, hq.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  have hseam : ∀ y : Handle, r y ∈ range l ↔ ‖y.1.2‖ = 1 := fun y => by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq, -, rfl⟩ := hlr.1 hx
      rw [handleTorus_of_norm_le hq, Circle.norm_coe]
    · intro hy
      let u : Circle := ⟨y.1.2, mem_sphere_zero_iff_norm.2 hy⟩
      exact ⟨_, hlr.2 ⟨(u, y.1.1), norm_fst_handle y, rfl,
        Subtype.ext (handleTorus_of_norm_le (norm_fst_handle y))⟩⟩
  set Z := traceSphere T e D
  obtain ⟨hZ, -, -⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  have hlZ : ∀ x, l x ∈ Z ↔ x ∈ D := by
    intro x
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨x', hx', h⟩ | ⟨y, hy, h⟩)
    · exact hl.injective h ▸ hx'
    · obtain ⟨q, hq, rfl, rfl⟩ := hlr.1 h.symm
      have h0 : q.2 = 0 := by simpa [handleTorus_of_norm_le hq] using hy
      refine hD.subset ⟨_, ⟨(0, q.1), rfl⟩, congrArg e ?_⟩
      rw [← Circle.exp_arg q.1, hk, ← T.core, ← T.circleTubeMap_exp, Circle.exp_arg, ← h0]
  have hrZ : ∀ y, r y ∈ Z ↔ y.1.1 = 0 := by
    intro y
    refine ⟨?_, fun h => Or.inr ⟨y, h, rfl⟩⟩
    rintro (⟨x, hx, h⟩ | ⟨y', hy', h⟩)
    · obtain ⟨q, hq, rfl, rfl⟩ := hlr.1 h
      obtain ⟨-, ⟨⟨i, u⟩, rfl⟩, hu⟩ := hD.boundary_eq_inter_boundary.superset
        ⟨hx, heb.subset (mem_range_self _)⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [← Circle.exp_arg u, hk, ← T.core, ← T.circleTubeMap_exp] at hu
      have hq' := T.isOpenEmbedding_circleTubeMap.injective (he.injective hu)
      rw [handleTorus_of_norm_le hq]
      exact (congrArg Prod.snd hq').symm
    · exact hr.injective h ▸ hy'
  -- off the cocore, push the handle onto its solid torus
  let U₁ : Set (Glued (e ∘ T.circleTubeMap) handleTorus) := (r '' {y | y.1.2 = 0})ᶜ
  have hU₁ : IsOpen U₁ :=
    (hr.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
  have hdisj : range l ⊆ U₁ := by
    rintro x hx ⟨y, hy, rfl⟩
    have h := (hseam y).1 hx
    rw [show y.1.2 = 0 from hy, norm_zero] at h
    exact zero_ne_one h
  let back : range r ≃ₜ Handle := hr.isEmbedding.toHomeomorph.symm
  have hback : ∀ (x) (h : x ∈ range r), r (back ⟨x, h⟩) = x := fun x h =>
    congrArg Subtype.val (hr.isEmbedding.toHomeomorph.apply_symm_apply ⟨x, h⟩)
  have hne : ∀ (a : U₁) (h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r),
      (back ⟨a, h⟩).1.2 ≠ 0 := fun a h h0 => a.2 ⟨_, h0, hback _ h⟩
  let s : I → Handle → ℂ := fun t y => ((1 - (t : ℝ)) + t * ‖y.1.2‖⁻¹ : ℝ) • y.1.2
  have hs : ∀ t y, y.1.2 ≠ 0 → ‖s t y‖ = (1 - (t : ℝ)) * ‖y.1.2‖ + t := by
    intro t y hy
    have := norm_pos_iff.2 hy
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 t.2.2)
      (mul_nonneg t.2.1 (inv_nonneg.2 (norm_nonneg _))))]
    field_simp
  let pt : ∀ (t : I) (a : U₁),
      (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r → Handle := fun t a h =>
    ⟨((back ⟨a, h⟩).1.1, s t (back ⟨a, h⟩)), mem_closedBall_zero_iff.2 (by
      rw [Prod.norm_mk, hs _ _ (hne a h)]
      refine max_le (norm_fst_handle _) ?_
      nlinarith [t.2.1, t.2.2, norm_snd_handle (back ⟨a, h⟩)])⟩
  have hpt : ∀ t (a : U₁) h, s t (back ⟨a, h⟩) = (back ⟨a, h⟩).1.2 → r (pt t a h) = a :=
      fun t a h hst =>
    (congrArg r (show pt t a h = back ⟨a, h⟩ from Subtype.ext (Prod.ext rfl hst))).trans (hback _ h)
  let push : I × U₁ → Glued (e ∘ T.circleTubeMap) handleTorus := fun q =>
    if h : (q.2 : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r then r (pt q.1 q.2 h)
    else q.2
  have hpush : ∀ t (a : U₁) h, push (t, a) = r (pt t a h) := fun t a h => dif_pos h
  have hfix : ∀ t (a : U₁), (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range l →
      push (t, a) = a := by
    intro t a ha
    by_cases h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r
    · refine (hpush t a h).trans (hpt t a h ?_)
      simp only [s, (hseam _).1 ((hback _ h).symm ▸ ha)]
      simp
    · exact dif_neg h
  have hc : Continuous push := by
    let Fr : Set (I × U₁) := {q | (q.2 : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r}
    let Fl : Set (I × U₁) := {q | (q.2 : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range l}
    have hFr : IsClosed Fr := hr.isClosed_range.preimage (by fun_prop)
    have hFl : IsClosed Fl := hl.isClosed_range.preimage (by fun_prop)
    rw [← continuousOn_univ, show (univ : Set (I × U₁)) = Fl ∪ Fr from
      (eq_univ_of_forall fun q => hcov _).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hFl hFr
    · exact (by fun_prop : Continuous fun q : I × U₁ =>
        (q.2 : Glued (e ∘ T.circleTubeMap) handleTorus)).continuousOn.congr
          fun q hq => hfix q.1 q.2 hq
    · rw [continuousOn_iff_continuous_domRestrict]
      let y : Fr → Handle := fun q => back ⟨q.1.2, q.2⟩
      have hyc : Continuous y := back.continuous.comp ((by fun_prop : Continuous fun q : Fr =>
        (q.1.2 : Glued (e ∘ T.circleTubeMap) handleTorus)).subtype_mk fun q => q.2)
      have hinv : Continuous fun q : Fr => ‖(y q).1.2‖⁻¹ := (by fun_prop :
        Continuous fun q : Fr => ‖(y q).1.2‖).inv₀ fun q => norm_ne_zero_iff.2 (hne _ q.2)
      have hy : Continuous fun q : Fr => ((y q).1.1,
          ((1 - (q.1.1 : ℝ)) + q.1.1 * ‖(y q).1.2‖⁻¹ : ℝ) • (y q).1.2) := by
        fun_prop
      exact (r.continuous.comp (hy.subtype_mk fun q => (pt q.1.1 q.1.2 q.2).2)).congr fun q =>
        (hpush q.1.1 q.1.2 q.2).symm
  have h0 : ∀ a, push (0, a) = a := fun a => by
    by_cases h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r
    · exact (hpush 0 a h).trans (hpt 0 a h (by simp [s]))
    · exact dif_neg h
  have hiff : ∀ t a, push (t, a) ∈ Z ↔ (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ Z := by
    intro t a
    by_cases h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r
    · rw [hpush t a h, hrZ]
      conv_rhs => rw [← hback _ h, hrZ]
    · rw [show push (t, a) = _ from dif_neg h]
  have hend : ∀ (a : U₁) (h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r),
      ∃ y : Handle, ‖y.1.2‖ = 1 ∧ r y = push (1, a) := fun a h =>
    ⟨pt 1 a h, (hs 1 _ (hne a h)).trans (by simp), (hpush 1 a h).symm⟩
  -- shrink the solid torus onto the knot
  let S : Set (Glued (e ∘ T.circleTubeMap) handleTorus) := r '' {y | ‖y.1.2‖ = 1}
  let y₀ : C(S, Handle) := ⟨fun a => back ⟨a, image_subset_range _ _ a.2⟩,
    back.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hy₀ : ∀ a, r (y₀ a) = a := fun a => hback _ _
  have hy₀' : ∀ a, ‖(y₀ a).1.2‖ = 1 := fun a => by
    obtain ⟨y, hy, hya⟩ := a.2
    rwa [hr.injective ((hy₀ a).trans hya.symm)]
  let G : C(I × S, Glued (e ∘ T.circleTubeMap) handleTorus) :=
    ⟨fun q => r ⟨(((1 - (q.1 : ℝ)) • (y₀ q.2).1.1, (y₀ q.2).1.2)), mem_closedBall_zero_iff.2 (by
      rw [Prod.norm_mk, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
      exact max_le (by nlinarith [q.1.2.1, norm_fst_handle (y₀ q.2), norm_nonneg (y₀ q.2).1.1])
        (hy₀' q.2).le)⟩,
      r.continuous.comp ((by fun_prop : Continuous fun q : I × S =>
        (((1 - (q.1 : ℝ)) • (y₀ q.2).1.1, (y₀ q.2).1.2))).subtype_mk _)⟩
  have hGZ : ∀ a : S, (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ Z ↔ (y₀ a).1.1 = 0 :=
    fun a => by rw [← hrZ, hy₀]
  have : SimplyConnectedSpace ↥(Z ∩ range l) := by
    obtain ⟨h, -⟩ := hD.2
    have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    have := h.contractibleSpace_iff.1 this
    have hrange : l '' D = Z ∩ range l := by
      ext x
      exact ⟨fun ⟨d, hd, hx⟩ => hx ▸ ⟨(hlZ d).2 hd, mem_range_self d⟩,
        fun ⟨hx, d, hd⟩ => ⟨d, (hlZ d).1 (hd ▸ hx), hd⟩⟩
    have := ((hl.isEmbedding.homeomorphImage D).trans
      (Homeomorph.setCongr hrange)).contractibleSpace_iff.1 this
    infer_instance
  refine injective_map_completion_of_deformations hp hZ (U₁ := U₁) (U₂ := (range l)ᶜ)
    (S := S) hU₁ hl.isClosed_range.isOpen_compl ?_ hdisj ⟨push, hc⟩ h0
    (fun t a ha => (hiff t a).2 ha) (fun t a ha _ => mt (hiff t a).1 ha) hfix ?_ ?_ G
    (fun a => ?_) (fun t a ha => ?_) (fun t a ha ht => ?_) (fun t a => ?_) (fun a => ?_) Φ hΦ hΦr
  · exact eq_univ_of_forall fun x => (em (x ∈ range l)).imp (fun h => hdisj h) id
  · intro a
    show push (1, a) ∈ range l
    by_cases h : (a : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r
    · obtain ⟨y, hy, hya⟩ := hend a h
      exact hya ▸ (hseam y).2 hy
    · rw [show push (1, a) = _ from dif_neg h]
      exact (hcov _).resolve_right h
  · intro a ha
    exact hend a ((hcov _).resolve_left ha)
  · refine Eq.trans (congrArg r (show _ = y₀ a from Subtype.ext (Prod.ext ?_ rfl))) (hy₀ a)
    simp
  · exact (hrZ _).2 (by simp [(hGZ a).1 ha])
  · refine fun h => ha ((hGZ a).2 ?_)
    have h' : (1 - (t : ℝ)) • (y₀ a).1.1 = 0 := (hrZ _).1 h
    exact (smul_eq_zero.1 h').resolve_left
      (sub_ne_zero.2 fun h1 => ht (Subtype.ext h1.symm))
  · exact (hseam _).2 (hy₀' a)
  · exact (hrZ _).2 (by simp)

end FarTopology.CG
