/-
The lifts of the turns of the handle to the completion.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionDeformation
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeCover
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TurnValue
import Canon.Lemmas.TopologicalTheories.CG.Seam.SilentPiece

/-!
# The lifts of the turns

In the completion of the degree cover over the trace, a lift of a loop of turns round the core of
the handle on which the degree is a multiple of the number of sheets is a loop; it shrinks to the
branch set with the radius, so every cocycle of the completion vanishes on it.

## Main results

* `FarTopology.CG.DegreeCover.exists_lift_compl`: paths off the branch set.
* `FarTopology.CG.DegreeCover.apply_of_turns`: the values on the lifts.
* `FarTopology.CG.DegreeCover.apply_of_turns_compl`: in the form of a piece.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularSimplex CassonGordon
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG.DegreeCover

open Knot
open Knot.CappedTube (Sphere₃)

section General

variable {X : Type} [TopologicalSpace X] {S : Set X} {a : singularCochain ↥Sᶜ ℤ 1} {n : ℕ}
  {G : Type} [AddCommGroup G] (C : DegreeCover a n) {N : Type} [TopologicalSpace N]

omit [AddCommGroup G] in
/-- A path of the completion off the branch set and a further set is one of the cover. -/
theorem exists_lift_compl (iP : C(N, Completion C.proj))
    (h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ)
    (hh : ∀ z, (h z : Completion C.proj) = Completion.ofCover z)
    {dS : singularCochain ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ ℤ 1} {ε : ℤ}
    (hdS : ∀ δ, dS (singularSimplexMap 1
      (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' S)ᶜ)) δ) = ε * C.degree δ)
    (aA : singularCochain (Completion C.proj) G 1)
    {x y : ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' S)ᶜ} (γ : Path x y) :
    ∃ (z z' : C.E) (δ : Path z z'), (∀ s, (C.proj (δ s) : X) = Completion.proj (γ s).1) ∧
      (z = z' → x = y) ∧
      aA (ofPath (γ.map (subsetInclusion
          (range iP ∪ Completion.proj (p := C.proj) ⁻¹' S)ᶜ).continuous)) =
        aA (ofPath (δ.map (Completion.isOpenEmbedding_ofCover C.proj.continuous).continuous)) ∧
      dS (ofPath (γ.map (offInclusion iP _).continuous)) = ε * C.degree (ofPath δ) := by
  let off := offInclusion iP (Completion.proj (p := C.proj) ⁻¹' S)
  let δ : Path (h.symm (off x)) (h.symm (off y)) := (γ.map off.continuous).map h.symm.continuous
  have hδ : ∀ s, h (δ s) = off (γ s) := fun s => h.apply_symm_apply _
  have hδ' : ∀ s, (Completion.ofCover (δ s) : Completion C.proj) = (γ s).1 := fun s =>
    (hh _).symm.trans (congrArg Subtype.val (hδ s))
  refine ⟨_, _, δ, fun s => ?_, fun hz => Subtype.ext
    (congrArg Subtype.val (h.symm.injective hz) :), congrArg aA (ext_toMap fun s => ?_), ?_⟩
  · rw [← hδ']
    rfl
  · rw [toMap_ofPath, toMap_ofPath]
    exact (hδ' _).symm
  · rw [← hdS]
    refine congrArg dS (ext_toMap fun s => ?_)
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    exact (hδ _).symm

end General

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {G : Type} [AddCommGroup G]

omit [CompactSpace Q] in
/-- **The lifts of the turns.**  They are loops of degree `k`, and cocycles of the completion
vanish on them. -/
theorem apply_of_turns (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (hS : IsClosed (traceSphere T e D)) {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1} {n : ℕ}
    [NeZero n] (C : DegreeCover aS n) (d k : ℤ) (p₀ : PuncturedHandle)
    (hturn : ∀ (x : ↥(traceSphere T e D)ᶜ) (c : Path x x),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → aS (ofPath c) = n * k)
    {aA : singularCochain (Completion C.proj) G 1}
    (haA : aA ∈ singularCocyclesB ℤ (Completion C.proj) G 1) {y y' : C.E} (γ : Path y y')
    (hγ : ∀ s, (C.proj (γ s)).1 = inrMap _ _ (handleTurn d (s, p₀)).1) :
    y = y' ∧ C.degree (ofPath γ) = k ∧ aA (ofPath
      (γ.map (Completion.isOpenEmbedding_ofCover C.proj.continuous).continuous)) = 0 := by
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hproj : C.proj y' = C.proj y := by
    have h0 := hγ 0
    have h1 := hγ 1
    rw [γ.source, handleTurn_zero] at h0
    rw [γ.target, handleTurn_one] at h1
    exact Subtype.ext (h1.trans h0.symm)
  let c : Path (C.proj y) (C.proj y) := (γ.map C.proj.continuous).cast rfl hproj.symm
  have hc := C.apply_map_path γ
  rw [show aS (ofPath (γ.map C.proj.continuous)) = n * k from
    (congrArg aS (ext_toMap fun s => by rw [toMap_ofPath, toMap_ofPath]; rfl)).trans
      (hturn _ c hγ)] at hc
  have hy : y = y' := C.isCocycleCover.eq_of_eq hproj.symm (by
    have h := congrArg (fun z : ℤ => (z : ZMod n)) hc
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add] at h
    exact (sub_eq_zero.1 h.symm).symm)
  subst hy
  refine ⟨rfl, ?_, ?_⟩
  · rw [sub_self, add_zero] at hc
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)) hc).symm
  -- shrink the radius
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hrS : ∀ p : Handle, r p ∈ traceSphere T e D ↔ p.1.1 = 0 :=
    inrMap_mem_traceSphere_iff hQ he heb hD
  let hom := hr.isEmbedding.toHomeomorph
  have hhom : ∀ a : ↥(range r), r (hom.symm a) = a := fun a =>
    congrArg Subtype.val (hom.apply_symm_apply a)
  let g : I × Handle → ℂ × ℂ := fun q => (((1 - (q.1 : ℝ) : ℝ) : ℂ) * q.2.1.1, q.2.1.2)
  have hg : ∀ q, g q ∈ closedBall (0 : ℂ × ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ (norm_snd_handle q.2)
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact mul_le_one₀ (sub_le_self _ q.1.2.1) (norm_nonneg _) (norm_fst_handle q.2)
  let H : C(I × ↥(range r), Glued (e ∘ T.circleTubeMap) handleTorus) :=
    ⟨fun q => r ⟨g (q.1, hom.symm q.2), hg _⟩, r.continuous.comp
      (((by fun_prop : Continuous g).comp
        (continuous_fst.prodMk (hom.symm.continuous.comp continuous_snd))).subtype_mk _)⟩
  obtain ⟨K, hK0, hKp, -⟩ := exists_lift_deformation C.isCoveringMap hS H
    (fun a => by
      refine Eq.trans ?_ (hhom a)
      exact congrArg r (Subtype.ext (Prod.ext (by simp [g]) rfl)))
    (fun t a ha => by
      rw [← hhom a, hrS] at ha
      exact (hrS _).2 (by simp [g, ha]))
    (fun t a ha ht h => by
      rw [← hhom a, hrS] at ha
      have h' := (hrS _).1 h
      simp only [g, mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero, ha, or_false] at h'
      exact ht (Subtype.ext h'.symm))
  let u : C(I, ↥(Completion.proj (p := C.proj) ⁻¹' range r)) :=
    ⟨fun s => ⟨Completion.ofCover (γ s), ⟨_, (hγ s).symm⟩⟩,
      ((Completion.isOpenEmbedding_ofCover C.proj.continuous).continuous.comp
        γ.continuous).subtype_mk _⟩
  let F : C(I × I, Completion C.proj) := K.comp ⟨fun q => (q.1, u q.2), by fun_prop⟩
  have hu : u 0 = u 1 := Subtype.ext (congrArg Completion.ofCover (γ.source.trans γ.target.symm))
  have hF1 : ∀ s, F (1, s) = F (1, 0) := fun s => by
    have key : ∀ s, Completion.proj (F (1, s)) =
        r ⟨((0 : ℂ), p₀.1.1.2), mem_closedBall_zero_iff.2 (by
          simpa [Prod.norm_def] using norm_snd_handle p₀.1)⟩ := fun s => by
      refine (hKp 1 (u s)).trans (congrArg r (Subtype.ext ?_))
      have hh : hom.symm ⟨Completion.proj (u s).1, (u s).2⟩ = (handleTurn d (s, p₀)).1 :=
        hr.injective ((hhom _).trans (hγ s))
      show g (1, hom.symm _) = _
      simp only [g, hh, coe_handleTurn]
      simp
    have hmem : ∀ s, Completion.proj (F (1, s)) ∈ traceSphere T e D := fun s => by
      rw [key]
      exact (hrS _).2 rfl
    rw [Completion.eq_ofBranch_of_proj_mem (hmem s), Completion.eq_ofBranch_of_proj_mem (hmem 0)]
    exact congrArg Completion.ofBranch (Subtype.ext ((key s).trans (key 0).symm))
  refine (apply_ofPath_eq_of_freeHomotopy haA F (fun t => congrArg K (Prod.ext rfl hu))
    (γ.map _) (Path.refl (F (1, 0))) (fun s => (hK0 (u s)).symm) (fun s => (hF1 s).symm)).trans
    (SingularCochain.map_ofPath_refl ((singularCocycles_one_eq ℤ _ _).le haA) _)

omit [CompactSpace Q] in
/-- **The lifts of the turns in the piece.**  The same off the branch set and the image of the
boundary. -/
theorem apply_of_turns_compl (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (hS : IsClosed (traceSphere T e D)) {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1} {n : ℕ}
    [NeZero n] (C : DegreeCover aS n) (d k : ℤ) (p₀ : PuncturedHandle)
    (hturn : ∀ (x : ↥(traceSphere T e D)ᶜ) (c : Path x x),
      (∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) → aS (ofPath c) = n * k)
    {aA : singularCochain (Completion C.proj) G 1}
    (haA : aA ∈ singularCocyclesB ℤ (Completion C.proj) G 1) {N : Type} [TopologicalSpace N]
    (iP : C(N, Completion C.proj))
    (h : C.E ≃ₜ ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ)
    (hh : ∀ z, (h z : Completion C.proj) = Completion.ofCover z)
    {dS : singularCochain ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ ℤ 1} {ε : ℤ}
    (hdS : ∀ δ, dS (singularSimplexMap 1
      (h : C(C.E, ↥(Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ)) δ) = ε * C.degree δ)
    {x y : ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ} (γ : Path x y)
    (hγ : ∀ s, Completion.proj (γ s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) :
    x = y ∧ aA (ofPath (γ.map (subsetInclusion
        (range iP ∪ Completion.proj (p := C.proj) ⁻¹' traceSphere T e D)ᶜ).continuous)) = 0 ∧
      dS (ofPath (γ.map (offInclusion iP _).continuous)) = ε * k := by
  refine (C.exists_lift_compl iP h hh hdS aA γ).elim fun z hz => hz.elim fun z' hz' =>
    hz'.elim fun δ hδ => ?_
  have hl := C.apply_of_turns hQ he heb hD hS d k p₀ hturn haA δ
    fun s => (hδ.1 s).trans (hγ s)
  exact ⟨hδ.2.1 hl.1, hδ.2.2.1.trans hl.2.2, hδ.2.2.2.trans (congrArg (ε * ·) hl.2.1)⟩

end FarTopology.CG.DegreeCover

end
