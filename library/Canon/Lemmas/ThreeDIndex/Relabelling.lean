/-
Ideal triangulations with their tetrahedra and vertices renumbered.
-/
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Mathlib.Topology.Constructions

/-!
# Renumbered triangulations

* `relabel`: a triangulation with its tetrahedra renamed by `e` and the vertices of each
  renumbered by `σ`, on the same space.
* `IsTorusCusped.relabel`, `IsTorusCusped.isOneEfficient_relabel`: with even renumberings, torus
  cusps and 1-efficiency are kept.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (e : Perm T.Tet)
  (σ : T.Tet → Perm (Fin 4))

/-- The new name of a vertex of a tetrahedron, or of the side opposite to it. -/
@[reducible] def relabelVertex : T.Tet × Fin 4 ≃ T.Tet × Fin 4 where
  toFun x := (e x.1, σ x.1 x.2)
  invFun y := (e.symm y.1, (σ (e.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

/-- The gluing map of a face after renumbering. -/
@[reducible] def relabelPerm (f : T.Face) : Perm (Fin 4) :=
  σ (T.side (f, true)).1 * T.perm f * (σ (T.side (f, false)).1)⁻¹

theorem relabelPerm_apply (f : T.Face) (a : Fin 4) :
    T.relabelPerm σ f (σ (T.side (f, false)).1 a) = σ (T.side (f, true)).1 (T.perm f a) := by
  simp

/-- Renumbering the barycentric coordinates of the points of the tetrahedra. -/
def relabelPoints : (Σ t, truncatedTetrahedron (T.ideal t)) ≃ₜ
    Σ t, truncatedTetrahedron fun a => T.ideal (e.symm t) ((σ (e.symm t)).symm a) where
  toFun p := ⟨e p.1, fun a => p.2.1 ((σ p.1).symm a),
    ⟨fun a => p.2.2.1.1 _, (Equiv.sum_comp (σ p.1).symm p.2.1).trans p.2.2.1.2⟩,
    fun a ha => p.2.2.2 _ (by simpa using ha)⟩
  invFun q := ⟨e.symm q.1, fun a => q.2.1 (σ (e.symm q.1) a),
    ⟨fun a => q.2.2.1.1 _, (Equiv.sum_comp (σ (e.symm q.1)) q.2.1).trans q.2.2.1.2⟩,
    fun a ha => q.2.2.2 _ (by simpa using ha)⟩
  left_inv := by
    rintro ⟨t, x⟩
    exact Sigma.subtype_ext (by simp) (funext fun a => by simp)
  right_inv := by
    rintro ⟨t, x⟩
    exact Sigma.subtype_ext (by simp) (funext fun a => by simp)
  continuous_toFun := continuous_sigma fun t => by
    dsimp only
    refine continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := continuous_sigma fun t => by
    dsimp only
    refine (continuous_sigmaMk (i := e.symm t)).comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val

theorem glueStep_relabelPoints (p q : Σ t, truncatedTetrahedron (T.ideal t)) :
    GlueStep T.side T.perm T.ideal p q ↔
      GlueStep (T.side.trans (T.relabelVertex e σ)) (T.relabelPerm σ)
        (fun t a => T.ideal (e.symm t) ((σ (e.symm t)).symm a))
        (T.relabelPoints e σ p) (T.relabelPoints e σ q) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  refine exists_congr fun f => ?_
  simp only [relabelPoints, relabelVertex, Equiv.coe_fn_mk,
    Equiv.trans_apply]
  show (_ ∧ _ ∧ _ ∧ x'.1 = x.1 ∘ (T.perm f).symm) ↔ e t = e (T.side (f, false)).1 ∧
    x.1 ((σ t).symm (σ (T.side (f, false)).1 (T.side (f, false)).2)) = 0 ∧
      e t' = e (T.side (f, true)).1 ∧
        (fun a => x'.1 ((σ t').symm a)) = (fun a => x.1 ((σ t).symm a)) ∘ (T.relabelPerm σ f).symm
  simp only [e.injective.eq_iff]
  refine and_congr_right fun ht => ?_
  subst ht
  simp only [Equiv.symm_apply_apply]
  refine and_congr_right fun _ => and_congr_right fun ht => ?_
  subst ht
  constructor <;> intro h <;> funext a
  · simp [h, Perm.mul_def, Perm.inv_def]
  · have := congrFun h (σ (T.side (f, true)).1 a)
    simpa [Perm.mul_def, Perm.inv_def] using this

/-- The glued spaces before and after renumbering. -/
def relabelHomeo : GluedSpace T.side T.perm T.ideal ≃ₜ GluedSpace (T.side.trans (T.relabelVertex e σ))
    (T.relabelPerm σ) (fun t a => T.ideal (e.symm t) ((σ (e.symm t)).symm a)) where
  toEquiv := Quot.congr (T.relabelPoints e σ).toEquiv (T.glueStep_relabelPoints e σ)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (T.relabelPoints e σ).continuous)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp (T.relabelPoints e σ).symm.continuous)

/-- The triangulation with the tetrahedron `t` renamed to `e t` and its vertex `a` to `σ t a`. -/
@[reducible] def relabel : GluedTetrahedra M where
  Tet := T.Tet
  Face := T.Face
  side := T.side.trans (T.relabelVertex e σ)
  perm := T.relabelPerm σ
  perm_apex f := (T.relabelPerm_apply σ f _).trans (congrArg _ (T.perm_apex f))
  ideal t a := T.ideal (e.symm t) ((σ (e.symm t)).symm a)
  ideal_perm f b hb := by
    simpa using T.ideal_perm f ((σ (T.side (f, false)).1).symm b) fun h => hb (by simp [← h])
  homeo := (T.relabelHomeo e σ).symm.trans T.homeo

/-- The new name of an edge of a tetrahedron. -/
def relabelTetEdge : T.Tet × TetEdge ≃ T.Tet × TetEdge where
  toFun x := (e x.1, ⟨x.2.1.image (σ x.1),
    (card_image_of_injective _ (σ x.1).injective).trans x.2.2⟩)
  invFun y := (e.symm y.1, ⟨y.2.1.image (σ (e.symm y.1)).symm,
    (card_image_of_injective _ (Equiv.injective _)).trans y.2.2⟩)
  left_inv x := by simp [image_image]
  right_inv y := by simp [image_image]

/-- The edges after renumbering are those before. -/
def relabelEdge : T.Edge ≃ (T.relabel e σ).Edge :=
  Quot.congr (T.relabelTetEdge e σ) fun x y => by
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    refine exists_congr fun f => ?_
    show (_ ∧ _ ∧ _ ∧ _) ↔ e t = e (T.side (f, false)).1 ∧
      σ (T.side (f, false)).1 (T.side (f, false)).2 ∉ s.1.image (σ t) ∧
        e t' = e (T.side (f, true)).1 ∧
          s'.1.image (σ t') = (s.1.image (σ t)).image (T.relabelPerm σ f)
    simp only [e.injective.eq_iff]
    refine and_congr_right fun ht => ?_
    subst ht
    simp only [(Equiv.injective _).mem_finset_image]
    refine and_congr_right fun _ => and_congr_right fun ht => ?_
    subst ht
    rw [image_image, show (T.relabelPerm σ f : Fin 4 → Fin 4) ∘ σ (T.side (f, false)).1 =
      σ (T.side (f, true)).1 ∘ T.perm f from funext (T.relabelPerm_apply σ f), ← image_image,
      (image_injective (Equiv.injective _)).eq_iff]

/-- The cusps after renumbering are those before. -/
def relabelCusp : T.Cusp ≃ (T.relabel e σ).Cusp :=
  Quot.congr (T.relabelVertex e σ) fun x y => by
    obtain ⟨t, a⟩ := x
    obtain ⟨t', a'⟩ := y
    refine exists_congr fun f => ?_
    show (_ ∧ _ ∧ _) ↔ e t = e (T.side (f, false)).1 ∧
      σ t a ≠ σ (T.side (f, false)).1 (T.side (f, false)).2 ∧
        (e t', σ t' a') = (e (T.side (f, true)).1, T.relabelPerm σ f (σ t a))
    simp only [e.injective.eq_iff, Prod.mk.injEq]
    refine and_congr_right fun ht => ?_
    subst ht
    simp only [(Equiv.injective _).ne_iff, relabelPerm_apply]
    refine and_congr_right fun _ => and_congr_right fun ht => ?_
    subst ht
    simp only [(Equiv.injective _).eq_iff]

/-- The new name of a corner. -/
def relabelCorner : T.Corner ≃ (T.relabel e σ).Corner where
  toFun x := ⟨(e x.1.1, σ x.1.1 x.1.2.1, σ x.1.1 x.1.2.2), (σ x.1.1).injective.ne x.2⟩
  invFun y := ⟨(e.symm y.1.1, (σ (e.symm y.1.1)).symm y.1.2.1, (σ (e.symm y.1.1)).symm y.1.2.2),
    (Equiv.injective _).ne y.2⟩
  left_inv x := by simp
  right_inv y := by simp

/-- The vertices of the cusp triangulation after renumbering are those before. -/
def relabelCuspVertex : T.CuspVertex ≃ (T.relabel e σ).CuspVertex :=
  Quot.congr (T.relabelCorner e σ) fun x y => by
    obtain ⟨⟨t, a, c⟩, hx⟩ := x
    obtain ⟨⟨t', a', c'⟩, hy⟩ := y
    refine exists_congr fun f => ?_
    show (_ ∧ _ ∧ _ ∧ _) ↔ e t = e (T.side (f, false)).1 ∧
      σ t a ≠ σ (T.side (f, false)).1 (T.side (f, false)).2 ∧
      σ t c ≠ σ (T.side (f, false)).1 (T.side (f, false)).2 ∧
        (e t', σ t' a', σ t' c') =
          (e (T.side (f, true)).1, T.relabelPerm σ f (σ t a), T.relabelPerm σ f (σ t c))
    simp only [e.injective.eq_iff, Prod.mk.injEq]
    refine and_congr_right fun ht => ?_
    subst ht
    simp only [(Equiv.injective _).ne_iff, relabelPerm_apply]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ht => ?_
    subst ht
    simp only [(Equiv.injective _).eq_iff]

theorem cusp_relabelCuspVertex (v : T.CuspVertex) :
    CuspVertex.cusp (T.relabel e σ) (T.relabelCuspVertex e σ v) =
      T.relabelCusp e σ (CuspVertex.cusp T v) :=
  by induction v using Quot.ind with | _ x => rfl

variable {T e σ}

/-- Even renumberings keep torus cusps. -/
theorem IsTorusCusped.relabel (hT : T.IsTorusCusped) (hσ : ∀ t, Perm.sign (σ t) = 1) :
    (T.relabel e σ).IsTorusCusped := by
  classical
  refine ⟨⟨fun t a => hT.1.1 _ _, fun f => ?_⟩, fun h => ?_⟩
  · show Perm.sign (σ _ * T.perm f * (σ _)⁻¹) = -1
    simp [hσ, hT.1.2 f]
  · obtain ⟨h, rfl⟩ := (T.relabelCusp e σ).surjective h
    convert hT.2 h using 1
    · refine congrArg (2 * ·) (Finset.card_equiv (T.relabelCuspVertex e σ).symm fun v => ?_)
      obtain ⟨v, rfl⟩ := (T.relabelCuspVertex e σ).surjective v
      simp [cusp_relabelCuspVertex]
    · refine Finset.card_equiv (T.relabelVertex e σ).symm fun x => ?_
      obtain ⟨x, rfl⟩ := (T.relabelVertex e σ).surjective x
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact (T.relabelCusp e σ).injective.eq_iff (a := T.cuspAt x.1 x.2) (b := h)

/-- The type of the pair of opposite edges to which a renumbering carries each type. -/
@[reducible] def relabelType (p : Perm (Fin 4)) (j : Fin 3) : Fin 3 :=
  pairIndex (p 0) (p (![1, 2, 3] j))

theorem relabelType_bijective : ∀ p : Perm (Fin 4), Function.Bijective (relabelType p) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem parameterIndex_image : ∀ (p : Perm (Fin 4)) (s s' : TetEdge), s'.1 = s.1.image p →
    s'.parameterIndex = relabelType p s.parameterIndex := by
  decide +kernel

theorem incidence_relabel (x : T.Edge) (t : T.Tet) (j : Fin 3) :
    (T.relabel e σ).incidence (T.relabelEdge e σ x) (e t) (relabelType (σ t) j) =
      T.incidence x t j := by
  classical
  unfold incidence edgeCount
  refine congrArg Nat.cast (Finset.card_bij'
    (fun s _ => ((T.relabelTetEdge e σ).symm (e t, s)).2)
    (fun s _ => (T.relabelTetEdge e σ (t, s)).2) ?_ ?_ ?_ ?_)
  all_goals
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
  · obtain ⟨y, hy⟩ := (T.relabelTetEdge e σ).surjective (e t, s)
    obtain ⟨t', s'⟩ := y
    have ht : t' = t := e.injective (congrArg Prod.fst hy)
    subst ht
    obtain rfl : _ = s := congrArg Prod.snd hy
    rw [← hy, Equiv.symm_apply_apply]
    refine ⟨(T.relabelEdge e σ).injective hs.1, (relabelType_bijective (σ t')).1 ?_⟩
    rw [← parameterIndex_image (σ t') s' (T.relabelTetEdge e σ (t', s')).2 rfl]
    exact hs.2
  · exact ⟨congrArg (T.relabelEdge e σ) hs.1,
      by rw [parameterIndex_image (σ t) s _ rfl, hs.2]⟩
  · obtain ⟨⟨t', s'⟩, hy⟩ := (T.relabelTetEdge e σ).surjective (e t, s)
    have ht : t' = t := e.injective (congrArg Prod.fst hy)
    subst ht
    rw [← hy, Equiv.symm_apply_apply, hy]
  · rw [show (e t, (T.relabelTetEdge e σ (t, s)).2) = T.relabelTetEdge e σ (t, s) from rfl]
    simp

theorem hasObstruction_of_relabel
    (h : ThreeDIndex.HasObstruction (T.relabel e σ).incidence) :
    ThreeDIndex.HasObstruction T.incidence := by
  obtain ⟨k, Q, ω, h₁, h₂, ⟨j₀, h₃⟩, h₄⟩ := h
  have hs : ∀ t j, ThreeDIndex.edgeSum T.incidence (k ∘ T.relabelEdge e σ) t j =
      ThreeDIndex.edgeSum (T.relabel e σ).incidence k (e t) (relabelType (σ t) j) := fun t j =>
    Fintype.sum_equiv (T.relabelEdge e σ) _ _ fun x => by rw [incidence_relabel]; rfl
  choose R hR using fun t => (relabelType_bijective (σ t)).2 (Q (e t))
  refine ⟨k ∘ T.relabelEdge e σ, R, ω ∘ e, fun t j hj => ?_, fun t => ?_,
    ⟨e.symm j₀, ?_⟩, ?_⟩
  · rw [hs]
    exact h₁ _ _ fun h => hj ((relabelType_bijective _).1 (h.trans (hR t).symm))
  · rw [hs, hR]
    exact h₂ _
  · rw [hs, hR, Function.comp, e.apply_symm_apply]
    exact h₃
  · simp only [Function.comp_apply]
    rw [(T.relabelEdge e σ).sum_comp k, Equiv.sum_comp e ω]
    exact h₄

/-- Even renumberings keep 1-efficiency. -/
theorem IsTorusCusped.isOneEfficient_relabel (hT : T.IsTorusCusped) (h : T.IsOneEfficient)
    (hσ : ∀ t, Perm.sign (σ t) = 1) : (T.relabel e σ).IsOneEfficient :=
  (hT.relabel hσ).isOneEfficient_iff.2 fun h' =>
    hT.isOneEfficient_iff.1 h (hasObstruction_of_relabel h')

end TuraevViro.GluedTetrahedra

end
