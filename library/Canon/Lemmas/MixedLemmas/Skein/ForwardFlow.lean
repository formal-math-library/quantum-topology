/-
Flows that move the marked points of a surface forward along the boundary.
-/
import Canon.Lemmas.Manifold.HalfPlaneCollar
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Forward flows

The maps of a flow are diffeomorphisms, so they keep the boundary of the surface.  On the
half-plane a flow that moves the marked points forward along the boundary moves them down the
boundary line, the further the longer it runs, and never past another marked point.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.diffeomorph`: the maps of the flow as diffeomorphisms.
* `MixedLemmas.Skein.IsForwardFlow.forward`: the marked points move forward.
* `MixedLemmas.Skein.IsForwardFlow.strictAnti`: on the half-plane a marked point moves down.
* `MixedLemmas.Skein.IsForwardFlow.lt_val_one`: it never comes to the next marked point.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ : ℝ → F → F}

/-- The map of the flow at the time `t` is undone by the one at the time `-t`. -/
theorem IsForwardFlow.apply_neg_apply (h : IsForwardFlow o B φ) (t : ℝ) (x : F) :
    φ (-t) (φ t x) = x := by
  rw [← h.2.2.1, neg_add_cancel, h.2.1]

/-- Each map of a forward flow is a diffeomorphism. -/
def IsForwardFlow.diffeomorph (h : IsForwardFlow o B φ) (t : ℝ) : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F where
  toFun := φ t
  invFun := φ (-t)
  left_inv := h.apply_neg_apply t
  right_inv x := by simpa using h.apply_neg_apply (-t) x
  contMDiff_toFun := h.1.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := h.1.comp (contMDiff_const.prodMk contMDiff_id)

/-- A forward flow keeps the boundary of the surface. -/
theorem IsForwardFlow.mem_boundary_iff (h : IsForwardFlow o B φ) (t : ℝ) {x : F} :
    φ t x ∈ (𝓡∂ 2).boundary F ↔ x ∈ (𝓡∂ 2).boundary F :=
  Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp)
    (h.diffeomorph t).isLocalDiffeomorph) x

/-- A forward flow never moves a marked point to a marked point, and it moves it forward. -/
theorem IsForwardFlow.forward (h : IsForwardFlow o B φ) {b : F} (hb : b ∈ B) :
    (∀ t > 0, φ t b ∉ B) ∧ ∃ ψ : EuclideanHalfSpace 2 → F, IsOrientedHalfDisc o ψ ∧ ψ 0 = b ∧
      ∀ t > 0, ∃ y ∈ standardHalfDisc, y.1 0 = 0 ∧ y.1 1 < 0 ∧ ψ y = φ t b := by
  obtain ⟨ψ, hψ, hd, -, hf⟩ := h.2.2.2
  refine ⟨fun t ht hm => ?_, ψ ⟨b, hb⟩, (hψ _).1, (hψ _).2, fun t ht => ?_⟩
  · obtain ⟨y, hy, -, hy1, e⟩ := hf ⟨b, hb⟩ t ht
    have h0 : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := fun k => by
      show |(0 : ℝ)| ≤ 3
      simp
    by_cases hbt : (⟨b, hb⟩ : B) = ⟨φ t b, hm⟩
    · have h1 : y = 0 := (hψ ⟨b, hb⟩).1.2.2.1 hy h0 (by
        rw [(hψ ⟨b, hb⟩).2, ← e]
        exact (congrArg Subtype.val hbt).symm)
      exact hy1.ne (by rw [h1]; rfl)
    · exact disjoint_left.1 (hd hbt) (mem_image_of_mem _ hy)
        ⟨0, h0, (hψ ⟨_, hm⟩).2.trans e⟩
  · obtain ⟨y, hy, hy0, hy1, e⟩ := hf ⟨b, hb⟩ t ht
    exact ⟨y, hy, hy0, hy1, e.symm⟩

/-- The marked points of a surface with a forward flow lie on its boundary. -/
theorem IsForwardFlow.subset_boundary (h : IsForwardFlow o B φ) : B ⊆ (𝓡∂ 2).boundary F := by
  intro b hb
  obtain ⟨-, ψ, hψ, rfl, -⟩ := h.forward hb
  exact (hψ.2.2.2 0).2 rfl

/-- A marked point is never twice at the same place. -/
theorem IsForwardFlow.injective (h : IsForwardFlow o B φ) {b : F} (hb : b ∈ B) :
    Function.Injective fun t => φ t b := by
  have key : ∀ s t, s < t → φ s b ≠ φ t b := by
    intro s t hst he
    refine (h.forward hb).1 (t - s) (sub_pos.2 hst) ?_
    have e : φ (t - s) b = b := by
      rw [sub_eq_neg_add, h.2.2.1, ← he, h.apply_neg_apply]
    rwa [e]
  intro s t he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hst
  · exact key s t hst he
  · exact key t s hst he.symm

section HalfPlane

variable {B : Set (EuclideanHalfSpace 2)} {φ : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
  {b : EuclideanHalfSpace 2}

/-- On the half-plane a marked point stays on the boundary line. -/
theorem IsForwardFlow.val_zero (h : IsForwardFlow halfPlaneOrientation B φ) (hb : b ∈ B) (t : ℝ) :
    (φ t b).1 0 = 0 :=
  (Manifold.HalfPlaneCollar.mem_boundary_iff _).1 ((h.mem_boundary_iff t).2 (h.subset_boundary hb))

/-- On the half-plane a marked point moves continuously along the boundary line. -/
theorem IsForwardFlow.continuous_val_one (h : IsForwardFlow halfPlaneOrientation B φ) :
    Continuous fun t => (φ t b).1 1 := by
  have h1 : Continuous fun t => φ t b :=
    h.1.continuous.comp (continuous_id.prodMk continuous_const)
  exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp h1)

/-- On the half-plane a forward flow moves each marked point down the boundary line. -/
theorem IsForwardFlow.strictAnti (h : IsForwardFlow halfPlaneOrientation B φ) (hb : b ∈ B) :
    StrictAnti fun t => (φ t b).1 1 := by
  have hi : Function.Injective fun t => (φ t b).1 1 := by
    intro s t he
    refine h.injective hb ?_
    show φ s b = φ t b
    rw [eq_bpt (h.val_zero hb s), eq_bpt (h.val_zero hb t)]
    exact congrArg bpt he
  refine (h.continuous_val_one.strictMono_of_inj hi).resolve_left fun hm => ?_
  obtain ⟨-, ψ, hψ, h0, hev⟩ := h.forward hb
  obtain ⟨y, -, hy0, hy1, hyt⟩ := hev 1 one_pos
  have h1 : (φ 0 b).1 1 < (φ 1 b).1 1 := hm one_pos
  rw [h.2.1, ← hyt, ← h0] at h1
  exact lt_asymm h1 (snd_lt_snd_of_isOrientedHalfDisc hψ rfl hy0 hy1)

/-- On the half-plane a marked point never comes to the next marked point below it. -/
theorem IsForwardFlow.lt_val_one (h : IsForwardFlow halfPlaneOrientation B φ) (hb : b ∈ B)
    {b' : EuclideanHalfSpace 2} (hb' : b' ∈ B) (hlt : b'.1 1 < b.1 1) (t : ℝ) :
    b'.1 1 < (φ t b).1 1 := by
  by_contra! hle
  have h0 : (φ 0 b).1 1 = b.1 1 := by rw [h.2.1]
  have ht : 0 < t := (h.strictAnti hb).lt_iff_gt.1 (hle.trans_lt (h0 ▸ hlt))
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht.le h.continuous_val_one.continuousOn
    ⟨hle, h0 ▸ hlt.le⟩
  have e' : (φ s b).1 1 = b'.1 1 := e
  have hs0 : 0 < s := hs.1.lt_of_ne fun hs0 => by
    rw [← hs0, h0] at e'
    exact hlt.ne' e'
  refine (h.forward hb).1 s hs0 ?_
  have e2 : φ s b = b' := by
    have h1 := h.val_zero hb' 0
    rw [h.2.1] at h1
    rw [eq_bpt (h.val_zero hb s), eq_bpt h1, e']
  rwa [e2]

end HalfPlane

end MixedLemmas.Skein
