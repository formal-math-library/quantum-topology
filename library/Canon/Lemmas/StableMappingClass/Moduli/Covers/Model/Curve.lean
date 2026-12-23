/-
The model stable curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Euler

/-!
# The model curve `D(w)`

For small parameters the glued surface, with the nodes that are not smoothed and the moved marks,
is a stable curve of the same genus: twice the genus less two plus the special points is, on every
component, the same sum over the components of `C` that it swallows.

## Main definitions

* `CoverDiscs.poleSet`: the poles of the cover by the model.
* `CoverDiscs.node`, `CoverDiscs.curve`: the nodes and the model stable curve.

## Main results

* `CoverDiscs.Normalises.mdifferentiableAt_coverFun`, `CoverDiscs.Normalises.order_pole_coverFun`.
* `CoverDiscs.Normalises.genus_curve`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Holomorphy descends along a local biholomorphism. -/
theorem mdifferentiableAt_of_comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : X → Y} {h : Y → ℂ} {x : X}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x)
    (hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ φ) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h (φ x) := by
  have hinv : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hc := MDifferentiableAt.comp (g := h ∘ φ) (f := hφ.localInverse) (φ x)
    (by rw [hinv]; exact hh) (hφ.localInverse_contMDiffAt.mdifferentiableAt (by simp))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hφ.localInverse_eventuallyEq_right] with y hy
  exact (congrArg h hy).symm

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- The poles and the discs, as indices. -/
abbrev Index (F : CoverDiscs C) (P : Finset C.carrier) : Type :=
  P ⊕ Cut F.crit C.nodes ⊕ Fin n

/-- The weight `-2` of a pole, `1` of a disc. -/
def weight (F : CoverDiscs C) (P : Finset C.carrier) : F.Index P → ℤ :=
  Sum.elim (fun _ => -2) fun _ => 1

variable {F : CoverDiscs C} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

/-- The poles lie in the core. -/
theorem Normalises.mem_core (hF : F.Normalises f P r) {p : C.carrier} (hp : p ∈ P) :
    p ∈ F.core := by
  by_contra h
  obtain ⟨s, z, hz, he⟩ := mem_iUnion.1 (not_not.1 h)
  exact hF.pole_notMem p hp (.inl s) ⟨z, closedBall_subset_closedBall one_le_two hz, he⟩

/-- The centres of cut discs are not in the core. -/
theorem center_notMem_core (s : Cut F.crit C.nodes) : F.center (.inl s) ∉ F.core := fun h => by
  have h0 := (F.symm_mem_core_iff (s := .inl s) (z := 0) (by simp)).1 h rfl
  simp at h0
  linarith

variable (F) (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)

open scoped Classical in
/-- The kept nodes, listed. -/
def keptEquiv : Fin (Fintype.card (F.keptNode w)) ≃ F.keptNode w :=
  (Fintype.equivFin _).symm

open scoped Classical in
/-- The nodes of the model curve. -/
def node (l : Fin (Fintype.card (F.keptNode w))) : F.Carrier w hw × F.Carrier w hw :=
  (F.specialPoint w hw (.inr ((F.keptEquiv w l).1, false)),
    F.specialPoint w hw (.inr ((F.keptEquiv w l).1, true)))

open scoped Classical in
/-- The branches of the model curve are distinguished points. -/
theorem branch_eq (p : Fin (Fintype.card (F.keptNode w)) × Bool) :
    (if p.2 then (F.node w hw p.1).2 else (F.node w hw p.1).1) =
      F.specialPoint w hw (.inr ((F.keptEquiv w p.1).1, p.2)) := by
  obtain ⟨l, _ | _⟩ := p <;> rfl

variable {F w}

/-- The marks are centred in discs of their own. -/
theorem markPoint_injective : Injective (F.markPoint w hw) := fun i j h => by
  have h' := congrArg Subtype.val ((F.model w hw).inl_injective h)
  exact Sum.inr_injective (F.eq_of_symm_eq ((Param.norm_mark_lt hw i).le.trans (by norm_num))
    ((Param.norm_mark_lt hw j).le.trans (by norm_num)) h').1

variable (hF : F.Normalises f P r)

open scoped Classical in
/-- The poles of the cover by the model. -/
def poleSet : Finset (F.Carrier w hw) :=
  P.attach.image fun p : P => F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩

/-- A point of the core is a pole exactly when it is one of `f`. -/
theorem ofCore_mem_poleSet {x : F.core} :
    F.ofCore w hw x ∈ poleSet hw hF ↔ (x : C.carrier) ∈ P := by
  simp only [poleSet, Finset.mem_image, Finset.mem_attach, true_and]
  refine ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  rw [← (F.model w hw).inl_injective hp]
  exact p.2

/-- A model function is holomorphic on its room. -/
theorem differentiableAt_pieceFun {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceRoom w p) :
    DifferentiableAt ℂ (F.pieceFun f r w p) u := by
  rcases p with j | ⟨k, b⟩
  · unfold pieceFun
    fun_prop
  · unfold pieceFun
    rcases hu with ht | ⟨hu, -⟩
    · simp only [ht, zero_div]
      fun_prop
    · have h : DifferentiableAt ℂ (fun v : ℂ => (w.2.1 k).2 / v) u :=
        (differentiableAt_const _).div differentiableAt_id hu
      fun_prop

/-- The function of the model is holomorphic off its poles. -/
theorem Normalises.mdifferentiableAt_coverFun (x : F.Carrier w hw) (hx : x ∉ poleSet hw hF) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.coverFun f r w hw) x := by
  let _ := F.riemannSurface_carrier w hw
  obtain ⟨hl, hr⟩ := F.isLocalDiffeomorph_ofCore_ofPiece w hw
  rcases (F.model w hw).surjective_proj x with ⟨a | y, rfl⟩
  · change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) _ (F.ofCore w hw a)
    have ha : (a : C.carrier) ∉ P := fun h => hx ((ofCore_mem_poleSet hw hF).2 h)
    exact mdifferentiableAt_of_comp (hl a) ((hF.mdifferentiableAt _ ha).comp a
      ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp)))
  · change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) _ (F.ofPiece w hw y)
    obtain ⟨p, hp⟩ := mem_iUnion.1 y.2
    have hdp : DifferentiableAt ℂ (F.piecesFun f r w) y := by
      have : DifferentiableAt ℂ (fun v => F.pieceFun f r w p (v - F.shift p)) (y : ℂ) :=
        (differentiableAt_pieceFun hp.1).comp (y : ℂ) (differentiableAt_id.sub_const _)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_pieceDom w p).preimage
        (by fun_prop : Continuous fun v : ℂ => v - F.shift p)).mem_nhds hp] with v hv
      exact piecesFun_eq hw hv
    have he : F.coverFun f r w hw ∘ F.ofPiece w hw = F.piecesFun f r w ∘ Subtype.val :=
      funext fun v => coverFun_ofPiece hF hw v
    exact mdifferentiableAt_of_comp (hr y) (he.symm ▸
      (mdifferentiableAt_iff_differentiableAt.2 hdp).comp y
        ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp)))

/-- The poles of the cover by the model are simple. -/
theorem Normalises.order_pole_coverFun (x : F.Carrier w hw) (hx : x ∈ poleSet hw hF) :
    let _ := F.riemannSurface_carrier w hw
    RiemannSurface.order (F.coverFun f r w hw) x = ((-1 : ℤ) : WithTop ℤ) := by
  let _ := F.riemannSurface_carrier w hw
  simp only [poleSet, Finset.mem_image, Finset.mem_attach, true_and] at hx
  obtain ⟨p, rfl⟩ := hx
  intro _
  rw [← order_comp_isLocalDiffeomorphAt ((F.isLocalDiffeomorph_ofCore_ofPiece w hw).1 _)]
  exact (order_comp_isLocalDiffeomorphAt
    (Manifold.isLocalDiffeomorph_subtype_val F.core ⟨p.1, hF.mem_core p.2⟩) f).trans
      (hF.order_pole p.1 p.2)

open scoped Classical in
include hF in
/-- On each component of `C`, twice the genus less two plus the special points is the weight of
the poles and discs in it. -/
theorem Normalises.total_eq (x : C.carrier) :
    2 * (Surface.genus (connectedComponent x) : ℤ) - 2 +
        Nat.card {i // ConnectedComponents.mk (C.mark i) = ConnectedComponents.mk x} +
        Nat.card {p : Fin C.nodes × Bool // ConnectedComponents.mk
          (if p.2 then (C.node p.1).2 else (C.node p.1).1) = ConnectedComponents.mk x} =
      ∑ i with ConnectedComponents.mk
          (Sum.elim (fun p : P => p.1) (Sum.elim (fun s => F.center (.inl s)) C.mark) i) =
        ConnectedComponents.mk x, F.weight P i := by
  have := C.compactSpace
  set pt : P ⊕ Fin F.crit → C.carrier :=
    Sum.elim (fun p : P => p.1) (fun j => F.center (.inl (.inl j)))
  set v : P ⊕ Fin F.crit → ℤ := Sum.elim (fun _ => -2) (fun _ => 1)
  have hram : ∀ y, ramification f y = ∑ i with pt i = y, v i ∧
      RiemannSurface.order (fun z => f z - f y) y ≠ ⊤ := by
    intro y
    by_cases hy : y ∈ P
    · have hc := hF.ramification_core (hF.mem_core hy)
      refine ⟨?_, hc.1⟩
      rw [hc.2.2 hy, Finset.sum_eq_single (.inl ⟨y, hy⟩)]
      · rfl
      · rintro (q | j) hq hne <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        · exact absurd (congrArg Sum.inl (Subtype.ext hq)) hne
        · replace hq : F.center (.inl (.inl j)) = y := hq
          exact absurd (hq ▸ hF.mem_core hy) (center_notMem_core _)
      · intro h
        exact absurd (by simp [pt]) h
    · by_cases hc : ∃ j, y = F.center (.inl (.inl j))
      · obtain ⟨j, rfl⟩ := hc
        refine ⟨?_, by rw [(hF.ramification_center j).1]; exact WithTop.coe_ne_top⟩
        rw [(hF.ramification_center j).2, Finset.sum_eq_single (.inr j)]
        · rfl
        · rintro (q | j') hq hne <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          · exact absurd (show (q : C.carrier) = F.center (.inl (.inl j)) from hq)
              fun h => hy (h ▸ q.2)
          · exact absurd (congrArg Sum.inr
              (Sum.inl_injective (Sum.inl_injective (F.center_injective hq)))) hne
        · intro h
          exact absurd (by simp [pt]) h
      · have ho := hF.regular y hy fun j h => hc ⟨j, h⟩
        refine ⟨?_, by rw [ho]; exact WithTop.coe_ne_top⟩
        rw [ramification, ho, Finset.sum_eq_zero]
        · simp
        · rintro (q | j) hq <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          · exact absurd (hq ▸ q.2) hy
          · exact absurd ⟨j, hq.symm⟩ hc
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hF.order_pole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  rw [← finsum_mem_ramification hF.mdifferentiableAt hneg (fun y => (hram y).2) x,
    finsum_mem_component_eq_sum pt v _ (fun y => (hram y).1) x]
  have hbr : ∀ p : Fin C.nodes × Bool,
      F.center (.inl (.inr p)) = if p.2 then (C.node p.1).2 else (C.node p.1).1 :=
    fun p => F.coord_branch p.1 p.2
  simp only [natCard_eq_sum_ite, Finset.sum_filter, Fintype.sum_sum_type, pt, v, weight,
    Sum.elim_inl, Sum.elim_inr, hbr]
  exact (by intros; ring : ∀ p c m b : ℤ, p + c + m + b = p + (c + b + m)) _ _ _ _

open scoped Classical in
include hF in
/-- On each component of the model, twice the genus less two plus the special points is the
weight of the poles and discs in it. -/
theorem Normalises.total_model_eq (x : F.Carrier w hw) :
    let _ := F.riemannSurface_carrier w hw
    2 * (Surface.genus (connectedComponent x) : ℤ) - 2 +
        Nat.card {i // ConnectedComponents.mk (F.markPoint w hw i) = ConnectedComponents.mk x} +
        Nat.card {p : Fin (Fintype.card (F.keptNode w)) × Bool // ConnectedComponents.mk
          (if p.2 then (F.node w hw p.1).2 else (F.node w hw p.1).1) = ConnectedComponents.mk x} =
      ∑ i with ConnectedComponents.mk (Sum.elim
            (fun p : P => F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩)
            (Sum.elim (F.specialPoint w hw) (F.markPoint w hw)) i) = ConnectedComponents.mk x,
        F.weight P i := by
  let _ := F.riemannSurface_carrier w hw
  have := F.compactSpace_carrier w hw
  set moving : Cut F.crit C.nodes → Prop :=
    fun s => ∀ k b, s = .inr (k, b) → (w.2.1 k).2 ≠ 0
  set pt : P ⊕ Cut F.crit C.nodes → F.Carrier w hw :=
    Sum.elim (fun p : P => F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩) (F.specialPoint w hw)
  set v : P ⊕ Cut F.crit C.nodes → ℤ :=
    Sum.elim (fun _ => -2) (fun s => if moving s then 1 else 0)
  have hcore : ∀ a : F.core, ramification (F.coverFun f r w hw) (F.ofCore w hw a) =
      ∑ i with pt i = F.ofCore w hw a, v i := by
    intro a
    rw [(hF.ramification_ofCore hw a).2]
    by_cases ha : (a : C.carrier) ∈ P
    · rw [(hF.ramification_core a.2).2.2 ha, Finset.sum_eq_single (.inl ⟨a, ha⟩)]
      · rfl
      · rintro (q | s) hq hne <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        · exact absurd (congrArg Sum.inl (show q = ⟨(a : C.carrier), ha⟩ from
            Subtype.ext (congrArg (fun b : F.core => (b : C.carrier))
              ((F.model w hw).inl_injective hq)))) hne
        · exact absurd hq.symm (F.specialPoint_ne_ofCore w hw s a)
      · intro h
        exact absurd (by simp [pt]) h
    · rw [(hF.ramification_core a.2).2.1 ha, Finset.sum_eq_zero]
      rintro (q | s) hq <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      · exact absurd q.2 fun h => ha ((congrArg Subtype.val ((F.model w hw).inl_injective hq)) ▸ h)
      · exact absurd hq.symm (F.specialPoint_ne_ofCore w hw s a)
  have hram : ∀ z, ramification (F.coverFun f r w hw) z = ∑ i with pt i = z, v i := by
    intro z
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj z
    · exact hcore a
    by_cases ha : ∃ a, F.ofCore w hw a = F.ofPiece w hw y
    · obtain ⟨a, ha⟩ := ha
      have := hcore a
      rwa [ha] at this
    change ramification (F.coverFun f r w hw) (F.ofPiece w hw y) =
      ∑ i with pt i = F.ofPiece w hw y, v i
    rw [(hF.ramification_ofPiece hw y).2]
    by_cases hs : ∃ s, y = F.specialPiece w hw s
    · obtain ⟨s, rfl⟩ := hs
      rw [Finset.sum_eq_single (.inr s)]
      · change _ = if moving s then (1 : ℤ) else 0
        refine if_congr ⟨fun ⟨s', h', he⟩ => ?_, fun h => ⟨s, h, rfl⟩⟩ rfl rfl
        rwa [F.specialPoint_injective w hw (congrArg (F.ofPiece w hw) he)]
      · rintro (q | s') hq hne <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        · exact absurd ⟨_, hq⟩ ha
        · exact absurd (congrArg Sum.inr (F.specialPoint_injective w hw hq)) hne
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (Sum.inr s),
          (show pt (.inr s) = F.ofPiece w hw (F.specialPiece w hw s) from rfl)⟩) h
    · rw [if_neg fun ⟨s, _, he⟩ => hs ⟨s, he⟩, Finset.sum_eq_zero]
      rintro (q | s') hq <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      · exact absurd ⟨_, hq⟩ ha
      · exact absurd ⟨s', ((F.model w hw).inr_injective hq).symm⟩ hs
  have hne : ∀ z, RiemannSurface.order
      (fun y => F.coverFun f r w hw y - F.coverFun f r w hw z) z ≠ ⊤ := by
    intro z
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj z
    exacts [(hF.ramification_ofCore hw a).1, (hF.ramification_ofPiece hw y).1]
  have hneg : ∀ p ∈ poleSet hw hF, RiemannSurface.order (F.coverFun f r w hw) p < 0 :=
    fun p hp => by
      rw [hF.order_pole_coverFun hw p hp]
      exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  rw [← finsum_mem_ramification (hF.mdifferentiableAt_coverFun hw) hneg hne x,
    finsum_mem_component_eq_sum pt v _ hram x]
  have hkept : (Nat.card {p : Fin (Fintype.card (F.keptNode w)) × Bool // ConnectedComponents.mk
        (if p.2 then (F.node w hw p.1).2 else (F.node w hw p.1).1) =
          ConnectedComponents.mk x} : ℤ) =
      ∑ s : Cut F.crit C.nodes, if ¬moving s ∧
        ConnectedComponents.mk (F.specialPoint w hw s) = ConnectedComponents.mk x
          then 1 else 0 := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    refine congrArg Nat.cast (Fintype.card_congr (Equiv.ofBijective
      (fun p => ⟨.inr ((F.keptEquiv w p.1.1).1, p.1.2),
        fun h => h _ _ rfl (F.keptEquiv w p.1.1).2, by
          have := p.2
          rwa [F.branch_eq] at this⟩) ⟨fun p q h => ?_, ?_⟩))
    · simp only [Subtype.mk.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext ((F.keptEquiv w).injective (Subtype.ext h.1)) h.2)
    · rintro ⟨s, hs, hx⟩
      obtain ⟨k, b, rfl, hk⟩ : ∃ k b, s = .inr (k, b) ∧ (w.2.1 k).2 = 0 := by
        by_contra hno
        exact hs fun k b hkb h0 => hno ⟨k, b, hkb, h0⟩
      obtain ⟨l, hl⟩ := (F.keptEquiv w).surjective ⟨k, hk⟩
      have hl' : (F.keptEquiv w l).1 = k := congrArg Subtype.val hl
      refine ⟨⟨(l, b), ?_⟩, Subtype.ext ?_⟩
      · rwa [F.branch_eq, hl']
      · change (Sum.inr ((F.keptEquiv w l).1, b) : Cut F.crit C.nodes) = _
        rw [hl']
  have hsplit : ∀ s : Cut F.crit C.nodes,
      (if ConnectedComponents.mk (F.specialPoint w hw s) = ConnectedComponents.mk x then (1 : ℤ)
        else 0) =
      (if ConnectedComponents.mk (F.specialPoint w hw s) = ConnectedComponents.mk x then
        (if moving s then (1 : ℤ) else 0) else 0) +
      if ¬moving s ∧
        ConnectedComponents.mk (F.specialPoint w hw s) = ConnectedComponents.mk x then 1 else 0 :=
    fun s => by
      by_cases h : moving s <;>
        by_cases h' : ConnectedComponents.mk (F.specialPoint w hw s) = ConnectedComponents.mk x <;>
          simp [h, h']
  rw [hkept]
  simp only [natCard_eq_sum_ite, Finset.sum_filter, Fintype.sum_sum_type (α₁ := P), pt, v,
    weight, Sum.elim_inl, Sum.elim_inr]
  refine Eq.trans ?_ (congrArg (_ + ·) (Fintype.sum_sum_type _).symm)
  refine Eq.trans ?_ (congrArg (fun S => _ + (S + _))
    ((Finset.sum_congr rfl fun s _ => hsplit s).trans Finset.sum_add_distrib).symm)
  exact (by intros; ring : ∀ p a m b : ℤ, p + a + m + b = p + (a + b + m)) _ _ _ _

open scoped Classical in
include hF in
/-- Genus and stability of the model curve. -/
theorem Normalises.genus_curve :
    ((∑ᶠ K : ConnectedComponents (F.Carrier w hw),
        Surface.genus {x // ConnectedComponents.mk x = K}) +
        Fintype.card (F.keptNode w) + 1 =
      g + Nat.card (ConnectedComponents (F.Carrier w hw))) ∧
    ∀ x : F.Carrier w hw, Surface.genus (connectedComponent x) ≤ 1 →
      3 - 2 * Surface.genus (connectedComponent x) ≤
        Nat.card {i // F.markPoint w hw i ∈ connectedComponent x} +
        Nat.card {p : Fin (Fintype.card (F.keptNode w)) × Bool //
          (if p.2 then (F.node w hw p.1).2 else (F.node w hw p.1).1) ∈ connectedComponent x} := by
  let _ := F.riemannSurface_carrier w hw
  have := F.compactSpace_carrier w hw
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ (F.Carrier w hw)
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hfinY : Finite (ConnectedComponents (F.Carrier w hw)) := finite_of_compact_of_discrete
  have hfinX : Finite (ConnectedComponents C.carrier) := finite_of_compact_of_discrete
  let _ := Fintype.ofFinite (ConnectedComponents (F.Carrier w hw))
  let _ := Fintype.ofFinite (ConnectedComponents C.carrier)
  obtain ⟨Φ, hsurj, hΦ, hΦs⟩ := F.exists_componentMap w hw
  set mX : Fin n → ConnectedComponents C.carrier := fun i => ConnectedComponents.mk (C.mark i)
  set bX : Fin C.nodes × Bool → ConnectedComponents C.carrier :=
    fun p => ConnectedComponents.mk (if p.2 then (C.node p.1).2 else (C.node p.1).1)
  set mY : Fin n → ConnectedComponents (F.Carrier w hw) :=
    fun i => ConnectedComponents.mk (F.markPoint w hw i)
  set bY : Fin (Fintype.card (F.keptNode w)) × Bool → ConnectedComponents (F.Carrier w hw) :=
    fun p => ConnectedComponents.mk (if p.2 then (F.node w hw p.1).2 else (F.node w hw p.1).1)
  set cX : F.Index P → ConnectedComponents C.carrier := fun i => ConnectedComponents.mk
    (Sum.elim (fun p : P => p.1) (Sum.elim (fun s => F.center (.inl s)) C.mark) i) with hcX
  set gX := fun v : ConnectedComponents C.carrier =>
    Surface.genus {x // ConnectedComponents.mk x = v}
  set gY := fun K : ConnectedComponents (F.Carrier w hw) =>
    Surface.genus {x // ConnectedComponents.mk x = K}
  set TX := fun v => ∑ i with cX i = v, F.weight P i
  set TY := fun K => ∑ i with Φ (cX i) = K, F.weight P i
  have hX : ∀ v, 2 * (gX v : ℤ) - 2 + Nat.card {i // mX i = v} + Nat.card {p // bX p = v} =
      TX v := by
    intro v
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    simp only [gX, genus_component]
    exact hF.total_eq x
  have hY : ∀ K, 2 * (gY K : ℤ) - 2 + Nat.card {i // mY i = K} + Nat.card {p // bY p = K} =
      TY K := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    simp only [gY, genus_component]
    refine (hF.total_model_eq hw x).trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcX]
    rcases i with p | s | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [hΦ]
    · rw [hΦs]
    · rw [markPoint, hΦ]
      refine Eq.to_iff (congrArg (fun a => Φ a = _) (ConnectedComponents.coe_eq_coe'.2 ?_))
      rw [← F.coord_mark i]
      exact ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
        ((F.coord (.inr i)).continuousOn_symm.mono
          (F.closedBall_subset _))).subset_connectedComponent
        ⟨0, mem_closedBall_self (by norm_num), rfl⟩
        ⟨w.2.2 i, mem_closedBall_zero_iff.2
          ((Param.norm_mark_lt hw i).le.trans (by norm_num)), rfl⟩
  have hposX : ∀ v, 1 ≤ TX v := by
    intro v
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    have hs := C.stable x
    have h := hX (x : ConnectedComponents C.carrier)
    simp only [gX, genus_component, mX, bX, ConnectedComponents.coe_eq_coe'] at h
    omega
  have hfib : ∀ K, TY K = ∑ v with Φ v = K, TX v := by
    intro K
    refine (Finset.sum_fiberwise_of_maps_to (g := cX) (t := ({v | Φ v = K} : Finset _))
      (fun i hi => ?_) _).symm.trans (Finset.sum_congr rfl fun v hv => Finset.sum_congr ?_
        fun _ _ => rfl)
    · simpa using hi
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      simpa using hv
  have hposY : ∀ K, 1 ≤ TY K := by
    intro K
    obtain ⟨v, rfl⟩ := hsurj K
    rw [hfib]
    exact (hposX v).trans (Finset.single_le_sum
      (fun u _ => zero_le_one.trans (hposX u)) (by simp))
  refine ⟨?_, fun x hg => ?_⟩
  · have hsum : ∑ K, TY K = ∑ v, TX v := by
      simp only [hfib]
      exact Finset.sum_fiberwise _ Φ TX
    have hsY : (∑ K, TY K) = 2 * ((∑ K, gY K : ℕ) : ℤ) -
        2 * Fintype.card (ConnectedComponents (F.Carrier w hw)) + n +
          2 * Fintype.card (F.keptNode w) := by
      simp only [← hY, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_sum, sum_card_fiber, ← Finset.mul_sum]
      simp [Nat.card_eq_fintype_card]
      ring
    have hsX : (∑ v, TX v) = 2 * ((∑ v, gX v : ℕ) : ℤ) -
        2 * Fintype.card (ConnectedComponents C.carrier) + n + 2 * C.nodes := by
      simp only [← hX, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_sum, sum_card_fiber, ← Finset.mul_sum]
      simp [Nat.card_eq_fintype_card]
      ring
    have hC := C.genus_eq
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hC
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    change (∑ K, gY K) + _ + 1 = _
    change (∑ v, gX v) + _ + 1 = _ at hC
    omega
  · have h := hposY (ConnectedComponents.mk x)
    rw [← hY] at h
    simp only [gY, genus_component, mY, bY, ConnectedComponents.coe_eq_coe'] at h
    omega

variable (F) (w)

open scoped Classical in
/-- **The model curve** `D(w)`. -/
def curve (hF : ∃ f P r, F.Normalises f P r) (hw : ‖w‖ < 1 / 8) :
    StableNodalCurve g n :=
  haveI := F.riemannSurface_carrier w hw
  haveI := F.compactSpace_carrier w hw
  { carrier := F.Carrier w hw
    nodes := Fintype.card (F.keptNode w)
    node := F.node w hw
    mark := F.markPoint w hw
    injective_branch := fun p q h => by
      simp only [F.branch_eq] at h
      have h' := F.specialPoint_injective w hw h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      exact Prod.ext ((F.keptEquiv w).injective (Subtype.ext h'.1)) h'.2
    injective_mark := markPoint_injective hw
    mark_ne_branch := fun i p h => by
      rw [F.branch_eq] at h
      exact F.specialPoint_ne_ofCore w hw _ _ h
    connected := F.connectedSpace_glued w hw (F.node w hw) fun k =>
      ⟨(F.keptEquiv w).symm k, by simp [node]⟩
    genus_eq := by
      obtain ⟨f, P, r, hf⟩ := hF
      exact (hf.genus_curve hw).1
    stable := by
      obtain ⟨f, P, r, hf⟩ := hF
      exact (hf.genus_curve hw).2 }

end CoverDiscs

end StableMappingClass.Moduli
