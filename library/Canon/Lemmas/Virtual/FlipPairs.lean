/-
Turning some components of a thickened surface upside down.
-/
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Turning components of a thickened surface upside down

An orientation-preserving diffeomorphism of thickened surfaces exchanges the two boundary surfaces
of some components and keeps them on the others.  It is thus the turn of a clopen part of the
surface, which reverses the interval and the orientation of that part, followed by an isomorphism
which keeps the lower boundary surface below.  Turns pass along isomorphisms and along
destabilisations.

## Main results

* `Virtual.SurfaceLink.exists_flipOn_isIsomorphic`: the factorisation.
* `Virtual.SurfaceLink.IsIsomorphic.exists_flipOn`: turns pass along isomorphisms.
* `Virtual.SurfaceLink.IsDestabilisation.exists_flipOn`: turns pass along destabilisations.
* `Virtual.SurfaceLink.IsIrreducible.flipOn`: a turned irreducible pair is irreducible.
-/

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

open Classical in
/-- The orientation which is reversed on a clopen set and kept outside it. -/
def Orientation.negOn (o : Orientation I M) {U : Set M} (hU : IsClopen U) : Orientation I M where
  toFun x := if x ∈ U then -o.toFun x else o.toFun x
  locally_const x₀ := by
    by_cases hx₀ : x₀ ∈ U
    · filter_upwards [(-o).locally_const x₀, hU.2.mem_nhds hx₀] with x hx hxU
      obtain ⟨A, hA, h⟩ := hx
      refine ⟨A, hA, ?_⟩
      rw [if_pos hxU, if_pos hx₀]
      exact h
    · filter_upwards [o.locally_const x₀, hU.compl.2.mem_nhds hx₀] with x hx hxU
      obtain ⟨A, hA, h⟩ := hx
      refine ⟨A, hA, ?_⟩
      rw [if_neg hxU, if_neg hx₀]
      exact h

/-- On the clopen set the changed orientation is the reversed one. -/
theorem Orientation.negOn_of_mem (o : Orientation I M) {U : Set M} (hU : IsClopen U) {x : M}
    (hx : x ∈ U) : (o.negOn hU).toFun x = (-o).toFun x :=
  if_pos hx

/-- Outside the clopen set the changed orientation is the given one. -/
theorem Orientation.negOn_of_notMem (o : Orientation I M) {U : Set M} (hU : IsClopen U) {x : M}
    (hx : x ∉ U) : (o.negOn hU).toFun x = o.toFun x :=
  if_neg hx

/-- Reversing twice on one clopen set gives the orientation back. -/
theorem Orientation.negOn_negOn (o : Orientation I M) {U : Set M} (hU : IsClopen U) :
    (o.negOn hU).negOn hU = o := by
  refine Orientation.ext fun x => ?_
  by_cases hx : x ∈ U
  · rw [Orientation.negOn_of_mem _ hU hx, Orientation.neg_toFun, Orientation.negOn_of_mem _ hU hx,
      Orientation.neg_toFun]
    exact _root_.Orientation.neg_neg_eq _
  · rw [Orientation.negOn_of_notMem _ hU hx, Orientation.negOn_of_notMem _ hU hx]

/-- Preserving orientation at a point depends on the orientations at the point and its image
only. -/
theorem Orientation.PreservesAt.congr_toFun {o₁ o₂ : Orientation I M}
    {o₁' o₂' : Orientation I' M'} {f : M → M'} {x : M} (h : o₁.PreservesAt o₁' f x)
    (e : o₁.toFun x = o₂.toFun x) (e' : o₁'.toFun (f x) = o₂'.toFun (f x)) :
    o₂.PreservesAt o₂' f x := by
  obtain ⟨A, hA, hAo⟩ := h
  exact ⟨A, hA, (e ▸ hAo).trans e'⟩

/-- A map which preserves orientation at a point still does so after both orientations are
reversed on clopen sets which contain either both the point and its image or neither. -/
theorem Orientation.PreservesAt.negOn {o : Orientation I M} {o' : Orientation I' M'} {U : Set M}
    {U' : Set M'} (hU : IsClopen U) (hU' : IsClopen U') {f : M → M'} {x : M}
    (h : o.PreservesAt o' f x) (hx : f x ∈ U' ↔ x ∈ U) :
    (o.negOn hU).PreservesAt (o'.negOn hU') f x := by
  by_cases hxU : x ∈ U
  · exact h.neg_neg.congr_toFun (o.negOn_of_mem hU hxU).symm
      (o'.negOn_of_mem hU' (hx.2 hxU)).symm
  · exact h.congr_toFun (o.negOn_of_notMem hU hxU).symm
      (o'.negOn_of_notMem hU' (fun h' => hxU (hx.1 h'))).symm

end Manifold

namespace Virtual.SurfaceLink

variable {P Q : SurfaceLink}

open Classical in
/-- The map of a thickened surface which turns the part over `U` upside down. -/
def flipMap (P : SurfaceLink) (U : Set P.S) (p : P.S × unitInterval) : P.S × unitInterval :=
  if p.1 ∈ U then (p.1, unitInterval.symm p.2) else p

/-- Turning keeps the point of the surface. -/
theorem fst_flipMap (P : SurfaceLink) (U : Set P.S) (p : P.S × unitInterval) :
    (P.flipMap U p).1 = p.1 := by
  rw [flipMap]
  split_ifs <;> rfl

/-- Over the turned part the height is reflected. -/
theorem flipMap_of_mem (P : SurfaceLink) {U : Set P.S} {p : P.S × unitInterval} (h : p.1 ∈ U) :
    P.flipMap U p = (p.1, unitInterval.symm p.2) :=
  if_pos h

/-- Outside the turned part nothing moves. -/
theorem flipMap_of_notMem (P : SurfaceLink) {U : Set P.S} {p : P.S × unitInterval}
    (h : p.1 ∉ U) : P.flipMap U p = p :=
  if_neg h

/-- Turning twice is the identity. -/
theorem flipMap_flipMap (P : SurfaceLink) (U : Set P.S) (p : P.S × unitInterval) :
    P.flipMap U (P.flipMap U p) = p := by
  by_cases h : p.1 ∈ U
  · rw [flipMap_of_mem _ h, flipMap_of_mem _ (p := (p.1, unitInterval.symm p.2)) h,
      unitInterval.symm_symm]
  · rw [flipMap_of_notMem _ h, flipMap_of_notMem _ h]

/-- Near a point over the turned part the turn is the product with the flip of the interval. -/
theorem flipMap_eventuallyEq_of_mem (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U)
    {p : P.S × unitInterval} (h : p.1 ∈ U) :
    Prod.map id BordismB.intervalFlip =ᶠ[𝓝 p] P.flipMap U := by
  filter_upwards [(hU.2.preimage continuous_fst).mem_nhds h] with q hq
  exact (flipMap_of_mem _ hq).symm

/-- Near a point outside the turned part the turn is the identity. -/
theorem flipMap_eventuallyEq_of_notMem (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U)
    {p : P.S × unitInterval} (h : p.1 ∉ U) : id =ᶠ[𝓝 p] P.flipMap U := by
  filter_upwards [(hU.compl.2.preimage continuous_fst).mem_nhds h] with q hq
  exact (flipMap_of_notMem _ hq).symm

/-- Turning a clopen part is smooth. -/
theorem contMDiff_flipMap (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    ContMDiff (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡∂ 1)) ∞ (P.flipMap U) := fun p => by
  by_cases h : p.1 ∈ U
  · exact ((contMDiff_id.prodMap BordismB.intervalFlip.contMDiff) p).congr_of_eventuallyEq
      (P.flipMap_eventuallyEq_of_mem hU h).symm
  · exact (contMDiff_id p).congr_of_eventuallyEq (P.flipMap_eventuallyEq_of_notMem hU h).symm

/-- Turning a clopen part upside down, as a diffeomorphism. -/
def flipDiffeo (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯ (P.S × unitInterval) where
  toFun := P.flipMap U
  invFun := P.flipMap U
  left_inv := P.flipMap_flipMap U
  right_inv := P.flipMap_flipMap U
  contMDiff_toFun := P.contMDiff_flipMap hU
  contMDiff_invFun := P.contMDiff_flipMap hU

/-- The turned link still lies in the interior. -/
theorem flipMap_mem_interior (P : SurfaceLink) (U : Set P.S) {p : P.S × unitInterval}
    (h : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1) :
    0 < ((P.flipMap U p).2 : ℝ) ∧ ((P.flipMap U p).2 : ℝ) < 1 := by
  rw [flipMap]
  split_ifs
  · rw [unitInterval.coe_symm_eq]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · exact h

/-- The pair obtained by turning the part over a clopen set upside down: the orientation of that
part of the surface is reversed and so is the height of the link there. -/
def flipOn (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) : SurfaceLink :=
  { P with
    orientation := P.orientation.negOn hU
    link := P.link.mapDiffeo (P.flipDiffeo hU)
    mem_interior := fun i t => P.flipMap_mem_interior U (P.mem_interior i t)
    meets := fun x => by
      obtain ⟨i, t, hit⟩ := P.meets ((P.flipDiffeo hU).symm x)
      exact ⟨i, t, (isPreconnected_connectedComponent.image _
        (P.flipDiffeo hU).continuous.continuousOn).subset_connectedComponent
          ⟨_, mem_connectedComponent, (P.flipDiffeo hU).apply_symm_apply x⟩ ⟨_, hit, rfl⟩⟩ }

/-- The link of a turned pair is the turned link. -/
theorem carrier_flipOn (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    (P.flipOn hU).link.carrier = P.flipMap U '' P.link.carrier :=
  Knot.Link.carrier_mapDiffeo _ _

/-- Turning twice gives the pair back. -/
theorem flipOn_flipOn (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    (P.flipOn hU).flipOn (U := U) hU = P := by
  have key : ∀ (o : Manifold.Orientation P.model P.S)
      (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n) h₁ h₂,
      o = P.orientation → L = P.link →
        ({ P with orientation := o, link := L, mem_interior := h₁, meets := h₂ } : SurfaceLink)
          = P := by
    rintro o L h₁ h₂ rfl rfl
    rfl
  exact key _ _ _ _ (P.orientation.negOn_negOn hU)
    (Knot.Link.ext fun i t => P.flipMap_flipMap U _)

/-- Turning a clopen part preserves the orientation of the thickened surface. -/
theorem preserves_flipDiffeo (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    P.thickenedOrientation.Preserves (P.flipOn hU).thickenedOrientation (P.flipDiffeo hU) := by
  intro p
  change (P.orientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
    ((P.orientation.negOn hU).prod (Manifold.Orientation.icc 0 1)) (P.flipMap U) p
  by_cases h : p.1 ∈ U
  · have h1 := Manifold.Orientation.PreservesAt.prodMap (f := id) (g := BordismB.intervalFlip)
      (P.orientation.preservesAt_id p.1) (BordismB.reverses_intervalFlip p.2) mdifferentiableAt_id
      (BordismB.intervalFlip.mdifferentiable (by simp) _)
    rw [Manifold.Orientation.prod_neg, ← Manifold.Orientation.neg_prod] at h1
    refine (h1.congr_of_eventuallyEq (P.flipMap_eventuallyEq_of_mem hU h)).congr_toFun rfl ?_
    rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.prod_toFun,
      P.orientation.negOn_of_mem hU ((P.fst_flipMap U p).symm ▸ h)]
  · refine ((Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq
      (P.flipMap_eventuallyEq_of_notMem hU h)).congr_toFun rfl ?_
    change ((P.orientation.prod (Manifold.Orientation.icc 0 1)).toFun (P.flipMap U p)) = _
    rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.prod_toFun,
      P.orientation.negOn_of_notMem hU ((P.fst_flipMap U p).symm ▸ h)]

/-- The first coordinate takes the vertical segment over a point into the connected component of
that of either of its ends. -/
theorem fst_mem_connectedComponent
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (x : P.S) (s s' : unitInterval) :
    (Φ (x, s')).1 ∈ connectedComponent (Φ (x, s)).1 :=
  (isPreconnected_range (f := fun u => (Φ (x, u)).1)
    (continuous_fst.comp (Φ.continuous.comp (Continuous.prodMk_right x)))
    ).subset_connectedComponent ⟨s, rfl⟩ ⟨s', rfl⟩

/-- The set of points of the surface whose lift at a boundary height goes to the upper boundary
surface is clopen. -/
theorem isClopen_setOf_snd_eq_one
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    {s : unitInterval} (hs : s = 0 ∨ s = 1) : IsClopen {x : P.S | (Φ (x, s)).2 = 1} := by
  have hc : Continuous fun x : P.S => (Φ (x, s)).2 :=
    continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_left s))
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have : {x : P.S | (Φ (x, s)).2 = 1} = {x | (Φ (x, s)).2 = 0}ᶜ := by
    ext x
    have h01 := (snd_diffeomorph_mem_iff Φ (x, s)).2 hs
    exact ⟨fun h h' => zero_ne_one (h'.symm.trans h), fun h => h01.resolve_left h⟩
  rw [this]
  exact (isClosed_eq hc continuous_const).isOpen_compl

/-- A diffeomorphism of thickened surfaces does not send both ends of a vertical segment to one
boundary surface. -/
theorem snd_apply_zero_ne_snd_apply_one
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (x : P.S) : (Φ (x, 0)).2 ≠ (Φ (x, 1)).2 := by
  intro e
  have h0 := (snd_diffeomorph_mem_iff Φ (x, 0)).2 (Or.inl rfl)
  set y := (Φ (x, 0)).1
  let e' : unitInterval := unitInterval.symm (Φ (x, 0)).2
  have he' : e' = 0 ∨ e' = 1 := by
    rcases h0 with h | h <;> simp [e', h]
  have hne : e' ≠ (Φ (x, 0)).2 := by
    rcases h0 with h | h <;> simp [e', h]
  -- the end opposite to the image comes from an end over the same component
  set z := Φ.symm (y, e') with hz
  have hz2 : z.2 = 0 ∨ z.2 = 1 := (snd_diffeomorph_mem_iff Φ.symm (y, e')).2 he'
  have hz1 : z.1 ∈ connectedComponent x := by
    have := fst_mem_connectedComponent Φ.symm y (Φ (x, 0)).2 e'
    rwa [show (y, (Φ (x, 0)).2) = Φ (x, 0) from rfl, Φ.symm_apply_apply] at this
  have hlevel : ∀ x' ∈ connectedComponent x, (Φ (x', z.2)).2 = 1 ↔ (Φ (x, z.2)).2 = 1 := by
    intro x' hx'
    have hcl := isClopen_setOf_snd_eq_one Φ hz2
    exact ⟨fun h => hcl.connectedComponent_subset h (connectedComponent_eq hx' ▸
      mem_connectedComponent), fun h => hcl.connectedComponent_subset h hx'⟩
  have hx2 : (Φ (x, z.2)).2 = (Φ (x, 0)).2 := by
    rcases hz2 with h | h <;> rw [h]
    exact e.symm
  have hl := hlevel z.1 hz1
  rw [hx2, show (z.1, z.2) = z from rfl, hz, Φ.apply_symm_apply] at hl
  have he'' : (y, e').2 = e' := rfl
  rw [he''] at hl
  rcases h0 with h | h <;> rcases he' with h' | h' <;> simp [h, h'] at hl hne

/-- An orientation-preserving diffeomorphism which carries one link onto another is a turn of a
clopen part followed by an isomorphism keeping the lower boundary surface below. -/
theorem exists_flipOn_isIsomorphic
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (hΦ : P.thickenedOrientation.Preserves Q.thickenedOrientation Φ)
    (hlink : Φ '' P.link.carrier = Q.link.carrier) :
    ∃ (U : Set P.S) (hU : IsClopen U), (P.flipOn hU).IsIsomorphic Q := by
  have hU := isClopen_setOf_snd_eq_one Φ (Or.inl rfl)
  refine ⟨_, hU, (P.flipDiffeo hU).symm.trans Φ,
    (P.preserves_flipDiffeo hU).diffeomorph_symm.diffeomorph_trans hΦ, ?_, ?_⟩
  · intro p
    change (Φ (P.flipMap _ p)).2 = 0 ↔ p.2 = 0
    have hp := snd_diffeomorph_mem_iff Φ (P.flipMap {x | (Φ (x, 0)).2 = 1} p)
    have hbot := (snd_diffeomorph_mem_iff Φ (p.1, 0)).2 (Or.inl rfl)
    have htop := (snd_diffeomorph_mem_iff Φ (p.1, 1)).2 (Or.inr rfl)
    have hne := snd_apply_zero_ne_snd_apply_one Φ p.1
    by_cases h : p.1 ∈ {x : P.S | (Φ (x, 0)).2 = 1}
    · rw [flipMap_of_mem _ h] at hp ⊢
      have h1 : (Φ (p.1, 1)).2 = 0 := htop.resolve_right fun h' => hne (Eq.trans h h'.symm)
      constructor
      · intro h'
        rcases hp.1 (Or.inl h') with h'' | h''
        · rw [show unitInterval.symm p.2 = 0 from h''] at h'
          exact absurd (h'.symm.trans h) zero_ne_one
        · simpa using congrArg unitInterval.symm h''
      · intro h'
        rw [h', unitInterval.symm_zero]
        exact h1
    · rw [flipMap_of_notMem _ h] at hp ⊢
      have h0 : (Φ (p.1, 0)).2 = 0 := hbot.resolve_right h
      constructor
      · intro h'
        refine (hp.1 (Or.inl h')).resolve_right fun h'' => ?_
        rw [show p = (p.1, 1) from Prod.ext rfl h''] at h'
        exact hne (h0.trans h'.symm)
      · intro h'
        rwa [show p = (p.1, 0) from Prod.ext rfl h']
  · rw [carrier_flipOn, ← hlink]
    show (fun p => Φ (P.flipMap _ p)) '' (P.flipMap _ '' P.link.carrier) = _
    rw [Set.image_image]
    exact Set.image_congr fun p _ => by rw [P.flipMap_flipMap]

/-- A turn passes along an isomorphism which keeps the lower boundary surface below. -/
theorem IsIsomorphic.exists_flipOn (h : IsIsomorphic P Q) {U : Set P.S} (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'), (P.flipOn hU).IsIsomorphic (Q.flipOn hU') := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  have hmem : ∀ y (s : unitInterval), (Φ.symm (y, s)).1 ∈ U ↔ (Φ.symm (y, 0)).1 ∈ U :=
    fun y s =>
      ⟨fun h' => hU.connectedComponent_subset h' (fst_mem_connectedComponent Φ.symm y s 0),
        fun h' => hU.connectedComponent_subset h' (fst_mem_connectedComponent Φ.symm y 0 s)⟩
  have hU' : IsClopen {y : Q.S | (Φ.symm (y, 0)).1 ∈ U} :=
    hU.preimage (continuous_fst.comp (Φ.symm.continuous.comp (Continuous.prodMk_left 0)))
  have hiff : ∀ p, (Φ p).1 ∈ {y : Q.S | (Φ.symm (y, 0)).1 ∈ U} ↔ p.1 ∈ U := fun p => by
    show (Φ.symm ((Φ p).1, 0)).1 ∈ U ↔ _
    rw [← hmem _ (Φ p).2, show ((Φ p).1, (Φ p).2) = Φ p from rfl, Φ.symm_apply_apply]
  refine ⟨_, hU', ((P.flipDiffeo hU).symm.trans Φ).trans (Q.flipDiffeo hU'),
    ((P.preserves_flipDiffeo hU).diffeomorph_symm.diffeomorph_trans hΦ).diffeomorph_trans
      (Q.preserves_flipDiffeo hU'), ?_, ?_⟩
  · intro p
    change (Q.flipMap _ (Φ (P.flipMap U p))).2 = 0 ↔ p.2 = 0
    by_cases hp : p.1 ∈ U
    · have hm : (Φ (P.flipMap U p)).1 ∈ {y : Q.S | (Φ.symm (y, 0)).1 ∈ U} :=
        (hiff _).2 ((P.fst_flipMap U p).symm ▸ hp)
      rw [Q.flipMap_of_mem hm, P.flipMap_of_mem hp]
      rw [unitInterval.symm_eq_zero, (lower_iff_upper Φ).1 hbot, unitInterval.symm_eq_one]
    · have hm : (Φ p).1 ∉ {y : Q.S | (Φ.symm (y, 0)).1 ∈ U} := fun h' => hp ((hiff p).1 h')
      rw [P.flipMap_of_notMem hp, Q.flipMap_of_notMem hm]
      exact hbot p
  · rw [carrier_flipOn, carrier_flipOn, ← hlink]
    show (fun p => Q.flipMap _ (Φ (P.flipMap U p))) '' (P.flipMap U '' P.link.carrier) = _
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => by rw [P.flipMap_flipMap]

/-- A turn passes along a destabilisation. -/
theorem IsDestabilisation.exists_flipOn (h : IsDestabilisation P Q) {U : Set P.S}
    (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'), (P.flipOn hU).IsDestabilisation (Q.flipOn hU') := by
  obtain ⟨c, ψ, g, hψ, hψ0, hdisj, hcut, hlink⟩ := h
  obtain ⟨hsrc, hdiscs, hor⟩ := hcut
  have himg : ∀ V : Set P.S, IsClopen V → Disjoint V c.carrier →
      IsClopen (g '' V) := fun V hV hVc => by
    have hsub : V ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hVc
    exact ⟨(hV.1.isCompact.image_of_continuousOn (g.contMDiffOn.continuousOn.mono hsub)).isClosed,
      g.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV.2 hsub⟩
  have hconn : IsPreconnected c.carrier := by
    rw [show c.carrier = Set.range (c 0) by
      ext; simp [Knot.Link.mem_carrier]]
    exact isPreconnected_range (c.contMDiff 0).continuous
  obtain ⟨U', hU', hiff⟩ : ∃ U' : Set Q.S, IsClopen U' ∧ ∀ x ∈ g.source, g x ∈ U' ↔ x ∈ U := by
    by_cases hc : (c.carrier ∩ U).Nonempty
    · have hcU : Disjoint Uᶜ c.carrier :=
        Set.disjoint_compl_left_iff_subset.2 (hconn.subset_isClopen hU hc)
      have hsub : Uᶜ ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hcU
      refine ⟨(g '' Uᶜ)ᶜ, (himg _ hU.compl hcU).compl, fun x hx => ?_⟩
      exact ⟨fun h' => by_contra fun h'' => h' ⟨x, h'', rfl⟩,
        fun h' ⟨z, hz, hzx⟩ => hz (g.toPartialEquiv.injOn (hsub hz) hx hzx ▸ h')⟩
    · have hcU : Disjoint U c.carrier := Set.disjoint_right.2 fun x hx hxU => hc ⟨x, hx, hxU⟩
      have hsub : U ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hcU
      exact ⟨g '' U, himg _ hU hcU, fun x hx =>
        ⟨fun ⟨z, hz, hzx⟩ => g.toPartialEquiv.injOn (hsub hz) hx hzx ▸ hz,
          fun h' => ⟨x, h', rfl⟩⟩⟩
  refine ⟨U', hU', c, fun u => ((P.flipDiffeo hU).trans (ψ u)).trans (P.flipDiffeo hU), g,
    ?_, ?_, ?_, ⟨hsrc, hdiscs, fun x hx => ?_⟩, ?_⟩
  · exact (P.contMDiff_flipMap hU).comp
      (hψ.comp (contMDiff_fst.prodMk ((P.contMDiff_flipMap hU).comp contMDiff_snd)))
  · refine Diffeomorph.ext fun p => ?_
    show P.flipMap U (ψ 0 (P.flipMap U p)) = p
    rw [hψ0]
    exact P.flipMap_flipMap U p
  · rw [carrier_flipOn]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩
    have hpe : p = ψ 1 (P.flipMap U q) := by
      have h' : P.flipMap U (P.flipMap U p) =
          P.flipMap U (P.flipMap U (ψ 1 (P.flipMap U q))) := congrArg (P.flipMap U) hpq
      rwa [P.flipMap_flipMap, P.flipMap_flipMap] at h'
    exact Set.disjoint_left.1 hdisj
      ⟨_, ⟨(P.fst_flipMap U q).symm ▸ hq.1, Set.mem_univ _⟩, hpe.symm⟩ hp
  · exact (hor x hx).negOn hU hU' (hiff x hx)
  · rw [carrier_flipOn, carrier_flipOn, ← hlink]
    show (fun q : P.S × unitInterval => (g q.1, q.2)) ''
      ((fun q => P.flipMap U ((ψ 1).symm (P.flipMap U q))) '' (P.flipMap U '' P.link.carrier)) = _
    rw [Set.image_image, Set.image_image, Set.image_image, Set.image_image]
    refine Set.image_congr fun p hp => ?_
    show (fun q : P.S × unitInterval => (g q.1, q.2))
      (P.flipMap U ((ψ 1).symm (P.flipMap U (P.flipMap U p)))) = Q.flipMap U' _
    rw [P.flipMap_flipMap]
    have hq : ((ψ 1).symm p).1 ∈ g.source := by
      rw [hsrc]
      exact fun hc => Set.disjoint_left.1 hdisj
        ⟨_, ⟨hc, Set.mem_univ _⟩, (ψ 1).apply_symm_apply p⟩ hp
    by_cases hxU : ((ψ 1).symm p).1 ∈ U
    · rw [P.flipMap_of_mem hxU, Q.flipMap_of_mem ((hiff _ hq).2 hxU)]
    · rw [P.flipMap_of_notMem hxU, Q.flipMap_of_notMem (fun h' => hxU ((hiff _ hq).1 h'))]

/-- Turning keeps irreducibility. -/
theorem IsIrreducible.flipOn (h : IsIrreducible P) {U : Set P.S} (hU : IsClopen U) :
    IsIrreducible (P.flipOn hU) := by
  rintro ⟨R, hR⟩
  obtain ⟨U', hU', hR'⟩ := hR.exists_flipOn (U := U) hU
  rw [flipOn_flipOn] at hR'
  exact h ⟨_, hR'⟩

end Virtual.SurfaceLink

end
