/-
A killed curve returns to a circle of a capped surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.LetterReturn
import Canon.Lemmas.Sutured.Slides.CappingBasic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Returns of killed curves

A local cocycle of a capped surface becomes one of the surface when the passage over each circle
is given a letter of its own, remembering the value reached before it.  The circles have
potentials for it, so the sets they kill have one.  Off the circles this gives a potential in the
capped surface; along a closed curve that crosses the circles it gives an arc between two
crossings of one circle from one side, along which the potential of the disc of that side is
continued.

## Main definitions

* `Sutured.Slides.levelMove`: the shift of the letters by the values.
* `Sutured.Slides.Capping.liftPotential`, `Sutured.Slides.Capping.lift`: the cocycle upstairs.

## Main results

* `Sutured.Slides.Capping.killed_image_incl`: killed sets off the circles.
* `Sutured.Slides.Capping.exists_returnArc`: the returning arc.
-/

open Set Filter Topology Function FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- The letters remembering values of a group, moved by these values. -/
def levelMove (α G : Type*) [Group G] : G →* MulAut (FreeGroup (α × G)) where
  toFun g := FreeGroup.freeGroupCongr ((Equiv.refl α).prodCongr (Equiv.mulLeft g))
  map_one' := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun a => ?_)
    simp
  map_mul' g h := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun a => ?_)
    simp [Prod.map, mul_assoc]

namespace Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
  {γ : Fin n → Circle → X} (C : Capping γ) {G : Type} [Group G]
  {ψ : C.Surface → C.Surface → G}

/-- A set of points off the circles is mapped into the capped surface as onto its image. -/
theorem eventually_incl_iff {x : X} (hx : x ∉ ⋃ i, range (γ i)) {S : Set X}
    (hS : S ⊆ (⋃ i, range (γ i))ᶜ) {P : C.Surface → Prop}
    (h : ∀ᶠ y in 𝓝[S] x, P (C.incl y)) : ∀ᶠ z in 𝓝[C.incl '' S] (C.incl x), P z := by
  have ho : IsOpen (⋃ i, range (γ i))ᶜ := C.isClosed_circles.isOpen_compl
  have hmap := C.map_incl_nhds hx
  rw [eventually_nhdsWithin_iff] at h ⊢
  have h' := image_mem_map (m := C.incl) (inter_mem h (ho.mem_nhds hx))
  rw [hmap] at h'
  filter_upwards [h']
  rintro _ ⟨y, hy, rfl⟩ ⟨s, hs, hse⟩
  obtain rfl := C.injOn_incl (hS hs) hy.2 hse
  exact hy.1 hs

variable (ψ) in
/-- The potential of the lifted cocycle on a band: the potentials `u` of the two discs, the one
on the positive side followed by the letter of the circle. -/
def liftPotential (u : Fin n × Bool → C.Surface → G) (i : Fin n) (x : X) :
    FreeGroup (Fin n × G) ⋊[levelMove (Fin n) G] G :=
  open scoped Classical in
  if x ∈ C.side (i, true) then
    SemidirectProduct.inr (u (i, true) (C.incl x)) * SemidirectProduct.inl (FreeGroup.of (i, 1))
  else if x ∈ C.side (i, false) then SemidirectProduct.inr (u (i, false) (C.incl x)) else 1

variable (ψ) in
/-- The cocycle on the surface: that of the capped surface, with a letter for each circle. -/
def lift (u : Fin n × Bool → C.Surface → G) (x y : X) :
    FreeGroup (Fin n × G) ⋊[levelMove (Fin n) G] G :=
  open scoped Classical in
  if h : ∃ i, x ∈ range (C.band i) ∧ y ∈ range (C.band i) then
    C.liftPotential u h.choose x * (C.liftPotential u h.choose y)⁻¹
  else SemidirectProduct.inr (ψ (C.incl x) (C.incl y))

variable {u : Fin n × Bool → C.Surface → G}

omit [T2Space X] in
/-- The lifted cocycle within one band. -/
theorem lift_eq {i : Fin n} {x y : X} (hx : x ∈ range (C.band i)) (hy : y ∈ range (C.band i)) :
    C.lift ψ u x y = C.liftPotential u i x * (C.liftPotential u i y)⁻¹ := by
  have h : ∃ l, x ∈ range (C.band l) ∧ y ∈ range (C.band l) := ⟨i, hx, hy⟩
  have hl : h.choose = i := by_contra fun hne =>
    disjoint_left.1 (C.disjoint_band hne) h.choose_spec.1 hx
  rw [lift, dif_pos h, hl]

omit [T2Space X] in
/-- The potential on a side. -/
theorem liftPotential_side {i : Fin n} {b : Bool} {x : X} (hx : x ∈ C.side (i, b)) :
    C.liftPotential u i x = SemidirectProduct.inr (u (i, b) (C.incl x)) *
      (bif b then SemidirectProduct.inl (FreeGroup.of (i, 1)) else 1) := by
  cases b
  · have : x ∉ C.side (i, true) := fun h =>
      disjoint_left.1 (C.disjoint_side (p := (i, false)) (by simp)) hx h
    simp [liftPotential, this, hx]
  · simp [liftPotential, hx]

omit [T2Space X] in
/-- The potential on a circle is trivial. -/
theorem liftPotential_circle {i : Fin n} {x : X} (hx : x ∈ range (γ i)) :
    C.liftPotential u i x = 1 := by
  have h : ∀ b, x ∉ C.side (i, b) := fun b h => h.1 (mem_iUnion.2 ⟨i, hx⟩)
  simp [liftPotential, h]

variable (hψ : IsLocalCocycle ψ)
  (hu : ∀ p, ∀ z ∈ range (C.cap p), ∀ᶠ w in 𝓝[range (C.cap p)] z, u p z = ψ z w * u p w)

include hu in
/-- Off the circles the lifted cocycle is the given one. -/
theorem eventually_lift_eq {x : X} (hx : x ∉ ⋃ i, range (γ i)) :
    ∀ᶠ y in 𝓝 x, C.lift ψ u x y = SemidirectProduct.inr (ψ (C.incl x) (C.incl y)) := by
  by_cases h : ∃ i, x ∈ range (C.band i)
  · obtain ⟨i, q, rfl⟩ := h
    have hq : q.2 ≠ 0 := fun h0 =>
      hx (mem_iUnion.2 ⟨i, (C.band_mem_circle_iff i).2 h0⟩)
    obtain ⟨b, hb⟩ : ∃ b, C.band i q ∈ C.side (i, b) := by
      rcases lt_or_gt_of_ne hq with h | h
      · exact ⟨false, C.band_mem_side i false (by simpa using h)⟩
      · exact ⟨true, C.band_mem_side i true (by simpa using h)⟩
    have ht : Tendsto C.incl (𝓝 (C.band i q)) (𝓝[range (C.cap (i, b))] (C.incl (C.band i q))) :=
      tendsto_nhdsWithin_iff.2 ⟨C.contMDiffOn_incl.continuousOn.continuousAt
        (C.isClosed_circles.isOpen_compl.mem_nhds hx),
        Filter.mem_of_superset ((C.isOpen_side (i, b)).mem_nhds hb) fun y hy => hy.2⟩
    filter_upwards [ht.eventually (hu (i, b) _ hb.2), (C.isOpen_side (i, b)).mem_nhds hb]
      with y hy hys
    rw [C.lift_eq (mem_range_self q) (C.side_subset_band _ hys), C.liftPotential_side hb,
      C.liftPotential_side hys, mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul,
      hy, mul_inv_cancel_right]
  · exact Eventually.of_forall fun y => dif_neg fun ⟨i, hi, _⟩ => h ⟨i, hi⟩

include hψ hu in
/-- The lifted cocycle is one. -/
theorem isLocalCocycle_lift : IsLocalCocycle (C.lift ψ u) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · by_cases h : ∃ i, x ∈ range (C.band i)
    · obtain ⟨i, hi⟩ := h
      rw [C.lift_eq hi hi, mul_inv_cancel]
    · rw [lift, dif_neg fun ⟨i, hi, _⟩ => h ⟨i, hi⟩, hψ.self, map_one]
  by_cases h : ∃ i, x ∈ range (C.band i)
  · obtain ⟨i, hi⟩ := h
    have ho := (C.isOpenMap_band i).isOpen_range
    filter_upwards [ho.mem_nhds hi] with y hy
    filter_upwards [ho.mem_nhds hy] with z hz
    rw [C.lift_eq hi hz, C.lift_eq hi hy, C.lift_eq hy hz]
    group
  · have hx : x ∉ ⋃ i, range (γ i) := fun hx =>
      let ⟨i, hi⟩ := mem_iUnion.1 hx
      h ⟨i, C.circle_subset_band i hi⟩
    have hout : ∀ y, C.lift ψ u x y = SemidirectProduct.inr (ψ (C.incl x) (C.incl y)) := fun y =>
      dif_neg fun ⟨i, hi, _⟩ => h ⟨i, hi⟩
    have ho := C.isClosed_circles.isOpen_compl
    have hc := C.contMDiffOn_incl.continuousOn
    filter_upwards [(hc.continuousAt (ho.mem_nhds hx)).eventually (hψ.trans (C.incl x)),
      ho.mem_nhds hx] with y hy hyo
    filter_upwards [(hc.continuousAt (ho.mem_nhds hyo)).eventually hy,
      C.eventually_lift_eq hu hyo] with z hz hz'
    rw [hout, hout, hz', hz, map_mul]

include hψ hu in
/-- A set killed by the circles has a potential of the lifted cocycle. -/
theorem killed_lift {S : Set X} (hS : IsKilledBy (fun i => range (γ i)) S) :
    Killed (C.lift ψ u) S := by
  refine hS _ _ (C.isLocalCocycle_lift hψ hu) fun i => ⟨fun _ => 1, fun x hx => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [C.lift_eq (C.circle_subset_band i hx) (C.circle_subset_band i hy),
    C.liftPotential_circle hx, C.liftPotential_circle hy]
  simp

include hψ in
omit [T2Space X] in
/-- Potentials on all the discs. -/
theorem exists_capPotentials :
    ∃ u : Fin n × Bool → C.Surface → G,
      ∀ p, ∀ z ∈ range (C.cap p), ∀ᶠ w in 𝓝[range (C.cap p)] z, u p z = ψ z w * u p w := by
  choose u hu using C.killed_range_cap hψ
  exact ⟨u, hu⟩

include hψ in
/-- **Killed sets off the circles** have potentials in the capped surface. -/
theorem killed_image_incl {S : Set X} (hS : S ⊆ (⋃ i, range (γ i))ᶜ)
    (hk : IsKilledBy (fun i => range (γ i)) S) : Killed ψ (C.incl '' S) := by
  classical
  obtain ⟨u, hu⟩ := C.exists_capPotentials hψ
  obtain ⟨μ, hμ⟩ := C.killed_lift hψ hu hk
  refine ⟨fun z => if h : z ∈ C.incl '' S then (μ h.choose).right else 1, ?_⟩
  have hval : ∀ x ∈ S, (if h : C.incl x ∈ C.incl '' S then (μ h.choose).right else 1) =
      (μ x).right := fun x hx => by
    have h : C.incl x ∈ C.incl '' S := mem_image_of_mem _ hx
    rw [dif_pos h, C.injOn_incl (hS h.choose_spec.1) (hS hx) h.choose_spec.2]
  rintro _ ⟨x, hx, rfl⟩
  refine C.eventually_incl_iff (hS hx) hS ?_
  filter_upwards [hμ x hx, (C.eventually_lift_eq hu (hS hx)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hy' hyS
  rw [hval x hx, hval y hyS, hy, hy', SemidirectProduct.mul_right, SemidirectProduct.right_inr]

include hψ in
/-- **Returns.** A closed curve killed by the circles that crosses them, each time from one side
to the other, leaves one circle on a side and comes back to it on that side, meeting no circle in
between, and the potential of the disc of that side continues along the arc. -/
theorem exists_returnArc {b : ℝ → X} (hb : Continuous b) (hper : Periodic b 1)
    (hk : IsKilledBy (fun i => range (γ i)) (range b))
    (hcross : ∀ t i, b t ∈ range (γ i) → ∃ d : Bool, (∀ᶠ v in 𝓝[<] t, b v ∈ C.side (i, !d)) ∧
      ∀ᶠ v in 𝓝[>] t, b v ∈ C.side (i, d))
    (hmeet : ∃ t, b t ∈ ⋃ i, range (γ i)) :
    ∃ (i : Fin n) (s : Bool) (a a' : ℝ), a < a' ∧ a' < a + 1 ∧
      b a ∈ range (γ i) ∧ b a' ∈ range (γ i) ∧
      (∀ᶠ v in 𝓝[>] a, b v ∈ C.side (i, s)) ∧ (∀ᶠ v in 𝓝[<] a', b v ∈ C.side (i, s)) ∧
      (∀ t ∈ Ioo a a', b t ∉ ⋃ l, range (γ l)) ∧
      ∃ (v : ℝ → G) (k : C.Surface → G),
        (∀ z ∈ range (C.cap (i, s)), ∀ᶠ w in 𝓝[range (C.cap (i, s))] z, k z = ψ z w * k w) ∧
        (∀ t ∈ Ioo a a', ∀ᶠ t' in 𝓝 t, v t = ψ (C.incl (b t)) (C.incl (b t')) * v t') ∧
        (∀ᶠ t in 𝓝[>] a, v t = k (C.incl (b t))) ∧ ∀ᶠ t in 𝓝[<] a', v t = k (C.incl (b t)) := by
  classical
  obtain ⟨u, hu⟩ := C.exists_capPotentials hψ
  obtain ⟨μ, hμ⟩ := (C.killed_lift hψ hu hk).exists_follows hb fun t => mem_range_self t
  set σ := fun t : ℝ => (μ (b t))⁻¹
  set w := fun t : ℝ => (σ t).left
  set Z := {t : ℝ | b t ∈ ⋃ i, range (γ i)}
  have hσ : ∀ t, ∀ᶠ t' in 𝓝 t, σ t' = σ t * C.lift ψ u (b t) (b t') := fun t =>
    (hμ t).mono fun t' h => by
      simp only [comp_apply, smul_eq_mul] at h
      simp [σ, h]
  have hσper : ∀ (t : ℝ) (m : ℤ), σ (t + m) = σ t := fun t m => by
    simp [σ, show b (t + m) = b t by simpa using hper.int_mul m t]
  have hout : ∀ t, t ∉ Z → ∀ᶠ t' in 𝓝 t,
      σ t' = σ t * SemidirectProduct.inr (ψ (C.incl (b t)) (C.incl (b t'))) := fun t ht => by
    filter_upwards [hσ t, (hb.tendsto t).eventually (C.eventually_lift_eq hu ht)] with t' h h'
    rw [h, h']
  have hconst : ∀ t ∉ Z, ∀ᶠ t' in 𝓝 t, w t' = w t := fun t ht =>
    (hout t ht).mono fun t' h => by
      simp only [w, h, SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one]
  have hnear : ∀ t i, b t ∈ range (γ i) → ∀ s, ∀ᶠ t' in 𝓝 t, b t' ∈ C.side (i, s) →
      w t' = w t * (bif s then (FreeGroup.of (i, (σ t).right))⁻¹ else 1) ∧
      (σ t').right = (σ t).right * (u (i, s) (C.incl (b t')))⁻¹ := fun t i hi s => by
    filter_upwards [hσ t] with t' h hs
    rw [C.lift_eq (C.circle_subset_band i hi) (C.side_subset_band _ hs),
      C.liftPotential_circle hi, C.liftPotential_side hs, one_mul, mul_inv_rev] at h
    simp only [w]
    rw [h]
    cases s
    · rw [cond_false, inv_one, one_mul, ← map_inv, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, SemidirectProduct.left_inr, SemidirectProduct.right_inr]
      exact ⟨by rw [map_one]; rfl, rfl⟩
    · rw [cond_true, ← map_inv, ← map_inv, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        map_one, mul_one, one_mul]
      exact ⟨by simp [levelMove], rfl⟩
  obtain ⟨t₀, ht₀⟩ := hmeet
  obtain ⟨i₀, -⟩ := mem_iUnion.1 ht₀
  have : Nonempty (Fin n) := ⟨i₀⟩
  choose! idx hidx using fun t (h : t ∈ Z) => mem_iUnion.1 h
  choose! dir hdir hdir' using fun t (h : t ∈ Z) => hcross t (idx t) (hidx t h)
  have hfin : ∀ x y : ℝ, {t ∈ Icc x y | t ∈ Z}.Finite := fun x y => by
    have hc : IsCompact {t ∈ Icc x y | t ∈ Z} :=
      isCompact_Icc.inter_right (C.isClosed_circles.preimage hb)
    have hiso : ∀ t ∈ {t ∈ Icc x y | t ∈ Z}, ∀ᶠ t' in 𝓝 t, t' ∈ Z → t' = t := fun t ht => by
      have h₁ := eventually_nhdsWithin_iff.1 ((hdir t ht.2).mono fun v hv =>
        (show v ∉ Z from hv.1))
      have h₂ := eventually_nhdsWithin_iff.1 ((hdir' t ht.2).mono fun v hv =>
        (show v ∉ Z from hv.1))
      filter_upwards [h₁, h₂] with v hv hv' hvZ
      rcases lt_trichotomy v t with h | h | h
      exacts [absurd hvZ (hv h), h, absurd hvZ (hv' h)]
    obtain ⟨F, hF, hcov⟩ := hc.elim_nhds_subcover (fun t => {t' | t' ∈ Z → t' = t}) hiso
    exact F.finite_toSet.subset fun t ht =>
      let ⟨t₀, h₀, h⟩ := mem_iUnion₂.1 (hcov ht)
      (h ht.2 : t = t₀) ▸ h₀
  have hZ : ∀ t ∈ Z, ∀ m : ℤ, t + (m : ℝ) ∈ Z := fun t ht m => by
    show b (t + m) ∈ ⋃ i, range (γ i)
    rwa [show b (t + m) = b t by simpa using hper.int_mul m t]
  have hside : ∀ {p p' : Fin n × Bool} {x : X}, x ∈ C.side p → x ∈ C.side p' → p = p' :=
    fun {p p' x} h h' => by_contra fun hne => disjoint_left.1 (C.disjoint_side hne) h h'
  have hpper : ∀ t ∈ Z, (((idx (t + 1), (σ (t + 1)).right), !dir (t + 1)) :
      (Fin n × G) × Bool) = ((idx t, (σ t).right), !dir t) := fun t ht => by
    have ht1 : t + 1 ∈ Z := by simpa using hZ t ht 1
    have hsh : Tendsto (fun v : ℝ => v + 1) (𝓝[>] t) (𝓝[>] (t + 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const (1 : ℝ)).tendsto t).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v (hv : t < v) =>
          (add_lt_add_iff_right (1 : ℝ)).2 hv⟩
    obtain ⟨v, hv, hv'⟩ := ((hsh.eventually (hdir' _ ht1)).and (hdir' t ht)).exists
    have h := hside hv (by rwa [hper v])
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2, show σ (t + 1) = σ t by simpa using hσper t 1]
  obtain ⟨a, ha, a', ha', haa, ha1, hfree, hi, hd⟩ := exists_opposite_letters
    (w := w) (fun t => by simp only [w, show σ (t + 1) = σ t by simpa using hσper t 1])
    hZ hfin ⟨t₀, ht₀⟩ hconst
    (p := fun t => ((idx t, (σ t).right), !dir t)) hpper fun t ht => by
      refine ⟨w t * (bif !dir t then (FreeGroup.of (idx t, (σ t).right))⁻¹ else 1), ?_, ?_⟩
      · filter_upwards [(hnear t _ (hidx t ht) (!dir t)).filter_mono nhdsWithin_le_nhds,
          hdir t ht] with v hv hv'
        exact (hv hv').1
      · filter_upwards [(hnear t _ (hidx t ht) (dir t)).filter_mono nhdsWithin_le_nhds,
          hdir' t ht] with v hv hv'
        rw [(hv hv').1]
        cases dir t
        · show w t * 1 = w t * (FreeGroup.of (idx t, (σ t).right))⁻¹ * FreeGroup.of _
          simp
        · show w t * (FreeGroup.of (idx t, (σ t).right))⁻¹ =
            w t * 1 * (FreeGroup.of (idx t, (σ t).right))⁻¹
          simp
  simp only [Prod.mk.injEq, Bool.not_not] at hi hd
  obtain ⟨hi, hlev⟩ := hi
  have hback : ∀ᶠ v in 𝓝[<] a', b v ∈ C.side (idx a, dir a) := by
    simpa [hi, hd] using hdir a' ha'
  refine ⟨idx a, dir a, a, a', haa, ha1, hidx a ha, hi ▸ hidx a' ha', hdir' a ha, hback,
    hfree, fun t => ((σ t).right)⁻¹ * (σ a).right, u (idx a, dir a), hu _, fun t ht => ?_, ?_, ?_⟩
  · filter_upwards [hout t (hfree t ht)] with t' h
    simp [h, mul_assoc]
  · filter_upwards [(hnear a _ (hidx a ha) (dir a)).filter_mono nhdsWithin_le_nhds,
      hdir' a ha] with v hv hv'
    simp [(hv hv').2, mul_assoc]
  · filter_upwards [(hnear a' _ (hi ▸ hidx a' ha') (dir a)).filter_mono nhdsWithin_le_nhds,
      hback] with v hv hv'
    simp [(hv hv').2, hlev, mul_assoc]

end Capping

end Sutured.Slides

end
