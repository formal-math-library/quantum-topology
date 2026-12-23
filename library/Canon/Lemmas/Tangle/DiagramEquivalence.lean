/-
What the moves between equivalent tangle diagrams keep: the crossings, their signs and the end
points follow the map of the plane by which the move is made.
-/
import Canon.Tangle.DiagramEquivalence
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.RescaleDiagram
import Canon.Lemmas.Tangle.ResolutionIsotopy

/-!
# Moves between equivalent tangle diagrams

Both moves of `TangleB.DiagramEquivalent` carry a diagram along a map `H` of the plane of the form
`(x, t) ↦ (φ (x, t), r t)`, with `r > 0` and `φ` increasing in `x`, that is differentiable with
positive Jacobian determinant (`TangleB.IsStripMap`).  This file shows what such a move keeps.

## Main results

* `TangleB.Covers.crossings_eq`: the crossings of the new diagram are the images of the
  crossings.
* `TangleB.Covers.isPositiveCrossing_iff`: the signs of the crossings are kept.
* `TangleB.Covers.endsMatch`: the end points keep their faces and their order.
* `TangleB.exists_stripMap_of_move`: the two moves are made along such maps.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {T T₀ T' : TangleB a c} {H : ℝ × ℝ → ℝ × ℝ} {r : ℝ}

/-! ### Matched points -/

/-- The first point of a matched pair is a point of the first tangle. -/
theorem fst_mem_carrier_of_mem_matchedPoints {m : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hm : m ∈ T.matchedPoints T₀) : m.1 ∈ T.carrier := by
  rcases hm with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The second point of a matched pair is a point of the second tangle. -/
theorem snd_mem_carrier_of_mem_matchedPoints {m : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hm : m ∈ T.matchedPoints T₀) : m.2 ∈ T₀.carrier := by
  rcases hm with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- Every point of the first tangle is the first point of a matched pair. -/
theorem exists_mem_matchedPoints_fst (T₀ : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ m ∈ T.matchedPoints T₀, m.1 = p := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩

/-- Every point of the second tangle is the second point of a matched pair. -/
theorem exists_mem_matchedPoints_snd (T : TangleB a c) {q : ℝ × ℝ × ℝ} (hq : q ∈ T₀.carrier) :
    ∃ m ∈ T.matchedPoints T₀, m.2 = q := by
  rcases hq with hq | hq
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
    exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
    exact ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩

/-- Of two different points over the same point of the plane one is in front of the other. -/
theorem inFront_or_inFront {p q : ℝ × ℝ × ℝ} (hne : p ≠ q) (h : proj p = proj q) :
    InFront p q ∨ InFront q p := by
  have h1 : (proj p).1 = (proj q).1 := congrArg Prod.fst h
  have h2 : (proj p).2 = (proj q).2 := congrArg Prod.snd h
  have hy : p.2.1 ≠ q.2.1 := fun e => hne (Prod.ext h1 (Prod.ext e h2))
  rcases lt_or_gt_of_ne hy with h' | h'
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h.symm, h'⟩

/-- A point in front of another point is a different point. -/
theorem InFront.ne {p q : ℝ × ℝ × ℝ} (h : InFront p q) : p ≠ q := fun e =>
  lt_irrefl _ (e ▸ h.2)

/-! ### Tangles that cover each other along a map of the plane -/

/-- The tangle `T₀` covers the tangle `T` along the map `H` of the plane: a point of `T₀` lies
over the image under `H` of the point of the plane below the point of `T` at the same parameter,
and a point of `T` is in front of another one exactly when the same holds for the points of `T₀`
at the same parameters.  This is the condition on the points in `TangleB.IsDiagramImage`. -/
def Covers (H : ℝ × ℝ → ℝ × ℝ) (T T₀ : TangleB a c) : Prop :=
  ∀ m ∈ T.matchedPoints T₀, ∀ m' ∈ T.matchedPoints T₀,
    proj m.2 = H (proj m.1) ∧ (InFront m.1 m'.1 ↔ InFront m.2 m'.2)

/-- A map of the plane along which a move between tangle diagrams is made: it multiplies the
height by the factor `r > 0`, is increasing along every horizontal line, and is differentiable
with positive Jacobian determinant. -/
def IsStripMap (H : ℝ × ℝ → ℝ × ℝ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ p, (H p).2 = r * p.2) ∧ (∀ t, StrictMono fun x => (H (x, t)).1) ∧
    ∀ p, ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt H A p ∧ 0 < det2 (A (1, 0)) (A (0, 1))

/-- A strip map is injective. -/
theorem IsStripMap.injective (hH : IsStripMap H r) : Function.Injective H := by
  intro p q e
  have h2 : p.2 = q.2 := by
    have e2 := congrArg Prod.snd e
    rw [hH.2.1, hH.2.1] at e2
    exact mul_left_cancel₀ hH.1.ne' e2
  have h1 : p.1 = q.1 := by
    apply (hH.2.2.1 p.2).injective
    show (H (p.1, p.2)).1 = (H (q.1, p.2)).1
    have hq : (q.1, p.2) = q := Prod.ext rfl h2
    rw [hq]
    exact congrArg Prod.fst e
  exact Prod.ext h1 h2

namespace Covers

/-- The projections of matched points correspond under the map. -/
theorem proj_eq (h : Covers H T T₀) {m : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hm : m ∈ T.matchedPoints T₀) : proj m.2 = H (proj m.1) :=
  (h m hm m hm).1

/-- The crossings of the covering tangle are the images of the crossings. -/
theorem crossings_eq (h : Covers H T T₀) : T₀.crossings = H '' T.crossings := by
  ext x
  constructor
  · rintro ⟨p', hp', q', hq', hne, hpx, hqx⟩
    obtain ⟨m, hm, rfl⟩ := exists_mem_matchedPoints_snd T hp'
    obtain ⟨m', hm', rfl⟩ := exists_mem_matchedPoints_snd T hq'
    have key : ∀ n ∈ T.matchedPoints T₀, ∀ n' ∈ T.matchedPoints T₀, InFront n.2 n'.2 →
        proj n.2 ∈ H '' T.crossings := by
      intro n hn n' hn' hf
      have hf' := (h n hn n' hn').2.2 hf
      exact ⟨proj n.1, ⟨n.1, fst_mem_carrier_of_mem_matchedPoints hn, n'.1,
        fst_mem_carrier_of_mem_matchedPoints hn', hf'.ne, rfl, hf'.1.symm⟩, (h.proj_eq hn).symm⟩
    rcases inFront_or_inFront hne (hpx.trans hqx.symm) with hf | hf
    · exact hpx ▸ key m hm m' hm' hf
    · exact hqx ▸ key m' hm' m hm hf
  · rintro ⟨x₀, ⟨p, hp, q, hq, hne, rfl, hqx⟩, rfl⟩
    obtain ⟨m, hm, rfl⟩ := exists_mem_matchedPoints_fst T₀ hp
    obtain ⟨m', hm', rfl⟩ := exists_mem_matchedPoints_fst T₀ hq
    have key : ∀ n ∈ T.matchedPoints T₀, ∀ n' ∈ T.matchedPoints T₀, InFront n.1 n'.1 →
        H (proj n.1) ∈ T₀.crossings := by
      intro n hn n' hn' hf
      have hf' := (h n hn n' hn').2.1 hf
      exact ⟨n.2, snd_mem_carrier_of_mem_matchedPoints hn, n'.2,
        snd_mem_carrier_of_mem_matchedPoints hn', hf'.ne, h.proj_eq hn,
        hf'.1.symm.trans (h.proj_eq hn)⟩
    rcases inFront_or_inFront hne hqx.symm with hf | hf
    · exact key m hm m' hm' hf
    · exact hqx ▸ key m' hm' m hm hf

/-- The projection of a curve in space has the projected velocity. -/
theorem _root_.TangleB.hasDerivAt_proj {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s => proj (γ s)) (proj v) t := by
  have h1 : HasDerivAt (fun s => (γ s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun s => (γ s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h22 : HasDerivAt (fun s => (γ s).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  exact h1.prodMk h22

/-- The projected velocity of an arc of the covering tangle is the image of the projected velocity
of the arc under the derivative of the map. -/
theorem proj_deriv_arc (h : Covers H T T₀) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : HasFDerivAt H A (proj (T.arc i t))) :
    proj (deriv (T₀.arc i) t) = A (proj (deriv (T.arc i) t)) := by
  have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd₀ : HasDerivAt (T₀.arc i) (deriv (T₀.arc i) t) t :=
    ((T₀.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => H (proj (T.arc i s))) (A (proj (deriv (T.arc i) t))) t :=
    hA.comp_hasDerivAt t (hasDerivAt_proj hd)
  have he : ∀ s ∈ Icc (0 : ℝ) 1, proj (T₀.arc i s) = H (proj (T.arc i s)) := fun s hs =>
    h.proj_eq (m := (T.arc i s, T₀.arc i s)) (Or.inl ⟨i, s, hs, rfl⟩)
  have h2 : HasDerivWithinAt (fun s => proj (T₀.arc i s)) (A (proj (deriv (T.arc i) t)))
      (Icc (0 : ℝ) 1) t :=
    h1.hasDerivWithinAt.congr he (he t ht)
  exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ (hasDerivAt_proj hd₀).hasDerivWithinAt h2

/-- The projected velocity of a closed curve of the covering tangle is the image of the projected
velocity of the closed curve under the derivative of the map. -/
theorem proj_deriv_circle (h : Covers H T T₀) (k : Fin c) (t : ℝ)
    {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : HasFDerivAt H A (proj (T.circle k t))) :
    proj (deriv (T₀.circle k) t) = A (proj (deriv (T.circle k) t)) := by
  have hd : HasDerivAt (T.circle k) (deriv (T.circle k) t) t :=
    ((T.circle_contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd₀ : HasDerivAt (T₀.circle k) (deriv (T₀.circle k) t) t :=
    ((T₀.circle_contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => H (proj (T.circle k s))) (A (proj (deriv (T.circle k) t))) t :=
    hA.comp_hasDerivAt t (hasDerivAt_proj hd)
  have he : (fun s => proj (T₀.circle k s)) = fun s => H (proj (T.circle k s)) :=
    funext fun s => h.proj_eq (m := (T.circle k s, T₀.circle k s)) (Or.inr ⟨k, s, rfl⟩)
  have h2 := hasDerivAt_proj hd₀
  rw [he] at h2
  exact h2.unique h1

/-- Every point of a tangle with its velocity is matched with a point of the covering tangle with
its velocity, and the projected velocities correspond under the derivative of the map. -/
theorem exists_jet_of_mem_jets (h : Covers H T T₀) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) :
    ∃ j₀ ∈ T₀.jets, (j.1, j₀.1) ∈ T.matchedPoints T₀ ∧
      ∀ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt H A (proj j.1) → proj j₀.2 = A (proj j.2) := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact ⟨(T₀.arc i t, deriv (T₀.arc i) t), Or.inl ⟨i, t, ht, rfl⟩, Or.inl ⟨i, t, ht, rfl⟩,
      fun A hA => h.proj_deriv_arc i ht hA⟩
  · exact ⟨(T₀.circle k t, deriv (T₀.circle k) t), Or.inr ⟨k, t, rfl⟩, Or.inr ⟨k, t, rfl⟩,
      fun A hA => h.proj_deriv_circle k t hA⟩

/-- Every point of the covering tangle with its velocity is matched with a point of the tangle
with its velocity, and the projected velocities correspond under the derivative of the map. -/
theorem exists_jet_of_mem_jets_cover (h : Covers H T T₀) {j₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj₀ : j₀ ∈ T₀.jets) :
    ∃ j ∈ T.jets, (j.1, j₀.1) ∈ T.matchedPoints T₀ ∧
      ∀ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt H A (proj j.1) → proj j₀.2 = A (proj j.2) := by
  rcases hj₀ with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact ⟨(T.arc i t, deriv (T.arc i) t), Or.inl ⟨i, t, ht, rfl⟩, Or.inl ⟨i, t, ht, rfl⟩,
      fun A hA => h.proj_deriv_arc i ht hA⟩
  · exact ⟨(T.circle k t, deriv (T.circle k) t), Or.inr ⟨k, t, rfl⟩, Or.inr ⟨k, t, rfl⟩,
      fun A hA => h.proj_deriv_circle k t hA⟩

/-- The signs of the crossings are kept: the image of a point of the plane is a positive crossing
of the covering tangle exactly when the point is a positive crossing of the tangle. -/
theorem isPositiveCrossing_iff (h : Covers H T T₀) (hH : IsStripMap H r) (x : ℝ × ℝ) :
    T₀.IsPositiveCrossing (H x) ↔ T.IsPositiveCrossing x := by
  constructor
  · rintro ⟨j₀, hj₀, j₀', hj₀', hx, hf, hdet⟩
    obtain ⟨j, hj, hm, hv⟩ := h.exists_jet_of_mem_jets_cover hj₀
    obtain ⟨j', hj', hm', hv'⟩ := h.exists_jet_of_mem_jets_cover hj₀'
    have hf' : InFront j.1 j'.1 := (h _ hm _ hm').2.2 hf
    have hjx : proj j.1 = x := hH.injective ((h.proj_eq hm).symm.trans hx)
    obtain ⟨A, hA, hApos⟩ := hH.2.2.2 (proj j.1)
    rw [hv A hA, hv' A (hf'.1 ▸ hA), det2_map] at hdet
    exact ⟨j, hj, j', hj', hjx, hf', (pos_iff_pos_of_mul_pos hdet).1 hApos⟩
  · rintro ⟨j, hj, j', hj', hx, hf, hdet⟩
    obtain ⟨j₀, hj₀, hm, hv⟩ := h.exists_jet_of_mem_jets hj
    obtain ⟨j₀', hj₀', hm', hv'⟩ := h.exists_jet_of_mem_jets hj'
    obtain ⟨A, hA, hApos⟩ := hH.2.2.2 (proj j.1)
    refine ⟨j₀, hj₀, j₀', hj₀', (h.proj_eq hm).trans (congrArg H hx), (h _ hm _ hm').2.1 hf, ?_⟩
    rw [hv A hA, hv' A (hf.1 ▸ hA), det2_map]
    exact mul_pos hApos hdet

/-- The end points keep their faces and, on each face, their order from left to right. -/
theorem endsMatch (h : Covers H T T₀) (hH : IsStripMap H r) (hh : T₀.height = r * T.height) :
    T.EndsMatch T₀ (Equiv.refl _) := by
  have hm : ∀ e : Fin a × Bool, (T.endPoint e, T₀.endPoint e) ∈ T.matchedPoints T₀ := fun e =>
    Or.inl ⟨e.1, if e.2 then 1 else 0, by split_ifs <;> simp, rfl⟩
  have hz : ∀ e : Fin a × Bool, (T₀.endPoint e).2.2 = r * (T.endPoint e).2.2 := fun e => by
    have e1 := congrArg Prod.snd (h.proj_eq (hm e))
    rw [hH.2.1] at e1
    exact e1
  have hx : ∀ e : Fin a × Bool,
      (T₀.endPoint e).1 = (H ((T.endPoint e).1, (T.endPoint e).2.2)).1 := fun e =>
    congrArg Prod.fst (h.proj_eq (hm e))
  have htop : ∀ e : Fin a × Bool, T₀.IsTopEnd e ↔ T.IsTopEnd e := fun e => by
    rw [IsTopEnd, IsTopEnd, hz e, hh]
    exact ⟨fun e' => mul_left_cancel₀ hH.1.ne' e', fun e' => by rw [e']⟩
  refine ⟨htop, fun e e' hface hlt => ?_⟩
  have hzz : (T.endPoint e).2.2 = (T.endPoint e').2.2 := by
    by_cases he : T.IsTopEnd e
    · exact he.trans (hface.1 he).symm
    · have he' : ¬ T.IsTopEnd e' := fun h' => he (hface.2 h')
      rw [(T.not_isTopEnd_iff e).1 he, (T.not_isTopEnd_iff e').1 he']
  show (T₀.endPoint e).1 < (T₀.endPoint e').1
  rw [hx e, hx e', hzz]
  exact hH.2.2.1 _ hlt

/-- A positive crossing is a crossing. -/
theorem _root_.TangleB.IsPositiveCrossing.mem_crossings' {x : ℝ × ℝ}
    (h : T.IsPositiveCrossing x) : x ∈ T.crossings := by
  obtain ⟨j, hj, j', hj', hx, hf, -⟩ := h
  have hcar : ∀ i ∈ T.jets, i.1 ∈ T.carrier := fun i hi => by
    rw [carrier_eq_image_jets]
    exact mem_image_of_mem _ hi
  exact ⟨j.1, hcar j hj, j'.1, hcar j' hj', hf.ne, hx, hf.1.symm.trans hx⟩

/-- The positive crossings of the covering tangle are the images of the positive crossings. -/
theorem setOf_isPositiveCrossing_eq (h : Covers H T T₀) (hH : IsStripMap H r) :
    {x | T₀.IsPositiveCrossing x} = H '' {x | T.IsPositiveCrossing x} := by
  ext x'
  constructor
  · intro hx'
    have hc : x' ∈ H '' T.crossings := h.crossings_eq ▸ hx'.mem_crossings'
    obtain ⟨x, -, rfl⟩ := hc
    exact ⟨x, (h.isPositiveCrossing_iff hH x).1 hx', rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h.isPositiveCrossing_iff hH x).2 hx

end Covers

/-! ### The two moves -/

/-- The last map of an isotopy of the plane that preserves the horizontal lines is a strip map of
factor `1`. -/
theorem IsLevelIsotopy.isStripMap {Φ : ℝ → ℝ × ℝ → ℝ} (hΦ : IsLevelIsotopy Φ) :
    IsStripMap (fun p => (Φ 1 p, p.2)) 1 := by
  obtain ⟨hsm, -, hd⟩ := hΦ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨one_pos, fun p => (one_mul _).symm, fun t => (hd 1 h1 t).strictMono, fun p => ?_⟩
  have hs : ContDiff ℝ ∞ (Φ 1) :=
    hsm.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 : ℝ), p))
  have hdiff : HasFDerivAt (Φ 1) (fderiv ℝ (Φ 1) p) p :=
    (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
  refine ⟨(fderiv ℝ (Φ 1) p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ),
    hdiff.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt, ?_⟩
  have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hpart : HasDerivAt (fun x => Φ 1 (x, p.2)) (fderiv ℝ (Φ 1) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, p.2)) p.1 hdiff hline
  have hpos := (hd 1 h1 p.2).deriv_pos p.1
  rw [hpart.deriv] at hpos
  simpa [det2] using hpos

/-- A rescaling of the plane by a positive factor is a strip map. -/
theorem isStripMap_scaling (hr : 0 < r) : IsStripMap (fun p : ℝ × ℝ => (r * p.1, r * p.2)) r := by
  refine ⟨hr, fun p => rfl, fun t x y hxy => mul_lt_mul_of_pos_left hxy hr, fun p => ?_⟩
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => r * p.1) (r • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul r
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => r * p.2) (r • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul r
  refine ⟨_, h1.prodMk h2, ?_⟩
  simp only [det2, ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_one, mul_zero, sub_zero]
  exact mul_pos hr hr

/-- Each of the two moves between tangle diagrams is made along a strip map, whose factor is the
ratio of the heights of the two boxes. -/
theorem exists_stripMap_of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') :
    ∃ (H : ℝ × ℝ → ℝ × ℝ) (r : ℝ), IsStripMap H r ∧ T'.height = r * T.height ∧
      T.IsDiagramImage H T' := by
  rcases h with ⟨hh, Φ, hΦ, himg⟩ | ⟨r, hr, hh, himg⟩
  · exact ⟨_, 1, hΦ.isStripMap, by rw [hh, one_mul], himg⟩
  · exact ⟨_, r, isStripMap_scaling hr, hh, himg⟩

/-- The crossings of the image of a diagram are the images of the crossings. -/
theorem IsDiagramImage.crossings_eq (h : T.IsDiagramImage H T') :
    T'.crossings = H '' T.crossings := by
  obtain ⟨-, -, T₀, hre, hc⟩ := h
  have hc' : Covers H T T₀ := hc
  rw [← hc'.crossings_eq]
  unfold crossings
  rw [hre.carrier_eq]

/-- The image of a diagram under a strip map has its end points on the same faces and in the same
order. -/
theorem IsDiagramImage.exists_endsMatch (h : T.IsDiagramImage H T') (hH : IsStripMap H r)
    (hh : T'.height = r * T.height) : ∃ σ : Equiv.Perm (Fin a), T.EndsMatch T' σ := by
  obtain ⟨-, -, T₀, hre, hc⟩ := h
  have hc' : Covers H T T₀ := hc
  obtain ⟨σ, hσ⟩ := hre.exists_endsMatch
  exact ⟨_, (hc'.endsMatch hH (hre.height_eq.trans hh)).trans hσ⟩

/-- A function that takes the same value on any two related elements takes the same value on
any two elements related by the generated equivalence relation. -/
theorem _root_.Relation.EqvGen.apply_eq {α β : Type*} {ρ : α → α → Prop} (f : α → β)
    (h : ∀ x y, ρ x y → f x = f y) {x y : α} (hxy : Relation.EqvGen ρ x y) : f x = f y :=
  congrArg (Quot.lift f h) (Quot.eqvGen_sound hxy)

/-! ### Rescaled tangles -/

/-- A rescaled tangle covers the tangle along the map `(x, z) ↦ (f x, g z)` of the plane. -/
theorem covers_rescale (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    Covers (fun p => (f p.1, g p.2)) T (T.rescale f g hf hg hf0 hg0) := by
  have key : ∀ m ∈ T.matchedPoints (T.rescale f g hf hg hf0 hg0),
      m.2 = (f m.1.1, m.1.2.1, g m.1.2.2) := by
    rintro m (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) <;> rfl
  intro m hm m' hm'
  rw [key m hm, key m' hm']
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨hp, hy⟩
    have h1 : (proj m.1).1 = (proj m'.1).1 := congrArg Prod.fst hp
    have h2 : (proj m.1).2 = (proj m'.1).2 := congrArg Prod.snd hp
    exact ⟨Prod.ext (congrArg f h1) (congrArg g h2), hy⟩
  · rintro ⟨hp, hy⟩
    have h1 : f m.1.1 = f m'.1.1 := congrArg Prod.fst hp
    have h2 : g m.1.2.2 = g m'.1.2.2 := congrArg Prod.snd hp
    exact ⟨Prod.ext (hf.strictMono.injective h1) (hg.strictMono.injective h2), hy⟩

/-- The move (b) leads from a tangle in generic position to its image under the rescaling
`(x, y, z) ↦ (r x, y, r z)` of its box. -/
theorem isScalingMove_rescale {T : TangleB a c} (hT : T.HasGenericProjection) (hr : 0 < r) :
    T.IsScalingMove (T.rescale (fun x => r * x) (fun z => r * z) (isIncrDiffeo_stretch hr)
      (isIncrDiffeo_stretch hr) (mul_zero r) (mul_zero r)) :=
  ⟨r, hr, rfl, hT, hasGenericProjection_rescale hT _ _ _ _, _, IsReparam.refl _,
    covers_rescale T _ _ _ _⟩

/-- The straight path from the identity to an increasing diffeomorphism of the `x`-axis is an
isotopy of the plane that preserves the horizontal lines. -/
theorem isLevelIsotopy_lerp {f : ℝ → ℝ} (hf : IsIncrDiffeo f) :
    IsLevelIsotopy fun s p => p.1 + s * (f p.1 - p.1) := by
  refine ⟨?_, fun p => by simp, fun s hs t => hf.lerp_id hs.1 hs.2⟩
  exact contDiff_snd.fst.add (contDiff_fst.mul ((hf.contDiff.comp contDiff_snd.fst).sub
    contDiff_snd.fst))

/-- The move (a) leads from a tangle in generic position to its image under a rescaling
`(x, y, z) ↦ (f x, y, z)` of the width of its box. -/
theorem isLevelMove_rescale {T : TangleB a c} (hT : T.HasGenericProjection) {f : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hf0 : f 0 = 0) :
    T.IsLevelMove (T.rescale f (fun z => z) hf isIncrDiffeo_id hf0 rfl) := by
  refine ⟨rfl, _, isLevelIsotopy_lerp hf, hT, hasGenericProjection_rescale hT _ _ _ _, _,
    IsReparam.refl _, ?_⟩
  have h := covers_rescale T hf isIncrDiffeo_id hf0 rfl
  have e : (fun p : ℝ × ℝ => (p.1 + 1 * (f p.1 - p.1), p.2)) = fun p => (f p.1, p.2) :=
    funext fun p => Prod.ext (by show p.1 + 1 * (f p.1 - p.1) = f p.1; ring) rfl
  show Covers (fun p : ℝ × ℝ => (p.1 + 1 * (f p.1 - p.1), p.2)) T _
  rw [e]
  exact h

/-- The move (a), along the isotopy that does not move the plane, leads from a tangle in generic
position to every tangle in generic position with the same height that covers it along the
identity, and to the changes of parametrisation of such a tangle. -/
theorem isLevelMove_of_covers {T T₀ T' : TangleB a c} (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (hh : T'.height = T.height) (hre : T₀.IsReparam T')
    (hc : Covers (fun p => (p.1, p.2)) T T₀) : T.IsLevelMove T' :=
  ⟨hh, fun _ p => p.1, ⟨contDiff_snd.fst, fun _ => rfl, fun _ _ _ => isIncrDiffeo_id⟩, hT, hT',
    T₀, hre, hc⟩

/-- A tangle covers itself along the identity. -/
theorem covers_self (T : TangleB a c) : Covers (fun p => (p.1, p.2)) T T := by
  have key : ∀ m ∈ T.matchedPoints T, m.2 = m.1 := by
    rintro m (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) <;> rfl
  intro m hm m' hm'
  rw [key m hm, key m' hm']
  exact ⟨rfl, Iff.rfl⟩

/-! ### What a move keeps -/

/-- A move leads from a tangle in generic position to a tangle in generic position. -/
theorem hasGenericProjection_of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') :
    T.HasGenericProjection ∧ T'.HasGenericProjection := by
  obtain ⟨H, r, -, -, himg⟩ := exists_stripMap_of_move h
  exact ⟨himg.1, himg.2.1⟩

/-- A move keeps the heights of the crossings relative to the height of the box. -/
theorem image_crossings_eq_of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') :
    (fun x : ℝ × ℝ => x.2 / T.height) '' T.crossings =
      (fun x : ℝ × ℝ => x.2 / T'.height) '' T'.crossings := by
  obtain ⟨H, r, hH, hh, himg⟩ := exists_stripMap_of_move h
  rw [himg.crossings_eq, image_image]
  refine image_congr fun x _ => ?_
  rw [hH.2.1, hh, mul_div_mul_left _ _ hH.1.ne']

/-- A move keeps the number of crossings. -/
theorem encard_crossings_eq_of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') :
    T.crossings.encard = T'.crossings.encard := by
  obtain ⟨H, r, hH, hh, himg⟩ := exists_stripMap_of_move h
  rw [himg.crossings_eq, hH.injective.encard_image]

/-- A move keeps the words of signs on the two boundary lines. -/
theorem words_eq_of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord := by
  obtain ⟨H, r, hH, hh, himg⟩ := exists_stripMap_of_move h
  obtain ⟨σ, hσ⟩ := himg.exists_endsMatch hH hh
  exact ⟨hσ.topWord_eq, hσ.botWord_eq⟩

/-! ### The equivalence relation -/

namespace DiagramEquivalent

variable {T'' : TangleB a c}

/-- A tangle in generic position has a diagram equivalent to itself. -/
theorem refl (hT : T.HasGenericProjection) : T.DiagramEquivalent T :=
  ⟨hT, Relation.EqvGen.refl T⟩

/-- A move gives equivalent diagrams. -/
theorem of_move (h : T.IsLevelMove T' ∨ T.IsScalingMove T') : T.DiagramEquivalent T' :=
  ⟨(hasGenericProjection_of_move h).1, Relation.EqvGen.rel _ _ h⟩

/-- A function on tangles that takes the same value before and after each move takes the same
value on tangles with equivalent diagrams. -/
theorem apply_eq {β : Type*} (f : TangleB a c → β)
    (hf : ∀ S S' : TangleB a c, S.IsLevelMove S' ∨ S.IsScalingMove S' → f S = f S')
    (h : T.DiagramEquivalent T') : f T = f T' :=
  Relation.EqvGen.apply_eq f hf h.2

/-- Tangles with equivalent diagrams are both in generic position. -/
theorem hasGenericProjection (h : T.DiagramEquivalent T') :
    T.HasGenericProjection ∧ T'.HasGenericProjection := by
  have e : T.HasGenericProjection = T'.HasGenericProjection :=
    h.apply_eq (fun S => S.HasGenericProjection) fun S S' hm =>
      propext (iff_of_true (hasGenericProjection_of_move hm).1 (hasGenericProjection_of_move hm).2)
  exact ⟨h.1, e ▸ h.1⟩

/-- Equivalence of diagrams is symmetric. -/
theorem symm (h : T.DiagramEquivalent T') : T'.DiagramEquivalent T :=
  ⟨h.hasGenericProjection.2, Relation.EqvGen.symm _ _ h.2⟩

/-- Equivalence of diagrams is transitive. -/
theorem trans (h : T.DiagramEquivalent T') (h' : T'.DiagramEquivalent T'') :
    T.DiagramEquivalent T'' :=
  ⟨h.1, Relation.EqvGen.trans _ _ _ h.2 h'.2⟩

end DiagramEquivalent

end TangleB
