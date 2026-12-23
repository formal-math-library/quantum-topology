/-
Codes of tangle diagrams under a change of the plane of projection: a tangle moved by a map of
space that acts on the `(x, z)`-plane by an injective orientation preserving map and keeps the
depth has the same code, up to the names of the end points.
-/
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.ClosureGeometry
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.Rescale

/-!
# Codes of tangle diagrams under a change of the plane

Let `ψ` be a map of the `(x, z)`-plane, and move a tangle `T` by the map of space
`(x, y, z) ↦ (ψ (x, z).1, y, ψ (x, z).2)`, which keeps the depth `y`.  If `ψ` is injective on the
projection of `T` and differentiable there with positive Jacobian determinant, the diagram of the
moved tangle is the image of the diagram of `T`: the crossings, the branch in front, the
counterclockwise order of the ends at each crossing and the arcs between crossings are the same.
Only the places of the end points on the two lines may change, as when the strip is bent so that
its top line comes to lie on the bottom line.

## Main definitions

* `TangleB.planeMove`: the map of space induced by a map of the plane.
* `TangleB.IsPlaneMove`: a tangle is another tangle moved by such a map.

## Main results

* `TangleB.IsPlaneMove.hasGenericProjection`: generic position is kept.
* `TangleB.RawPD.IsMarking.planeMove`, `TangleB.RawPD.Presents.planeMove`: a code of the diagram of
  a tangle, with its end points renamed, is a code of the diagram of the moved tangle.
* `TangleB.RawPD.Presents.planeMove_refl`: the same when the end points keep their places.
* `TangleB.RawPD.Presents.of_isRescaling`: a code of a tangle is a code of its rescalings.
* `TangleB.RawPD.Presents.of_bend`: the code of a tangle whose strip is bent so that the top line
  comes to lie on the bottom line.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a b a' b' k l : ℕ}

/-- The map of space that moves the `(x, z)`-plane by `ψ` and keeps the depth `y`. -/
def planeMove (ψ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((ψ (proj p)).1, p.2.1, (ψ (proj p)).2)

/-- The projection of a moved point is the image of its projection. -/
theorem proj_planeMove (ψ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : proj (planeMove ψ p) = ψ (proj p) :=
  rfl

/-- A linear map of the plane multiplies the determinant of two vectors by its own. -/
theorem det2_map (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    det2 (A u) (A v) = det2 (A (1, 0)) (A (0, 1)) * det2 u v := by
  have hA : ∀ w : ℝ × ℝ, A w = w.1 • A (1, 0) + w.2 • A (0, 1) := by
    intro w
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hA u, hA v]
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A linear map of the plane with non-zero determinant kills no non-zero vector. -/
theorem map_ne_zero_of_det2_ne_zero {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : det2 (A (1, 0)) (A (0, 1)) ≠ 0) {u : ℝ × ℝ} (hu : u ≠ 0) : A u ≠ 0 := by
  intro h0
  have e1 := det2_map A u (1, 0)
  have e2 := det2_map A u (0, 1)
  rw [h0] at e1 e2
  simp only [det2, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self, mul_zero, mul_one,
    zero_sub, sub_zero] at e1 e2
  have h1 : u.2 = 0 := by
    rcases mul_eq_zero.1 e1.symm with h | h
    · exact absurd h hA
    · linarith
  have h2 : u.1 = 0 := by
    rcases mul_eq_zero.1 e2.symm with h | h
    · exact absurd h hA
    · exact h
  exact hu (Prod.ext h2 h1)

/-- The velocity of a curve moved by `planeMove ψ`. -/
theorem hasDerivAt_planeMove {ψ : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t : ℝ} (hψ : HasFDerivAt ψ A (proj (γ t))) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => planeMove ψ (γ s)) ((A (proj v)).1, v.2.1, (A (proj v)).2) t := by
  have h1 : HasDerivAt (fun s => (γ s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun s => (γ s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h21 : HasDerivAt (fun s => (γ s).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h22 : HasDerivAt (fun s => (γ s).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have hp : HasDerivAt (fun s => proj (γ s)) (proj v) t := h1.prodMk h22
  have hq : HasDerivAt (fun s => ψ (proj (γ s))) (A (proj v)) t := hψ.comp_hasDerivAt t hp
  have hq1 : HasDerivAt (fun s => (ψ (proj (γ s))).1) (A (proj v)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hq
  have hq2 : HasDerivAt (fun s => (ψ (proj (γ s))).2) (A (proj v)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hq
  exact hq1.prodMk (h21.prodMk hq2)

/-- The tangle `T'` is the tangle `T` moved by the map of space that acts on the `(x, z)`-plane by
`ψ` and keeps the depth, where `ψ` is injective on the projection of `T` and differentiable with
positive Jacobian determinant at its points. -/
def IsPlaneMove (T T' : TangleB k l) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = planeMove ψ (T.arc i t)) ∧
  (∀ j t, T'.circle j t = planeMove ψ (T.circle j t)) ∧
  InjOn ψ (proj '' T.carrier) ∧
  ∀ p ∈ proj '' T.carrier, ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ A p ∧
    0 < det2 (A (1, 0)) (A (0, 1))

namespace IsPlaneMove

variable {T T' : TangleB k l} {ψ : ℝ × ℝ → ℝ × ℝ}

/-- The components of the moved tangle are the moved components. -/
theorem curve_eq (h : T.IsPlaneMove T' ψ) (x : Fin k ⊕ Fin l) {t : ℝ}
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) :
    T'.curve x t = planeMove ψ (T.curve x t) := by
  cases x with
  | inl i => exact h.1 i t (ht i rfl)
  | inr j => exact h.2.1 j t

/-- The points of the moved tangle are the moved points. -/
theorem carrier_eq (h : T.IsPlaneMove T' ψ) : T'.carrier = planeMove ψ '' T.carrier := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨T.arc i t, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), (h.1 i t ht).symm⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨T.circle j t, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), (h.2.1 j t).symm⟩
  · rintro ⟨q, (hq | hq), rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
      exact Or.inl (mem_iUnion.2 ⟨i, t, ht, h.1 i t ht⟩)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion.2 ⟨j, t, h.2.1 j t⟩)

/-- Points of the tangle with the same moved projection have the same projection. -/
theorem proj_eq_of_map_eq (h : T.IsPlaneMove T' ψ) {p q : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (hq : q ∈ T.carrier) (e : ψ (proj p) = ψ (proj q)) : proj p = proj q :=
  h.2.2.1 (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) e

/-- Different points of the tangle are moved to different points. -/
theorem planeMove_injOn (h : T.IsPlaneMove T' ψ) : InjOn (planeMove ψ) T.carrier := by
  intro p hp q hq e
  have h2 : proj p = proj q := h.proj_eq_of_map_eq hp hq (congrArg proj e)
  have h3 : (planeMove ψ p).2.1 = (planeMove ψ q).2.1 := by rw [e]
  have h4 : (proj p).1 = (proj q).1 := by rw [h2]
  have h5 : (proj p).2 = (proj q).2 := by rw [h2]
  exact Prod.ext h4 (Prod.ext h3 h5)

/-- The crossings of the moved tangle are the images of the crossings. -/
theorem crossings_eq (h : T.IsPlaneMove T' ψ) : T'.crossings = ψ '' T.crossings := by
  ext c
  constructor
  · rintro ⟨p', hp', q', hq', hne, hpc, hqc⟩
    rw [h.carrier_eq] at hp' hq'
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    have h2 : proj p = proj q := h.proj_eq_of_map_eq hp hq (hpc.trans hqc.symm)
    exact ⟨proj p, ⟨p, hp, q, hq, fun e => hne (by rw [e]), rfl, h2.symm⟩, hpc⟩
  · rintro ⟨c₀, ⟨p, hp, q, hq, hne, rfl, hqc⟩, rfl⟩
    refine ⟨planeMove ψ p, ?_, planeMove ψ q, ?_, fun e => hne (h.planeMove_injOn hp hq e), rfl, ?_⟩
    · rw [h.carrier_eq]
      exact mem_image_of_mem _ hp
    · rw [h.carrier_eq]
      exact mem_image_of_mem _ hq
    · rw [proj_planeMove, hqc]

/-- The image of the projection of a point of the tangle is a crossing of the moved tangle exactly
when the projection is a crossing of the tangle. -/
theorem map_mem_crossings_iff (h : T.IsPlaneMove T' ψ) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ψ (proj p) ∈ T'.crossings ↔ proj p ∈ T.crossings := by
  rw [h.crossings_eq]
  constructor
  · rintro ⟨c₀, hc₀, e⟩
    obtain ⟨q, hq, r, hr, hne, rfl, hrq⟩ := hc₀
    rw [← h.proj_eq_of_map_eq hq hp e]
    exact ⟨q, hq, r, hr, hne, rfl, hrq⟩
  · exact fun hc => mem_image_of_mem _ hc

/-- The projected velocity of a component of the moved tangle is the image of the projected
velocity under the derivative of `ψ`. -/
theorem proj_deriv_curve (h : T.IsPlaneMove T' ψ) (x : Fin k ⊕ Fin l) {t : ℝ}
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) {A : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hA : HasFDerivAt ψ A (proj (T.curve x t))) :
    proj (deriv (T'.curve x) t) = A (proj (deriv (T.curve x) t)) := by
  cases x with
  | inl i =>
    have ht' := ht i rfl
    have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd' : HasDerivAt (T'.arc i) (deriv (T'.arc i) t) t :=
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 := hasDerivAt_planeMove hA hd
    have h2 : HasDerivWithinAt (T'.arc i) _ (Icc (0 : ℝ) 1) t :=
      h1.hasDerivWithinAt.congr (fun s hs => h.1 i s hs) (h.1 i t ht')
    have h3 := (uniqueDiffOn_Icc_zero_one t ht').eq_deriv _ hd'.hasDerivWithinAt h2
    show proj (deriv (T'.arc i) t) = _
    rw [h3]
    rfl
  | inr j =>
    have hd : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun s => planeMove ψ (T.circle j s)) _ t :=
      hasDerivAt_planeMove (γ := T.circle j) hA hd
    have h2 : T'.circle j = fun s => planeMove ψ (T.circle j s) := funext (h.2.1 j)
    show proj (deriv (T'.circle j) t) = _
    rw [h2, h1.deriv]
    rfl

/-- Every point of the moved tangle with its velocity comes from a point of the tangle with its
velocity. -/
theorem exists_of_mem_jets (h : T.IsPlaneMove T' ψ) {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj' : j' ∈ T'.jets) :
    ∃ j ∈ T.jets, j'.1 = planeMove ψ j.1 ∧
      ∀ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt ψ A (proj j.1) → proj j'.2 = A (proj j.2) := by
  rcases hj' with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨(T.arc i t, deriv (T.arc i) t), Or.inl ⟨i, t, ht, rfl⟩, h.1 i t ht,
      fun A hA => h.proj_deriv_curve (Sum.inl i) (fun _ _ => ht) hA⟩
  · exact ⟨(T.circle j t, deriv (T.circle j) t), Or.inr ⟨j, t, rfl⟩, h.2.1 j t,
      fun A hA => h.proj_deriv_curve (Sum.inr j) (fun i hi => by cases hi) hA⟩

/-- A tangle in generic position stays in generic position when it is moved. -/
theorem hasGenericProjection (h : T.IsPlaneMove T' ψ) (hT : T.HasGenericProjection) :
    T'.HasGenericProjection := by
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := by
    intro j hj
    rw [carrier_eq_image_jets]
    exact mem_image_of_mem _ hj
  refine ⟨?_, ?_, ?_⟩
  · intro j' hj'
    obtain ⟨j, hj, -, hv⟩ := h.exists_of_mem_jets hj'
    obtain ⟨A, hA, hdet⟩ := h.2.2.2 _ (mem_image_of_mem _ (hcar j hj))
    rw [hv A hA]
    exact map_ne_zero_of_det2_ne_zero hdet.ne' (hT.1 j hj)
  · intro j₁' hj₁' j₂' hj₂' hne hproj
    obtain ⟨j₁, hj₁, e₁, hv₁⟩ := h.exists_of_mem_jets hj₁'
    obtain ⟨j₂, hj₂, e₂, hv₂⟩ := h.exists_of_mem_jets hj₂'
    have hp : proj j₁.1 = proj j₂.1 := by
      apply h.proj_eq_of_map_eq (hcar j₁ hj₁) (hcar j₂ hj₂)
      rw [← proj_planeMove ψ j₁.1, ← proj_planeMove ψ j₂.1, ← e₁, ← e₂]
      exact hproj
    have hne' : j₁.1 ≠ j₂.1 := fun e => hne (by rw [e₁, e₂, e])
    obtain ⟨A, hA, hdet⟩ := h.2.2.2 _ (mem_image_of_mem _ (hcar j₁ hj₁))
    rw [hv₁ A hA, hv₂ A (hp ▸ hA), det2_map]
    exact mul_ne_zero hdet.ne' (hT.2.1 j₁ hj₁ j₂ hj₂ hne' hp)
  · intro p' hp' q' hq' r' hr' e1 e2
    rw [h.carrier_eq] at hp' hq' hr'
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨r, hr, rfl⟩ := hr'
    rcases hT.2.2 p hp q hq r hr (h.proj_eq_of_map_eq hp hq e1) (h.proj_eq_of_map_eq hq hr e2)
      with e | e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (by rw [e]))

end IsPlaneMove

/-- The points of the components at the parameters of `[0, 1]`, and all the points of the closed
components, are points of the tangle. -/
theorem curve_mem_carrier (T : TangleB k l) (x : Fin k ⊕ Fin l) {t : ℝ}
    (ht : ∀ i, x = Sum.inl i → t ∈ Icc (0 : ℝ) 1) : T.curve x t ∈ T.carrier := by
  cases x with
  | inl i => exact Or.inl (mem_iUnion.2 ⟨i, t, ht i rfl, rfl⟩)
  | inr j => exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The crossings are projections of points of the tangle. -/
theorem crossings_subset_image_proj (T : TangleB k l) : T.crossings ⊆ proj '' T.carrier := by
  rintro c ⟨p, hp, -, -, -, hpc, -⟩
  exact ⟨p, hp, hpc⟩

/-- The end points of the moved tangle are the moved end points. -/
theorem IsPlaneMove.endPoint_eq {T T' : TangleB k l} {ψ : ℝ × ℝ → ℝ × ℝ} (h : T.IsPlaneMove T' ψ)
    (e : Fin k × Bool) : T'.endPoint e = planeMove ψ (T.endPoint e) := by
  refine h.1 e.1 _ ?_
  cases e.2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

namespace RawPD

variable {P : RawPD a b} {o : P.Orientation} {T T' : TangleB k l} {comp : P.Dart → Fin k ⊕ Fin l}
  {par : P.Dart → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}

/-- A marking of a code on a tangle is a marking of the code with renamed end points on the moved
tangle, provided that the renaming `e` is the one that the move induces: the end points named
bottom end points by `e` sit on the bottom face of the moved tangle, from left to right, and those
named top end points on its top face, from left to right. -/
theorem IsMarking.planeMove (hM : P.IsMarking o T comp par) (h : T.IsPlaneMove T' ψ)
    (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (hbot : ∀ i : Fin a', (T'.curve (comp (Sum.inr (e.symm (Sum.inl i))))
      (par (Sum.inr (e.symm (Sum.inl i))))).2.2 = 0)
    (hbotmono : StrictMono fun i : Fin a' => (T'.curve (comp (Sum.inr (e.symm (Sum.inl i))))
      (par (Sum.inr (e.symm (Sum.inl i))))).1)
    (htop : ∀ i : Fin b', (T'.curve (comp (Sum.inr (e.symm (Sum.inr i))))
      (par (Sum.inr (e.symm (Sum.inr i))))).2.2 = T'.height)
    (htopmono : StrictMono fun i : Fin b' => (T'.curve (comp (Sum.inr (e.symm (Sum.inr i))))
      (par (Sum.inr (e.symm (Sum.inr i))))).1) :
    (P.reindex e).IsMarking (o.reindex e) T'
      (fun d => comp ((reindexDart P.numCrossings e).symm d))
      (fun d => par ((reindexDart P.numCrossings e).symm d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hM
  have hq : ∀ d, T.curve (comp d) (par d) ∈ T.carrier := fun d =>
    T.curve_mem_carrier (comp d) (fun _ _ => h2 d)
  have hq' : ∀ d, T'.curve (comp d) (par d) = TangleB.planeMove ψ (T.curve (comp d) (par d)) :=
    fun d => h.curve_eq (comp d) (fun _ _ => h2 d)
  have key : ∀ p : Fin a ⊕ Fin b, ∃ e₀ : Fin k × Bool, comp (Sum.inr p) = Sum.inl e₀.1 ∧
      par (Sum.inr p) = (if e₀.2 then 1 else 0) ∧ o.out (Sum.inr p) = !e₀.2 := by
    rintro (i | j)
    · obtain ⟨e₀, e1, e2, e3, -⟩ := h7 i
      exact ⟨e₀, e1, e2, e3⟩
    · obtain ⟨e₀, e1, e2, e3, -⟩ := h10 j
      exact ⟨e₀, e1, e2, e3⟩
  have hreach : ∀ e₀ : Fin k × Bool, ∃ p : Fin a ⊕ Fin b,
      T'.curve (comp (Sum.inr p)) (par (Sum.inr p)) = T'.endPoint e₀ := by
    intro e₀
    rcases (T.endPoint_mem_endLines e₀).2.2.2 with hz | hz
    · obtain ⟨i, hi⟩ := h9 e₀ hz
      exact ⟨Sum.inl i, by rw [hq', hi, h.endPoint_eq]⟩
    · obtain ⟨j, hj⟩ := h12 e₀ hz
      exact ⟨Sum.inr j, by rw [hq', hj, h.endPoint_eq]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => h1 x
  · exact fun d => h2 _
  · intro c
    show T'.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) ≠
      T'.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) ∧
      proj (T'.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) =
        proj (T'.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))
    rw [hq', hq']
    exact ⟨fun e => (h3 c).1 (h.planeMove_injOn (hq _) (hq _) e),
      by rw [proj_planeMove, proj_planeMove, (h3 c).2]⟩
  · intro c
    show P.oddOver c = true ↔ InFront (T'.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))
      (T'.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))
    rw [h4 c, hq', hq']
    constructor
    · rintro ⟨e, hy⟩
      exact ⟨by rw [proj_planeMove, proj_planeMove, e], hy⟩
    · rintro ⟨-, hy⟩
      exact ⟨(h3 c).2.symm, hy⟩
  · intro c
    show o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) ↔
      0 < det2 (proj (deriv (T'.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
        (proj (deriv (T'.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1)))))
    obtain ⟨A, hA, hdet⟩ := h.2.2.2 _ (mem_image_of_mem _ (hq (Sum.inl (c, 0))))
    have hA1 : HasFDerivAt ψ A (proj (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))) :=
      (h3 c).2 ▸ hA
    rw [h.proj_deriv_curve _ (fun _ _ => h2 _) hA, h.proj_deriv_curve _ (fun _ _ => h2 _) hA1,
      det2_map, h5 c]
    constructor
    · exact fun hpos => mul_pos hdet hpos
    · exact fun hpos => (pos_iff_pos_of_mul_pos hpos).1 hdet
  · show BijOn (fun c : P.Crossing => proj (T'.curve (comp (Sum.inl (c, 0)))
      (par (Sum.inl (c, 0))))) univ T'.crossings
    have hfun : (fun c : P.Crossing => proj (T'.curve (comp (Sum.inl (c, 0)))
        (par (Sum.inl (c, 0))))) = ψ ∘ fun c : P.Crossing =>
          proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) := by
      funext c
      rw [hq']
      rfl
    rw [hfun, h.crossings_eq]
    exact (h.2.2.1.mono T.crossings_subset_image_proj).bijOn_image.comp h6
  · intro i
    obtain ⟨e₀, hc, hp, ho⟩ := key (e.symm (Sum.inl i))
    refine ⟨e₀, hc, hp, ho, ?_⟩
    have hb := hbot i
    rw [hc, hp] at hb
    exact hb
  · exact hbotmono
  · intro e₀ he₀
    obtain ⟨p, hp⟩ := hreach e₀
    rcases hep : e p with i | j
    · refine ⟨i, ?_⟩
      show T'.curve (comp (Sum.inr (e.symm (Sum.inl i)))) (par (Sum.inr (e.symm (Sum.inl i)))) =
        T'.endPoint e₀
      rw [← hep, e.symm_apply_apply]
      exact hp
    · exfalso
      have ht := htop j
      rw [← hep, e.symm_apply_apply, hp, he₀] at ht
      exact T'.height_pos.ne ht
  · intro i
    obtain ⟨e₀, hc, hp, ho⟩ := key (e.symm (Sum.inr i))
    refine ⟨e₀, hc, hp, ho, ?_⟩
    have hb := htop i
    rw [hc, hp] at hb
    exact hb
  · exact htopmono
  · intro e₀ he₀
    obtain ⟨p, hp⟩ := hreach e₀
    rcases hep : e p with i | j
    · exfalso
      have hb := hbot i
      rw [← hep, e.symm_apply_apply, hp, he₀] at hb
      exact T'.height_pos.ne' hb
    · refine ⟨j, ?_⟩
      show T'.curve (comp (Sum.inr (e.symm (Sum.inr j)))) (par (Sum.inr (e.symm (Sum.inr j)))) =
        T'.endPoint e₀
      rw [← hep, e.symm_apply_apply]
      exact hp
  · intro d' hout
    obtain ⟨δ, hδ, hc, hs, hfree⟩ := h13 ((reindexDart P.numCrossings e).symm d') hout
    have hedge : (reindexDart P.numCrossings e).symm ((P.reindex e).edge d') =
        P.edge ((reindexDart P.numCrossings e).symm d') :=
      Equiv.symm_apply_apply _ _
    refine ⟨δ, hδ, ?_, ?_, ?_⟩
    · show comp ((reindexDart P.numCrossings e).symm ((P.reindex e).edge d')) = _
      rw [hedge]
      exact hc
    · show SameParam _ (par ((reindexDart P.numCrossings e).symm ((P.reindex e).edge d'))) _
      rw [hedge]
      exact hs
    · intro θ hθ hmem'
      apply hfree θ hθ
      have hmem : proj (T'.curve (comp ((reindexDart P.numCrossings e).symm d'))
          (par ((reindexDart P.numCrossings e).symm d') + θ)) ∈ T'.crossings := hmem'
      generalize (reindexDart P.numCrossings e).symm d' = d at hc hs hmem ⊢
      have hin : ∀ i, comp d = Sum.inl i → par d + θ ∈ Icc (0 : ℝ) 1 := by
        intro i hi
        rw [hi] at hs
        have hs' : par (P.edge d) = par d + δ := hs
        have hd1 := h2 (P.edge d)
        have hd0 := h2 d
        exact ⟨by linarith [hθ.1, hd0.1], by linarith [hθ.2, hd1.2]⟩
      rw [h.curve_eq (comp d) hin, proj_planeMove] at hmem
      exact (h.map_mem_crossings_iff (T.curve_mem_carrier (comp d) hin)).1 hmem
  · show P.loops = Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings}
    have hiff : ∀ j : Fin l, (∀ t, proj (T'.circle j t) ∉ T'.crossings) ↔
        ∀ t, proj (T.circle j t) ∉ T.crossings := by
      intro j
      refine forall_congr' fun t => ?_
      rw [h.2.1 j t, proj_planeMove,
        h.map_mem_crossings_iff (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))]
    simp only [hiff]
    exact h14

/-- A code of the diagram of a tangle, with its end points renamed, is a code of the diagram of
the moved tangle, provided that the renaming `e` is the one that the move induces: for every
placing of the code on the tangle, the end points named bottom end points by `e` sit on the bottom
face of the moved tangle, from left to right, and those named top end points on its top face, from
left to right. -/
theorem Presents.planeMove (hP : P.Presents o T) (h : T.IsPlaneMove T' ψ)
    (e : Fin a ⊕ Fin b ≃ Fin a' ⊕ Fin b')
    (hends : ∀ comp par, P.IsMarking o T comp par →
      (∀ i : Fin a', (T'.curve (comp (Sum.inr (e.symm (Sum.inl i))))
        (par (Sum.inr (e.symm (Sum.inl i))))).2.2 = 0) ∧
      (StrictMono fun i : Fin a' => (T'.curve (comp (Sum.inr (e.symm (Sum.inl i))))
        (par (Sum.inr (e.symm (Sum.inl i))))).1) ∧
      (∀ i : Fin b', (T'.curve (comp (Sum.inr (e.symm (Sum.inr i))))
        (par (Sum.inr (e.symm (Sum.inr i))))).2.2 = T'.height) ∧
      StrictMono fun i : Fin b' => (T'.curve (comp (Sum.inr (e.symm (Sum.inr i))))
        (par (Sum.inr (e.symm (Sum.inr i))))).1) :
    (P.reindex e).Presents (o.reindex e) T' := by
  obtain ⟨hT, comp, par, hM⟩ := hP
  obtain ⟨e1, e2, e3, e4⟩ := hends comp par hM
  exact ⟨h.hasGenericProjection hT, _, _, hM.planeMove h e e1 e2 e3 e4⟩

/-- Renaming the end points along the identity does not change what a code is placed on. -/
theorem IsMarking.of_reindex_refl
    (hM : (P.reindex (Equiv.refl _)).IsMarking (o.reindex (Equiv.refl _)) T comp par) :
    P.IsMarking o T comp par := by
  have hid : ∀ d, reindexDart P.numCrossings (Equiv.refl (Fin a ⊕ Fin b)) d = d := by
    rintro (x | p) <;> rfl
  have hid' : ∀ d, (reindexDart P.numCrossings (Equiv.refl (Fin a ⊕ Fin b))).symm d = d := by
    rintro (x | p) <;> rfl
  have hedge : ∀ d, (P.reindex (Equiv.refl _)).edge d = P.edge d := fun d =>
    (hid _).trans (congrArg P.edge (hid' d))
  have hout : ∀ d, (o.reindex (Equiv.refl _)).out d = o.out d := fun d => congrArg o.out (hid' d)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hM
  refine ⟨h1, h2, h3, h4, ?_, h6, ?_, h8, h9, ?_, h11, h12, ?_, h14⟩
  · intro c
    have h5' := h5 c
    rw [hout (Sum.inl (c, 0)), hout (Sum.inl (c, 1))] at h5'
    exact h5'
  · intro i
    obtain ⟨e₀, e1, e2, e3, e4⟩ := h7 i
    exact ⟨e₀, e1, e2, (hout _).symm.trans e3, e4⟩
  · intro i
    obtain ⟨e₀, e1, e2, e3, e4⟩ := h10 i
    exact ⟨e₀, e1, e2, (hout _).symm.trans e3, e4⟩
  · intro d hd
    obtain ⟨δ, hδ, hc, hs, hfree⟩ := h13 d ((hout d).trans hd)
    rw [hedge d] at hc hs
    exact ⟨δ, hδ, hc, hs, hfree⟩

/-- A code of the diagram of a tangle is a code of the diagram of the moved tangle, provided that
the move keeps the end points on their faces and in their order: for every placing of the code on
the tangle, the bottom end points sit on the bottom face of the moved tangle, from left to right,
and the top end points on its top face, from left to right. -/
theorem Presents.planeMove_refl (hP : P.Presents o T) (h : T.IsPlaneMove T' ψ)
    (hends : ∀ comp par, P.IsMarking o T comp par →
      (∀ i : Fin a, (T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).2.2 = 0) ∧
      (StrictMono fun i : Fin a =>
        (T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1) ∧
      (∀ i : Fin b,
        (T'.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).2.2 = T'.height) ∧
      StrictMono fun i : Fin b =>
        (T'.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1) :
    P.Presents o T' := by
  obtain ⟨hT, comp, par, hM⟩ := hP
  obtain ⟨e1, e2, e3, e4⟩ := hends comp par hM
  have hM' := hM.planeMove h (Equiv.refl _) e1 e2 e3 e4
  have hcomp : @Eq ((P.reindex (Equiv.refl (Fin a ⊕ Fin b))).Dart → Fin k ⊕ Fin l)
      (fun d => comp ((reindexDart P.numCrossings (Equiv.refl (Fin a ⊕ Fin b))).symm d)) comp :=
    funext fun d => by rcases d with x | p <;> rfl
  have hpar : @Eq ((P.reindex (Equiv.refl (Fin a ⊕ Fin b))).Dart → ℝ)
      (fun d => par ((reindexDart P.numCrossings (Equiv.refl (Fin a ⊕ Fin b))).symm d)) par :=
    funext fun d => by rcases d with x | p <;> rfl
  rw [hcomp, hpar] at hM'
  exact ⟨h.hasGenericProjection hT, comp, par, hM'.of_reindex_refl⟩

/-- A code of the diagram of a tangle is a code of the diagram of every rescaling of the
tangle. -/
theorem Presents.of_isRescaling (hP : P.Presents o T) (hr : T.IsRescaling T') :
    P.Presents o T' := by
  obtain ⟨f, g, hf, hg, hf0, hfw, hg0, hgh, harc, hcirc⟩ := hr
  have hmove : T.IsPlaneMove T' (fun p => (f p.1, g p.2)) := by
    refine ⟨fun i t _ => harc i t, hcirc, ?_, ?_⟩
    · intro p _ q _ e
      have e1 : f p.1 = f q.1 := congrArg Prod.fst e
      have e2 : g p.2 = g q.2 := congrArg Prod.snd e
      exact Prod.ext (hf.strictMono.injective e1) (hg.strictMono.injective e2)
    · intro p _
      have h1 : HasFDerivAt (f ∘ Prod.fst) (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hf.hasDerivAt p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (g ∘ Prod.snd) (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (hg.hasDerivAt p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine ⟨_, h1.prodMk h2, ?_⟩
      simp only [det2, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_one, mul_zero, sub_zero]
      exact mul_pos (hf.deriv_pos _) (hg.deriv_pos _)
  refine hP.planeMove_refl hmove ?_
  intro comp par hM
  have hq : ∀ d, T'.curve (comp d) (par d) =
      TangleB.planeMove (fun p => (f p.1, g p.2)) (T.curve (comp d) (par d)) :=
    fun d => hmove.curve_eq (comp d) (fun _ _ => hM.2.1 d)
  obtain ⟨-, -, -, -, -, -, h7, h8, -, h10, h11, -, -, -⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨e₀, e1, e2, -, e4⟩ := h7 i
    rw [hq]
    show g (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).2.2 = 0
    rw [e1, e2]
    show g (T.endPoint e₀).2.2 = 0
    rw [e4, hg0]
  · intro i j hij
    show (T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 <
      (T'.curve (comp (Sum.inr (Sum.inl j))) (par (Sum.inr (Sum.inl j)))).1
    rw [hq, hq]
    exact hf.strictMono (h8 hij)
  · intro i
    obtain ⟨e₀, e1, e2, -, e4⟩ := h10 i
    rw [hq]
    show g (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).2.2 = T'.height
    rw [e1, e2]
    show g (T.endPoint e₀).2.2 = T'.height
    rw [e4, hgh]
  · intro i j hij
    show (T'.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1 <
      (T'.curve (comp (Sum.inr (Sum.inr j))) (par (Sum.inr (Sum.inr j)))).1
    rw [hq, hq]
    exact hf.strictMono (h11 hij)

/-- **The code of a bent tangle.**  Let the tangle `T'` be the tangle `T` moved by a map of space
that acts on the `(x, z)`-plane by `ψ` and keeps the depth, where `ψ` is smooth, injective with
positive Jacobian determinant on the closed strip of `T`, and carries both lines bounding the
strip to the bottom line: the bottom line increasingly, the top line decreasingly and to the right
of the bottom line.  Then a code of the diagram of `T`, with its top end points renamed as bottom
end points that follow the old bottom end points in the reverse order, is a code of the diagram
of `T'`. -/
theorem Presents.of_bend {P : RawPD a b} {o : P.Orientation} {T T' : TangleB k l}
    (hP : P.Presents o T) {c : ℕ} (hc : a + b = c)
    (ψ : ℝ × ℝ → ℝ × ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hinj : InjOn ψ (Icc 0 T.width ×ˢ Icc 0 T.height))
    (hdet : ∀ p ∈ Icc 0 T.width ×ˢ Icc 0 T.height,
      0 < det2 (fderiv ℝ ψ p (1, 0)) (fderiv ℝ ψ p (0, 1)))
    (hbot : ∀ x ∈ Ioo 0 T.width, (ψ (x, 0)).2 = 0)
    (htop : ∀ x ∈ Ioo 0 T.width, (ψ (x, T.height)).2 = 0)
    (hbm : StrictMonoOn (fun x => (ψ (x, 0)).1) (Ioo 0 T.width))
    (htm : StrictAntiOn (fun x => (ψ (x, T.height)).1) (Ioo 0 T.width))
    (hlt : ∀ x ∈ Ioo 0 T.width, ∀ x' ∈ Ioo 0 T.width, (ψ (x, 0)).1 < (ψ (x', T.height)).1)
    (harc : ∀ i t, T'.arc i t =
      ((ψ (proj (T.arc i t))).1, (T.arc i t).2.1, (ψ (proj (T.arc i t))).2))
    (hcirc : ∀ j t, T'.circle j t =
      ((ψ (proj (T.circle j t))).1, (T.circle j t).2.1, (ψ (proj (T.circle j t))).2)) :
    (P.reindex (RawPD.bendEquiv a b hc)).Presents (o.reindex (RawPD.bendEquiv a b hc)) T' := by
  have hstrip : ∀ p ∈ T.carrier, proj p ∈ Icc 0 T.width ×ˢ Icc 0 T.height := by
    intro p hp
    rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
    · obtain ⟨h1, h2, -, -, h5, h6⟩ := hb
      exact ⟨⟨h1.le, h2.le⟩, ⟨h5.le, h6.le⟩⟩
    · obtain ⟨h1, h2, -, h4⟩ := T.endPoint_mem_endLines e
      refine ⟨⟨h1.le, h2.le⟩, ?_⟩
      show (T.endPoint e).2.2 ∈ Icc 0 T.height
      rcases h4 with h4 | h4
      · rw [h4]
        exact ⟨le_rfl, T.height_pos.le⟩
      · rw [h4]
        exact ⟨T.height_pos.le, le_rfl⟩
  have hmove : T.IsPlaneMove T' ψ := by
    refine ⟨fun i t _ => harc i t, hcirc, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      exact hinj (hstrip p hp) (hstrip q hq) e
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ((hψ.differentiable (by simp)) _).hasFDerivAt, hdet _ (hstrip p hp)⟩
  refine hP.planeMove hmove _ ?_
  intro comp par hM
  have hq : ∀ d, T'.curve (comp d) (par d) =
      TangleB.planeMove ψ (T.curve (comp d) (par d)) :=
    fun d => hmove.curve_eq (comp d) (fun _ _ => hM.2.1 d)
  obtain ⟨-, -, -, -, -, -, h7, h8, -, h10, h11, -, -, -⟩ := hM
  -- the bottom end points of the code sit at points `(x, 0, 0)` of `T`
  have hB : ∀ i : Fin a, ∃ x ∈ Ioo 0 T.width,
      T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) = (x, 0, 0) := by
    intro i
    obtain ⟨e₀, e1, e2, -, e4⟩ := h7 i
    obtain ⟨k1, k2, k3, -⟩ := T.endPoint_mem_endLines e₀
    refine ⟨(T.endPoint e₀).1, ⟨k1, k2⟩, ?_⟩
    rw [e1, e2]
    exact Prod.ext rfl (Prod.ext k3 e4)
  -- the top end points of the code sit at points `(x, 0, height)` of `T`
  have hT : ∀ j : Fin b, ∃ x ∈ Ioo 0 T.width,
      T.curve (comp (Sum.inr (Sum.inr j))) (par (Sum.inr (Sum.inr j))) = (x, 0, T.height) := by
    intro j
    obtain ⟨e₀, e1, e2, -, e4⟩ := h10 j
    obtain ⟨k1, k2, k3, -⟩ := T.endPoint_mem_endLines e₀
    refine ⟨(T.endPoint e₀).1, ⟨k1, k2⟩, ?_⟩
    rw [e1, e2]
    exact Prod.ext rfl (Prod.ext k3 e4)
  choose xB hxB hxB' using hB
  choose xT hxT hxT' using hT
  have hBmono : StrictMono xB := by
    intro i j hij
    have h := h8 hij
    simp only [hxB'] at h
    exact h
  have hTmono : StrictMono xT := by
    intro i j hij
    have h := h11 hij
    simp only [hxT'] at h
    exact h
  have hqB : ∀ i : Fin a, T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) =
      ((ψ (xB i, 0)).1, 0, (ψ (xB i, 0)).2) := fun i => by
    rw [hq, hxB']
    rfl
  have hqT : ∀ j : Fin b, T'.curve (comp (Sum.inr (Sum.inr j))) (par (Sum.inr (Sum.inr j))) =
      ((ψ (xT j, T.height)).1, 0, (ψ (xT j, T.height)).2) := fun j => by
    rw [hq, hxT']
    rfl
  refine ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
  · intro i
    rcases (RawPD.bendEquiv a b hc).symm (Sum.inl i) with i₀ | j₀
    · rw [hqB]
      exact hbot _ (hxB i₀)
    · rw [hqT]
      exact htop _ (hxT j₀)
  · intro i j hij
    show (T'.curve (comp (Sum.inr ((RawPD.bendEquiv a b hc).symm (Sum.inl i))))
        (par (Sum.inr ((RawPD.bendEquiv a b hc).symm (Sum.inl i))))).1 <
      (T'.curve (comp (Sum.inr ((RawPD.bendEquiv a b hc).symm (Sum.inl j))))
        (par (Sum.inr ((RawPD.bendEquiv a b hc).symm (Sum.inl j))))).1
    have hij' : (i : ℕ) < j := hij
    obtain ⟨p, hp⟩ : ∃ p, (RawPD.bendEquiv a b hc).symm (Sum.inl i) = p := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, (RawPD.bendEquiv a b hc).symm (Sum.inl j) = r := ⟨_, rfl⟩
    have hi : RawPD.bendEquiv a b hc p = Sum.inl i := by rw [← hp, Equiv.apply_symm_apply]
    have hj : RawPD.bendEquiv a b hc r = Sum.inl j := by rw [← hr, Equiv.apply_symm_apply]
    rw [hp, hr]
    rcases p with i₀ | i₀ <;> rcases r with j₀ | j₀
    · rw [RawPD.bendEquiv_inl] at hi hj
      have ei : (i₀ : ℕ) = i := congrArg Fin.val (Sum.inl_injective hi)
      have ej : (j₀ : ℕ) = j := congrArg Fin.val (Sum.inl_injective hj)
      rw [hqB, hqB]
      exact hbm (hxB i₀) (hxB j₀) (hBmono (show i₀ < j₀ from by
        show (i₀ : ℕ) < j₀
        omega))
    · rw [hqB, hqT]
      exact hlt _ (hxB i₀) _ (hxT j₀)
    · exfalso
      rw [RawPD.bendEquiv_inr] at hi
      rw [RawPD.bendEquiv_inl] at hj
      have ei : a + (i₀.rev : ℕ) = i := congrArg Fin.val (Sum.inl_injective hi)
      have ej : (j₀ : ℕ) = j := congrArg Fin.val (Sum.inl_injective hj)
      have := j₀.isLt
      omega
    · rw [RawPD.bendEquiv_inr] at hi hj
      have ei : a + (i₀.rev : ℕ) = i := congrArg Fin.val (Sum.inl_injective hi)
      have ej : a + (j₀.rev : ℕ) = j := congrArg Fin.val (Sum.inl_injective hj)
      rw [Fin.val_rev] at ei ej
      rw [hqT, hqT]
      exact htm (hxT j₀) (hxT i₀) (hTmono (show j₀ < i₀ from by
        show (j₀ : ℕ) < i₀
        have := i₀.isLt
        have := j₀.isLt
        omega))

end RawPD

end TangleB
