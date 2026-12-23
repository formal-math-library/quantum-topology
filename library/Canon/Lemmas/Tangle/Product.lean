import Canon.Tangle.Product
import Canon.Tangle.Reparam
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.CurveRays
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Tangle.Tensor

/-!
# Products and tensor products of tangles

First properties of the relations `TangleB.IsProduct` and `TangleB.IsTensor` and of the oriented
image `TangleB.orientedCarrier` on which they are stated.

## Main results

* `TangleB.exists_pos_smul_eq_of_mem_orientedCarrier`: the directions over one point of the
  oriented image form one open ray.
* `TangleB.IsReparam.orientedCarrier_eq`: an orientation-preserving change of parametrisation
  keeps the oriented image.
* `TangleB.IsProduct.unique`, `TangleB.IsTensor.unique`: a product and a tensor product are
  determined as oriented images.
* `TangleB.isProduct_congr`, `TangleB.isTensor_congr`: both relations are unchanged by
  orientation-preserving changes of parametrisation.
* `TangleB.IsProduct.assoc`, `TangleB.IsTensor.assoc`, `TangleB.IsProduct.interchange`:
  associativity of both operations and their compatibility.
* `TangleB.isTensor_tensor`: two tangles of the same height have a tensor product.
* `TangleB.orientedCarrier_segment`, `TangleB.orientedCarrier_roundCircle`: the oriented images
  of the explicit tangles.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The oriented image -/

/-- The oriented image of a tangle is the union of those of its arcs, over `[0, 1]`, and of its
closed curves, over all times. -/
theorem orientedCarrier_eq_iUnion (T : TangleB a c) :
    T.orientedCarrier =
      (⋃ i, curveRays (T.arc i) (Icc 0 1)) ∪ ⋃ j, curveRays (T.circle j) univ := by
  ext q
  simp only [orientedCarrier, curveRays, mem_union, mem_ofPred_eq, mem_iUnion, mem_univ,
    true_and]

/-- A point of an arc with a positive multiple of the velocity lies in the oriented image. -/
theorem mem_orientedCarrier_arc (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {k : ℝ} (hk : 0 < k) : (T.arc i t, k • deriv (T.arc i) t) ∈ T.orientedCarrier :=
  Or.inl ⟨i, t, ht, k, hk, rfl⟩

/-- A point of a closed curve with a positive multiple of the velocity lies in the oriented
image. -/
theorem mem_orientedCarrier_circle (T : TangleB a c) (j : Fin c) (t : ℝ) {k : ℝ} (hk : 0 < k) :
    (T.circle j t, k • deriv (T.circle j) t) ∈ T.orientedCarrier :=
  Or.inr ⟨j, t, k, hk, rfl⟩

/-- The points of the oriented image lie strictly between the side faces of the box. -/
theorem fst_mem_Ioo_of_mem_orientedCarrier (T : TangleB a c) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T.orientedCarrier) : q.1.1 ∈ Ioo (0 : ℝ) T.width := by
  rcases hq with ⟨i, t, ht, k, -, rfl⟩ | ⟨j, t, k, -, rfl⟩
  · exact T.arc_fst_mem_Ioo i ht
  · exact T.circle_fst_mem_Ioo j t

/-- The heights of the points of the oriented image lie between `0` and the height of the
box. -/
theorem snd_snd_mem_Icc_of_mem_orientedCarrier (T : TangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier) :
    q.1.2.2 ∈ Icc (0 : ℝ) T.height := by
  rcases hq with ⟨i, t, ht, k, -, rfl⟩ | ⟨j, t, k, -, rfl⟩
  · exact T.arc_snd_snd_mem_Icc i ht
  · exact ⟨(T.circle_snd_snd_mem_Ioo j t).1.le, (T.circle_snd_snd_mem_Ioo j t).2.le⟩

/-- The directions in the oriented image are not zero. -/
theorem snd_ne_zero_of_mem_orientedCarrier (T : TangleB a c) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T.orientedCarrier) : q.2 ≠ 0 := by
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
  · exact smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht)
  · exact smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t)

/-- The directions over a point of the oriented image are closed under positive multiples. -/
theorem smul_mem_orientedCarrier (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) {k : ℝ} (hk : 0 < k) : (p, k • v) ∈ T.orientedCarrier := by
  rcases h with ⟨i, t, ht, l, hl, e⟩ | ⟨j, t, l, hl, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inl ⟨i, t, ht, k * l, mul_pos hk hl, by rw [smul_smul]⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inr ⟨j, t, k * l, mul_pos hk hl, by rw [smul_smul]⟩

/-- The velocity of a curve of period one has period one. -/
theorem deriv_add_intCast_of_periodic {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Function.Periodic γ 1) (t : ℝ)
    (n : ℤ) : deriv γ (t + n) = deriv γ t := by
  have hshift : (fun x => γ (x + n)) = γ := by
    funext x
    simpa using hγ.int_mul n x
  have h := deriv_comp_add_const γ (n : ℝ) t
  rw [hshift] at h
  exact h.symm

/-- The directions over one point of the oriented image form a single open ray: any two of them
differ by a positive factor. -/
theorem exists_pos_smul_eq_of_mem_orientedCarrier (T : TangleB a c) {p v v' : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) (h' : (p, v') ∈ T.orientedCarrier) :
    ∃ k : ℝ, 0 < k ∧ v' = k • v := by
  rcases h with ⟨i, t, ht, l, hl, e⟩ | ⟨j, t, l, hl, e⟩ <;>
    rcases h' with ⟨i', t', ht', l', hl', e'⟩ | ⟨j', t', l', hl', e'⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' e1
    exact ⟨l' / l, div_pos hl' hl, by rw [smul_smul, div_mul_cancel₀ l' hl.ne']⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    exact absurd e1 (T.arc_ne_circle i j' t ht t')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    exact absurd e1.symm (T.arc_ne_circle i' j t' ht' t)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp e1
    have ht : t = t' + n := le_antisymm (sub_le_iff_le_add'.1 hn.le) (le_sub_iff_add_le'.1 hn.ge)
    have hd : deriv (T.circle j) t = deriv (T.circle j) t' := by
      rw [ht]
      exact deriv_add_intCast_of_periodic (T.circle_periodic j) t' n
    exact ⟨l' / l, div_pos hl' hl, by rw [hd, smul_smul, div_mul_cancel₀ l' hl.ne']⟩

/-- Forgetting the directions, the oriented image of a tangle is its image. -/
theorem image_fst_orientedCarrier (T : TangleB a c) : Prod.fst '' T.orientedCarrier = T.carrier := by
  ext p
  simp only [carrier, mem_image, mem_union, mem_iUnion, mem_range]
  constructor
  · rintro ⟨q, ⟨i, t, ht, k, -, rfl⟩ | ⟨j, t, k, -, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_orientedCarrier_arc i ht one_pos, rfl⟩
    · exact ⟨_, T.mem_orientedCarrier_circle j t one_pos, rfl⟩

/-- The points of the oriented image on the bottom or the top face of the box are the end
points of the arcs there, with their directions. -/
theorem mem_orientedCarrier_face_iff (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) :
    (p, v) ∈ T.orientedCarrier ↔
      ∃ i, ∃ t, (t = 0 ∨ t = 1) ∧ T.arc i t = p ∧ ∃ k : ℝ, 0 < k ∧ v = k • deriv (T.arc i) t := by
  constructor
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨i, t, ?_, rfl, k, hk, rfl⟩
      rcases hz with hz | hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht hz
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have h := T.circle_snd_snd_mem_Ioo j t
      rcases hz with hz | hz
      · exact absurd hz h.1.ne'
      · exact absurd hz h.2.ne
  · rintro ⟨i, t, ht, rfl, k, hk, rfl⟩
    refine T.mem_orientedCarrier_arc i ?_ hk
    rcases ht with rfl | rfl <;> simp

/-! ### Changes of parametrisation -/

/-- Reparametrising a curve over `[0, 1]` by an increasing diffeomorphism fixing `0` and `1`
keeps its oriented image. -/
theorem curveRays_of_reparam {γ γ' : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hγ' : Differentiable ℝ γ') (hφ : IsIncrDiffeo φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ (φ t)) :
    curveRays γ' (Icc 0 1) = curveRays γ (Icc 0 1) := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ' t = deriv φ t • deriv γ (φ t) := by
    intro t ht
    have hcomp : HasDerivAt (γ ∘ φ) (deriv φ t • deriv γ (φ t)) t :=
      (hγ (φ t)).hasDerivAt.scomp t (hφ.hasDerivAt t)
    rw [deriv_eq_of_eqOn_Icc ht (hγ' t) hcomp.differentiableAt (fun s hs => h s hs)]
    exact hcomp.deriv
  ext q
  constructor
  · rintro ⟨t, ht, k, hk, rfl⟩
    refine ⟨φ t, hφ.mem_Icc h0 h1 ht, k * deriv φ t, mul_pos hk (hφ.deriv_pos t), ?_⟩
    rw [h t ht, hderiv t ht, smul_smul]
  · rintro ⟨s, hs, k, hk, rfl⟩
    obtain ⟨t, rfl⟩ := hφ.surjective s
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [← hφ.strictMono.le_iff_le, h0]
        exact hs.1
      · rw [← hφ.strictMono.le_iff_le, h1]
        exact hs.2
    refine ⟨t, ht, k / deriv φ t, div_pos hk (hφ.deriv_pos t), ?_⟩
    rw [h t ht, hderiv t ht, smul_smul, div_mul_cancel₀ k (hφ.deriv_pos t).ne']

/-- Reparametrising a curve over the whole line by an increasing diffeomorphism keeps its
oriented image. -/
theorem curveRays_univ_of_reparam {γ γ' : ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hψ : IsIncrDiffeo ψ) (h : ∀ t, γ' t = γ (ψ t)) :
    curveRays γ' univ = curveRays γ univ := by
  have hderiv : ∀ t, deriv γ' t = deriv ψ t • deriv γ (ψ t) := by
    intro t
    have hcomp : HasDerivAt (γ ∘ ψ) (deriv ψ t • deriv γ (ψ t)) t :=
      (hγ (ψ t)).hasDerivAt.scomp t (hψ.hasDerivAt t)
    have e : γ' = γ ∘ ψ := funext h
    rw [e]
    exact hcomp.deriv
  ext q
  constructor
  · rintro ⟨t, -, k, hk, rfl⟩
    refine ⟨ψ t, mem_univ _, k * deriv ψ t, mul_pos hk (hψ.deriv_pos t), ?_⟩
    rw [h t, hderiv t, smul_smul]
  · rintro ⟨s, -, k, hk, rfl⟩
    obtain ⟨t, rfl⟩ := hψ.surjective s
    refine ⟨t, mem_univ _, k / deriv ψ t, div_pos hk (hψ.deriv_pos t), ?_⟩
    rw [h t, hderiv t, smul_smul, div_mul_cancel₀ k (hψ.deriv_pos t).ne']

/-- An orientation-preserving change of parametrisation keeps the oriented image. -/
theorem IsReparam.orientedCarrier_eq {T T' : TangleB a c} (h : T.IsReparam T') :
    T'.orientedCarrier = T.orientedCarrier := by
  obtain ⟨σ, τ, φ, ψ, hvia⟩ := h
  rw [orientedCarrier_eq_iUnion, orientedCarrier_eq_iUnion]
  have harc : (⋃ i, curveRays (T'.arc i) (Icc 0 1)) = ⋃ i, curveRays (T.arc i) (Icc 0 1) := by
    rw [← σ.surjective.iUnion_comp fun i => curveRays (T'.arc i) (Icc 0 1)]
    refine iUnion_congr fun i => ?_
    exact curveRays_of_reparam ((T.arc_contDiff i).differentiable (by simp))
      ((T'.arc_contDiff (σ i)).differentiable (by simp)) (hvia.arc_diffeo i) (hvia.arc_zero i)
      (hvia.arc_one i) fun t ht => hvia.arc_eq i ht
  have hcirc : (⋃ j, curveRays (T'.circle j) univ) = ⋃ j, curveRays (T.circle j) univ := by
    rw [← τ.surjective.iUnion_comp fun j => curveRays (T'.circle j) univ]
    refine iUnion_congr fun j => ?_
    exact curveRays_univ_of_reparam ((T.circle_contDiff j).differentiable (by simp))
      (hvia.circle_diffeo j) fun t => hvia.circle_eq j t
  rw [harc, hcirc]

/-! ### Translations of oriented images -/

/-- Membership in a translated oriented image. -/
theorem mem_image_add_iff {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {u p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' S ↔ (p - u, v) ∈ S := by
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simpa using hq
  · intro h
    exact ⟨(p - u, v), h, by simp⟩

/-- Translating an oriented image twice. -/
theorem image_add_image_add (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (u u' : ℝ × ℝ × ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u', q.2)) ''
        ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' S) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (u + u'), q.2)) '' S := by
  rw [image_image]
  simp only [add_assoc]

/-! ### The product -/

section Product

variable {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ a' c' : ℕ}
variable {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T : TangleB a c}

/-- The factors of a product have the same width. -/
theorem IsProduct.width_eq (h : IsProduct T₁ T₂ T) : T₁.width = T₂.width :=
  h.1

/-- A product has the width of its lower factor. -/
theorem IsProduct.width_right (h : IsProduct T₁ T₂ T) : T.width = T₂.width :=
  h.2.1

/-- A product has the width of its upper factor. -/
theorem IsProduct.width_left (h : IsProduct T₁ T₂ T) : T.width = T₁.width :=
  h.2.1.trans h.1.symm

/-- The height of a product is the sum of the heights of its factors. -/
theorem IsProduct.height_eq (h : IsProduct T₁ T₂ T) : T.height = T₁.height + T₂.height :=
  h.2.2.1

/-- The lower ends of the upper factor of a product are the upper ends of its lower factor,
with the same directions. -/
theorem IsProduct.ends_iff (h : IsProduct T₁ T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔ ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier :=
  h.2.2.2.1 x v

/-- The oriented image of a product. -/
theorem IsProduct.orientedCarrier_eq_union (h : IsProduct T₁ T₂ T) :
    T.orientedCarrier = T₂.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) ''
        T₁.orientedCarrier :=
  h.2.2.2.2

/-- A point with a direction lies in the oriented image of a product exactly when it lies in
that of the lower factor, or when the point lowered by the height of the lower factor lies, with
the same direction, in that of the upper factor. -/
theorem IsProduct.mem_orientedCarrier_iff (h : IsProduct T₁ T₂ T) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ T.orientedCarrier ↔
      (p, v) ∈ T₂.orientedCarrier ∨ (p - (0, 0, T₂.height), v) ∈ T₁.orientedCarrier := by
  rw [h.orientedCarrier_eq_union, mem_union, mem_image_add_iff]

/-- Two products of the same factors have the same box and the same oriented image. -/
theorem IsProduct.unique {T' : TangleB a' c'} (h : IsProduct T₁ T₂ T) (h' : IsProduct T₁ T₂ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  ⟨h.width_right.trans h'.width_right.symm, h.height_eq.trans h'.height_eq.symm,
    h.orientedCarrier_eq_union.trans h'.orientedCarrier_eq_union.symm⟩

/-- Being a product only depends on the boxes and the oriented images of the three tangles. -/
theorem isProduct_iff_of_eq {b₁ d₁ b₂ d₂ b d : ℕ} {T₁' : TangleB b₁ d₁} {T₂' : TangleB b₂ d₂}
    {T' : TangleB b d} (hw₁ : T₁.width = T₁'.width) (hh₁ : T₁.height = T₁'.height)
    (ho₁ : T₁.orientedCarrier = T₁'.orientedCarrier) (hw₂ : T₂.width = T₂'.width)
    (hh₂ : T₂.height = T₂'.height) (ho₂ : T₂.orientedCarrier = T₂'.orientedCarrier)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (ho : T.orientedCarrier = T'.orientedCarrier) :
    IsProduct T₁ T₂ T ↔ IsProduct T₁' T₂' T' := by
  unfold IsProduct
  rw [hw₁, hh₁, ho₁, hw₂, hh₂, ho₂, hw, hh, ho]

/-- Being a product is unchanged by orientation-preserving changes of parametrisation of the
three tangles. -/
theorem isProduct_congr {T₁' : TangleB a₁ c₁} {T₂' : TangleB a₂ c₂} {T' : TangleB a c}
    (h₁ : T₁.IsReparam T₁') (h₂ : T₂.IsReparam T₂') (h : T.IsReparam T') :
    IsProduct T₁ T₂ T ↔ IsProduct T₁' T₂' T' :=
  isProduct_iff_of_eq h₁.width_eq h₁.height_eq h₁.orientedCarrier_eq.symm h₂.width_eq
    h₂.height_eq h₂.orientedCarrier_eq.symm h.width_eq h.height_eq h.orientedCarrier_eq.symm

/-- The lower ends of a product are those of its lower factor. -/
theorem IsProduct.bottom_iff (h : IsProduct T₁ T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ T.orientedCarrier ↔ ((x, 0, 0), v) ∈ T₂.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff]
  refine or_iff_left fun h' => ?_
  have h1 := (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier h').1
  have h2 := T₂.height_pos
  simp only [Prod.mk_sub_mk, sub_zero, zero_sub] at h1
  exact h1.not_gt (neg_lt_zero.2 h2)

/-- The upper ends of a product are those of its upper factor. -/
theorem IsProduct.top_iff (h : IsProduct T₁ T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, T.height), v) ∈ T.orientedCarrier ↔ ((x, 0, T₁.height), v) ∈ T₁.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff, h.height_eq]
  have e : ((x, 0, T₁.height + T₂.height) : ℝ × ℝ × ℝ) - (0, 0, T₂.height) = (x, 0, T₁.height) := by
    simp
  rw [e]
  refine or_iff_right fun h' => ?_
  have h1 := (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier h').2
  have h2 := T₁.height_pos
  simp only at h1
  exact h1.not_gt (lt_add_of_pos_left _ h2)

/-- The product is associative: if `T₁₂` is a product of `T₁` and `T₂`, and `T₂₃` one of `T₂`
and `T₃`, then the products of `T₁₂` and `T₃` are the products of `T₁` and `T₂₃`. -/
theorem IsProduct.assoc {T₁₂ : TangleB a₁₂ c₁₂} {T₂₃ : TangleB a₂₃ c₂₃} (h₁₂ : IsProduct T₁ T₂ T₁₂)
    (h₂₃ : IsProduct T₂ T₃ T₂₃) : IsProduct T₁₂ T₃ T ↔ IsProduct T₁ T₂₃ T := by
  have hunion : T₃.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₃.height), q.2)) ''
          T₁₂.orientedCarrier =
      T₂₃.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂₃.height), q.2)) ''
          T₁.orientedCarrier := by
    rw [h₁₂.orientedCarrier_eq_union, h₂₃.orientedCarrier_eq_union, image_union,
      image_add_image_add, union_assoc, h₂₃.height_eq]
    simp
  constructor
  · intro h
    refine ⟨h₁₂.width_eq.trans (h₂₃.width_eq.trans h₂₃.width_right.symm),
      h.width_right.trans h₂₃.width_right.symm,
      ?_, fun x v => ?_, ?_⟩
    · rw [h.height_eq, h₁₂.height_eq, h₂₃.height_eq, add_assoc]
    · rw [h₁₂.ends_iff, h₂₃.top_iff]
    · rw [h.orientedCarrier_eq_union, hunion]
  · intro h
    refine ⟨h₁₂.width_right.trans (h₂₃.width_eq), h.width_right.trans h₂₃.width_right,
      ?_, fun x v => ?_, ?_⟩
    · rw [h.height_eq, h₁₂.height_eq, h₂₃.height_eq, add_assoc]
    · rw [h₁₂.bottom_iff, h₂₃.ends_iff]
    · rw [h.orientedCarrier_eq_union, hunion]

/-- The image of a product is the image of the lower factor together with the image of the
upper factor moved up by the height of the lower one. -/
theorem IsProduct.carrier_eq (h : IsProduct T₁ T₂ T) :
    T.carrier = T₂.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) '' T₁.carrier := by
  rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, ← image_fst_orientedCarrier,
    h.orientedCarrier_eq_union, image_union, image_image, image_image]

end Product

/-! ### The explicit tangles -/

/-- The oriented image of a tangle with one arc and no closed curve. -/
theorem orientedCarrier_of_one_arc (T : TangleB 1 0) :
    T.orientedCarrier = curveRays (T.arc 0) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty fun j => curveRays (T.circle j) univ,
    union_empty]
  ext q
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, h⟩ => by rwa [Subsingleton.elim 0 i], fun h => ⟨0, h⟩⟩

/-- The oriented image of a tangle with one closed curve and no arc. -/
theorem orientedCarrier_of_one_circle (T : TangleB 0 1) :
    T.orientedCarrier = curveRays (T.circle 0) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty fun i => curveRays (T.arc i) (Icc 0 1),
    empty_union, ← curveRays_univ_of_periodic (T.circle_periodic 0)]
  ext q
  simp only [mem_iUnion]
  exact ⟨fun ⟨j, h⟩ => by rwa [Subsingleton.elim 0 j], fun h => ⟨0, h⟩⟩

/-- The points on the bottom or top face of the oriented image of a tangle with one arc and no
closed curve are the two end points of the arc, with the directions of the arc there. -/
theorem mem_orientedCarrier_face_iff_of_one_arc (T : TangleB 1 0) {p v : ℝ × ℝ × ℝ}
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) :
    (p, v) ∈ T.orientedCarrier ↔
      (T.arc 0 0 = p ∧ ∃ k : ℝ, 0 < k ∧ v = k • deriv (T.arc 0) 0) ∨
        (T.arc 0 1 = p ∧ ∃ k : ℝ, 0 < k ∧ v = k • deriv (T.arc 0) 1) := by
  rw [T.mem_orientedCarrier_face_iff hz]
  constructor
  · rintro ⟨i, t, rfl | rfl, h1, h2⟩
    · exact Or.inl (by rw [Subsingleton.elim 0 i]; exact ⟨h1, h2⟩)
    · exact Or.inr (by rw [Subsingleton.elim 0 i]; exact ⟨h1, h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, 0, Or.inl rfl, h1, h2⟩
    · exact ⟨0, 1, Or.inr rfl, h1, h2⟩

/-- The oriented image of a vertical strand. -/
theorem orientedCarrier_segment (w h a : ℝ) (down : Bool) (hh : 0 < h) (ha : 0 < a)
    (haw : a < w) :
    (segment w h a down hh ha haw).orientedCarrier =
      {q | q.1.1 = a ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        if down then q.2.2.2 < 0 else 0 < q.2.2.2} :=
  (orientedCarrier_of_one_arc _).trans (curveRays_strand a hh down)

/-- The oriented image of the standing half circle. -/
theorem orientedCarrier_halfCircleCap (w h x r : ℝ) (rightward : Bool) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh : r < h) :
    (halfCircleCap w h x r rightward hr hx hxw hrh).orientedCarrier =
      curveRays (Curve.arch x 0 (signedRadius rightward r) r) (Icc 0 1) :=
  orientedCarrier_of_one_arc _

/-- The oriented image of the hanging half circle. -/
theorem orientedCarrier_halfCircleCup (w h x r : ℝ) (rightward : Bool) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh : r < h) :
    (halfCircleCup w h x r rightward hr hx hxw hrh).orientedCarrier =
      curveRays (Curve.arch x h (signedRadius rightward r) (-r)) (Icc 0 1) :=
  orientedCarrier_of_one_arc _

/-- The oriented image of the round circle. -/
theorem orientedCarrier_roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w)
    (hz : r < z) (hzh : z + r < h) :
    (roundCircle w h x z r hr hx hxw hz hzh).orientedCarrier =
      curveRays (Curve.circle x z r) (Icc 0 1) :=
  orientedCarrier_of_one_circle _

/-! ### The tensor product -/

section Tensor

variable {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ a' c' : ℕ}
variable {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T : TangleB a c}

/-- The factors of a tensor product have the same height. -/
theorem IsTensor.height_eq (h : IsTensor T₁ T₂ T) : T₁.height = T₂.height :=
  h.1

/-- A tensor product has the height of its left factor. -/
theorem IsTensor.height_left (h : IsTensor T₁ T₂ T) : T.height = T₁.height :=
  h.2.1

/-- A tensor product has the height of its right factor. -/
theorem IsTensor.height_right (h : IsTensor T₁ T₂ T) : T.height = T₂.height :=
  h.2.1.trans h.1

/-- The width of a tensor product is the sum of the widths of its factors. -/
theorem IsTensor.width_eq (h : IsTensor T₁ T₂ T) : T.width = T₁.width + T₂.width :=
  h.2.2.1

/-- The oriented image of a tensor product. -/
theorem IsTensor.orientedCarrier_eq_union (h : IsTensor T₁ T₂ T) :
    T.orientedCarrier = T₁.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (T₁.width, 0, 0), q.2)) ''
        T₂.orientedCarrier :=
  h.2.2.2

/-- A point with a direction lies in the oriented image of a tensor product exactly when it
lies in that of the left factor, or when the point moved to the left by the width of the left
factor lies, with the same direction, in that of the right factor. -/
theorem IsTensor.mem_orientedCarrier_iff (h : IsTensor T₁ T₂ T) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ T.orientedCarrier ↔
      (p, v) ∈ T₁.orientedCarrier ∨ (p - (T₁.width, 0, 0), v) ∈ T₂.orientedCarrier := by
  rw [h.orientedCarrier_eq_union, mem_union, mem_image_add_iff]

/-- Two tensor products of the same factors have the same box and the same oriented image. -/
theorem IsTensor.unique {T' : TangleB a' c'} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁ T₂ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  ⟨h.width_eq.trans h'.width_eq.symm, h.height_left.trans h'.height_left.symm,
    h.orientedCarrier_eq_union.trans h'.orientedCarrier_eq_union.symm⟩

/-- Being a tensor product only depends on the boxes and the oriented images of the three
tangles. -/
theorem isTensor_iff_of_eq {b₁ d₁ b₂ d₂ b d : ℕ} {T₁' : TangleB b₁ d₁} {T₂' : TangleB b₂ d₂}
    {T' : TangleB b d} (hw₁ : T₁.width = T₁'.width) (hh₁ : T₁.height = T₁'.height)
    (ho₁ : T₁.orientedCarrier = T₁'.orientedCarrier) (hw₂ : T₂.width = T₂'.width)
    (hh₂ : T₂.height = T₂'.height) (ho₂ : T₂.orientedCarrier = T₂'.orientedCarrier)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (ho : T.orientedCarrier = T'.orientedCarrier) :
    IsTensor T₁ T₂ T ↔ IsTensor T₁' T₂' T' := by
  unfold IsTensor
  rw [hw₁, hh₁, ho₁, hw₂, hh₂, ho₂, hw, hh, ho]

/-- Being a tensor product is unchanged by orientation-preserving changes of parametrisation of
the three tangles. -/
theorem isTensor_congr {T₁' : TangleB a₁ c₁} {T₂' : TangleB a₂ c₂} {T' : TangleB a c}
    (h₁ : T₁.IsReparam T₁') (h₂ : T₂.IsReparam T₂') (h : T.IsReparam T') :
    IsTensor T₁ T₂ T ↔ IsTensor T₁' T₂' T' :=
  isTensor_iff_of_eq h₁.width_eq h₁.height_eq h₁.orientedCarrier_eq.symm h₂.width_eq
    h₂.height_eq h₂.orientedCarrier_eq.symm h.width_eq h.height_eq h.orientedCarrier_eq.symm

/-- The tensor product is associative: if `T₁₂` is a tensor product of `T₁` and `T₂`, and `T₂₃`
one of `T₂` and `T₃`, then the tensor products of `T₁₂` and `T₃` are those of `T₁` and `T₂₃`. -/
theorem IsTensor.assoc {T₁₂ : TangleB a₁₂ c₁₂} {T₂₃ : TangleB a₂₃ c₂₃} (h₁₂ : IsTensor T₁ T₂ T₁₂)
    (h₂₃ : IsTensor T₂ T₃ T₂₃) : IsTensor T₁₂ T₃ T ↔ IsTensor T₁ T₂₃ T := by
  have hunion : T₁₂.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (T₁₂.width, 0, 0), q.2)) ''
          T₃.orientedCarrier =
      T₁.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (T₁.width, 0, 0), q.2)) ''
          T₂₃.orientedCarrier := by
    rw [h₁₂.orientedCarrier_eq_union, h₂₃.orientedCarrier_eq_union, image_union,
      image_add_image_add, union_assoc, h₁₂.width_eq]
    simp [add_comm]
  constructor
  · intro h
    refine ⟨h₁₂.height_eq.trans h₂₃.height_left.symm, h.height_left.trans h₁₂.height_left, ?_, ?_⟩
    · rw [h.width_eq, h₁₂.width_eq, h₂₃.width_eq, add_assoc]
    · rw [h.orientedCarrier_eq_union, hunion]
  · intro h
    refine ⟨h₁₂.height_right.trans h₂₃.height_eq, h.height_left.trans h₁₂.height_left.symm, ?_, ?_⟩
    · rw [h.width_eq, h₁₂.width_eq, h₂₃.width_eq, add_assoc]
    · rw [h.orientedCarrier_eq_union, hunion]

/-- The image of a tensor product is the image of the left factor together with the image of
the right factor moved to the right by the width of the left one. -/
theorem IsTensor.carrier_eq (h : IsTensor T₁ T₂ T) :
    T.carrier = T₁.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (T₁.width, 0, 0)) '' T₂.carrier := by
  rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, ← image_fst_orientedCarrier,
    h.orientedCarrier_eq_union, image_union, image_image, image_image]

/-- A union over `Fin (m + n)` splits into the unions over the first `m` and the last `n`
indices. -/
theorem iUnion_fin_add {α : Type*} {m n : ℕ} (f : Fin (m + n) → Set α) :
    ⋃ i, f i = (⋃ i : Fin m, f (Fin.castAdd n i)) ∪ ⋃ i : Fin n, f (Fin.natAdd m i) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, hi⟩
    | right i => exact Or.inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hi⟩

/-- The oriented image of two tangles side by side. -/
theorem orientedCarrier_tensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) :
    (tensor T₁ T₂ h).orientedCarrier = T₁.orientedCarrier ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (T₁.width, 0, 0), q.2)) ''
        T₂.orientedCarrier := by
  rw [orientedCarrier_eq_iUnion, orientedCarrier_eq_iUnion, orientedCarrier_eq_iUnion,
    iUnion_fin_add, iUnion_fin_add, image_union, image_iUnion, image_iUnion]
  simp only [tensor_arc_castAdd, tensor_arc_natAdd, tensor_circle_castAdd, tensor_circle_natAdd,
    image_add_curveRays]
  rw [union_union_union_comm]

/-- Two tangles side by side form a tensor product of the two. -/
theorem isTensor_tensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (h : T₁.height = T₂.height) :
    IsTensor T₁ T₂ (tensor T₁ T₂ h) :=
  ⟨h, rfl, rfl, orientedCarrier_tensor T₁ T₂ h⟩

/-- Any two tangles of the same height have a tensor product. -/
theorem exists_isTensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) (h : T₁.height = T₂.height) :
    ∃ T : TangleB (a₁ + a₂) (c₁ + c₂), IsTensor T₁ T₂ T :=
  ⟨tensor T₁ T₂ h, isTensor_tensor T₁ T₂ h⟩

end Tensor

/-! ### Compatibility of the two operations -/

/-- The interchange law: for four tangles `T₁`, `T₂` (upper row) and `T₃`, `T₄` (lower row),
with `A` a tensor product of `T₁` and `T₂`, `B` one of `T₃` and `T₄`, `C` a product of `T₁` and
`T₃`, and `D` one of `T₂` and `T₄`, the products of `A` and `B` are the tensor products of `C`
and `D`. -/
theorem IsProduct.interchange {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ : ℕ}
    {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T₄ : TangleB a₄ c₄}
    {A : TangleB m₁ n₁} {B : TangleB m₂ n₂} {C : TangleB m₃ n₃} {D : TangleB m₄ n₄} {T : TangleB a c}
    (hA : IsTensor T₁ T₂ A) (hB : IsTensor T₃ T₄ B) (hC : IsProduct T₁ T₃ C)
    (hD : IsProduct T₂ T₄ D) : IsProduct A B T ↔ IsTensor C D T := by
  have hunion : B.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, B.height), q.2)) ''
          A.orientedCarrier =
      C.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (C.width, 0, 0), q.2)) ''
          D.orientedCarrier := by
    rw [hA.orientedCarrier_eq_union, hB.orientedCarrier_eq_union, hC.orientedCarrier_eq_union,
      hD.orientedCarrier_eq_union, image_union, image_union, image_add_image_add,
      image_add_image_add, hB.height_left, hC.width_right, ← hB.height_eq, hC.width_eq,
      union_union_union_comm]
    simp
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hC.height_eq, hD.height_eq, hA.height_eq, hB.height_eq]
    · rw [h.height_eq, hC.height_eq, hA.height_left, hB.height_left]
    · rw [h.width_right, hB.width_eq, hC.width_right, hD.width_right]
    · rw [h.orientedCarrier_eq_union, hunion]
  · intro h
    refine ⟨?_, ?_, ?_, fun x v => ?_, ?_⟩
    · rw [hA.width_eq, hB.width_eq, hC.width_eq, hD.width_eq]
    · rw [h.width_eq, hB.width_eq, hC.width_right, hD.width_right]
    · rw [h.height_left, hC.height_eq, hA.height_left, hB.height_left]
    · rw [hA.mem_orientedCarrier_iff, hB.mem_orientedCarrier_iff, hB.height_left]
      have e1 : ((x, 0, 0) : ℝ × ℝ × ℝ) - (T₁.width, 0, 0) = (x - T₁.width, 0, 0) := by
        simp [Prod.ext_iff]
      have e2 : ((x, 0, T₃.height) : ℝ × ℝ × ℝ) - (T₃.width, 0, 0) =
          (x - T₁.width, 0, T₄.height) := by
        simp [hC.width_eq, hB.height_eq]
      rw [e1, e2, hC.ends_iff, hD.ends_iff]
    · rw [h.orientedCarrier_eq_union, hunion]

end TangleB
