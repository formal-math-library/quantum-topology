/-
Gluing two closed pieces of a space again along their intersection after a twist.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Gluing two pieces of a space after a twist

Let `P` and `Q` be two subsets of a space `M`, let `e : S → M` be a map and `h : S → S` a twist.
A relation `r` on the disjoint union of `P` and `Q` *glues along `e` after `h`* if it relates
exactly the point `e x` of `P` to the point `e (h x)` of `Q`.  The lemmas here describe the
quotient by such a relation; the relation itself is a parameter, so that they apply to every
relation of this shape.

## Main results

* `Manifold3.GluePieces.mk_inl_eq_mk_inr_iff`: a point of `P` and a point of `Q` are glued
  exactly when they are `e x` and `e (h x)`.
* `Manifold3.GluePieces.nonempty_homeomorph_quot_of_extends`: if the twist extends to a
  homeomorphism of the piece `Q`, the glued space is homeomorphic to `M`.
* `Manifold3.GluePieces.nonempty_homeomorph_quot_swap`: gluing `P` to `Q` after a twist is
  gluing `Q` to `P` after the inverse twist.
* `Manifold3.GluePieces.nonempty_homeomorph_prod_real`: for `M = S × ℝ`, cut along `S × {0}`,
  every twist by a homeomorphism of `S` gives a space homeomorphic to `S × ℝ`.
-/

open Set Topology Function

namespace Manifold3.GluePieces

variable {S M : Type*} {e : S → M} {h : S → S} {P Q : Set M} {r : P ⊕ Q → P ⊕ Q → Prop}

/-- A point `e x` of the first piece is glued to the point `e (h x)` of the second piece. -/
theorem mk_inl_eq_mk_inr
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (x : S) (hP : e x ∈ P) (hQ : e (h x) ∈ Q) :
    Quot.mk r (Sum.inl ⟨e x, hP⟩) = Quot.mk r (Sum.inr ⟨e (h x), hQ⟩) :=
  Quot.sound ((hr _ _).2 ⟨⟨e x, hP⟩, ⟨e (h x), hQ⟩, x, rfl, rfl, rfl, rfl⟩)

open Classical in
/-- A choice of a point in every class of the gluing, if `e` and the twist `h` are injective: a
point of the first piece represents its class, and a point of the second piece is represented by
itself unless it is glued to a point of the first piece, which then represents it. -/
theorem exists_representative
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (he : Injective e) (hh : Injective h) :
    ∃ c : Quot r → P ⊕ Q, (∀ p : P, c (Quot.mk r (Sum.inl p)) = Sum.inl p) ∧
      ∀ q : Q, (∀ p : P, c (Quot.mk r (Sum.inr q)) = Sum.inl p →
          ∃ x, (p : M) = e x ∧ (q : M) = e (h x)) ∧
        ∀ q' : Q, c (Quot.mk r (Sum.inr q)) = Sum.inr q' → q' = q := by
  let c : P ⊕ Q → P ⊕ Q := fun a => Sum.elim Sum.inl
    (fun q' : Q => if hq : ∃ p' : P, ∃ x, (p' : M) = e x ∧ (q' : M) = e (h x)
      then Sum.inl hq.choose else Sum.inr q') a
  have hc : ∀ a b, r a b → c a = c b := by
    intro a b hab
    obtain ⟨p', q', x, rfl, rfl, hp', hq'⟩ := (hr a b).1 hab
    have hex : ∃ p'' : P, ∃ x, (p'' : M) = e x ∧ (q' : M) = e (h x) := ⟨p', x, hp', hq'⟩
    change Sum.inl p' = if hq : ∃ p'' : P, ∃ x, (p'' : M) = e x ∧ (q' : M) = e (h x)
      then Sum.inl hq.choose else Sum.inr q'
    rw [dif_pos hex]
    obtain ⟨y, hy1, hy2⟩ := hex.choose_spec
    have hxy : x = y := hh (he (hq'.symm.trans hy2))
    exact congrArg Sum.inl (Subtype.ext (by rw [hp', hy1, hxy]))
  refine ⟨Quot.lift c hc, fun p => rfl, fun q => ⟨fun p hp => ?_, fun q' hq' => ?_⟩⟩
  · change (if hq : ∃ p' : P, ∃ x, (p' : M) = e x ∧ (q : M) = e (h x)
      then Sum.inl hq.choose else Sum.inr q) = Sum.inl p at hp
    by_cases hq : ∃ p' : P, ∃ x, (p' : M) = e x ∧ (q : M) = e (h x)
    · rw [dif_pos hq] at hp
      obtain ⟨y, hy1, hy2⟩ := hq.choose_spec
      exact ⟨y, by rw [← Sum.inl.inj hp, hy1], hy2⟩
    · rw [dif_neg hq] at hp
      exact absurd hp (by simp)
  · change (if hq : ∃ p' : P, ∃ x, (p' : M) = e x ∧ (q : M) = e (h x)
      then Sum.inl hq.choose else Sum.inr q) = Sum.inr q' at hq'
    by_cases hq : ∃ p' : P, ∃ x, (p' : M) = e x ∧ (q : M) = e (h x)
    · rw [dif_pos hq] at hq'
      exact absurd hq' (by simp)
    · rw [dif_neg hq] at hq'
      exact (Sum.inr.inj hq').symm

/-- A point of the first piece and a point of the second piece are glued exactly when they are
`e x` and `e (h x)` for one point `x`, if `e` and the twist `h` are injective. -/
theorem mk_inl_eq_mk_inr_iff
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (he : Injective e) (hh : Injective h) {p : P} {q : Q} :
    Quot.mk r (Sum.inl p) = Quot.mk r (Sum.inr q) ↔ ∃ x, (p : M) = e x ∧ (q : M) = e (h x) := by
  constructor
  · intro hpq
    obtain ⟨c, hc1, hc2⟩ := exists_representative hr he hh
    exact (hc2 q).1 p (by rw [← hpq, hc1])
  · rintro ⟨x, hp, hq⟩
    exact Quot.sound ((hr _ _).2 ⟨p, q, x, rfl, rfl, hp, hq⟩)

/-- The first piece sits in the glued space: no two of its points are glued to each other, if
`e` and the twist `h` are injective. -/
theorem mk_inl_injective
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (he : Injective e) (hh : Injective h) : Injective fun p : P => Quot.mk r (Sum.inl p) := by
  intro p p' hpp
  obtain ⟨c, hc1, -⟩ := exists_representative hr he hh
  have h1 := congrArg c hpp
  rw [hc1, hc1] at h1
  exact Sum.inl.inj h1

/-- The second piece sits in the glued space: no two of its points are glued to each other, if
`e` and the twist `h` are injective. -/
theorem mk_inr_injective
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (he : Injective e) (hh : Injective h) : Injective fun q : Q => Quot.mk r (Sum.inr q) := by
  intro q q' hqq
  obtain ⟨c, -, hc2⟩ := exists_representative hr he hh
  have h1 : c (Quot.mk r (Sum.inr q)) = c (Quot.mk r (Sum.inr q')) := congrArg c hqq
  rcases hcq : c (Quot.mk r (Sum.inr q)) with p | q₁
  · obtain ⟨x, hx1, hx2⟩ := (hc2 q).1 p hcq
    obtain ⟨y, hy1, hy2⟩ := (hc2 q').1 p (h1 ▸ hcq)
    have hxy : x = y := he (hx1.symm.trans hy1)
    exact Subtype.ext (by rw [hx2, hy2, hxy])
  · have h2 := (hc2 q).2 q₁ hcq
    have h3 := (hc2 q').2 q₁ (h1 ▸ hcq)
    rw [← h2, h3]

section Topological

variable [TopologicalSpace M]

open Classical in
/-- If the twist extends to a homeomorphism `T` of the second piece, the space got by gluing the
two pieces again after the twist is homeomorphic to the space `M` itself: the first piece is
kept and the second piece is put back by `T`. -/
theorem nonempty_homeomorph_quot_of_extends
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ) (hF : P ∩ Q = range e)
    (T : Q ≃ₜ Q) (hT : ∀ q : Q, ∀ x, (q : M) = e x → (T q : M) = e (h x)) :
    Nonempty (M ≃ₜ Quot r) := by
  have hmemQ : ∀ m : M, m ∉ P → m ∈ Q := fun m hm =>
    ((hPQ ▸ mem_univ m : m ∈ P ∪ Q)).resolve_left hm
  -- the map from the glued space to `M`
  let f : P ⊕ Q → M := Sum.elim Subtype.val (fun q => (T.symm q : M))
  have hf : ∀ a b, r a b → f a = f b := by
    intro a b hab
    obtain ⟨p, q, x, rfl, rfl, hp, hq⟩ := (hr a b).1 hab
    have hxQ : e x ∈ Q := (hF ▸ mem_range_self x : e x ∈ P ∩ Q).2
    have h1 : T ⟨e x, hxQ⟩ = q := Subtype.ext ((hT ⟨e x, hxQ⟩ x rfl).trans hq.symm)
    change (p : M) = (T.symm q : M)
    rw [← h1, Homeomorph.symm_apply_apply, hp]
  have hfc : Continuous f :=
    continuous_subtype_val.sumElim (continuous_subtype_val.comp T.symm.continuous)
  -- the map from `M` to the glued space
  let g : M → Quot r := fun m =>
    if hm : m ∈ P then Quot.mk r (Sum.inl ⟨m, hm⟩)
    else Quot.mk r (Sum.inr (T ⟨m, (hPQ ▸ mem_univ m : m ∈ P ∪ Q).resolve_left hm⟩))
  have hgP : ∀ p : P, g p = Quot.mk r (Sum.inl p) := fun p => dif_pos p.2
  have hgQ : ∀ q : Q, g q = Quot.mk r (Sum.inr (T q)) := by
    intro q
    by_cases hq : (q : M) ∈ P
    · obtain ⟨x, hx⟩ : (q : M) ∈ range e := hF ▸ ⟨hq, q.2⟩
      have h1 : g q = Quot.mk r (Sum.inl ⟨q, hq⟩) := dif_pos hq
      rw [h1]
      exact Quot.sound ((hr _ _).2 ⟨⟨q, hq⟩, T q, x, rfl, rfl, hx.symm, hT q x hx.symm⟩)
    · exact dif_neg hq
  have hgc : Continuous g := by
    rw [← continuousOn_univ, ← hPQ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hP hQ
    · rw [continuousOn_iff_continuous_domRestrict]
      have : P.domRestrict g = fun p : P => Quot.mk r (Sum.inl p) := funext hgP
      rw [this]
      exact continuous_quot_mk.comp continuous_inl
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Q.domRestrict g = fun q : Q => Quot.mk r (Sum.inr (T q)) := funext hgQ
      rw [this]
      exact continuous_quot_mk.comp (continuous_inr.comp T.continuous)
  refine ⟨{ toFun := g
            invFun := Quot.lift f hf
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := hgc
            continuous_invFun := continuous_quot_lift hf hfc }⟩
  · intro m
    by_cases hm : m ∈ P
    · have h1 : g m = Quot.mk r (Sum.inl ⟨m, hm⟩) := dif_pos hm
      rw [h1]
      rfl
    · have h1 : g m = Quot.mk r (Sum.inr (T ⟨m, hmemQ m hm⟩)) := dif_neg hm
      rw [h1]
      change (T.symm (T ⟨m, hmemQ m hm⟩) : M) = m
      rw [Homeomorph.symm_apply_apply]
  · rintro ⟨a⟩
    rcases a with p | q
    · exact hgP p
    · change g (T.symm q : M) = Quot.mk r (Sum.inr q)
      rw [hgQ, Homeomorph.apply_symm_apply]

/-- Gluing `P` to `Q` after a twist `h` gives the same space as gluing `Q` to `P` after the
inverse `h'` of the twist: the two pieces change places. -/
theorem nonempty_homeomorph_quot_swap {h' : S → S} {r' : Q ⊕ P → Q ⊕ P → Prop}
    (hr : ∀ a b, r a b ↔ ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : M) = e x ∧ (q : M) = e (h x))
    (hr' : ∀ a b, r' a b ↔ ∃ (q : Q) (p : P) (x : S), a = Sum.inl q ∧ b = Sum.inr p ∧
      (q : M) = e x ∧ (p : M) = e (h' x))
    (h1 : ∀ x, h' (h x) = x) (h2 : ∀ x, h (h' x) = x) :
    Nonempty (Quot r ≃ₜ Quot r') := by
  have hf : ∀ a b, r a b → Quot.mk r' a.swap = Quot.mk r' b.swap := by
    intro a b hab
    obtain ⟨p, q, x, rfl, rfl, hp, hq⟩ := (hr a b).1 hab
    exact (Quot.sound ((hr' _ _).2 ⟨q, p, h x, rfl, rfl, hq, by rw [h1, hp]⟩)).symm
  have hg : ∀ a b, r' a b → Quot.mk r a.swap = Quot.mk r b.swap := by
    intro a b hab
    obtain ⟨q, p, x, rfl, rfl, hq, hp⟩ := (hr' a b).1 hab
    exact (Quot.sound ((hr _ _).2 ⟨p, q, h' x, rfl, rfl, hp, by rw [h2, hq]⟩)).symm
  exact ⟨{
    toFun := Quot.lift (fun a => Quot.mk r' a.swap) hf
    invFun := Quot.lift (fun a => Quot.mk r a.swap) hg
    left_inv := fun c => Quot.inductionOn c fun a => by simp
    right_inv := fun c => Quot.inductionOn c fun a => by simp
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_sum_swap)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_sum_swap) }⟩

end Topological

/-! ### The product of a space with the line, cut along the slice at height zero -/

section Product

/-- The two halves cover the product `S × ℝ`. -/
theorem lower_union_upper : {p : S × ℝ | p.2 ≤ 0} ∪ {p : S × ℝ | 0 ≤ p.2} = univ :=
  eq_univ_of_forall fun p => le_total p.2 0

/-- The two halves of the product `S × ℝ` meet in the slice at height zero. -/
theorem lower_inter_upper :
    {p : S × ℝ | p.2 ≤ 0} ∩ {p : S × ℝ | 0 ≤ p.2} = range fun s : S => (s, (0 : ℝ)) := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, Prod.ext rfl (le_antisymm h2 h1)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩

variable [TopologicalSpace S]

/-- The lower half `S × (-∞, 0]` of the product `S × ℝ` is closed. -/
theorem isClosed_lower : IsClosed {p : S × ℝ | p.2 ≤ 0} :=
  isClosed_le continuous_snd continuous_const

/-- The upper half `S × [0, ∞)` of the product `S × ℝ` is closed. -/
theorem isClosed_upper : IsClosed {p : S × ℝ | 0 ≤ p.2} :=
  isClosed_le continuous_const continuous_snd

/-- The slice at height zero is an embedding of `S` into the product `S × ℝ`. -/
theorem isEmbedding_slice : IsEmbedding fun s : S => (s, (0 : ℝ)) :=
  isEmbedding_prodMkLeft (0 : ℝ)

/-- Every point of the slice at height zero is a limit of points of the lower half of the product
`S × ℝ` outside the slice. -/
theorem range_subset_closure_lower_diff :
    (range fun s : S => (s, (0 : ℝ))) ⊆
      closure ({p : S × ℝ | p.2 ≤ 0} \ range fun s : S => (s, (0 : ℝ))) := by
  have h1 : {p : S × ℝ | p.2 ≤ 0} \ (range fun s : S => (s, (0 : ℝ))) = univ ×ˢ Iio (0 : ℝ) := by
    ext p
    constructor
    · rintro ⟨hp, hp'⟩
      exact ⟨mem_univ _, lt_of_le_of_ne hp fun h0 => hp' ⟨p.1, Prod.ext rfl h0.symm⟩⟩
    · rintro ⟨-, hp⟩
      have hp' : p.2 < 0 := hp
      exact ⟨le_of_lt hp', fun ⟨s', hs'⟩ => (ne_of_lt hp') (congrArg Prod.snd hs').symm⟩
  rintro _ ⟨s, rfl⟩
  rw [h1, closure_prod_eq, closure_univ, closure_Iio]
  exact ⟨mem_univ _, le_refl (0 : ℝ)⟩

/-- Every point of the slice at height zero is a limit of points of the upper half of the product
`S × ℝ` outside the slice. -/
theorem range_subset_closure_upper_diff :
    (range fun s : S => (s, (0 : ℝ))) ⊆
      closure ({p : S × ℝ | 0 ≤ p.2} \ range fun s : S => (s, (0 : ℝ))) := by
  have h1 : {p : S × ℝ | 0 ≤ p.2} \ (range fun s : S => (s, (0 : ℝ))) = univ ×ˢ Ioi (0 : ℝ) := by
    ext p
    constructor
    · rintro ⟨hp, hp'⟩
      exact ⟨mem_univ _, lt_of_le_of_ne hp fun h0 => hp' ⟨p.1, Prod.ext rfl h0⟩⟩
    · rintro ⟨-, hp⟩
      have hp' : 0 < p.2 := hp
      exact ⟨le_of_lt hp', fun ⟨s', hs'⟩ => (ne_of_gt hp') (congrArg Prod.snd hs').symm⟩
  rintro _ ⟨s, rfl⟩
  rw [h1, closure_prod_eq, closure_univ, closure_Ioi]
  exact ⟨mem_univ _, le_refl (0 : ℝ)⟩

/-- Cut the product `S × ℝ` along the slice at height zero and glue the two halves again after
a twist by a homeomorphism `h` of `S`: the space obtained is homeomorphic to `S × ℝ`, because
the twist extends over the upper half as `h` at every height. -/
theorem nonempty_homeomorph_prod_real (h : S ≃ₜ S)
    {r : ({p : S × ℝ | p.2 ≤ 0} : Set (S × ℝ)) ⊕ ({p : S × ℝ | 0 ≤ p.2} : Set (S × ℝ)) →
      ({p : S × ℝ | p.2 ≤ 0} : Set (S × ℝ)) ⊕ ({p : S × ℝ | 0 ≤ p.2} : Set (S × ℝ)) → Prop}
    (hr : ∀ a b, r a b ↔ ∃ (p : ({p : S × ℝ | p.2 ≤ 0} : Set (S × ℝ)))
      (q : ({p : S × ℝ | 0 ≤ p.2} : Set (S × ℝ))) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧
      (p : S × ℝ) = (x, (0 : ℝ)) ∧ (q : S × ℝ) = (h x, (0 : ℝ))) :
    Nonempty (S × ℝ ≃ₜ Quot r) := by
  refine nonempty_homeomorph_quot_of_extends (e := fun s : S => (s, (0 : ℝ))) (h := h) hr
    isClosed_lower isClosed_upper lower_union_upper lower_inter_upper
    ((h.prodCongr (Homeomorph.refl ℝ)).subtype fun p => Iff.rfl) ?_
  intro q x hq
  change ((h (q : S × ℝ).1, (q : S × ℝ).2) : S × ℝ) = (h x, (0 : ℝ))
  rw [hq]

end Product

end Manifold3.GluePieces
