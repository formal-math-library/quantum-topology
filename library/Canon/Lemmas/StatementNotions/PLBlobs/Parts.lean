import Canon.Lemmas.StatementNotions.PLBlobs.Fields

/-!
# Parts of parts

A map to a part of a manifold is determined by its composite with the inclusion, if it maps interior
points to interior points.  Fields that agree outside a part, and on the part outside a smaller one,
agree outside the smaller one.

## Main results

* `PLBlob.IsPart.eq_of_comp_eq`: maps to a part.
* `PLBlob.SystemOfFields.SameOutside.comp`, `PLBlob.SystemOfFields.SameOutside.of_comp`: fields that
  agree outside a part of a part.
-/

open Set Function PLTopology

namespace PLBlob

variable {n k : ℕ}

/-- Parts may be reparametrised. -/
theorem _root_.PLTopology.hasPart_comp_homeo {M W : Manifold k} {s : GluingSequence M W}
    {B B' : Manifold k} {p : B → W} (hp : s.HasPart p) (e : B'.Homeo B) : s.HasPart (p ∘ e) := by
  have key {M W : Manifold k} {h : GluingSequence M W} {p : B → W} (hp : h.HasSummand p) :
      h.HasSummand (p ∘ e) := by
    obtain ⟨R, i, j, hij, rfl⟩ := hp
    exact ⟨R, i ∘ e, j, ⟨hij.isPL_left.comp e.isPL, hij.isPL_right, hij.injective_left.comp
      (EquivLike.injective e), hij.injective_right, by
        rw [(EquivLike.surjective e).range_comp]
        exact hij.isCompl_range⟩, rfl⟩
  induction s with
  | homeo _ => exact key hp
  | glue _ _ ih => exact hp.imp key fun hp => ih hp e key

namespace IsPart

variable {P D W : Manifold k} {p : D → W} (hp : IsPart p)
include hp

/-- Interior points of a part are not identified with other points. -/
theorem eq_of_apply_eq {x y : D} (hx : x ∉ D.rim) (h : p x = p y) : x = y := by
  obtain ⟨M, s, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  refine c.isSum.injective_left (c.rest.eq_of_proj_eq (fun h' => hx (c.isSum.mem_rim h')) ?_)
  rwa [c.rest_i, c.rest_i]

/-- A map to a part is determined by its composite with the inclusion. -/
theorem eq_of_comp_eq {t t' : P → D} (ht : IsPart t) (ht' : Continuous t') (h : p ∘ t = p ∘ t') :
    t = t' :=
  ht.isPL.continuous.ext_on P.dense_compl_rim ht' fun x hx =>
    hp.eq_of_apply_eq (fun h' => hx (ht.mem_rim h')) (congrFun h x)

end IsPart

namespace SystemOfFields

variable {S : SystemOfFields n} {D L X : Manifold (k + 1)} {p : D → X} {x x' : S.Field X}
  {d d' : S.Field D}

theorem SameOutside.comp_homeo (h : S.SameOutside p x x') (e : L.Homeo D) :
    S.SameOutside (p ∘ e) x x' := by
  obtain ⟨R, M, i, j, s, m, m', hij, rfl, h⟩ := h
  exact ⟨R, M, i ∘ e, j, s, m, m', ⟨hij.isPL_left.comp e.isPL, hij.isPL_right,
    hij.injective_left.comp (EquivLike.injective e), hij.injective_right, by
      rw [(EquivLike.surjective e).range_comp]
      exact hij.isCompl_range⟩, rfl, h⟩

/-- Fields that agree outside a part, and on the part outside a smaller one, agree outside the
smaller one. -/
theorem SameOutside.comp (h : S.SameOutside p x x') (hd : S.Restricts p x d)
    (hd' : S.Restricts p x' d') {i : L → D} (hi : S.SameOutside i d d') :
    S.SameOutside (p ∘ i) x x' := by
  obtain ⟨R, M, a, b, s, m, m', hab, rfl, hm, hm', hb, r, hr, hr'⟩ := h
  obtain ⟨R₁, M₁, a₁, b₁, s₁, m₁, m₁', hab₁, rfl, hm₁, hm₁', hb₁, r₁, hr₁, hr₁'⟩ := hi
  obtain ⟨M₂, a₂, b₂, s₂, hab₂, hs₂, -, -, -, hS⟩ := exists_refinement s₁ hab s
  have ha := hab.isPL_left
  obtain ⟨m₂, hm₂, ham, hbm⟩ := hS S hm (S.restricts_of_comp ha hm.restricts_proj hd) hm₁
  obtain ⟨m₂', hm₂', ham', hbm'⟩ := hS S hm' (S.restricts_of_comp ha hm'.restricts_proj hd') hm₁'
  have h1 : s₂.proj ∘ a₂ ∘ a₁ = (s.proj ∘ a) ∘ s₁.proj ∘ a₁ := funext fun y => hs₂ _
  exact h1 ▸ sameOutside_of_summands (IsSum.symm hab₂) hab₁ hm₂ hm₂'
    (S.bd_eq_of_summands hab₂ ham ham' (hbm r hr) (hbm' r hr') hb₁ rfl) (hbm r hr) (hbm' r hr')
      (S.restricts_comp ham hr₁) (S.restricts_comp ham' hr₁')

/-- Fields that agree outside a connected part agree outside every part that contains it, and on
this part they agree outside the smaller one, if one of them splits along both parts. -/
theorem SameOutside.of_comp [PreconnectedSpace L] [Nonempty L] {i : L → D}
    (h : S.SameOutside (p ∘ i) x x') (hi : IsPart i) {R M : Manifold (k + 1)} {a : L → M}
    {b : R → M} (hab : Manifold.IsSum a b) {s : GluingSequence M X} (ha : s.proj ∘ a = p ∘ i)
    (hp : s.HasPart p) {m : S.Field M} (hm : S.Splits s x m) :
    S.SameOutside p x x' ∧
      ∀ {d d'}, S.Restricts p x d → S.Restricts p x' d' → S.SameOutside i d d' := by
  have hp' : IsPart p := ⟨M, s, hp⟩
  obtain ⟨m', hm', hb, hr⟩ := h.exists_splits hab ha hm
  replace hr := hr _ (S.restricts_right hab m)
  obtain ⟨c⟩ := exists_coarsening hp
  obtain ⟨R', e, e', he, hea⟩ := (c.exists_lift_or_subset hab).resolve_right fun hs => by
    obtain ⟨y, hy⟩ := L.dense_compl_rim.nonempty
    rw [ha] at hs
    exact (hp'.comp hi).notMem_closure hy (hs (mem_range_self (i y)))
  refine ⟨c.sameOutside hm hm' hb fun r hr' => restricts_of_injective hab.isPL_right
    hab.injective_right c.isSum_source.isPL_right ?_ (S.restricts_right hab m) hr hr',
    fun hd hd' => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (IsSum.exists_left_or_right hab (c.b z)).resolve_left fun ⟨w, hw⟩ =>
      IsSum.left_ne_right c.isSum_source (e w) z ((congrFun hea w).trans hw)
  · obtain rfl : i = c.first.proj ∘ e := hp'.eq_of_comp_eq hi
      (c.first.isPL_proj.comp he.isPL_left).continuous (by
        rw [← ha, ← hea]
        exact funext fun y => c.proj_a (e y))
    exact c.sameOutside_inner hab he hea hm hm' hb (S.restricts_right hab m) hr hd hd'

end SystemOfFields

end PLBlob
