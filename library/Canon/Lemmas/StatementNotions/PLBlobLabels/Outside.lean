/-
Fields outside the twigs as fields on the complement.
-/
import Canon.StatementNotions.PLBlobLabels

/-!
# Fields outside the twigs

A field outside the twigs of a configuration of blobs is a field on the closure of the complement of
the twigs, together with its values on the boundaries of the twigs.  The closure need not be a
manifold, so the field is given by its restriction to the manifolds into which the closure is cut.

## Main results

* `PLBlob.SystemOfFields.IsCut.exists_hasSummand`: all twigs are summands of the first stage of one
  gluing decomposition.
* `PLBlob.SystemOfFields.exists_rest`: the closure of the complement of the twigs is the image of
  the rest of this stage.
* `PLBlob.SystemOfFields.outside_eq_outside_iff`: equality of fields outside the twigs.
* `PLBlob.SystemOfFields.outside_eq_outside_iff_of_restricts`: the case in which the closure of the
  complement is a manifold.
-/

open Set Function PLTopology

namespace PLBlob.SystemOfFields

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {Q : Finset (Blob X)}

/-- The twigs of a configuration along which a field splits are **summands** of the first stage of a
gluing decomposition along which the field splits. -/
theorem IsCut.exists_hasSummand {x : S.Field X} (hx : S.IsCut Q x) :
    ∃ (M : Manifold (k + 1)) (s : GluingSequence M X) (m : S.Field M), S.Splits s x m ∧
      ∀ t, Minimal (· ∈ Q) t → s.HasSummand t.map := by
  classical
  suffices h : ∀ A : Finset (Blob X), (∀ t ∈ A, Minimal (· ∈ Q) t) →
      ∃ (M : Manifold (k + 1)) (s : GluingSequence M X) (m : S.Field M), S.Splits s x m ∧
        (∀ t ∈ A, s.HasSummand t.map) ∧ ∀ b ∈ Q, s.HasPart b.map by
    obtain ⟨M, s, m, hm, hA, -⟩ := h {t ∈ Q | Minimal (· ∈ Q) t} fun t ht =>
      (Finset.mem_filter.1 ht).2
    exact ⟨M, s, m, hm, fun t ht => hA t (Finset.mem_filter.2 ⟨ht.1, ht⟩)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨M, s, m, hm, hQ⟩ := hx
    exact fun _ => ⟨M, s, m, hm, by simp, hQ⟩
  | insert a A haA ih =>
    intro hA
    have ha := hA a (Finset.mem_insert_self a A)
    obtain ⟨M, s, m, hm, hs, hQ⟩ := ih fun t ht => hA t (Finset.mem_insert_of_mem ht)
    obtain ⟨c⟩ := exists_coarsening (hQ a ha.1)
    obtain ⟨m', -, -, -, hm', -⟩ := c.splits S hm
    refine ⟨_, c.rest, m', hm', fun t ht => ?_, fun b hb => ?_⟩
    · obtain rfl | ht := Finset.mem_insert.1 ht
      · exact ⟨_, c.i, c.j, c.isSum, c.rest_comp_i⟩
      obtain ⟨R, i, j, hij, hi⟩ := hs t ht
      obtain hr | hr := c.isSum_source.subset_or_subset hij.isPL_left.continuous
      · obtain ⟨R', d, d', hd, hdi⟩ := c.isSum_source.exists_lift hij hr
        have := ha.eq_of_le (hA t (Finset.mem_insert_of_mem ht)).1 (c.le_of_comp_eq hi hd hdi)
        exact absurd (this ▸ ht) haA
      · obtain ⟨R', d, d', hd, hdi⟩ := (IsSum.symm c.isSum_source).exists_lift hij hr
        obtain ⟨R'', e, he⟩ := (IsSum.symm c.isSum).exists_comp hd
        refine ⟨R'', c.j ∘ d, e, he, ?_⟩
        rw [← hi, ← hdi]
        exact funext fun y => c.rest_j (d y)
    · obtain ⟨d, hd, hdb⟩ | h := c.parts b.map (hQ b hb)
      · obtain rfl := ha.eq_of_le hb ⟨d, ⟨_, _, hd⟩, hdb⟩
        exact .first c.isSum c.rest_comp_i
      · exact h

private theorem finite_twig : Finite (Twig Q) :=
  (Q.finite_toSet.subset fun t (ht : Minimal (· ∈ Q) t) => ht.1).to_subtype

/-- **The rest of the manifold.**  Let all twigs be summands of the first stage of a gluing
decomposition.  Then the closure of the complement of the twigs is the image of the rest of this
stage. -/
theorem exists_rest {M : Manifold (k + 1)} {s : GluingSequence M X}
    {R : Twig Q → Manifold (k + 1)} {i : ∀ t : Twig Q, t.1.ball → M} {j : ∀ t, R t → M}
    (hij : ∀ t, Manifold.IsSum (i t) (j t)) (hi : ∀ t, s.proj ∘ i t = t.1.map) :
    ∃ (L L' : Manifold (k + 1)) (d : L → M) (d' : L' → M), Manifold.IsSum d d' ∧
      range d = (⋃ t, range (i t))ᶜ ∧
        range (s.proj ∘ d) = closure (⋃ t : Twig Q, range t.1.map)ᶜ := by
  have := finite_twig (Q := Q)
  have hV : IsClopen (⋃ t, range (i t))ᶜ :=
    (isClopen_iUnion_of_finite fun t => (hij t).isClopen_range).compl
  obtain ⟨L, d, hd⟩ := exists_isPiece_of_isClopen M hV
  obtain ⟨L', d', hd'⟩ := Manifold.exists_isSum hd.isPL hd.injective (hd.range_eq ▸ hV)
  refine ⟨L, L', d, d', hd', hd.range_eq, ?_⟩
  have h : range d' = ⋃ t, range (i t) := by
    rw [← hd'.isCompl_range.compl_eq, hd.range_eq, compl_compl]
  rw [s.range_comp_right (IsSum.symm hd'), range_comp, h, image_iUnion]
  simp only [← range_comp, hi]

section cover

variable {M : Manifold (k + 1)} {f : M → X} {m : S.Field M} {y : S.Field X}

/-- The field `y` pulls back along `f` to `m` on all summands that lie in `U`. -/
private def RestrictsOn (f : M → X) (m : S.Field M) (y : S.Field X) (U : Set M) : Prop :=
  ∀ ⦃N R : Manifold (k + 1)⦄ ⦃a : N → M⦄ ⦃b : R → M⦄, Manifold.IsSum a b → range a ⊆ U →
    ∀ ⦃w⦄, S.Restricts a m w → S.Restricts (f ∘ a) y w

private theorem RestrictsOn.range {B R : Manifold (k + 1)} {i : B → M} {j : R → M}
    (hij : Manifold.IsSum i j) {e : S.Field B} (hm : S.Restricts i m e)
    (hy : S.Restricts (f ∘ i) y e) : RestrictsOn f m y (range i) := by
  intro N R a b hab hr w hw
  obtain ⟨R', d, d', hd, rfl⟩ := hij.exists_lift hab hr
  exact S.restricts_comp (f := f ∘ i) hy (S.restricts_of_comp (f := i) hd.isPL_left hm hw)

private theorem RestrictsOn.union {U V W : Set M} (hU : RestrictsOn f m y U) (hUc : IsClopen U)
    (hV : RestrictsOn f m y V) (hW : W ⊆ U ∪ V) : RestrictsOn f m y W := by
  intro N R a b hab hr w hw
  have hc := hUc.preimage hab.isPL_left.continuous
  obtain ⟨N₁, a₁, h₁⟩ := exists_isPiece_of_isClopen N hc
  obtain ⟨N₂, a₂, h₂⟩ := exists_isPiece_of_isClopen N hc.compl
  have h : Manifold.IsSum a₁ a₂ := ⟨h₁.isPL, h₂.isPL, h₁.injective, h₂.injective, by
    rw [h₁.range_eq, h₂.range_eq]
    exact isCompl_compl⟩
  obtain ⟨R₁, b₁, hb₁⟩ := hab.exists_comp h
  obtain ⟨R₂, b₂, hb₂⟩ := hab.exists_comp (IsSum.symm h)
  refine S.restricts_sum h (S.restricts_left h w) (S.restricts_right h w)
    (hU hb₁ ?_ (S.restricts_comp hw (S.restricts_left h w)))
    (hV hb₂ ?_ (S.restricts_comp hw (S.restricts_right h w)))
  · rintro _ ⟨z, rfl⟩
    exact h₁.range_eq.subset (mem_range_self z)
  · rintro _ ⟨z, rfl⟩
    exact (hW (hr (mem_range_self (a₂ z)))).resolve_left (h₂.range_eq.subset (mem_range_self z))

private theorem RestrictsOn.restricts (h : RestrictsOn f m y univ) : S.Restricts f y m := by
  obtain ⟨R, b, hb⟩ := Manifold.exists_isSum (X := M) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  exact h hb (subset_univ _) (S.restricts_id m)

end cover

end PLBlob.SystemOfFields

namespace PLBlob.SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {Q : Finset (Blob X)}
  {C : Set (S.Field X.boundary)} {x y : CutField C Q}

/-- The fields have the same values on the boundaries of the twigs and the same restrictions to the
closure of the complement of the twigs, however it is cut into manifolds. -/
private def AgreeOutside (x y : CutField C Q) : Prop :=
  (∀ t, Minimal (· ∈ Q) t → S.bd (S.restrict t x.1) = S.bd (S.restrict t y.1)) ∧
    ∀ (Z : Manifold (n + 1)) (p : Z → X) (z : S.Field Z), IsPart p →
      range p = closure (⋃ t : Twig Q, range t.1.map)ᶜ → (S.Restricts p x.1 z ↔ S.Restricts p y.1 z)

private theorem agreeOutside_of_eq (h : outside x = outside y) : AgreeOutside x y := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel x y h =>
    obtain ⟨t, e, h⟩ := h
    refine ⟨fun a ha => h ▸ (x.2.1.bd_restrict_replace t.2 ha.1 e).symm, fun Z p z hp hr => ?_⟩
    by_cases he : S.bd (S.restrict t.1 x.1) = S.bd e
    swap
    · rw [h, x.2.1.replace_of_ne t.2.1 he]
    -- both fields are glued from the same field on the rest of the manifold
    obtain ⟨M, s, m, hm, hs⟩ := x.2.1.exists_hasSummand
    choose R i j hij hi using fun t : Twig Q => hs t.1 t.2
    obtain ⟨L, L', d, d', hd, hdr, hdp⟩ := exists_rest hij hi
    obtain ⟨x', m', hm', hie, hb, r, hr₁, hr₂⟩ :=
      exists_change (hij t) (hi t) hm (x.2.1.restricts t.2.1) he
    have hy : y.1 = x' := h.trans (replace_eq
      ⟨R t, M, i t, j t, s, m, m', hij t, hi t, hm, hm', hb, r, hr₁, hr₂⟩
        (hi t ▸ S.restricts_comp hm'.restricts_proj hie))
    have h1 := S.restricts_left hd m
    have h2 : S.Restricts d m' (S.sumEquiv hd m).1 := by
      refine restricts_of_injective (hij t).isPL_right (hij t).injective_right hd.isPL_left ?_ hr₁
        hr₂ h1
      rintro _ ⟨u, rfl⟩
      exact (IsSum.exists_left_or_right (hij t) (d u)).resolve_left fun ⟨w, hw⟩ =>
        hdr.subset (mem_range_self u) (mem_iUnion.2 ⟨t, w, hw⟩)
    have h1 := S.restricts_comp hm.restricts_proj h1
    have h2 := S.restricts_comp hm'.restricts_proj h2
    rw [hy]
    exact ⟨S.restricts_of_range_eq hp.injOn (hr.trans hdp.symm) h1 h2,
      S.restricts_of_range_eq hp.injOn (hr.trans hdp.symm) h2 h1⟩
  | refl x => exact ⟨fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩
  | symm x y _ ih =>
    exact ⟨fun t ht => (ih.1 t ht).symm, fun Z p z hp hr => (ih.2 Z p z hp hr).symm⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨fun t ht => (ih.1 t ht).trans (ih'.1 t ht), fun Z p z hp hr =>
      (ih.2 Z p z hp hr).trans (ih'.2 Z p z hp hr)⟩

/-- Without a change outside the twigs, the restrictions to the twigs can be replaced by those of
another field with the same values on the boundaries of the twigs. -/
theorem exists_outside_eq_restrict_eq
    (h : ∀ t, Minimal (· ∈ Q) t → S.bd (S.restrict t x.1) = S.bd (S.restrict t y.1)) :
    ∃ x' : CutField C Q, outside x = outside x' ∧
      ∀ t, Minimal (· ∈ Q) t → S.restrict t x'.1 = S.restrict t y.1 := by
  classical
  suffices h : ∀ A : Finset (Blob X), (∀ t ∈ A, Minimal (· ∈ Q) t) →
      ∃ x' : CutField C Q, outside x = outside x' ∧
        ∀ t ∈ A, S.restrict t x'.1 = S.restrict t y.1 by
    obtain ⟨x', hx', hA⟩ := h {t ∈ Q | Minimal (· ∈ Q) t} fun t ht => (Finset.mem_filter.1 ht).2
    exact ⟨x', hx', fun t ht => hA t (Finset.mem_filter.2 ⟨ht.1, ht⟩)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨x, rfl, by simp⟩
  | insert a A haA ih =>
    intro hA
    have ha := hA a (Finset.mem_insert_self a A)
    obtain ⟨x', hx', hA'⟩ := ih fun t ht => hA t (Finset.mem_insert_of_mem ht)
    refine ⟨⟨S.replace a (S.restrict a y.1) x'.1, x'.2.1.replace ha _,
      (S.bd_replace a _ _).symm ▸ x'.2.2⟩, hx'.trans (Quot.sound ⟨⟨a, ha⟩, _, rfl⟩), fun t ht => ?_⟩
    obtain rfl | ht' := Finset.mem_insert.1 ht
    · exact x'.2.1.restrict_replace_self ha (((agreeOutside_of_eq hx').1 t ha).symm.trans (h t ha))
    · exact (x'.2.1.restrict_replace ha (hA t ht).1
        (fun hat => haA ((hA t ht).eq_of_le ha.1 hat ▸ ht')) _).trans (hA' t ht')

/-- **Fields outside the twigs.**  Two fields that split along the configuration `Q` give the same
field outside the twigs exactly when they have the same values on the boundaries of the twigs and
the same restriction to the closure of the complement of the twigs, however this closure is cut into
manifolds. -/
theorem outside_eq_outside_iff :
    outside x = outside y ↔
      (∀ t, Minimal (· ∈ Q) t → S.bd (S.restrict t x.1) = S.bd (S.restrict t y.1)) ∧
        ∀ (Z : Manifold (n + 1)) (p : Z → X) (z : S.Field Z), IsPart p →
          range p = closure (⋃ t : Twig Q, range t.1.map)ᶜ →
            (S.Restricts p x.1 z ↔ S.Restricts p y.1 z) := by
  classical
  refine ⟨agreeOutside_of_eq, fun ⟨hb, hr⟩ => ?_⟩
  obtain ⟨x', hx', hA⟩ := exists_outside_eq_restrict_eq hb
  rw [hx']
  obtain ⟨M, s, m, hm, hs⟩ := x'.2.1.exists_hasSummand
  choose R i j hij hi using fun t : Twig Q => hs t.1 t.2
  have := finite_twig (Q := Q)
  have := Fintype.ofFinite (Twig Q)
  -- `y` is glued from the same field as `x'`, on the rest and on every twig
  have hrest : RestrictsOn s.proj m y.1 (⋃ t, range (i t))ᶜ := by
    obtain ⟨L, L', d, d', hd, hdr, hp⟩ := exists_rest hij hi
    have hd₁ := S.restricts_left hd m
    have hpart : IsPart (s.proj ∘ d) := ⟨M, s, .first hd rfl⟩
    rw [← hdr]
    exact .range hd hd₁ ((hr _ _ _ hpart hp).1 (((agreeOutside_of_eq hx').2 _ _ _ hpart hp).2
      (S.restricts_comp hm.restricts_proj hd₁)))
  have htwig : ∀ t, RestrictsOn s.proj m y.1 (range (i t)) := fun t =>
    .range (hij t) (S.restricts_of_comp (hij t).isPL_left hm.restricts_proj
      (hi t ▸ x'.2.1.restricts t.2.1)) (hA t.1 t.2 ▸ hi t ▸ y.2.1.restricts t.2.1)
  have key : ∀ A : Finset (Twig Q),
      RestrictsOn s.proj m y.1 ((⋃ t, range (i t))ᶜ ∪ ⋃ t ∈ A, range (i t)) := fun A => by
    induction A using Finset.induction_on with
    | empty => simpa using hrest
    | insert a A _ ih =>
      refine (htwig a).union (hij a).isClopen_range ih ?_
      rw [Finset.set_biUnion_insert, union_left_comm]
  have huniv := key Finset.univ
  simp only [Finset.mem_univ, iUnion_true, compl_union_self] at huniv
  exact congrArg outside (Subtype.ext (hm.eq_of_restricts huniv.restricts).symm)

/-- If the closure of the complement of the twigs is a manifold `W` to which the fields restrict,
then a field outside the twigs consists of a field on `W` and its values on the boundaries of the
twigs. -/
theorem outside_eq_outside_iff_of_restricts {W : Manifold (n + 1)} {p : W → X} (hp : IsPart p)
    (hr : range p = closure (⋃ t : Twig Q, range t.1.map)ᶜ) {w w' : S.Field W}
    (hx : S.Restricts p x.1 w) (hy : S.Restricts p y.1 w') :
    outside x = outside y ↔
      (∀ t, Minimal (· ∈ Q) t → S.bd (S.restrict t x.1) = S.bd (S.restrict t y.1)) ∧ w = w' := by
  rw [outside_eq_outside_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · exact S.restricts_unique ((h W p w hp hr).1 hx) hy
  · rintro rfl Z q z hq hqr
    exact ⟨S.restricts_of_range_eq hq.injOn (hqr.trans hr.symm) hx hy,
      S.restricts_of_range_eq hq.injOn (hqr.trans hr.symm) hy hx⟩

end PLBlob.SystemOfFields
