import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening
import Canon.Lemmas.StatementNotions.PLBlobs.PartsAsSubsets

/-!
# Changing a field on a part of a manifold

A field that is glued along a gluing decomposition can be glued again after a change that keeps the
boundary value.  A field is determined by its restriction to a part and by its restriction to the
rest of the manifold, however the rest is cut into manifolds.

## Main results

* `PLBlob.SystemOfFields.exists_splits`: fields with the same boundary value can be glued.
* `PLBlob.SystemOfFields.SameOutside.restricts`, `PLBlob.SystemOfFields.SameOutside.eq`: fields that
  agree outside a part.
* `PLBlob.Coarsening.bd_eq`: boundary values on bigger parts.
-/

open Set Function PLTopology

namespace PLBlob

variable {k n : ℕ}

namespace SystemOfFields

variable (S : SystemOfFields n)

theorem restricts_incl_comp_iff {X : Manifold (k + 1)} {l : ℕ} {N : Manifold l}
    {f : N → X.boundary} (hf : IsPL f) {x : S.Field X} {y : S.Field N} :
    S.Restricts (X.incl ∘ f) x y ↔ S.Restricts f (S.bd x) y :=
  ⟨S.restricts_of_comp hf (S.restricts_bd x), S.restricts_comp (S.restricts_bd x)⟩

/-- The boundary value of a glued field depends only on the boundary value of the field that is
glued. -/
theorem bd_eq_of_restricts_proj {X Z : Manifold (k + 1)} (g : Gluing X Z) {z z' : S.Field Z}
    {x x' : S.Field X} (h : S.Restricts g.proj z x) (h' : S.Restricts g.proj z' x')
    (hx : S.bd x = S.bd x') : S.bd z = S.bd z' :=
  (S.restricts_incl_iff.1 (S.restricts_boundary_glue g h h' (hx ▸ S.restricts_bd x)
    (S.restricts_bd x') (S.restricts_bd z))).symm

/-- A field with the same boundary value as one that can be glued can be glued. -/
theorem exists_splits : ∀ {k : ℕ} {M W : Manifold (k + 1)} (h : GluingSequence M W) {w : S.Field W}
    {m m' : S.Field M}, S.Splits h w m → S.bd m = S.bd m' →
      ∃ w', S.Splits h w' m' ∧ S.bd w = S.bd w'
  | _, _, _, .homeo e, w, m, m', hm, hb => by
    refine ⟨S.map e m', S.restricts_map e m', ?_⟩
    rw [← S.restricts_homeo_iff.1 hm, S.bd_map, S.bd_map, hb]
  | _, _, _, .glue g h, w, m, m', hm, hb => by
    obtain ⟨z, hz, hm⟩ := hm
    obtain ⟨y, hy, hy'⟩ := (S.exists_restricts_proj_iff g m).1 ⟨z, hm⟩
    rw [S.restricts_incl_comp_iff g.isPL_fst, hb, ← S.restricts_incl_comp_iff g.isPL_fst] at hy
    rw [S.restricts_incl_comp_iff g.isPL_snd, hb, ← S.restricts_incl_comp_iff g.isPL_snd] at hy'
    obtain ⟨z', hz'⟩ := S.exists_glue g m' y hy hy'
    obtain ⟨w', hw', hww'⟩ := exists_splits h hz (S.bd_eq_of_restricts_proj g hm hz' hb)
    exact ⟨w', ⟨z', hw', hz'⟩, hww'⟩

theorem Splits.restricts_proj {S : SystemOfFields n} {M W : Manifold k} {h : GluingSequence M W}
    {w : S.Field W} {m : S.Field M} (hm : S.Splits h w m) : S.Restricts h.proj w m := by
  induction h with
  | homeo e => exact hm
  | glue g h ih =>
    obtain ⟨z, hz, hm⟩ := hm
    exact S.restricts_comp (ih hz) hm

/-- The field glued from a field is unique. -/
theorem Splits.eq {S : SystemOfFields n} {M W : Manifold k} {h : GluingSequence M W}
    {w w' : S.Field W} {m : S.Field M} (hm : S.Splits h w m) (hm' : S.Splits h w' m) : w = w' :=
  hm'.eq_of_restricts hm.restricts_proj

section summand

variable {A B M : Manifold (k + 1)} {a : A → M} {b : B → M} (h : Manifold.IsSum a b)
include h

theorem restricts_boundaryLeft {m : S.Field M} {d : S.Field A} (hd : S.Restricts a m d) :
    S.Restricts (IsSum.boundaryLeft h) (S.bd m) (S.bd d) := by
  have := S.restricts_comp hd (S.restricts_bd d)
  exact S.restricts_of_comp h.boundary.isPL_left (S.restricts_bd m) this

/-- The boundary value of a field on a summand. -/
theorem bd_eq_of_restricts_summand {m m' : S.Field M} {d d' : S.Field A} (hd : S.Restricts a m d)
    (hd' : S.Restricts a m' d') (hm : S.bd m = S.bd m') : S.bd d = S.bd d' :=
  S.restricts_unique (S.restricts_boundaryLeft h hd) (hm ▸ S.restricts_boundaryLeft h hd')

/-- The boundary value of a field on a disjoint union. -/
theorem bd_eq_of_summands {m m' : S.Field M} {d d' : S.Field A} {r r' : S.Field B}
    (hd : S.Restricts a m d) (hd' : S.Restricts a m' d') (hr : S.Restricts b m r)
    (hr' : S.Restricts b m' r') (hdd : S.bd d = S.bd d') (hrr : S.bd r = S.bd r') :
    S.bd m = S.bd m' :=
  S.eq_of_restricts_summands h.boundary (S.restricts_boundaryLeft h hd)
    (S.restricts_boundaryLeft (IsSum.symm h) hr) (hdd ▸ S.restricts_boundaryLeft h hd')
    (hrr ▸ S.restricts_boundaryLeft (IsSum.symm h) hr')

end summand

variable {S} {D W : Manifold (k + 1)} {p : D → W} {x x' x'' : S.Field W} {d d' : S.Field D}

theorem SameOutside.symm (h : S.SameOutside p x x') : S.SameOutside p x' x := by
  obtain ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hb, r, hr, hr'⟩ := h
  exact ⟨R, M, i, j, h, m', m, hij, hi, hm', hm, hb.symm, r, hr', hr⟩

/-- The boundary value on a part is the same for fields that agree outside it. -/
theorem SameOutside.bd_eq_restrict (h : S.SameOutside p x x') (hd : S.Restricts p x d)
    (hd' : S.Restricts p x' d') : S.bd d = S.bd d' := by
  obtain ⟨R, M, i, j, s, m, m', hij, rfl, hm, hm', hb, -⟩ := h
  exact S.bd_eq_of_restricts_summand hij
    (S.restricts_of_comp hij.isPL_left hm.restricts_proj hd)
    (S.restricts_of_comp hij.isPL_left hm'.restricts_proj hd') hb

/-- Fields that agree outside a part have the same restriction to the rest of the manifold, however
the rest is cut into manifolds. -/
theorem SameOutside.restricts (h : S.SameOutside p x x') {N : Manifold (k + 1)} {f : N → W}
    (hfi : InjOn f N.rimᶜ) (hf : range f = closure (range p)ᶜ) {y : S.Field N}
    (hy : S.Restricts f x y) : S.Restricts f x' y := by
  obtain ⟨R, M, i, j, h, m, m', hij, rfl, hm, hm', hb, r, hr, hr'⟩ := h
  exact S.restricts_of_range_eq hfi (hf.trans (h.range_comp_right hij).symm)
    (S.restricts_comp hm.restricts_proj hr) (S.restricts_comp hm'.restricts_proj hr') hy

/-- A field is determined by its values inside and outside a part. -/
theorem SameOutside.eq (h : S.SameOutside p x x') (h' : S.SameOutside p x x'')
    (hd : S.Restricts p x' d) (hd' : S.Restricts p x'' d) : x' = x'' := by
  obtain ⟨R, M, i, j, h, m, m', hij, rfl, hm, hm', hb, r, hr, hr'⟩ := h
  have hj : IsPart (h.proj ∘ j) := ⟨M, h, .first (IsSum.symm hij) rfl⟩
  have hr'' := h'.restricts hj.injOn (h.range_comp_right hij)
    (S.restricts_comp hm.restricts_proj hr)
  exact (hm'.eq_of_restricts (S.restricts_sum hij
    (S.restricts_of_comp hij.isPL_left hm'.restricts_proj hd) hr' hd' hr'')).symm

/-- Agreeing outside a part does not depend on the gluing decomposition: if one of the fields is
glued along a decomposition in which the part is a summand of the first stage, then so is the other
one. -/
theorem SameOutside.exists_splits (h : S.SameOutside p x x') {R M : Manifold (k + 1)} {i : D → M}
    {j : R → M} (hij : Manifold.IsSum i j) {s : GluingSequence M W} (hi : s.proj ∘ i = p)
    {m : S.Field M} (hm : S.Splits s x m) :
    ∃ m', S.Splits s x' m' ∧ S.bd m = S.bd m' ∧ ∀ r, S.Restricts j m r → S.Restricts j m' r := by
  obtain ⟨R₁, M₁, i₁, j₁, s₁, -, m₁, hij₁, hi₁, -, hm₁, -⟩ := id h
  have hd := S.restricts_left hij m
  have hr := S.restricts_right hij m
  have hd' := hi₁ ▸ S.restricts_comp hm₁.restricts_proj (S.restricts_left hij₁ m₁)
  obtain ⟨m', hmd, hmr⟩ := S.exists_sum hij (S.sumEquiv hij₁ m₁).1 (S.sumEquiv hij m).2
  have hb := S.bd_eq_of_summands hij hd hmd hr hmr
    (h.bd_eq_restrict (hi ▸ S.restricts_comp hm.restricts_proj hd) hd') rfl
  obtain ⟨y, hy, -⟩ := S.exists_splits s hm hb
  obtain rfl : y = x' := SameOutside.eq ⟨R, M, i, j, s, m, m', hij, hi, hm, hy, hb, _, hr, hmr⟩ h
    (hi ▸ S.restricts_comp hy.restricts_proj hmd) hd'
  exact ⟨m', hy, hb, fun r hr' => S.restricts_unique hr hr' ▸ hmr⟩

theorem SameOutside.trans (h : S.SameOutside p x x') (h' : S.SameOutside p x' x'') :
    S.SameOutside p x x'' := by
  obtain ⟨R, M, i, j, s, m, m', hij, hi, hm, hm', hb, r, hr, hr'⟩ := h
  obtain ⟨m'', hm'', hb', hmr⟩ := h'.exists_splits hij hi hm'
  exact ⟨R, M, i, j, s, m, m'', hij, hi, hm, hm'', hb.trans hb', r, hr, hmr r hr'⟩

theorem SameOutside.bd_eq (h : S.SameOutside p x x') : S.bd x = S.bd x' := by
  obtain ⟨R, M, i, j, h, m, m', hij, rfl, hm, hm', hb, r, hr, hr'⟩ := h
  obtain ⟨w, hw, hb⟩ := S.exists_splits h hm hb
  rw [hb, hw.eq hm']

/-- Fields that agree on one of two disjoint parts and outside both agree outside the other one. -/
theorem sameOutside_of_summands {A B N O R : Manifold (k + 1)} {i : B → N} {o : O → N} {i' : A → O}
    {r : R → O} {h : GluingSequence N W} {m m' : S.Field N} (hi : Manifold.IsSum i o)
    (hi' : Manifold.IsSum i' r) (hm : S.Splits h x m) (hm' : S.Splits h x' m')
    (hb : S.bd m = S.bd m') {f : S.Field B} {ρ : S.Field R} (hf : S.Restricts i m f)
    (hf' : S.Restricts i m' f) (hρ : S.Restricts (o ∘ r) m ρ) (hρ' : S.Restricts (o ∘ r) m' ρ) :
    S.SameOutside (h.proj ∘ o ∘ i') x x' := by
  obtain ⟨R₁, j, hj⟩ := (IsSum.symm hi).exists_comp hi'
  obtain ⟨R₂, b, r', hb', hjb⟩ := (IsSum.symm hj).exists_lift hi <| by
    rintro _ ⟨y, rfl⟩
    exact (IsSum.exists_left_or_right hj (i y)).resolve_left fun ⟨z, hz⟩ =>
      IsSum.left_ne_right hi y (i' z) hz.symm
  have hs := S.restricts_right hj m
  have ht := S.restricts_right hb' (S.sumEquiv hj m).2
  refine ⟨R₁, N, o ∘ i', j, h, m, m', hj, rfl, hm, hm', hb, _, hs, S.restricts_sum hb'
    (S.restricts_of_comp hb'.isPL_left hs (hjb ▸ hf)) ht (hjb ▸ hf')
      (restricts_of_injective (hi.isPL_right.comp hi'.isPL_right)
        (hi.injective_right.comp hi'.injective_right) (hj.isPL_right.comp hb'.isPL_right) ?_ hρ hρ'
          (S.restricts_comp hs ht))⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ | ⟨z, hz⟩ := IsSum.exists_left_or_right hi (j (r' y))
  · rw [← hjb] at hz
    exact absurd (hj.injective_right hz) (IsSum.left_ne_right hb' z y)
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := IsSum.exists_left_or_right hi' z
    exacts [absurd hz (IsSum.left_ne_right hj w _), ⟨w, hz⟩]

end SystemOfFields

namespace Coarsening

variable {D R M W P : Manifold (k + 1)} {h : GluingSequence M W} {q : P → W} (c : Coarsening h q)

/-- A connected summand of the source lies inside the part or outside. -/
theorem exists_lift_or_subset {i : D → M} {j : R → M} (hij : Manifold.IsSum i j)
    [PreconnectedSpace D] :
    (∃ (R' : Manifold (k + 1)) (e : D → c.inner) (e' : R' → c.inner), Manifold.IsSum e e' ∧
      c.a ∘ e = i) ∨ range q ⊆ closure (range (h.proj ∘ i))ᶜ := by
  refine (c.isSum_source.subset_or_subset hij.isPL_left.continuous).imp
    (c.isSum_source.exists_lift hij) fun hr => ?_
  rw [← h.range_comp_right hij]
  rintro _ ⟨y, rfl⟩
  obtain ⟨y, rfl⟩ := c.first.proj_surjective y
  rcases IsSum.exists_left_or_right hij (c.a y) with ⟨d, hd⟩ | ⟨r, hr'⟩
  · obtain ⟨z, hz⟩ := hr (mem_range_self d)
    exact absurd (hd.symm.trans hz.symm) (IsSum.left_ne_right c.isSum_source y z)
  · exact ⟨r, (congrArg h.proj hr').trans (c.proj_a y)⟩

variable {S : SystemOfFields n} {x x' : S.Field W} {m m' : S.Field M}

include c in
/-- Fields that are glued from fields with the same restriction to a summand have the same
restriction to a part that is glued inside this summand. -/
theorem restricts {j : R → M} (hj : IsPL j) (hji : Injective j) (hc : range c.a ⊆ range j)
    (hm : S.Splits h x m) (hm' : S.Splits h x' m') {r : S.Field R} (hr : S.Restricts j m r)
    (hr' : S.Restricts j m' r) {d : S.Field P} (hd : S.Restricts q x d) : S.Restricts q x' d := by
  obtain ⟨m₁, d₁, d₀, -, hm₁, hd₁, hd₀, hdd, -⟩ := c.splits S hm
  obtain ⟨m₁', d₁', d₀', -, hm₁', hd₁', hd₀', hdd', -⟩ := c.splits S hm'
  have h1 := S.restricts_comp hm₁.restricts_proj hd₁
  have h2 := S.restricts_comp hm₁'.restricts_proj hd₁'
  rw [c.rest_comp_i] at h1 h2
  obtain rfl := S.restricts_unique hd h1
  obtain rfl := S.restricts_unique hd₀'
    (SystemOfFields.restricts_of_injective hj hji c.isSum_source.isPL_left hc hr hr' hd₀)
  exact hdd.eq hdd' ▸ h2

include c in
/-- The boundary value on a part of a field that splits depends only on the boundary value of the
field from which it is glued. -/
theorem bd_eq (hm : S.Splits h x m) (hm' : S.Splits h x' m') (hb : S.bd m = S.bd m')
    {d d' : S.Field P} (hd : S.Restricts q x d) (hd' : S.Restricts q x' d') : S.bd d = S.bd d' := by
  obtain ⟨m₁, d₁, d₀, r, hm₁, hd₁, hd₀, hdd, -, -⟩ := c.splits S hm
  obtain ⟨m₁', d₁', d₀', r', hm₁', hd₁', hd₀', hdd', -, -⟩ := c.splits S hm'
  have h1 := S.restricts_comp hm₁.restricts_proj hd₁
  have h2 := S.restricts_comp hm₁'.restricts_proj hd₁'
  rw [c.rest_comp_i] at h1 h2
  obtain rfl := S.restricts_unique hd h1
  obtain rfl := S.restricts_unique hd' h2
  obtain ⟨w, hw, hbw⟩ := S.exists_splits c.first hdd
    (S.bd_eq_of_restricts_summand c.isSum_source hd₀ hd₀' hb)
  rw [hbw, hw.eq hdd']

/-- Fields that agree outside a part agree outside every larger part. -/
theorem sameOutside (hm : S.Splits h x m) (hm' : S.Splits h x' m') (hb : S.bd m = S.bd m')
    (hr : ∀ r, S.Restricts c.b m r → S.Restricts c.b m' r) : S.SameOutside q x x' := by
  obtain ⟨m₁, d₁, d₀, r, hm₁, hd₁, hd₀, hdd, hr₁, hr₂⟩ := c.splits S hm
  obtain ⟨m₁', d₁', d₀', r', hm₁', hd₁', hd₀', hdd', hr₁', hr₂'⟩ := c.splits S hm'
  obtain rfl := S.restricts_unique hr₁' (hr r hr₁)
  have h1 := S.restricts_comp hm₁.restricts_proj hd₁
  have h2 := S.restricts_comp hm₁'.restricts_proj hd₁'
  rw [c.rest_comp_i] at h1 h2
  exact ⟨_, _, c.i, c.j, c.rest, m₁, m₁', c.isSum, c.rest_comp_i, hm₁, hm₁',
    S.bd_eq_of_summands c.isSum hd₁ hd₁' hr₂ hr₂' (c.bd_eq hm hm' hb h1 h2) rfl, r', hr₂, hr₂'⟩

/-- Fields that agree outside a summand of the first stage agree outside it on every part that
contains it. -/
theorem sameOutside_inner {D R' : Manifold (k + 1)} {i : D → M} {j : R → M}
    (hij : Manifold.IsSum i j) {e : D → c.inner} {e' : R' → c.inner} (he : Manifold.IsSum e e')
    (hi : c.a ∘ e = i) (hm : S.Splits h x m) (hm' : S.Splits h x' m') (hb : S.bd m = S.bd m')
    {r : S.Field R} (hr : S.Restricts j m r) (hr' : S.Restricts j m' r) {d d' : S.Field P}
    (hd : S.Restricts q x d) (hd' : S.Restricts q x' d') :
    S.SameOutside (c.first.proj ∘ e) d d' := by
  obtain ⟨m₁, d₁, d₀, -, hm₁, hd₁, hd₀, hdd, -⟩ := c.splits S hm
  obtain ⟨m₁', d₁', d₀', -, hm₁', hd₁', hd₀', hdd', -⟩ := c.splits S hm'
  have h1 := S.restricts_comp hm₁.restricts_proj hd₁
  have h2 := S.restricts_comp hm₁'.restricts_proj hd₁'
  rw [c.rest_comp_i] at h1 h2
  obtain rfl := S.restricts_unique hd h1
  obtain rfl := S.restricts_unique hd' h2
  have hr₀ := S.restricts_right he d₀
  refine ⟨R', c.inner, e, e', c.first, d₀, d₀', he, rfl, hdd, hdd',
    S.bd_eq_of_restricts_summand c.isSum_source hd₀ hd₀' hb, _, hr₀,
    S.restricts_of_comp he.isPL_right hd₀' (SystemOfFields.restricts_of_injective hij.isPL_right
      hij.injective_right (c.isSum_source.isPL_left.comp he.isPL_right) ?_ hr hr'
        (S.restricts_comp hd₀ hr₀))⟩
  rintro _ ⟨y, rfl⟩
  refine (IsSum.exists_left_or_right hij (c.a (e' y))).resolve_left fun ⟨z, hz⟩ => ?_
  rw [← hi] at hz
  exact IsSum.left_ne_right he z y (c.isSum_source.injective_left hz)

end Coarsening

end PLBlob
