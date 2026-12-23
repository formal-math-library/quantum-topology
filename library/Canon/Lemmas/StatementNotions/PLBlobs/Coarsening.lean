import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Canon.StatementNotions.PLBlobs

/-!
# Rearranging gluing decompositions

Let `D` be a part of a gluing decomposition of `W`.  Then the gluings inside `D` can be done first,
so that `D` becomes a summand of the first stage of another gluing decomposition of `W`.  All
connected parts of the given decomposition occur before or after, and fields that split along it
split accordingly.  Conversely, a gluing decomposition of a summand of the first stage can be done
first.  In particular parts of parts are parts, and the blobs of a manifold are partially ordered.

## Main results

* `PLBlob.exists_coarsening`, `PLBlob.exists_refinement`: the two constructions.
* `PLBlob.IsPart.comp`: parts of parts.
* `PLBlob.Blob.instPartialOrder`: the partial order.
-/

open Set Function Topology PLTopology

namespace PLBlob

variable {k : ℕ}

/-- A summand of the first stage is a part. -/
theorem GluingSequence.HasPart.first {D R M W : Manifold k} {h : GluingSequence M W} {i : D → M}
    {j : R → M} {p : D → W} (hij : Manifold.IsSum i j) (hp : h.proj ∘ i = p) : h.HasPart p := by
  cases h with
  | homeo e => exact ⟨R, i, j, hij, hp⟩
  | glue g h => exact .inl ⟨R, i, j, hij, hp⟩

/-- A gluing decomposition `h` of `W` with a part `p : D → W`, rearranged: the gluings inside `D`
are done before the others. -/
structure Coarsening {D M W : Manifold k} (h : GluingSequence M W) (p : D → W) where
  /-- The part of `M` over `D`. -/
  inner : Manifold k
  /-- The rest of `M`. -/
  outer : Manifold k
  a : inner → M
  b : outer → M
  isSum_source : Manifold.IsSum a b
  /-- The disjoint union of `D` and the rest of `M`. -/
  source : Manifold k
  i : D → source
  j : outer → source
  isSum : Manifold.IsSum i j
  /-- The gluings inside `D`. -/
  first : GluingSequence inner D
  /-- The other gluings. -/
  rest : GluingSequence source W
  rest_i : ∀ x, rest.proj (i x) = p x
  rest_j : ∀ x, rest.proj (j x) = h.proj (b x)
  proj_a : ∀ x, h.proj (a x) = p (first.proj x)
  parts : ∀ {P : Manifold k} [PreconnectedSpace P] (q : P → W), h.HasPart q →
    (∃ d, first.HasPart d ∧ p ∘ d = q) ∨ rest.HasPart q
  splits : ∀ {n : ℕ} (S : SystemOfFields n) {w m}, S.Splits h w m → ∃ m' d d₀ r,
    S.Splits rest w m' ∧ S.Restricts i m' d ∧ S.Restricts a m d₀ ∧ S.Splits first d d₀ ∧
      S.Restricts b m r ∧ S.Restricts j m' r

/-- If the part is a summand of the first stage, nothing has to be rearranged. -/
noncomputable def Coarsening.ofSummand {D R M W : Manifold k} {h : GluingSequence M W}
    {i : D → M} {j : R → M} (hij : Manifold.IsSum i j) : Coarsening h (h.proj ∘ i) where
  inner := D
  outer := R
  a := i
  b := j
  isSum_source := hij
  source := M
  i := i
  j := j
  isSum := hij
  first := .homeo (.refl _)
  rest := h
  rest_i := fun _ => rfl
  rest_j := fun _ => rfl
  proj_a := fun _ => rfl
  parts := fun _ => .inr
  splits := fun S _ m hm => ⟨m, _, _, _, hm, S.restricts_left hij m, S.restricts_left hij m,
    S.restricts_id _, S.restricts_right hij m, S.restricts_right hij m⟩

/-- The gluings inside a part can be done first. -/
theorem exists_coarsening {D M W : Manifold k} {h : GluingSequence M W} {p : D → W}
    (hp : h.HasPart p) : Nonempty (Coarsening h p) := by
  induction h with
  | homeo e =>
    obtain ⟨R, i, j, hij, rfl⟩ := hp
    exact ⟨.ofSummand hij⟩
  | @glue k X Z W g h ih =>
    obtain ⟨R, i, j, hij, rfl⟩ | hp := hp
    · exact ⟨.ofSummand hij⟩
    obtain ⟨c⟩ := ih hp
    obtain ⟨A, B, a, b, gA, gB, hab, hgA, hgB⟩ := g.exists_summands c.isSum_source
    obtain ⟨M, i, j, hij⟩ := exists_isSum D B
    obtain ⟨v, hv, hvi, hvj⟩ := IsSum.exists_desc hij c.isSum.isPL_left
      (c.isSum.isPL_right.comp gB.isPL_proj)
    let g' : Gluing M c.source := gluingSummand (IsSum.symm hij) (IsSum.symm c.isSum) gB hv hvj hvi
    exact ⟨{
      inner := A
      outer := B
      a := a
      b := b
      isSum_source := hab
      source := M
      i := i
      j := j
      isSum := hij
      first := .glue gA c.first
      rest := .glue g' c.rest
      rest_i := fun x => (congrArg c.rest.proj (hvi x)).trans (c.rest_i x)
      rest_j := fun x => (congrArg c.rest.proj (hvj x)).trans ((c.rest_j _).trans
        (congrArg h.proj (hgB x)))
      proj_a := fun x => (congrArg h.proj (hgA x).symm).trans (c.proj_a _)
      parts := fun q hq => by
        obtain ⟨R, d, d', hd, hq⟩ | hq := hq
        · rcases hab.subset_or_subset hd.isPL_left.continuous with hr | hr
          · obtain ⟨P', e, e', he, hea⟩ := hab.exists_lift hd hr
            refine .inl ⟨_, .first he rfl, funext fun x => ?_⟩
            exact (c.proj_a _).symm.trans ((congrArg h.proj (hgA (e x))).trans
              ((congrArg (fun y => h.proj (g.proj y)) (congrFun hea x)).trans (congrFun hq x)))
          · obtain ⟨P', e, e', he, heb⟩ := (IsSum.symm hab).exists_lift hd hr
            obtain ⟨P'', e'', he''⟩ := (IsSum.symm hij).exists_comp he
            refine .inr (.first he'' (funext fun x => ?_))
            exact (congrArg c.rest.proj (hvj (e x))).trans ((c.rest_j _).trans
              ((congrArg h.proj (hgB (e x))).trans
                ((congrArg (fun y => h.proj (g.proj y)) (congrFun heb x)).trans (congrFun hq x))))
        · exact (c.parts q hq).imp (fun ⟨d, hd, hdq⟩ => ⟨d, .inr hd, hdq⟩) .inr
      splits := fun S w m ⟨z, hz, hm⟩ => by
        obtain ⟨z', d, d₀, r, hz', hd, hd₀, hdd, hr, hr'⟩ := c.splits S hz
        have key : ∀ {A' : Manifold (k + 1)} {a' : A' → Z} {A₁ : Manifold (k + 1)} {a₁ : A₁ → X}
            {u : A₁ → A'} {y y₁}, IsPL u → (∀ x, a' (u x) = g.proj (a₁ x)) → S.Restricts a' z y →
              S.Restricts a₁ m y₁ → S.Restricts u y y₁ := fun {A' a' A₁ a₁ u y y₁} hu' hu hy hy₁ =>
          S.restricts_of_comp hu' hy ((funext hu : a' ∘ u = g.proj ∘ a₁) ▸ S.restricts_comp hm hy₁)
        obtain ⟨m', hmi, hmj⟩ := S.exists_sum hij d (S.sumEquiv hab m).2
        have hB := key gB.isPL_proj hgB hr (S.restricts_right hab m)
        refine ⟨m', d, _, _, ⟨z', hz', S.restricts_sum hij hmi hmj ?_ ?_⟩, hmi,
          S.restricts_left hab m, ⟨d₀, hdd, key gA.isPL_proj hgA hd₀ (S.restricts_left hab m)⟩,
          S.restricts_right hab m, hmj⟩
        · exact (funext hvi : v ∘ i = c.i) ▸ hd
        · exact (funext hvj : v ∘ j = c.j ∘ gB.proj) ▸ S.restricts_comp hr' hB }⟩

theorem Coarsening.rest_comp_i {D M W : Manifold k} {h : GluingSequence M W} {p : D → W}
    (c : Coarsening h p) : c.rest.proj ∘ c.i = p :=
  funext c.rest_i

/-- A gluing decomposition of a summand of the first stage can be done first. -/
theorem exists_refinement {A T O N W : Manifold k} (s : GluingSequence A T) {i : T → N} {j : O → N}
    (hij : Manifold.IsSum i j) (h : GluingSequence N W) :
    ∃ (M : Manifold k) (i' : A → M) (j' : O → M) (h' : GluingSequence M W), Manifold.IsSum i' j' ∧
      (∀ x, h'.proj (i' x) = h.proj (i (s.proj x))) ∧ (∀ x, h'.proj (j' x) = h.proj (j x)) ∧
      (∀ {P : Manifold k} (d : P → T), s.HasPart d → h'.HasPart (h.proj ∘ i ∘ d)) ∧
      (∀ {P : Manifold k} (q : P → W), h.HasPart q → h'.HasPart q) ∧
      ∀ {n : ℕ} (S : SystemOfFields n) {w m t a}, S.Splits h w m → S.Restricts i m t →
        S.Splits s t a → ∃ m', S.Splits h' w m' ∧ S.Restricts i' m' a ∧
          ∀ r, S.Restricts j m r → S.Restricts j' m' r := by
  induction s with
  | @homeo k A T e =>
    have hie : Manifold.IsSum (i ∘ e) j := ⟨hij.isPL_left.comp e.isPL, hij.isPL_right,
      hij.injective_left.comp (EquivLike.injective e), hij.injective_right, by
        rw [(EquivLike.surjective e).range_comp]; exact hij.isCompl_range⟩
    refine ⟨N, i ∘ e, j, h, hie, fun _ => rfl, fun _ => rfl, fun {P} d hd => ?_, fun q hq => hq,
      fun S _ m t a hm ht ha => ⟨m, hm, S.restricts_comp ht ha, fun _ h => h⟩⟩
    obtain ⟨R, d, d', hd, rfl⟩ := hd
    obtain ⟨P', c, hc⟩ := hie.exists_comp hd
    exact .first hc rfl
  | @glue k A Z T g s ih =>
    obtain ⟨N₁, i₁, j₁, h₁, hij₁, hi₁, hj₁, hs, hh, hS⟩ := ih hij h
    obtain ⟨M, i', j', hij'⟩ := exists_isSum A O
    obtain ⟨v, hv, hvi, hvj⟩ := IsSum.exists_desc hij' (hij₁.isPL_left.comp g.isPL_proj)
      hij₁.isPL_right
    let g' : Gluing M N₁ := gluingSummand hij' hij₁ g hv hvi hvj
    have hi' : ∀ x, h₁.proj (v (i' x)) = h.proj (i (s.proj (g.proj x))) := fun x =>
      (congrArg h₁.proj (hvi x)).trans (hi₁ _)
    refine ⟨M, i', j', .glue g' h₁, hij', hi', fun x => (congrArg h₁.proj (hvj x)).trans (hj₁ x),
      fun {P} d hd => ?_, fun q hq => .inr (hh q hq), fun S _ m t a hm ht ha => ?_⟩
    · obtain ⟨R, d, d', hd, rfl⟩ | hd := hd
      · obtain ⟨P', c, hc⟩ := hij'.exists_comp hd
        exact .first hc (funext fun x => hi' (d x))
      · exact .inr (hs _ hd)
    · obtain ⟨z, hz, ha⟩ := ha
      obtain ⟨m₁, hm₁, hz₁, hr₁⟩ := hS S hm ht hz
      obtain ⟨m', hma, hmr⟩ := S.exists_sum hij' a (S.sumEquiv hij₁ m₁).2
      have hmr₁ := S.restricts_right hij₁ m₁
      refine ⟨m', ⟨m₁, hm₁, S.restricts_sum hij' hma hmr ?_ ?_⟩, hma, fun r hr => ?_⟩
      · exact (funext hvi : v ∘ i' = i₁ ∘ g.proj) ▸ S.restricts_comp hz₁ ha
      · exact (funext hvj : v ∘ j' = j₁) ▸ hmr₁
      · exact S.restricts_unique (hr₁ r hr) hmr₁ ▸ hmr

/-! ### Parts -/

theorem isPart_id (X : Manifold k) : IsPart (id : X → X) := by
  obtain ⟨R, j, hj⟩ := Manifold.exists_isSum (X := X) isPL_id injective_id
    (by rw [range_id]; exact isClopen_univ)
  exact ⟨X, .homeo (.refl _), .first hj rfl⟩

namespace IsPart

variable {D W : Manifold k} {p : D → W}

/-- A part of a part is a part. -/
theorem comp {P : Manifold k} {q : W → P} (hq : IsPart q) (hp : IsPart p) : IsPart (q ∘ p) := by
  obtain ⟨M, h, hq⟩ := hq
  obtain ⟨M₁, h₁, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hq
  obtain ⟨N, i, j, s, -, -, -, hs, -⟩ := exists_refinement h₁ c.isSum c.rest
  refine ⟨N, s, ?_⟩
  rw [← c.rest_comp_i]
  exact hs p hp

variable (hp : IsPart p)
include hp

theorem isPL : IsPL p := by
  obtain ⟨M, h, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  exact c.rest_comp_i ▸ c.rest.isPL_proj.comp c.isSum.isPL_left

/-- Interior points of a part are interior points. -/
theorem mem_rim {x : D} (hx : p x ∈ W.rim) : x ∈ D.rim := by
  obtain ⟨M, s, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  exact c.isSum.mem_rim (c.rest.mem_rim_of_proj (by rwa [c.rest_i]))

/-- Interior points of a part do not lie in the closure of the complement. -/
theorem notMem_closure {x : D} (hx : x ∉ D.rim) : p x ∉ closure (range p)ᶜ := by
  obtain ⟨M, s, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  rw [← c.rest_comp_i, ← c.rest.range_comp_right c.isSum]
  rintro ⟨r, hr⟩
  exact IsSum.left_ne_right c.isSum x r
    (c.rest.eq_of_proj_eq (fun h' => hx (c.isSum.mem_rim h')) hr.symm)

/-- Interior points of a part are not glued to other points. -/
theorem eq_of_map_eq {x y : D} (hx : x ∉ D.rim) (h : p x = p y) : x = y := by
  obtain ⟨M, s, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  refine c.isSum.injective_left (c.rest.eq_of_proj_eq (fun h' => hx (c.isSum.mem_rim h')) ?_)
  rwa [c.rest_i, c.rest_i]

theorem injOn : InjOn p D.rimᶜ := fun _ hx _ _ => hp.eq_of_map_eq hx

/-- A map of a part to itself over the manifold is the identity. -/
theorem eq_id {f : D → D} (hf : Continuous f) (h : p ∘ f = p) : f = id :=
  hf.ext_on D.dense_compl_rim continuous_id fun x hx =>
    (hp.eq_of_map_eq hx (congrFun h x).symm).symm

end IsPart

namespace Blob

variable {X : Manifold (k + 1)}

instance (b : Blob X) : PreconnectedSpace b.ball := b.isBall_ball.preconnectedSpace

theorem exists_notMem_rim (b : Blob X) : ∃ x, x ∉ b.ball.rim := by
  obtain ⟨e⟩ := b.isBall_ball
  have : Nonempty b.ball := ⟨e.symm ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  exact b.ball.dense_compl_rim.nonempty

/-- Blobs are partially ordered by inclusion. -/
instance instPartialOrder : PartialOrder (Blob X) where
  le_refl b := ⟨id, isPart_id _, rfl⟩
  le_trans a b c := fun ⟨t, ht, hta⟩ ⟨u, hu, hub⟩ => ⟨u ∘ t, hu.comp ht, by rw [← hta, ← hub]; rfl⟩
  le_antisymm a b := fun ⟨t, ht, hta⟩ ⟨u, hu, hub⟩ => by
    have h1 : u ∘ t = id := a.isPart_map.eq_id (hu.isPL.continuous.comp ht.isPL.continuous)
      (by rw [← comp_assoc, hub, hta])
    have h2 : t ∘ u = id := b.isPart_map.eq_id (ht.isPL.continuous.comp hu.isPL.continuous)
      (by rw [← comp_assoc, hta, hub])
    obtain ⟨e, he⟩ := exists_homeo_of_bijective ht.isPL
      ⟨LeftInverse.injective (congrFun h1), RightInverse.surjective (congrFun h2)⟩
    exact Quotient.out_equiv_out.1 ⟨e, he ▸ hta⟩

/-- Every ball with the inclusion of a part is a blob. -/
theorem exists_of_isPart {D : Manifold (k + 1)} {p : D → X} (hD : D.IsBall) (hp : IsPart p) :
    ∃ (b : Blob X) (e : b.ball.Homeo D), p ∘ e = b.map :=
  let b : BallIn X := ⟨⟨D, p⟩, hD, hp⟩
  ⟨⟦b⟧, Quotient.mk_out b⟩

/-- A blob does not lie outside a blob that is contained in it or contains it. -/
theorem not_subset_closure {a b : Blob X} (h : a ≤ b ∨ b ≤ a) :
    ¬range b.map ⊆ closure (range a.map)ᶜ := fun hr => by
  obtain ⟨t, ht, hta⟩ | ⟨t, ht, htb⟩ := h
  · obtain ⟨y, hy⟩ := a.exists_notMem_rim
    exact a.isPart_map.notMem_closure hy (hr ⟨t y, congrFun hta y⟩)
  · obtain ⟨y, hy⟩ := b.exists_notMem_rim
    refine a.isPart_map.notMem_closure (fun h' => hy (ht.mem_rim h')) (hr ⟨y, ?_⟩)
    exact (congrFun htb y).symm

end Blob

end PLBlob
