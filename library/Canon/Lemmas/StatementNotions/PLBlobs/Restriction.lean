import Canon.Lemmas.StatementNotions.PLBlobs.Push

/-!
# Restricting configurations to summands

A gluing decomposition of a disjoint union restricts to gluing decompositions of the summands.  So a
field that splits along a configuration of blobs restricts to fields that split along the blobs in
the summands.

## Main results

* `PLBlob.GluingSequence.exists_restriction`: gluing decompositions.
* `PLBlob.SystemOfFields.IsCut.restrict`: configurations.
-/

open Set Function PLTopology

noncomputable section

namespace PLBlob

/-- A summand of the first stage of a gluing decomposition, restricted to a summand. -/
theorem GluingSequence.HasSummand.restrict {k : ℕ} {M X Y Z A B P : Manifold k}
    {h : GluingSequence M Z} {i : X → Z} {j : Y → Z} {a : A → M} {b : B → M}
    {s : GluingSequence A X} (hij : Manifold.IsSum i j) (hab : Manifold.IsSum a b)
    (ha : ∀ x, h.proj (a x) = i (s.proj x)) (hb : ∀ y, h.proj (b y) ∈ range j) {q : P → X}
    (hq : h.HasSummand (i ∘ q)) : s.HasPart q := by
  obtain ⟨R, d, d', hd, hq⟩ := hq
  have hr : range d ⊆ range a := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := IsSum.exists_left_or_right hab (d p)
    · exact ⟨x, hx⟩
    · obtain ⟨y', hy'⟩ := hb y
      exact absurd ((congrFun hq p).symm.trans ((congrArg h.proj hy).symm.trans hy'.symm))
        (IsSum.left_ne_right hij _ _)
  obtain ⟨R', e, e', he, hea⟩ := hab.exists_lift hd hr
  exact .first he (funext fun p => hij.injective_left ((ha (e p)).symm.trans
    ((congrArg h.proj (congrFun hea p)).trans (congrFun hq p))))

/-- A gluing decomposition of a disjoint union restricts to the summands. -/
theorem GluingSequence.exists_restriction {k : ℕ} {M X Y Z : Manifold k} (h : GluingSequence M Z)
    {i : X → Z} {j : Y → Z} (hij : Manifold.IsSum i j) :
    ∃ (A B : Manifold k) (a : A → M) (b : B → M) (s : GluingSequence A X), Manifold.IsSum a b ∧
      (∀ x, h.proj (a x) = i (s.proj x)) ∧ (∀ y, h.proj (b y) ∈ range j) ∧
      (∀ {P : Manifold k} (q : P → X), h.HasPart (i ∘ q) → s.HasPart q) ∧
      ∀ {n : ℕ} (S : SystemOfFields n) {z m x}, S.Splits h z m → S.Restricts i z x →
        ∃ x₀, S.Restricts a m x₀ ∧ S.Splits s x x₀ := by
  induction h with
  | @homeo k M Z e =>
    have hc {X : Manifold k} (i : X → Z) : range (e.symm ∘ i) = e ⁻¹' range i := by
      rw [range_comp]
      exact e.toEquiv.symm.image_eq_preimage_symm _
    have hab : Manifold.IsSum (e.symm ∘ i) (e.symm ∘ j) := by
      refine ⟨e.symm.isPL.comp hij.isPL_left, e.symm.isPL.comp hij.isPL_right,
        (EquivLike.injective e.symm).comp hij.injective_left,
        (EquivLike.injective e.symm).comp hij.injective_right, ?_⟩
      rw [hc, hc, ← hij.isCompl_range.compl_eq]
      exact isCompl_compl
    have ha (x) : (homeo e).proj ((e.symm ∘ i) x) = i ((homeo (.refl X.carrier)).proj x) :=
      e.apply_symm_apply _
    have hb (y) : (homeo e).proj ((e.symm ∘ j) y) ∈ range j := ⟨y, (e.apply_symm_apply _).symm⟩
    refine ⟨X, Y, _, _, .homeo (.refl _), hab, ha, hb, fun q hq => hq.restrict hij hab ha hb,
      fun S z m x hm hx => ⟨x, S.restricts_of_comp hab.isPL_left hm ?_, S.restricts_id x⟩⟩
    exact (funext ha : e ∘ e.symm ∘ i = i).symm ▸ hx
  | @glue k M N Z g h ih =>
    obtain ⟨A', B', a', b', s, hab', ha', hb', hs, hS⟩ := ih hij
    obtain ⟨A, B, a, b, gA, gB, hab, hgA, hgB⟩ := g.exists_summands hab'
    have ha (x) : (glue g h).proj (a x) = i ((glue gA s).proj x) :=
      (congrArg h.proj (hgA x)).symm.trans (ha' _)
    have hb (y) : (glue g h).proj (b y) ∈ range j := by
      obtain ⟨y', hy'⟩ := hb' (gB.proj y)
      exact ⟨y', hy'.trans (congrArg h.proj (hgB y))⟩
    refine ⟨A, B, a, b, .glue gA s, hab, ha, hb, fun q hq => hq.elim
      (fun hq => hq.restrict hij hab ha hb) fun hq => .inr (hs q hq), fun S z m x hm hx => ?_⟩
    obtain ⟨z', hz', hm⟩ := hm
    obtain ⟨x₁, hx₁, hsx⟩ := hS S hz' hx
    refine ⟨_, S.restricts_left hab m, x₁, hsx, S.restricts_of_comp gA.isPL_proj hx₁ ?_⟩
    rw [show a' ∘ gA.proj = g.proj ∘ a from funext hgA]
    exact S.restricts_comp hm (S.restricts_left hab m)

variable {k : ℕ} {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)

/-- A blob that lies in a summand is a blob of it. -/
theorem Blob.exists_push_eq {c : Blob Z} (hc : range c.map ⊆ range i) :
    ∃ b : Blob X, b.push h.isPart = c := by
  choose q hq using fun p => hc (mem_range_self p)
  obtain ⟨M, s, hs⟩ := c.isPart_map
  obtain ⟨A, B, a, b, t, -, -, -, ht, -⟩ := s.exists_restriction h
  obtain ⟨b, e, hb⟩ := exists_of_isPart c.isBall_ball ⟨A, t, ht q ((funext hq : i ∘ q = _) ▸ hs)⟩
  exact ⟨b, (push_eq_iff h.isPart).2 ⟨e, hb ▸ funext fun p => (hq (e p)).symm⟩⟩

/-- The blobs of a disjoint union are those of the summands. -/
theorem Blob.sumEmb_surjective : Surjective (sumEmb h) := fun c => by
  have := c.isBall_ball.preconnectedSpace
  obtain hc | hc := h.subset_or_subset c.isPart_map.isPL.continuous
  · exact (exists_push_eq h hc).elim fun b hb => ⟨.inl b, hb⟩
  · exact (exists_push_eq (IsSum.symm h) hc).elim fun b hb => ⟨.inr b, hb⟩

/-- A field that splits along a configuration splits along the blobs in a summand. -/
theorem SystemOfFields.IsCut.restrict {n : ℕ} {S : SystemOfFields n} {z : S.Field Z}
    {x : S.Field X} {R : Finset (Blob Z)} (hz : S.IsCut R z) (hx : S.Restricts i z x)
    {Q : Finset (Blob X)} (hQ : ∀ b ∈ Q, b.push h.isPart ∈ R) : S.IsCut Q x := by
  obtain ⟨M, s, m, hm, hR⟩ := hz
  obtain ⟨A, B, a, b, t, -, -, -, ht, hS⟩ := s.exists_restriction h
  obtain ⟨x₀, -, hx₀⟩ := hS S hm hx
  refine ⟨A, t, x₀, hx₀, fun b hb => ht _ ?_⟩
  rw [← Blob.map_comp_pushHomeo h.isPart]
  exact hasPart_comp_homeo (hR _ (hQ b hb)) _

end PLBlob

end
