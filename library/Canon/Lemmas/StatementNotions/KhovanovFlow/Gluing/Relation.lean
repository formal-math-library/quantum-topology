/-
Gluing finitely many compact spaces along their boundaries.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells

/-!
# Gluing cells

Points of the boundaries of finitely many compact spaces, the cells, are glued to points of cells of
lower levels; the points of the boundaries that are glued to nothing become a base point.  If the
gluing is transitive and closed, and the points to which one point is glued are glued to each other,
then the result is a compact Hausdorff space that is built from the cells.

## Main definitions

* `StatementNotions.KhovanovFlow.GlueRel`: the identifications.
* `StatementNotions.KhovanovFlow.IsGluing`: the rules for the gluing.

## Main results

* `StatementNotions.KhovanovFlow.IsGluing.t2Space`: the glued space is a Hausdorff space.
* `StatementNotions.KhovanovFlow.IsGluing.isCellular`: the glued space is built from the cells.
-/

open Set Topology

namespace StatementNotions.KhovanovFlow

universe u v

variable {ι : Type u} {K : ι → Type v}

/-- The identifications of a gluing `r` of the boundaries `B x` of the cells `K x`: a point is
identified with the points to which it is glued, and with an added point if it lies in the boundary
and is glued to nothing. -/
def GlueRel (B : ∀ x, Set (K x)) (r : ∀ ⦃x y : ι⦄, K x → K y → Prop)
    (c c' : PUnit.{max u v + 1} ⊕ Σ x, K x) : Prop :=
  (∃ (x y : ι) (a : K x) (b : K y), r a b ∧ c = .inr ⟨x, a⟩ ∧ c' = .inr ⟨y, b⟩) ∨
    ∃ (x : ι) (a : K x), a ∈ B x ∧ (∀ (y : ι) (b : K y), ¬ r a b) ∧ c = .inr ⟨x, a⟩ ∧
      c' = .inl PUnit.unit

/-- The rules for a gluing `r` of the boundaries `B x` of the cells `K x` with the levels `g x`.
If a point `a` is glued to a point `b` outside the boundaries, then the points of the boundary near
`a` are glued to the cell of `b`, or to another cell between the cells of `a` and `b`. -/
structure IsGluing [∀ x, TopologicalSpace (K x)] (g : ι → ℕ) (B : ∀ x, Set (K x))
    (r : ∀ ⦃x y : ι⦄, K x → K y → Prop) : Prop where
  lt : ∀ ⦃x y : ι⦄ {a : K x} {b : K y}, r a b → g y < g x
  mem : ∀ ⦃x y : ι⦄ {a : K x} {b : K y}, r a b → a ∈ B x
  trans : ∀ ⦃x y z : ι⦄ {a : K x} {b : K y} {c : K z}, r a b → r b c → r a c
  eq_or : ∀ ⦃x y z : ι⦄ {a : K x} {b : K y} {c : K z}, r a b → r a c →
    (⟨y, b⟩ : Σ x, K x) = ⟨z, c⟩ ∨ r b c ∨ r c b
  isClosed_rel : ∀ x y : ι, IsClosed {p : K x × K y | r p.1 p.2}
  isClosed_boundary : ∀ x : ι, IsClosed (B x)
  eventually : ∀ ⦃x y : ι⦄ {a : K x} {b : K y}, r a b → b ∉ B y → ∀ᶠ a' in 𝓝 a, a' ∈ B x →
    ∃ (z : ι) (c c' : K z), r a c ∧ ((⟨z, c⟩ : Σ x, K x) = ⟨y, b⟩ ∨ r c b) ∧ r a' c'

namespace IsGluing

variable [∀ x, TopologicalSpace (K x)] {g : ι → ℕ} {B : ∀ x, Set (K x)}
  {r : ∀ ⦃x y : ι⦄, K x → K y → Prop}

/-- The points outside the boundaries that are equal to a given point or to which it is glued. -/
def ends (B : ∀ x, Set (K x)) (r : ∀ ⦃x y : ι⦄, K x → K y → Prop) :
    PUnit.{max u v + 1} ⊕ (Σ x, K x) → Set (Σ x, K x)
  | .inl _ => ∅
  | .inr z => {w | w.2 ∉ B w.1 ∧ (z = w ∨ r z.2 w.2)}

/-- Identified points have the same ends. -/
theorem ends_eq (h : IsGluing g B r) {c c' : PUnit.{max u v + 1} ⊕ Σ x, K x}
    (hcc : GlueRel B r c c') : ends B r c = ends B r c' := by
  rcases hcc with ⟨x, y, a, b, hab, rfl, rfl⟩ | ⟨x, a, ha, hn, rfl, rfl⟩
  · ext ⟨z, c⟩
    refine and_congr_right fun hc => ⟨?_, ?_⟩
    · rintro (h1 | h1)
      · cases h1
        exact absurd (h.mem hab) hc
      · rcases h.eq_or hab h1 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr h2
        · exact absurd (h.mem h2) hc
    · rintro (h1 | h1)
      · cases h1
        exact Or.inr hab
      · exact Or.inr (h.trans hab h1)
  · refine eq_empty_of_forall_notMem ?_
    rintro ⟨z, c⟩ ⟨hc, h1 | h1⟩
    · cases h1
      exact hc ha
    · exact hn z c h1

/-- A point without ends is identified with the added point. -/
theorem mk_eq_of_ends_eq_empty (h : IsGluing g B r) {x : ι} {a : K x}
    (ha : ends B r (.inr ⟨x, a⟩) = ∅) :
    Quot.mk (GlueRel B r) (.inr ⟨x, a⟩) = Quot.mk (GlueRel B r) (.inl PUnit.unit) := by
  induction hn : g x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hr : ∃ (y : ι) (b : K y), r a b
    · obtain ⟨y, b, hab⟩ := hr
      have h1 : GlueRel B r (.inr ⟨x, a⟩) (.inr ⟨y, b⟩) := Or.inl ⟨x, y, a, b, hab, rfl, rfl⟩
      exact (Quot.sound h1).trans (ih (g y) (hn ▸ h.lt hab) (h.ends_eq h1 ▸ ha) rfl)
    · refine Quot.sound (Or.inr ⟨x, a, ?_, fun y b hab => hr ⟨y, b, hab⟩, rfl, rfl⟩)
      by_contra haB
      exact eq_empty_iff_forall_notMem.1 ha ⟨x, a⟩ ⟨haB, Or.inl rfl⟩

omit [∀ x, TopologicalSpace (K x)] in
/-- A point is identified with its ends. -/
theorem mk_eq_of_mem_ends {c : PUnit.{max u v + 1} ⊕ Σ x, K x} {w : Σ x, K x}
    (hw : w ∈ ends B r c) : Quot.mk (GlueRel B r) c = Quot.mk (GlueRel B r) (.inr w) := by
  rcases c with c | ⟨x, a⟩
  · exact absurd hw (notMem_empty w)
  · rcases hw.2 with rfl | h1
    · rfl
    · exact Quot.sound (Or.inl ⟨x, w.1, a, w.2, h1, rfl, rfl⟩)

/-- Two points are identified if and only if they have the same ends. -/
theorem mk_eq_mk_iff (h : IsGluing g B r) {c c' : PUnit.{max u v + 1} ⊕ Σ x, K x} :
    Quot.mk (GlueRel B r) c = Quot.mk (GlueRel B r) c' ↔ ends B r c = ends B r c' := by
  refine ⟨fun hcc => congrArg (Quot.lift (ends B r) fun _ _ => h.ends_eq) hcc, fun hcc => ?_⟩
  rcases (ends B r c).eq_empty_or_nonempty with h1 | ⟨w, hw⟩
  · have key : ∀ c, ends B r c = ∅ →
        Quot.mk (GlueRel B r) c = Quot.mk (GlueRel B r) (.inl PUnit.unit) := by
      rintro (c | ⟨x, a⟩) hc
      · rfl
      · exact h.mk_eq_of_ends_eq_empty hc
    exact (key c h1).trans (key c' (hcc ▸ h1)).symm
  · exact (mk_eq_of_mem_ends hw).trans (mk_eq_of_mem_ends (hcc ▸ hw)).symm

/-- A point outside the boundaries has only one end, itself. -/
theorem ends_of_notMem (h : IsGluing g B r) {x : ι} {a : K x} (ha : a ∉ B x) :
    ends B r (.inr ⟨x, a⟩) = {⟨x, a⟩} := by
  ext ⟨y, b⟩
  constructor
  · rintro ⟨-, h1 | h1⟩
    · exact h1.symm
    · exact absurd (h.mem h1) ha
  · rintro h1
    rw [h1]
    exact ⟨ha, Or.inl rfl⟩

/-- **The glued space is built from the cells.** -/
theorem isCellular (h : IsGluing g B r) :
    IsCellular g B (Quot.mk (GlueRel B r) (.inl PUnit.unit)) fun x a =>
      Quot.mk (GlueRel B r) (.inr ⟨x, a⟩) where
  continuous x := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)
  exists_eq p hp := by
    obtain ⟨c, rfl⟩ := Quot.exists_rep p
    rcases (ends B r c).eq_empty_or_nonempty with h1 | ⟨w, hw⟩
    · exact absurd (h.mk_eq_mk_iff.2 h1) hp
    · exact ⟨w.1, w.2, by
        rcases c with c | c
        · exact absurd hw (notMem_empty w)
        · exact hw.1, (mk_eq_of_mem_ends hw).symm⟩
  ne_pt x a ha hpt := by
    have h1 := h.mk_eq_mk_iff.1 hpt
    rw [h.ends_of_notMem ha] at h1
    exact singleton_ne_empty _ h1
  sigma_eq x y a ha b hb hab := by
    have h1 := h.mk_eq_mk_iff.1 hab
    rw [h.ends_of_notMem ha, h.ends_of_notMem hb] at h1
    exact singleton_injective h1
  boundary x a ha := by
    by_cases hr : ∃ (y : ι) (b : K y), r a b
    · obtain ⟨y, b, hab⟩ := hr
      have h1 : GlueRel B r (.inr ⟨x, a⟩) (.inr ⟨y, b⟩) := Or.inl ⟨x, y, a, b, hab, rfl, rfl⟩
      exact Or.inr ⟨y, h.lt hab, b, (Quot.sound h1).symm⟩
    · exact Or.inl (Quot.sound (Or.inr ⟨x, a, ha, fun y b hab => hr ⟨y, b, hab⟩, rfl, rfl⟩))

/-- The points of a cell that are identified with points outside the boundaries form an open set. -/
theorem isOpen_ends [Finite ι] [∀ x, CompactSpace (K x)] (h : IsGluing g B r) (x : ι) :
    IsOpen {a : K x | a ∉ B x ∨ ∃ (y : ι) (b : K y), r a b ∧ b ∉ B y} := by
  induction hn : g x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    rcases ha with ha | ⟨y, b, hab, hb⟩
    · filter_upwards [(h.isClosed_boundary x).isOpen_compl.mem_nhds ha] with a' ha'
      exact Or.inl ha'
    -- near `a` the gluing to a cell between the two cells is continuous
    have key : ∀ z : ι, ∀ᶠ a' in 𝓝 a, ∀ c c' : K z, r a c →
        ((⟨z, c⟩ : Σ x, K x) = ⟨y, b⟩ ∨ r c b) → r a' c' →
          c' ∉ B z ∨ ∃ (y : ι) (b : K y), r c' b ∧ b ∉ B y := by
      intro z
      by_cases hz : ∃ c : K z, r a c ∧ ((⟨z, c⟩ : Σ x, K x) = ⟨y, b⟩ ∨ r c b)
      · obtain ⟨c, hac, hcb⟩ := hz
        have hc : c ∉ B z ∨ ∃ (y : ι) (b : K y), r c b ∧ b ∉ B y := by
          rcases hcb with hcb | hcb
          · cases hcb
            exact Or.inl hb
          · exact Or.inr ⟨y, b, hcb, hb⟩
        have h1 := isClosedMap_fst_of_compactSpace _ ((h.isClosed_rel x z).inter
          ((ih (g z) (hn ▸ h.lt hac) z rfl).isClosed_compl.preimage continuous_snd))
        have h2 : a ∉ Prod.fst '' ({p : K x × K z | r p.1 p.2} ∩
            Prod.snd ⁻¹' {c : K z | c ∉ B z ∨ ∃ (y : ι) (b : K y), r c b ∧ b ∉ B y}ᶜ) := by
          rintro ⟨⟨a', c'⟩, ⟨h3, h4⟩, rfl⟩
          rcases h.eq_or hac h3 with h5 | h5 | h5
          · cases h5
            exact h4 hc
          · exact lt_irrefl _ (h.lt h5)
          · exact lt_irrefl _ (h.lt h5)
        filter_upwards [h1.isOpen_compl.mem_nhds h2] with a' ha' _ c' _ _ hc'
        by_contra h3
        exact ha' ⟨(a', c'), ⟨hc', h3⟩, rfl⟩
      · exact Filter.Eventually.of_forall fun a' c c' h1 h2 => absurd ⟨c, h1, h2⟩ hz
    filter_upwards [h.eventually hab hb, Filter.eventually_all.2 key] with a' h1 h2
    by_cases ha' : a' ∈ B x
    · obtain ⟨z, c, c', h3, h4, h5⟩ := h1 ha'
      rcases h2 z c c' h3 h4 h5 with h6 | ⟨w, e, h6, h7⟩
      · exact Or.inr ⟨z, c', h5, h6⟩
      · exact Or.inr ⟨w, e, h.trans h5 h6, h7⟩
    · exact Or.inl ha'

/-- The relation that two points are equal or the first is glued to the second is closed. -/
theorem isClosed_eq_or [Finite ι] [∀ x, T2Space (K x)] (h : IsGluing g B r) :
    IsClosed {p : (Σ x, K x) × Σ x, K x | p.1 = p.2 ∨ r p.1.2 p.2.2} := by
  refine isClosed_diagonal.union ?_
  have e : {p : (Σ x, K x) × Σ x, K x | r p.1.2 p.2.2} =
      ⋃ x, ⋃ y, Prod.map (Sigma.mk x) (Sigma.mk y) '' {p : K x × K y | r p.1 p.2} := by
    ext ⟨⟨x, a⟩, ⟨y, b⟩⟩
    simp only [mem_iUnion]
    constructor
    · exact fun hab => ⟨x, y, (a, b), hab, rfl⟩
    · rintro ⟨x', y', ⟨a', b'⟩, hab, he⟩
      cases he
      exact hab
  change IsClosed {p : (Σ x, K x) × Σ x, K x | r p.1.2 p.2.2}
  rw [e]
  exact isClosed_iUnion_of_finite fun x => isClosed_iUnion_of_finite fun y =>
    (IsClosedEmbedding.sigmaMk.prodMap .sigmaMk).isClosedMap _ (h.isClosed_rel x y)

omit [∀ x, TopologicalSpace (K x)] in
/-- The points without ends. -/
theorem ends_eq_empty_iff {x : ι} {a : K x} : ends B r (.inr ⟨x, a⟩) = ∅ ↔
    a ∈ B x ∧ ∀ (y : ι) (b : K y), r a b → b ∈ B y := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    refine ⟨?_, fun y b hab => ?_⟩
    · by_contra ha
      exact h ⟨x, a⟩ ⟨ha, Or.inl rfl⟩
    · by_contra hb
      exact h ⟨y, b⟩ ⟨hb, Or.inr hab⟩
  · rintro ⟨ha, h⟩ ⟨y, b⟩ ⟨hb, h1 | h1⟩
    · cases h1
      exact hb ha
    · exact hb (h y b h1)

/-- **The glued space is a Hausdorff space.** -/
theorem t2Space [Finite ι] [∀ x, T2Space (K x)] [∀ x, CompactSpace (K x)] (h : IsGluing g B r) :
    T2Space (Quot (GlueRel B r)) := by
  refine isQuotientMap_quot_mk.t2Space_of_isClosed_ker ?_
  have hL : IsClosed {c | ends B r c = ∅} := by
    refine isClosed_sum_iff.2 ⟨?_, isClosed_sigma_iff.2 fun x => ?_⟩
    · convert isClosed_univ using 1
      exact eq_univ_of_forall fun _ => rfl
    · convert (h.isOpen_ends x).isClosed_compl using 1
      ext a
      refine ends_eq_empty_iff.trans ?_
      rw [mem_compl_iff, mem_ofPred_eq, not_or, not_not]
      refine and_congr_right fun _ => ?_
      simp only [not_exists, not_and, not_not]
  have hJ : IsClosed {p : (Σ x, K x) × Σ x, K x | ∃ w : Σ x, K x,
      (p.1 = w ∨ r p.1.2 w.2) ∧ (p.2 = w ∨ r p.2.2 w.2)} := by
    have h1 := isClosedMap_fst_of_compactSpace _
      ((h.isClosed_eq_or.preimage (f := fun p : ((Σ x, K x) × Σ x, K x) × Σ x, K x => (p.1.1, p.2))
        (by fun_prop)).inter (h.isClosed_eq_or.preimage
          (f := fun p : ((Σ x, K x) × Σ x, K x) × Σ x, K x => (p.1.2, p.2)) (by fun_prop)))
    convert h1 using 1
    ext p
    exact ⟨fun ⟨w, hw⟩ => ⟨(p, w), hw, rfl⟩, fun ⟨⟨p', w⟩, hw, hp⟩ => ⟨w, hp ▸ hw⟩⟩
  convert (hL.prod hL).union
    ((IsClosedEmbedding.inr.prodMap IsClosedEmbedding.inr).isClosedMap _ hJ) using 1
  ext ⟨c, c'⟩
  constructor
  · intro hcc
    have he := h.mk_eq_mk_iff.1 hcc
    rcases (ends B r c).eq_empty_or_nonempty with h1 | ⟨w, hw⟩
    · exact Or.inl ⟨h1, he.symm.trans h1⟩
    · have hw' : w ∈ ends B r c' := he ▸ hw
      rcases c with c | z
      · exact absurd hw (notMem_empty w)
      rcases c' with c' | z'
      · exact absurd hw' (notMem_empty w)
      exact Or.inr ⟨(z, z'), ⟨w, hw.2, hw'.2⟩, rfl⟩
  · have key : ∀ z w : Σ x, K x, z = w ∨ r z.2 w.2 →
        Quot.mk (GlueRel B r) (.inr z) = Quot.mk (GlueRel B r) (.inr w) := by
      rintro z w (rfl | hzw)
      · rfl
      · exact Quot.sound (Or.inl ⟨z.1, w.1, z.2, w.2, hzw, rfl, rfl⟩)
    rintro (⟨h1, h2⟩ | ⟨⟨z, z'⟩, ⟨w, hw, hw'⟩, he⟩)
    · exact h.mk_eq_mk_iff.2 (h1.trans h2.symm)
    · cases he
      exact (key z w hw).trans (key z' w hw').symm

/-- The rules for a gluing hold for subspaces of the cells, if points of the subspaces are glued
only to points of the subspaces. -/
theorem comap {K' : ι → Type*} [∀ x, TopologicalSpace (K' x)] {B' : ∀ x, Set (K' x)}
    {r' : ∀ ⦃x y : ι⦄, K' x → K' y → Prop} (h : IsGluing g B r) (φ : ∀ x, K' x → K x)
    (hφ : ∀ x, Continuous (φ x)) (hinj : ∀ x, Function.Injective (φ x))
    (hB : ∀ x a, a ∈ B' x ↔ φ x a ∈ B x)
    (hr : ∀ ⦃x y⦄ {a : K' x} {b : K' y}, r' a b ↔ r (φ x a) (φ y b))
    (hsat : ∀ ⦃x y⦄ {a : K' x} {b : K y}, r (φ x a) b → b ∈ range (φ y)) : IsGluing g B' r' where
  lt _ _ _ _ hab := h.lt (hr.1 hab)
  mem _ _ _ _ hab := (hB _ _).2 (h.mem (hr.1 hab))
  trans _ _ _ _ _ _ hab hbc := hr.2 (h.trans (hr.1 hab) (hr.1 hbc))
  eq_or x y z a b c hab hac := by
    rcases h.eq_or (hr.1 hab) (hr.1 hac) with h1 | h1 | h1
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
      exact Or.inl (by rw [hinj y (eq_of_heq h2)])
    · exact Or.inr (Or.inl (hr.2 h1))
    · exact Or.inr (Or.inr (hr.2 h1))
  isClosed_rel x y := by
    convert (h.isClosed_rel x y).preimage ((hφ x).prodMap (hφ y)) using 1
    exact Set.ext fun p => hr (a := p.1) (b := p.2)
  isClosed_boundary x := by
    convert (h.isClosed_boundary x).preimage (hφ x) using 1
    exact Set.ext (hB x)
  eventually x y a b hab hb := by
    filter_upwards [(hφ x).continuousAt.eventually
      (h.eventually (hr.1 hab) fun hb' => hb ((hB y b).2 hb'))] with a' h1 ha'
    obtain ⟨z, c, c', h2, h3, h4⟩ := h1 ((hB x a').1 ha')
    obtain ⟨c, rfl⟩ := hsat h2
    obtain ⟨c', rfl⟩ := hsat h4
    refine ⟨z, c, c', hr.2 h2, ?_, hr.2 h4⟩
    rcases h3 with h3 | h3
    · obtain ⟨rfl, h5⟩ := Sigma.mk.inj_iff.1 h3
      exact Or.inl (by rw [hinj z (eq_of_heq h5)])
    · exact Or.inr (hr.2 h3)

end IsGluing

end StatementNotions.KhovanovFlow
