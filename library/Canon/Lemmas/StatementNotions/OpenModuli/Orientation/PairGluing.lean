/-
The exact sequence of cochains of a glued pair of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.CocycleGlue
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.ShortExact

/-!
# Glued pairs of spaces

When a pair of spaces is glued from two others, the cochains of the first piece can be extended by
zero and those of the whole can be restricted to the second piece.  This gives a short exact
sequence.

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.isShortExact`.
-/

open Set Topology DetCohomology Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The pair `(Z, C)` is glued from `(X, A)` and `(Y, B)`, where `A` is what `X` shares with `Y` and
`C`, and the integer cocycles of `(Y, B)` extend to `(Z, C)`. -/
structure IsPairGluing (A : Set X) (B : Set Y) (C : Set Z) (i : X → Z) (j : Y → Z) : Prop where
  left : IsOpenEmbedding i
  right : IsOpenEmbedding j
  mem_range : ∀ z, z ∈ range i ∨ z ∈ range j
  isOpen : IsOpen C
  mem_left : ∀ x, x ∈ A ↔ i x ∈ C ∨ i x ∈ range j
  mem_right : ∀ y, y ∈ B ↔ j y ∈ C
  exists_cocycle : ∀ c : relCocycles B, ∃ e : relCocycles (i ⁻¹' C),
    ∀ {x y x' y'} (p : Path x y) (q : Path x' y'), (∀ t, i (p t) = j (q t)) →
      e.1 _ _ p = c.1 _ _ q

omit [TopologicalSpace Z] in
/-- The differences of a function at the ends of paths are a cocycle that extends another one. -/
theorem exists_cocycle_of_primitive {B : Set Y} {C : Set Z} {i : X → Z} {j : Y → Z}
    {c : relCocycles B} (f : X → ℤ) (hf : ∀ {x y x' y'} (p : Path x y) (q : Path x' y'),
      (∀ t, i (p t) = j (q t)) → f y - f x = c.1 _ _ q)
    (hC : ∀ {x y} (p : Path x y), (∀ t, i (p t) ∈ C) → f x = f y) :
    ∃ e : relCocycles (i ⁻¹' C), ∀ {x y x' y'} (p : Path x y) (q : Path x' y'),
      (∀ t, i (p t) = j (q t)) → e.1 _ _ p = c.1 _ _ q :=
  ⟨⟨fun x y _ => f y - f x, fun _ _ => (sub_add_sub_cancel' _ _ _).symm, fun _ => rfl,
    fun p hp => sub_eq_zero.2 (hC p hp).symm⟩, hf⟩

/-- Cocycles are equal if they agree on the paths in the members of a cover. -/
theorem relCocycles_ext {C : Set Z} {i : X → Z} {j : Y → Z} (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hij : ∀ z, z ∈ range i ∨ z ∈ range j) {c e : relCocycles C}
    (h : ∀ {x y} (p : Path x y), c.1 _ _ (p.map hi.continuous) = e.1 _ _ (p.map hi.continuous))
    (h' : ∀ {x y} (p : Path x y), c.1 _ _ (p.map hj.continuous) = e.1 _ _ (p.map hj.continuous)) :
    c = e := by
  refine sub_eq_zero.1 (Subtype.ext (funext fun x => funext fun y => funext fun p => ?_))
  refine (c - e).2.eq_zero_of_cover hi.isOpen_range hj.isOpen_range (B := univ) (fun z _ => hij z)
    (fun p _ hp => ?_) p fun _ => trivial
  change c.1 _ _ p - e.1 _ _ p = 0
  rw [sub_eq_zero]
  rcases hp with hp | hp
  · exact (VanKampen.congr_of_forall_eq c.1 _ _ fun t => (apply_liftPath hi p hp t).symm).trans
      ((h (liftPath hi p hp)).trans
        (VanKampen.congr_of_forall_eq e.1 _ _ fun t => apply_liftPath hi p hp t))
  · exact (VanKampen.congr_of_forall_eq c.1 _ _ fun t => (apply_liftPath hj p hp t).symm).trans
      ((h' (liftPath hj p hp)).trans
        (VanKampen.congr_of_forall_eq e.1 _ _ fun t => apply_liftPath hj p hp t))

namespace IsPairGluing

variable {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}

/-- The relative cocycles of the first piece extend by zero. -/
theorem exists_extension (h : IsPairGluing A B C i j) (c : relCocycles A) :
    ∃ e : relCocycles C, (∀ {x y} (p : Path x y), e.1 _ _ (p.map i.continuous) = c.1 _ _ p) ∧
      ∀ {x y} (p : Path x y), e.1 _ _ (p.map j.continuous) = 0 := by
  obtain ⟨f, hf, hi, hj⟩ := exists_isRelCocycle_glue h.left h.right h.mem_range c.2
    (0 : relCocycles B).2 fun p q hpq =>
      c.2.eq_zero p fun t => (h.mem_left _).2 (Or.inr ⟨q t, (hpq t).symm⟩)
  refine ⟨⟨f, hf.trans, hf.homotopic, fun p hp => ?_⟩, hi, hj⟩
  refine hf.eq_zero_of_cover h.left.isOpen_range h.right.isOpen_range (B := C)
    (fun z _ => h.mem_range z) (fun p hp hp' => ?_) p hp
  rcases hp' with hp' | hp'
  · refine (VanKampen.congr_of_forall_eq f _ _
      fun t => (apply_liftPath h.left p hp' t).symm).trans ((hi (liftPath h.left p hp')).trans ?_)
    refine c.2.eq_zero _ fun t => (h.mem_left _).2 (Or.inl ?_)
    rw [apply_liftPath h.left p hp' t]
    exact hp t
  · exact (VanKampen.congr_of_forall_eq f _ _
      fun t => (apply_liftPath h.right p hp' t).symm).trans (hj (liftPath h.right p hp'))

theorem extend_apply_right (h : IsPairGluing A B C i j) (f : relFunctions A) (y : Y) :
    extend i f.1 0 (j y) = 0 := by
  by_cases hy : ∃ x, i x = j y
  · obtain ⟨x, hx⟩ := hy
    rw [← hx, h.left.injective.extend_apply]
    exact f.2 x ((h.mem_left x).2 (Or.inr ⟨y, hx.symm⟩))
  · exact extend_apply' _ _ _ hy

/-- The extension by zero of the relative cochains of the first piece. -/
def extension (h : IsPairGluing A B C i j) : Square (relCoboundary A) (relCoboundary C) where
  φ₀ :=
    { toFun := fun f => ⟨extend i f.1 0, fun z hz => by
        by_cases hx : ∃ x, i x = z
        · obtain ⟨x, rfl⟩ := hx
          rw [h.left.injective.extend_apply]
          exact f.2 x ((h.mem_left x).2 (Or.inl hz))
        · exact extend_apply' _ _ _ hx⟩
      map_add' := fun f g => Subtype.ext <| by
        change extend i (f.1 + g.1) 0 = extend i f.1 0 + extend i g.1 0
        rw [← extend_add, add_zero]
      map_smul' := fun r f => Subtype.ext <| by
        change extend i (r • f.1) 0 = r • extend i f.1 0
        rw [← extend_smul, smul_zero] }
  φ₁ :=
    { toFun := fun c => (h.exists_extension c).choose
      map_add' := fun c e => relCocycles_ext h.left h.right h.mem_range
        (fun p => by
          rw [(h.exists_extension (c + e)).choose_spec.1 p]
          exact congrArg₂ (· + ·) ((h.exists_extension c).choose_spec.1 p).symm
            ((h.exists_extension e).choose_spec.1 p).symm)
        fun p => by
          rw [(h.exists_extension (c + e)).choose_spec.2 p]
          exact (congrArg₂ (· + ·) ((h.exists_extension c).choose_spec.2 p)
            ((h.exists_extension e).choose_spec.2 p)).symm
      map_smul' := fun r c => relCocycles_ext h.left h.right h.mem_range
        (fun p => by
          rw [(h.exists_extension (r • c)).choose_spec.1 p]
          exact congrArg (r • ·) ((h.exists_extension c).choose_spec.1 p).symm)
        fun p => by
          rw [(h.exists_extension (r • c)).choose_spec.2 p]
          exact ((congrArg (r • ·) ((h.exists_extension c).choose_spec.2 p)).trans
            (smul_zero r)).symm }
  comm f := relCocycles_ext h.left h.right h.mem_range
    (fun {x y} p => by
      refine Eq.trans ?_ ((h.exists_extension (relCoboundary A f)).choose_spec.1 p).symm
      change extend i f.1 0 (i y) - extend i f.1 0 (i x) = f.1 y - f.1 x
      rw [h.left.injective.extend_apply, h.left.injective.extend_apply])
    fun {x y} p => by
      refine Eq.trans ?_ ((h.exists_extension (relCoboundary A f)).choose_spec.2 p).symm
      change extend i f.1 0 (j y) - extend i f.1 0 (j x) = 0
      rw [h.extend_apply_right, h.extend_apply_right, sub_self]

theorem extension_apply (h : IsPairGluing A B C i j) (f : relFunctions A) (x : X) :
    (h.extension.φ₀ f).1 (i x) = f.1 x :=
  h.left.injective.extend_apply _ _ _

theorem extension_map (h : IsPairGluing A B C i j) (c : relCocycles A) {x y : X} (p : Path x y) :
    (h.extension.φ₁ c).1 _ _ (p.map i.continuous) = c.1 _ _ p :=
  (h.exists_extension c).choose_spec.1 p

theorem extension_map_right (h : IsPairGluing A B C i j) (c : relCocycles A) {x y : Y}
    (p : Path x y) : (h.extension.φ₁ c).1 _ _ (p.map j.continuous) = 0 :=
  (h.exists_extension c).choose_spec.2 p

theorem mapsTo_right (h : IsPairGluing A B C i j) : MapsTo j B C := fun y => (h.mem_right y).1

/-- A path in `Z` in the image of `Y` on which a cocycle is known. -/
theorem eq_map_right (h : IsPairGluing A B C i j) (c : ∀ x y : Z, Path x y → ℤ) {x y : Z}
    (p : Path x y) (hp : ∀ t, p t ∈ range j) :
    c _ _ p = c _ _ ((liftPath h.right p hp).map j.continuous) :=
  VanKampen.congr_of_forall_eq c _ _ fun t => (apply_liftPath h.right p hp t).symm

theorem eq_map_left (h : IsPairGluing A B C i j) (c : ∀ x y : Z, Path x y → ℤ) {x y : Z}
    (p : Path x y) (hp : ∀ t, p t ∈ range i) :
    c _ _ p = c _ _ ((liftPath h.left p hp).map i.continuous) :=
  VanKampen.congr_of_forall_eq c _ _ fun t => (apply_liftPath h.left p hp t).symm

/-- The relative cocycles of the second piece are restrictions. -/
theorem restrict_surjective₁ (h : IsPairGluing A B C i j) :
    Surjective (relRestrict j h.mapsTo_right).φ₁ := by
  intro c
  obtain ⟨f, hf⟩ := h.exists_cocycle c
  obtain ⟨e, he, hei, hej⟩ := exists_isRelCocycle_glue h.left h.right h.mem_range f.2 c.2
    fun p q => hf p q
  refine ⟨⟨e, he.trans, he.homotopic, fun p hp => ?_⟩, Subtype.ext ?_⟩
  · refine he.eq_zero_of_cover h.left.isOpen_range h.right.isOpen_range (B := C)
      (fun z _ => h.mem_range z) (fun p hp hp' => ?_) p hp
    rcases hp' with hp' | hp'
    · rw [h.eq_map_left e p hp', hei]
      refine f.2.eq_zero _ fun t => ?_
      rw [mem_preimage, apply_liftPath h.left p hp' t]
      exact hp t
    · rw [h.eq_map_right e p hp', hej]
      refine c.2.eq_zero _ fun t => (h.mem_right _).2 ?_
      rw [apply_liftPath h.right p hp' t]
      exact hp t
  · exact funext fun x => funext fun y => funext fun p => hej p

/-- The cochains of a glued pair are an extension of those of the pieces. -/
theorem isShortExact (h : IsPairGluing A B C i j) :
    IsShortExact h.extension (relRestrict j h.mapsTo_right) where
  injective₀ f g hfg := Subtype.ext <| funext fun x => by
    rw [← h.extension_apply, hfg, h.extension_apply]
  injective₁ c e hce := Subtype.ext <| funext fun x => funext fun y => funext fun p => by
    rw [← h.extension_map, hce, h.extension_map]
  surjective₀ g := by
    refine ⟨⟨extend j g.1 0, fun z hz => ?_⟩, Subtype.ext <| funext fun y =>
      h.right.injective.extend_apply _ _ _⟩
    by_cases hy : ∃ y, j y = z
    · obtain ⟨y, rfl⟩ := hy
      rw [h.right.injective.extend_apply]
      exact g.2 y ((h.mem_right y).2 hz)
    · exact extend_apply' _ _ _ hy
  surjective₁ := h.restrict_surjective₁
  exact₀ F := by
    refine ⟨fun hF => ?_, ?_⟩
    · have hF' : ∀ y, F.1 (j y) = 0 := fun y => congrFun (congrArg Subtype.val hF) y
      refine ⟨⟨F.1 ∘ i, fun x hx => ?_⟩, Subtype.ext <| funext fun z => ?_⟩
      · rcases (h.mem_left x).1 hx with hx | ⟨y, hy⟩
        · exact F.2 _ hx
        · exact (congrArg F.1 hy.symm).trans (hF' y)
      · rcases h.mem_range z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact h.extension_apply _ x
        · exact (h.extend_apply_right _ y).trans (hF' y).symm
    · rintro ⟨f, rfl⟩
      exact Subtype.ext <| funext fun y => h.extend_apply_right f y
  exact₁ c := by
    refine ⟨fun hc => ?_, ?_⟩
    · have hc' : ∀ {x y : Y} (p : Path x y), c.1 _ _ (p.map j.continuous) = 0 := fun {x y} p =>
        congrFun (congrFun (congrFun (congrArg Subtype.val hc) x) y) p
      have hA : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A) → c.1 _ _ (p.map i.continuous) = 0 := by
        intro x y p hp
        refine c.2.eq_zero_of_cover h.isOpen h.right.isOpen_range (B := C ∪ range j) subset_rfl
          (fun q _ hq => ?_) _ fun t => (h.mem_left _).1 (hp t)
        rcases hq with hq | hq
        · exact c.2.eq_zero q hq
        · rw [h.eq_map_right c.1 q hq, hc']
      let e : relCocycles A := ⟨((relRestrict i (mapsTo_empty _ C)).φ₁ c).1,
        ((relRestrict i (mapsTo_empty _ C)).φ₁ c).2.trans,
        ((relRestrict i (mapsTo_empty _ C)).φ₁ c).2.homotopic, hA⟩
      refine ⟨e, relCocycles_ext h.left h.right h.mem_range (fun p => h.extension_map e p)
        fun p => ?_⟩
      exact (h.extension_map_right e p).trans (hc' p).symm
    · rintro ⟨e, rfl⟩
      exact Subtype.ext <| funext fun x => funext fun y => funext fun p => h.extension_map_right e p

/-- Two disjoint pieces can be exchanged. -/
theorem symm (h : IsPairGluing A B C i j) (hij : ∀ x y, i x ≠ j y) : IsPairGluing B A C j i where
  left := h.right
  right := h.left
  mem_range z := (h.mem_range z).symm
  isOpen := h.isOpen
  mem_left y := (h.mem_right y).trans (or_iff_left fun ⟨x, hx⟩ => hij x y hx).symm
  mem_right x := (h.mem_left x).trans (or_iff_left fun ⟨y, hy⟩ => hij x y hy.symm)
  exists_cocycle _ := ⟨0, fun _ _ hpq => (hij _ _ (hpq 0).symm).elim⟩

end IsPairGluing

end StatementNotions.OpenModuli
