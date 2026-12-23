/-
Oriented families of surfaces with flags of filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeExists
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.OrientationTheory
import Canon.Lemmas.StatementNotions.OpenModuli.UnionExists

/-!
# Families of surfaces with flags of filling systems

An oriented family of surfaces with a monotone family of filling systems, indexed by a preorder, can
be pulled back, glued and united, like the families of surfaces themselves.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily`: oriented families of surfaces with monotone families of
  filling systems.
* `StatementNotions.OpenModuli.FlaggedFamily.IsIso`, `IsComposite`, `IsUnion`, `IsStrip`: their
  isomorphisms, composites, unions and strips.
-/

open ChainFactorization Set Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily

/-- An oriented family of surfaces with a monotone family of filling systems. -/
structure FlaggedFamily {L : Type u} (T : OrientationTheory L) (α β : OpenClosedBoundary L) (n : ℕ)
    (P : Type) [Preorder P] where
  /-- The surfaces. -/
  surface : SurfaceFamily α β n
  /-- The orientation. -/
  orientation : T.Or surface
  /-- The filling systems. -/
  flag : P → Set (ArcClass ((𝓡∂ 2).boundary surface.carrier))
  isFilling_flag : ∀ k, surface.IsFilling (flag k)
  monotone_flag : Monotone flag

namespace FlaggedFamily

variable {L : Type u} {T : OrientationTheory L} {α α' α'' β β' β'' γ γ' δ : OpenClosedBoundary L}
  {l m n : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- An isomorphism that respects orientations and filling systems. -/
def IsIso (x y : FlaggedFamily T α β n P)
    (φ : ExtendedSimplex n → x.surface.carrier → y.surface.carrier) : Prop :=
  ∃ h : SurfaceFamily.IsIso x.surface y.surface φ, T.Carries φ x.orientation y.orientation ∧
    ∀ k, y.flag k = h.isEmbeddingFamily.arcs '' x.flag k

/-- The family `z` is glued from `x` and `y`. -/
def IsComposite (x : FlaggedFamily T α β n P) (y : FlaggedFamily T β γ n P)
    (z : FlaggedFamily T α γ n P) (i : ExtendedSimplex n → x.surface.carrier → z.surface.carrier)
    (j : ExtendedSimplex n → y.surface.carrier → z.surface.carrier) : Prop :=
  ∃ h : SurfaceFamily.IsComposite x.surface y.surface z.surface i j,
    T.Glues i j x.orientation y.orientation z.orientation ∧ ∀ k, z.flag k =
      h.left.isEmbeddingFamily.arcs '' x.flag k ∪ h.right.isEmbeddingFamily.arcs '' y.flag k

/-- The family `z` is the union of `x` and `y`, whose earlier piece for the orientations is `y`. -/
def IsUnion (x : FlaggedFamily T α α' n P) (y : FlaggedFamily T β β' n P)
    (z : FlaggedFamily T (α.union β) (α'.union β') n P)
    (i : ExtendedSimplex n → x.surface.carrier → z.surface.carrier)
    (j : ExtendedSimplex n → y.surface.carrier → z.surface.carrier) : Prop :=
  ∃ h : SurfaceFamily.IsUnion x.surface y.surface z.surface i j,
    T.Glues j i y.orientation x.orientation z.orientation ∧ ∀ k, z.flag k =
      h.left.isEmbeddingFamily.arcs '' x.flag k ∪ h.right.isEmbeddingFamily.arcs '' y.flag k

/-- The family consists of positively oriented strips. -/
def IsStrip (e : BoundaryIso α β) (x : FlaggedFamily T α β n P) : Prop :=
  ∃ h : SurfaceFamily.IsStrip e x.surface, x.orientation = T.one h

/-- The pullback of a family. -/
def pull (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) (x : FlaggedFamily T α β n P) :
    FlaggedFamily T α β m Q where
  surface := x.surface.comap θ
  orientation := T.comap θ x.orientation
  flag k := x.flag (η k)
  isFilling_flag k := (x.isFilling_flag (η k)).comap θ
  monotone_flag := x.monotone_flag.comp η.monotone

/-- The family with the opposite orientation. -/
def reverse (x : FlaggedFamily T α β n P) : FlaggedFamily T α β n P :=
  { x with orientation := T.neg x.orientation }

theorem IsIso.refl (x : FlaggedFamily T α β n P) : IsIso x x fun _ z => z :=
  ⟨.refl _, T.carries_refl _, fun _ =>
    (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _).symm⟩

variable {x x' x'' : FlaggedFamily T α β n P}

theorem IsIso.exists_symm {φ} (h : IsIso x x' φ) : ∃ ψ, IsIso x' x ψ := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨ψ, hψ, h1, h2⟩ := h.exists_symm
  refine ⟨ψ, hψ, T.carries_symm h hψ h1 ho, fun k => ?_⟩
  rw [hf, h.isEmbeddingFamily.image_arcs_comp hψ.isEmbeddingFamily (.refl _) fun b x =>
    (h1 b x).symm, IsEmbeddingFamily.image_arcs_eq_self _ fun _ _ => rfl]

theorem IsIso.trans {φ ψ} (h : IsIso x x' φ) (h' : IsIso x' x'' ψ) :
    IsIso x x'' fun b => ψ b ∘ φ b := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨h', ho', hf'⟩ := h'
  refine ⟨h.trans h', T.carries_trans h h' ho ho', fun k => ?_⟩
  rw [hf', hf, h.isEmbeddingFamily.image_arcs_comp]
  exact fun _ _ => rfl

/-- Isomorphisms are pulled back. -/
theorem IsIso.pull {φ} (h : IsIso x x' φ) (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) :
    IsIso (x.pull θ η) (x'.pull θ η) fun b => φ (ExtendedSimplex.map θ b) := by
  obtain ⟨h, ho, hf⟩ := h
  refine ⟨h.comap θ, T.carries_comap θ h ho, fun k => (hf (η k)).trans ?_⟩
  rw [← h.isEmbeddingFamily.arcs_comap θ]
  rfl

variable (x) in
theorem exists_isIso_pull_id : ∃ φ, IsIso (x.pull id .id) x φ := by
  refine ⟨_, isIso_comap_id _, T.comap_id _, fun k => ?_⟩
  have h := (IsEmbeddingFamily.refl (n := n) x.surface.carrier).image_arcs_eq_self
    (fun _ _ => rfl) (x.flag k)
  exact h.symm

variable (x) in
theorem exists_isIso_pull_comp {R : Type} [Preorder R] (θ : Fin (m + 1) → Fin (n + 1))
    (θ' : Fin (l + 1) → Fin (m + 1)) (η : Q →o P) (η' : R →o Q) :
    ∃ φ, IsIso (x.pull (θ ∘ θ') (η.comp η')) ((x.pull θ η).pull θ' η') φ := by
  refine ⟨_, isIso_comap_comp _ _ _, T.comap_comp _ _ _, fun k => ?_⟩
  have h := (IsEmbeddingFamily.refl (n := l) x.surface.carrier).image_arcs_eq_self
    (fun _ _ => rfl) (x.flag (η (η' k)))
  exact h.symm

theorem IsIso.reverse {φ} (h : IsIso x x' φ) : IsIso x.reverse x'.reverse φ :=
  let ⟨h, ho, hf⟩ := h
  ⟨h, T.carries_neg ho, hf⟩

variable (x) in
theorem reverse_reverse : x.reverse.reverse = x := by
  rw [reverse, reverse, T.neg_neg]

variable (x) in
theorem pull_reverse (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) :
    x.reverse.pull θ η = (x.pull θ η).reverse := by
  rw [pull, reverse, T.comap_neg]
  rfl

section Composite

variable {y y' : FlaggedFamily T β γ n P} {z z' : FlaggedFamily T α γ n P}

variable (x y) in
theorem exists_isComposite : ∃ (z : FlaggedFamily T α γ n P) (i : _) (j : _),
    IsComposite x y z i j := by
  obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isComposite x.surface y.surface
  obtain ⟨c, hc⟩ := T.exists_glues h x.orientation y.orientation
  exact ⟨⟨Z, c, fun k => _, fun k => h.isFilling (x.isFilling_flag k) (y.isFilling_flag k),
    fun k l hkl => union_subset_union (image_mono (x.monotone_flag hkl))
      (image_mono (y.monotone_flag hkl))⟩, i, j, h, hc, fun _ => rfl⟩

variable {i : ExtendedSimplex n → x.surface.carrier → z.surface.carrier}
  {j : ExtendedSimplex n → y.surface.carrier → z.surface.carrier}

theorem IsComposite.exists_isIso {i' j' φ ψ} (h : IsComposite x y z i j)
    (h' : IsComposite x' y' z' i' j') (hφ : IsIso x x' φ) (hψ : IsIso y y' ψ) :
    ∃ χ, IsIso z z' χ := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨h', ho', hf'⟩ := h'
  obtain ⟨hφ, oφ, fφ⟩ := hφ
  obtain ⟨hψ, oψ, fψ⟩ := hψ
  obtain ⟨χ, hχ, h1, h2⟩ := h.exists_isIso h' hφ hψ
  refine ⟨χ, hχ, T.carries_of_glues h h' hφ hψ hχ h1 h2 ho ho' oφ oψ, fun k => ?_⟩
  rw [hf, hf', fφ, fψ, image_union]
  congr 1
  · exact hφ.isEmbeddingFamily.image_arcs_image_arcs h'.left.isEmbeddingFamily
      h.left.isEmbeddingFamily hχ.isEmbeddingFamily (fun b x => (h1 b x).symm) _
  · exact hψ.isEmbeddingFamily.image_arcs_image_arcs h'.right.isEmbeddingFamily
      h.right.isEmbeddingFamily hχ.isEmbeddingFamily (fun b x => (h2 b x).symm) _

theorem IsComposite.pull (h : IsComposite x y z i j) (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) :
    IsComposite (x.pull θ η) (y.pull θ η) (z.pull θ η) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) := by
  obtain ⟨h, ho, hf⟩ := h
  refine ⟨h.comap θ, T.glues_comap θ h ho, fun k => (hf (η k)).trans ?_⟩
  rw [← h.left.isEmbeddingFamily.arcs_comap θ, ← h.right.isEmbeddingFamily.arcs_comap θ]
  rfl

theorem IsComposite.reverse_left (h : IsComposite x y z i j) :
    IsComposite x.reverse y z.reverse i j :=
  let ⟨h, ho, hf⟩ := h
  ⟨h, T.glues_neg_left ho, hf⟩

theorem IsComposite.reverse_right (h : IsComposite x y z i j) :
    IsComposite x y.reverse z.reverse i j :=
  let ⟨h, ho, hf⟩ := h
  ⟨h, T.glues_neg_right ho, hf⟩

/-- Gluing is associative. -/
theorem IsComposite.assoc {w : FlaggedFamily T γ δ n P} {v : FlaggedFamily T β δ n P}
    {t : FlaggedFamily T α δ n P} {k l p q} (h : IsComposite x y z i j)
    (ht : IsComposite z w t k l) (hv : IsComposite y w v p q) : ∃ i j, IsComposite x v t i j := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨ht, ot, ft⟩ := ht
  obtain ⟨hv, ov, fv⟩ := hv
  obtain ⟨m, hm, h1, h2⟩ := h.assoc ht hv
  refine ⟨_, m, hm, T.assoc h ht hv hm h1 h2 ho ot ov, fun k => ?_⟩
  rw [ft, hf, fv, image_union, image_union, union_assoc]
  congr 1
  · exact h.left.isEmbeddingFamily.image_arcs_comp ht.left.isEmbeddingFamily
      hm.left.isEmbeddingFamily (fun _ _ => rfl) _
  congr 1
  · exact h.right.isEmbeddingFamily.image_arcs_image_arcs ht.left.isEmbeddingFamily
      hv.left.isEmbeddingFamily hm.right.isEmbeddingFamily (fun b x => (h1 b x).symm) _
  · exact (hv.right.isEmbeddingFamily.image_arcs_comp hm.right.isEmbeddingFamily
      ht.right.isEmbeddingFamily (fun b x => (h2 b x).symm) _).symm

end Composite

section Strip

variable {e : BoundaryIso α β}

/-- The filling systems of strips contain all arcs. -/
theorem IsStrip.flag_eq (h : IsStrip e x) (k : P) : x.flag k = univ :=
  h.1.isFilling_iff.1 (x.isFilling_flag k)

variable (T P) in
theorem exists_isStrip (n : ℕ) (e : BoundaryIso α β) (hα : α.numClosed = 0) :
    ∃ x : FlaggedFamily T α β n P, IsStrip e x := by
  obtain ⟨X, h⟩ := SurfaceFamily.exists_isStrip n e hα
  exact ⟨⟨X, T.one h, fun _ => univ, fun _ => h.isFilling_iff.2 rfl, monotone_const⟩, h, rfl⟩

theorem IsStrip.exists_isIso (h : IsStrip e x) (h' : IsStrip e x') : ∃ φ, IsIso x x' φ := by
  obtain ⟨φ, hφ⟩ := h.1.exists_isIso h'.1
  refine ⟨φ, hφ, ?_, fun k => ?_⟩
  · rw [h.2, h'.2]
    exact T.carries_one h.1 h'.1 hφ
  · rw [h'.flag_eq]
    exact (h'.1.isFilling_iff.1 (hφ.isFilling (x.isFilling_flag k))).symm

theorem IsStrip.pull (h : IsStrip e x) (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) :
    IsStrip e (x.pull θ η) :=
  ⟨h.1.comap θ, (congrArg (T.comap θ) h.2).trans (T.comap_one θ h.1)⟩

variable (x) in
/-- Gluing strips to the outgoing boundaries changes nothing. -/
theorem exists_isComposite_strip {s : FlaggedFamily T β β n P} (hs : IsStrip (.refl β) s) :
    ∃ i j, IsComposite x s x i j := by
  obtain ⟨j, h⟩ := exists_isComposite_refl_right hs.1 x.surface
  refine ⟨_, j, h, ?_, fun k => ?_⟩
  · rw [hs.2]
    exact T.glues_one_right hs.1 h _
  · rw [hs.1.image_arcs_union_right h (x.isFilling_flag k),
      IsEmbeddingFamily.image_arcs_eq_self _ fun _ _ => rfl]

variable (x) in
/-- Gluing strips to the incoming boundaries changes nothing. -/
theorem exists_strip_isComposite {s : FlaggedFamily T α α n P} (hs : IsStrip (.refl α) s) :
    ∃ i j, IsComposite s x x i j := by
  obtain ⟨j, h⟩ := exists_isComposite_refl_left hs.1 x.surface
  refine ⟨j, _, h, ?_, fun k => ?_⟩
  · rw [hs.2]
    exact T.glues_one_left hs.1 h _
  · rw [hs.1.image_arcs_union_left h (x.isFilling_flag k),
      IsEmbeddingFamily.image_arcs_eq_self _ fun _ _ => rfl]

/-- Strips glued to strips are strips. -/
theorem IsStrip.trans {f : BoundaryIso β γ} {y : FlaggedFamily T β γ n P}
    {z : FlaggedFamily T α γ n P} {i j} (hx : IsStrip e x) (hy : IsStrip f y)
    (h : IsComposite x y z i j) : IsStrip (e.trans f) z := by
  obtain ⟨h, ho, -⟩ := h
  refine ⟨hx.1.trans hy.1 h, T.eq_of_carries ?_⟩
  rw [hx.2, hy.2] at ho
  exact T.carries_of_glues h h (.refl _) (.refl _) (.refl _) (fun _ _ => rfl) (fun _ _ => rfl) ho
    (T.glues_one_one hx.1 hy.1 _ h) (T.carries_refl _) (T.carries_refl _)

end Strip

section Union

variable {x x' : FlaggedFamily T α α' n P} {y y' : FlaggedFamily T β β' n P}
  {z z' : FlaggedFamily T (α.union β) (α'.union β') n P}

variable (x y) in
theorem exists_isUnion : ∃ (z : FlaggedFamily T (α.union β) (α'.union β') n P) (i : _) (j : _),
    IsUnion x y z i j := by
  obtain ⟨Z, i, j, h⟩ := SurfaceFamily.exists_isUnion x.surface y.surface
  obtain ⟨c, hc⟩ := T.exists_glues_union h x.orientation y.orientation
  exact ⟨⟨Z, c, fun k => _, fun k => h.isFilling (x.isFilling_flag k) (y.isFilling_flag k),
    fun k l hkl => union_subset_union (image_mono (x.monotone_flag hkl))
      (image_mono (y.monotone_flag hkl))⟩, i, j, h, hc, fun _ => rfl⟩

variable {i : ExtendedSimplex n → x.surface.carrier → z.surface.carrier}
  {j : ExtendedSimplex n → y.surface.carrier → z.surface.carrier}

theorem IsUnion.exists_isIso {i' j' φ ψ} (h : IsUnion x y z i j) (h' : IsUnion x' y' z' i' j')
    (hφ : IsIso x x' φ) (hψ : IsIso y y' ψ) : ∃ χ, IsIso z z' χ := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨h', ho', hf'⟩ := h'
  obtain ⟨hφ, oφ, fφ⟩ := hφ
  obtain ⟨hψ, oψ, fψ⟩ := hψ
  obtain ⟨χ, hχ, h1, h2⟩ := h.exists_isIso h' hφ hψ
  refine ⟨χ, hχ, T.carries_of_glues_union h h' hφ hψ hχ h1 h2 ho ho' oφ oψ, fun k => ?_⟩
  rw [hf, hf', fφ, fψ, image_union]
  congr 1
  · exact hφ.isEmbeddingFamily.image_arcs_image_arcs h'.left.isEmbeddingFamily
      h.left.isEmbeddingFamily hχ.isEmbeddingFamily (fun b x => (h1 b x).symm) _
  · exact hψ.isEmbeddingFamily.image_arcs_image_arcs h'.right.isEmbeddingFamily
      h.right.isEmbeddingFamily hχ.isEmbeddingFamily (fun b x => (h2 b x).symm) _

theorem IsUnion.pull (h : IsUnion x y z i j) (θ : Fin (m + 1) → Fin (n + 1)) (η : Q →o P) :
    IsUnion (x.pull θ η) (y.pull θ η) (z.pull θ η) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) := by
  obtain ⟨h, ho, hf⟩ := h
  refine ⟨h.comap θ, T.glues_comap_union θ h ho, fun k => (hf (η k)).trans ?_⟩
  rw [← h.left.isEmbeddingFamily.arcs_comap θ, ← h.right.isEmbeddingFamily.arcs_comap θ]
  rfl

theorem IsUnion.reverse_left (h : IsUnion x y z i j) : IsUnion x.reverse y z.reverse i j :=
  let ⟨h, ho, hf⟩ := h
  ⟨h, T.glues_neg_right ho, hf⟩

theorem IsUnion.reverse_right (h : IsUnion x y z i j) : IsUnion x y.reverse z.reverse i j :=
  let ⟨h, ho, hf⟩ := h
  ⟨h, T.glues_neg_left ho, hf⟩

/-- Unions of strips are strips. -/
theorem IsUnion.isStrip {e : BoundaryIso α α'} {f : BoundaryIso β β'} (h : IsUnion x y z i j)
    (hx : IsStrip e x) (hy : IsStrip f y) : IsStrip (e.union f) z := by
  obtain ⟨h, ho, -⟩ := h
  refine ⟨h.isStrip hx.1 hy.1, T.eq_of_carries ?_⟩
  rw [hx.2, hy.2] at ho
  exact T.carries_of_glues_union h h (.refl _) (.refl _) (.refl _) (fun _ _ => rfl)
    (fun _ _ => rfl) ho (T.glues_one_one_union hx.1 hy.1 _ h) (T.carries_refl _) (T.carries_refl _)

/-- Unions of composites are composites of unions, up to the sign of the exchange. -/
theorem IsUnion.interchange {w : FlaggedFamily T α' α'' n P} {w' : FlaggedFamily T β' β'' n P}
    {u : FlaggedFamily T (α'.union β') (α''.union β'') n P}
    {s : FlaggedFamily T (α.union β) (α''.union β'') n P} {v : FlaggedFamily T α α'' n P}
    {v' : FlaggedFamily T β β'' n P} {i' j' k k' p p' q q'} (h : IsUnion x y z i j)
    (hu : IsUnion w w' u i' j') (hs : IsComposite z u s k k') (hv : IsComposite x w v p p')
    (hv' : IsComposite y w' v' q q') : ∃ f g, IsUnion v v'
      (if Even (T.degree w'.surface * T.degree x.surface) then s else s.reverse) f g := by
  obtain ⟨h, ho, hf⟩ := h
  obtain ⟨hu, ou, fu⟩ := hu
  obtain ⟨hs, os, fs⟩ := hs
  obtain ⟨hv, ov, fv⟩ := hv
  obtain ⟨hv', ov', fv'⟩ := hv'
  obtain ⟨f, g, hfg, f1, f2, g1, g2⟩ := h.interchange hu hs hv hv'
  have key := T.interchange h hu hs hv hv' hfg f1 f2 g1 g2 ho ou os ov ov'
  have hflag : ∀ k, s.flag k = hfg.left.isEmbeddingFamily.arcs '' v.flag k ∪
      hfg.right.isEmbeddingFamily.arcs '' v'.flag k := fun k => by
    rw [fs, hf, fu, fv, fv', image_union, image_union, image_union, image_union,
      union_union_union_comm]
    congr 2
    · exact h.left.isEmbeddingFamily.image_arcs_image_arcs hs.left.isEmbeddingFamily
        hv.left.isEmbeddingFamily hfg.left.isEmbeddingFamily (fun b x => (f1 b x).symm) _
    · exact hu.left.isEmbeddingFamily.image_arcs_image_arcs hs.right.isEmbeddingFamily
        hv.right.isEmbeddingFamily hfg.left.isEmbeddingFamily (fun b x => (f2 b x).symm) _
    · exact h.right.isEmbeddingFamily.image_arcs_image_arcs hs.left.isEmbeddingFamily
        hv'.left.isEmbeddingFamily hfg.right.isEmbeddingFamily (fun b x => (g1 b x).symm) _
    · exact hu.right.isEmbeddingFamily.image_arcs_image_arcs hs.right.isEmbeddingFamily
        hv'.right.isEmbeddingFamily hfg.right.isEmbeddingFamily (fun b x => (g2 b x).symm) _
  by_cases hE : Even (T.degree w'.surface * T.degree x.surface)
  · rw [if_pos hE] at key ⊢
    exact ⟨f, g, hfg, key, hflag⟩
  · rw [if_neg hE] at key ⊢
    exact ⟨f, g, hfg, key, hflag⟩

/-- Unions are associative up to strips. -/
theorem IsUnion.assoc {u : FlaggedFamily T γ γ' n P}
    {v : FlaggedFamily T ((α.union β).union γ) ((α'.union β').union γ') n P}
    {a : FlaggedFamily T ((α'.union β').union γ') (α'.union (β'.union γ')) n P}
    {t : FlaggedFamily T ((α.union β).union γ) (α'.union (β'.union γ')) n P}
    {w : FlaggedFamily T (β.union γ) (β'.union γ') n P}
    {q : FlaggedFamily T (α.union (β.union γ)) (α'.union (β'.union γ')) n P}
    {b : FlaggedFamily T ((α.union β).union γ) (α.union (β.union γ)) n P} {k l p p' r r' f g}
    (h : IsUnion x y z i j) (hv : IsUnion z u v k l) (ha : IsStrip (.assoc α' β' γ') a)
    (ht : IsComposite v a t p p') (hw : IsUnion y u w r r') (hq : IsUnion x w q f g)
    (hb : IsStrip (.assoc α β γ) b) : ∃ i j, IsComposite b q t i j := by
  obtain ⟨h, oh, fh⟩ := h
  obtain ⟨hv, ov, fv⟩ := hv
  obtain ⟨ht, ot, ft⟩ := ht
  obtain ⟨hw, ow, fw⟩ := hw
  obtain ⟨hq, oq, fq⟩ := hq
  obtain ⟨c, m, hm, m1, m2, m3⟩ := h.assoc hv ha.1 ht hw hq hb.1
  refine ⟨c, m, hm, ?_, fun k => ?_⟩
  · rw [hb.2]
    rw [ha.2] at ot
    exact T.union_assoc h hv ha.1 ht hw hq hb.1 hm m1 m2 m3 oh ov ot ow oq
  · have h1 := hv.left.isEmbeddingFamily.comp h.left.isEmbeddingFamily
    have h2 := hv.left.isEmbeddingFamily.comp h.right.isEmbeddingFamily
    have h3 := hq.right.isEmbeddingFamily.comp hw.left.isEmbeddingFamily
    have h4 := hq.right.isEmbeddingFamily.comp hw.right.isEmbeddingFamily
    rw [hb.1.image_arcs_union_left hm (q.isFilling_flag k), ft,
      ha.1.image_arcs_union_right ht (v.isFilling_flag k), fv, fh, fq, fw]
    simp only [image_union, union_assoc]
    rw [
      h.left.isEmbeddingFamily.image_arcs_comp hv.left.isEmbeddingFamily h1 fun _ _ => rfl,
      h.right.isEmbeddingFamily.image_arcs_comp hv.left.isEmbeddingFamily h2 fun _ _ => rfl,
      hw.left.isEmbeddingFamily.image_arcs_comp hq.right.isEmbeddingFamily h3 fun _ _ => rfl,
      hw.right.isEmbeddingFamily.image_arcs_comp hq.right.isEmbeddingFamily h4 fun _ _ => rfl]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
    · exact h1.image_arcs_image_arcs ht.left.isEmbeddingFamily hq.left.isEmbeddingFamily
        hm.right.isEmbeddingFamily (fun b x => (m1 b x).symm) _
    · exact h2.image_arcs_image_arcs ht.left.isEmbeddingFamily h3
        hm.right.isEmbeddingFamily (fun b x => (m2 b x).symm) _
    · exact hv.right.isEmbeddingFamily.image_arcs_image_arcs ht.left.isEmbeddingFamily h4
        hm.right.isEmbeddingFamily (fun b x => (m3 b x).symm) _

/-- Unions can be exchanged up to strips and a sign. -/
theorem IsUnion.swap {a : FlaggedFamily T (α'.union β') (β'.union α') n P}
    {t : FlaggedFamily T (α.union β) (β'.union α') n P}
    {q : FlaggedFamily T (β.union α) (β'.union α') n P}
    {b : FlaggedFamily T (α.union β) (β.union α) n P} {p p' f g} (h : IsUnion x y z i j)
    (ha : IsStrip (.swap α' β') a) (ht : IsComposite z a t p p') (hq : IsUnion y x q f g)
    (hb : IsStrip (.swap α β) b) : ∃ i j, IsComposite b q
      (if Even (T.degree x.surface * T.degree y.surface) then t else t.reverse) i j := by
  obtain ⟨h, oh, fh⟩ := h
  obtain ⟨ht, ot, ft⟩ := ht
  obtain ⟨hq, oq, fq⟩ := hq
  obtain ⟨c, m, hm, m1, m2⟩ := h.swap ha.1 ht hq hb.1
  rw [ha.2] at ot
  have key := T.union_swap h ha.1 ht hq hb.1 hm m1 m2 oh ot oq
  rw [← hb.2] at key
  have hflag : ∀ k, t.flag k = hm.left.isEmbeddingFamily.arcs '' b.flag k ∪
      hm.right.isEmbeddingFamily.arcs '' q.flag k := fun k => by
    rw [hb.1.image_arcs_union_left hm (q.isFilling_flag k), ft,
      ha.1.image_arcs_union_right ht (z.isFilling_flag k), fh, fq, image_union, image_union,
      union_comm]
    refine congrArg₂ _ ?_ ?_
    · exact h.right.isEmbeddingFamily.image_arcs_image_arcs ht.left.isEmbeddingFamily
        hq.left.isEmbeddingFamily hm.right.isEmbeddingFamily (fun b x => (m1 b x).symm) _
    · exact h.left.isEmbeddingFamily.image_arcs_image_arcs ht.left.isEmbeddingFamily
        hq.right.isEmbeddingFamily hm.right.isEmbeddingFamily (fun b x => (m2 b x).symm) _
  by_cases hE : Even (T.degree x.surface * T.degree y.surface)
  · rw [if_pos hE] at key ⊢
    exact ⟨c, m, hm, key, hflag⟩
  · rw [if_neg hE] at key ⊢
    exact ⟨c, m, hm, key, hflag⟩

end Union

/-- The union with the empty surface is the surface up to strips. -/
theorem IsUnion.empty {α β : OpenBoundary L}
    {o : FlaggedFamily T (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n P}
    {x : FlaggedFamily T α.1 β.1 n P}
    {z : FlaggedFamily T ((OpenBoundary.empty L).union α).1 ((OpenBoundary.empty L).union β).1 n P}
    {a : FlaggedFamily T ((OpenBoundary.empty L).union β).1 β.1 n P}
    {t : FlaggedFamily T ((OpenBoundary.empty L).union α).1 β.1 n P}
    {b : FlaggedFamily T ((OpenBoundary.empty L).union α).1 α.1 n P} {i j p p'}
    (ho : IsStrip (.refl _) o) (h : IsUnion o x z i j) (ha : IsStrip β.emptyUnion a)
    (ht : IsComposite z a t p p') (hb : IsStrip α.emptyUnion b) : ∃ i j, IsComposite b x t i j := by
  obtain ⟨h, oh, fh⟩ := h
  obtain ⟨ht, ot, ft⟩ := ht
  obtain ⟨c, hm⟩ := SurfaceFamily.IsUnion.empty ho.1 h ha.1 ht hb.1
  refine ⟨c, _, hm, ?_, fun k => ?_⟩
  · rw [hb.2]
    rw [ha.2] at ot
    rw [ho.2] at oh
    exact T.union_empty ho.1 h ha.1 ht hb.1 hm oh ot
  · rw [hb.1.image_arcs_union_left hm (x.isFilling_flag k), ft,
      ha.1.image_arcs_union_right ht (z.isFilling_flag k), fh, image_union]
    have he : o.flag k = ∅ := eq_empty_of_forall_notMem fun c _ => by
      obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
      exact (ho.1.exists_eq ((ExtendedSimplex.chart n).symm 0) (γ.1 0)).choose.elim0
    rw [he, image_empty, image_empty, empty_union]
    exact h.right.isEmbeddingFamily.image_arcs_comp ht.left.isEmbeddingFamily
      hm.right.isEmbeddingFamily (fun _ _ => rfl) _

end FlaggedFamily

end StatementNotions.OpenModuli
