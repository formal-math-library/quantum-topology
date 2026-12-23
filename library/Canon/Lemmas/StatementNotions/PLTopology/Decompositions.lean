import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# Composites of gluings

A finite family of maps from compact piecewise-linear manifolds to another one is a gluing
decomposition if the disjoint union of the family can be glued to it in finitely many steps.
Decompositions can be refined.

## Main definitions

* `PLTopology.IsGluingMap u`: the map `u` is the composite map of a sequence of gluings.
* `PLTopology.IsDecomposition p`: the family of maps `p` is a gluing decomposition.

## Main results

* `PLTopology.IsGluingMap.comp`, `PLTopology.IsDisjointUnion.isGluingMap`: composites and disjoint
  unions of sequences of gluings.
* `PLTopology.IsDecomposition.comp`: decompositions of the parts of a decomposition.
-/

open Set Function Topology PLBlob

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-- The map `u` is the composite map of a sequence of gluings. -/
def IsGluingMap {X W : Manifold k} (u : X → W) : Prop :=
  ∃ s : GluingSequence X W, s.proj = u

theorem isGluingMap_homeo {X W : Manifold k} (e : X.Homeo W) : IsGluingMap e :=
  ⟨.homeo e, rfl⟩

theorem isGluingMap_proj {X W : Manifold (k + 1)} (g : Gluing X W) : IsGluingMap g.proj :=
  ⟨.glue g (.homeo (.refl _)), rfl⟩

theorem IsGluingMap.isPL {X W : Manifold k} {u : X → W} (hu : IsGluingMap u) : IsPL u := by
  obtain ⟨s, rfl⟩ := hu
  exact s.isPL_proj

/-- A gluing of `X` gives one of a manifold homeomorphic to `X`. -/
def gluingCompHomeo {X Y W : Manifold (k + 1)} (g : Gluing Y W) (e : X.Homeo Y) : Gluing X W where
  seam := g.seam
  fst := e.boundary.symm ∘ g.fst
  snd := e.boundary.symm ∘ g.snd
  isPL_fst := e.boundary.symm.isPL.comp g.isPL_fst
  isPL_snd := e.boundary.symm.isPL.comp g.isPL_snd
  fst_injective := (EquivLike.injective e.boundary.symm).comp g.fst_injective
  snd_injective := (EquivLike.injective e.boundary.symm).comp g.snd_injective
  disjoint_range := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (EquivLike.injective e.boundary.symm)).2 g.disjoint_range
  proj := g.proj ∘ e
  isPL_proj := g.isPL_proj.comp e.isPL
  proj_surjective := g.proj_surjective.comp (EquivLike.surjective e)
  proj_eq_iff x y := by
    have h (x : X) (p : Y.boundary) : x = X.incl (e.boundary.symm p) ↔ e x = Y.incl p := by
      rw [← (EquivLike.injective e).eq_iff, ← Manifold.incl_boundary, PLHomeo.apply_symm_apply]
    simp only [comp_apply, g.proj_eq_iff, h, (EquivLike.injective e).eq_iff]

theorem IsGluingMap.comp {X Y Z : Manifold k} {v : Y → Z} {u : X → Y} (hv : IsGluingMap v)
    (hu : IsGluingMap u) : IsGluingMap (v ∘ u) := by
  obtain ⟨s, rfl⟩ := hu
  induction s with
  | homeo e =>
    obtain ⟨_ | ⟨g, t⟩, rfl⟩ := hv
    · exact isGluingMap_homeo (e.trans _)
    · exact ⟨.glue (gluingCompHomeo g e) t, rfl⟩
  | glue g s ih =>
    obtain ⟨t, ht⟩ := ih hv
    exact ⟨.glue g t, congrArg (· ∘ g.proj) ht⟩

/-- A bijective piecewise-linear map between compact manifolds is a homeomorphism. -/
theorem exists_homeo_of_bijective {X Y : Manifold k} {w : X → Y} (hw : IsPL w) (hb : Bijective w) :
    ∃ e : X.Homeo Y, ⇑e = w := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hw hb.1
  exact ⟨e.trans (.ofEq (by rw [hb.2.range_eq, image_univ, Subtype.range_coe])),
    funext fun x => Subtype.ext (he x)⟩

/-- A gluing of a summand. -/
def gluingSummand {X Y M Z Z' : Manifold (k + 1)} {i : X → Z} {j : M → Z} {i' : Y → Z'}
    {j' : M → Z'} (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j') (g : Gluing X Y) {w : Z → Z'}
    (hw : IsPL w) (hi : ∀ x, w (i x) = i' (g.proj x)) (hj : ∀ m, w (j m) = j' m) : Gluing Z Z' where
  seam := g.seam
  fst := IsSum.boundaryLeft h ∘ g.fst
  snd := IsSum.boundaryLeft h ∘ g.snd
  isPL_fst := (IsSum.isPL_boundaryLeft h).comp g.isPL_fst
  isPL_snd := (IsSum.isPL_boundaryLeft h).comp g.isPL_snd
  fst_injective := (IsSum.boundaryLeft_injective h).comp g.fst_injective
  snd_injective := (IsSum.boundaryLeft_injective h).comp g.snd_injective
  disjoint_range := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (IsSum.boundaryLeft_injective h)).2 g.disjoint_range
  proj := w
  isPL_proj := hw
  proj_surjective z := by
    rcases IsSum.exists_left_or_right h' z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨x, rfl⟩ := g.proj_surjective y
      exact ⟨i x, hi x⟩
    · exact ⟨j m, hj m⟩
  proj_eq_iff x y := by
    have hne := IsSum.left_ne_right h
    have hne' := IsSum.left_ne_right h'
    simp only [comp_apply, IsSum.incl_boundaryLeft]
    rcases IsSum.exists_left_or_right h x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases IsSum.exists_left_or_right h y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simp only [hi, h'.injective_left.eq_iff, g.proj_eq_iff, h.injective_left.eq_iff]
    · simp [hi, hj, hne', hne, (hne _ _).symm]
    · simp [hi, hj, (hne' _ _).symm, (hne _ _).symm]
    · simp [hj, h'.injective_right.eq_iff, h.injective_right.eq_iff, (hne _ _).symm]

/-- A sequence of gluings of a summand. -/
theorem IsGluingMap.summand {X Y M Z Z' : Manifold k} {i : X → Z} {j : M → Z} {i' : Y → Z'}
    {j' : M → Z'} (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j') {u : X → Y}
    (hu : IsGluingMap u) {w : Z → Z'} (hi : ∀ x, w (i x) = i' (u x)) (hj : ∀ m, w (j m) = j' m) :
    IsGluingMap w := by
  obtain ⟨s, rfl⟩ := hu
  induction s with
  | homeo e =>
    have hw : IsPL w := IsSum.isPL_of_comp h
      ((funext hi : w ∘ i = i' ∘ e) ▸ h'.isPL_left.comp e.isPL)
      ((funext hj : w ∘ j = j') ▸ h'.isPL_right)
    obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hw ((IsSum.isDisjointUnion h).bijective_of_comp
      (IsSum.isDisjointUnion h') (u := Bool.rec id e)
        (Bool.rec bijective_id (EquivLike.bijective e)) (Bool.rec hj hi))
    exact isGluingMap_homeo e
  | @glue k X Y₀ Y g s ih =>
    obtain ⟨Z₀, i₀, j₀, h₀⟩ := exists_isSum Y₀ M
    obtain ⟨v, hv, hvi, hvj⟩ := IsSum.exists_desc h (h₀.isPL_left.comp g.isPL_proj) h₀.isPL_right
    obtain ⟨v', -, hvi', hvj'⟩ := IsSum.exists_desc h₀ (h'.isPL_left.comp s.isPL_proj) h'.isPL_right
    have hw : w = v' ∘ v := funext fun z => by
      rcases IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨m, rfl⟩
      · exact (hi x).trans (.symm <| (congrArg v' (hvi x)).trans (hvi' _))
      · exact (hj m).trans (.symm <| (congrArg v' (hvj m)).trans (hvj' _))
    exact hw ▸ (ih h₀ h' hvj' hvi').comp (isGluingMap_proj (gluingSummand h h₀ g hv hvi hvj))

/-- Sequences of gluings of two summands. -/
theorem IsGluingMap.sum {X Y M N Z Z' : Manifold k} {i : X → Z} {j : M → Z} {i' : Y → Z'}
    {j' : N → Z'} (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j') {u : X → Y}
    (hu : IsGluingMap u) {v : M → N} (hv : IsGluingMap v) {w : Z → Z'}
    (hi : ∀ x, w (i x) = i' (u x)) (hj : ∀ m, w (j m) = j' (v m)) : IsGluingMap w := by
  obtain ⟨Z₀, i₀, j₀, h₀⟩ := exists_isSum Y M
  obtain ⟨u', -, hui, huj⟩ := IsSum.exists_desc h (h₀.isPL_left.comp hu.isPL) h₀.isPL_right
  obtain ⟨v', -, hvi, hvj⟩ := IsSum.exists_desc h₀ h'.isPL_left (h'.isPL_right.comp hv.isPL)
  have hw : w = v' ∘ u' := funext fun z => by
    rcases IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨m, rfl⟩
    · exact (hi x).trans (.symm <| (congrArg v' (hui x)).trans (hvi _))
    · exact (hj m).trans (.symm <| (congrArg v' (huj m)).trans (hvj _))
  exact hw ▸ (IsGluingMap.summand (IsSum.symm h₀) (IsSum.symm h') hv hvj hvi).comp
    (IsGluingMap.summand h h₀ hu hui huj)

/-- The members of a family may be renamed. -/
theorem IsDisjointUnion.comp_equiv {ι κ : Type*} {X : κ → Manifold k} {Z : Manifold k}
    {i : ∀ a, X a → Z} (h : IsDisjointUnion i) (e : ι ≃ κ) : IsDisjointUnion fun a => i (e a) :=
  ⟨fun a => h.isPL (e a), h.bijective.comp (Equiv.sigmaCongrLeft (β := fun a => X a) e).bijective⟩

/-- A disjoint union is the disjoint union of one member of the family and that of the others. -/
theorem IsDisjointUnion.isSum {ι : Type*} {X : Option ι → Manifold k} {R Z : Manifold k}
    {i : ∀ a, X a → Z} (h : IsDisjointUnion i) {r : ∀ a, X (some a) → R} (hr : IsDisjointUnion r)
    {ρ : R → Z} (hρ : IsPL ρ) (hρr : ∀ a x, ρ (r a x) = i (some a) x) :
    Manifold.IsSum (i none) ρ where
  isPL_left := h.isPL none
  isPL_right := hρ
  injective_left := h.injective none
  injective_right y y' hy := by
    obtain ⟨a, x, rfl⟩ := hr.exists_eq y
    obtain ⟨b, x', rfl⟩ := hr.exists_eq y'
    rw [hρr, hρr] at hy
    cases h.eq_of_apply_eq hy
    rfl
  isCompl_range := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun z => ?_)⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨a, y, rfl⟩ := hr.exists_eq y
      rw [hρr] at hy
      cases h.eq_of_apply_eq hy
    · obtain ⟨_ | a, x, rfl⟩ := h.exists_eq z
      exacts [.inl ⟨x, rfl⟩, .inr ⟨r a x, hρr a x⟩]

/-- Sequences of gluings of the members of a finite family. -/
theorem IsDisjointUnion.isGluingMap {ι : Type*} [Finite ι] {X Y : ι → Manifold k}
    {Z Z' : Manifold k} {i : ∀ a, X a → Z} {i' : ∀ a, Y a → Z'} (h : IsDisjointUnion i)
    (h' : IsDisjointUnion i') {u : ∀ a, X a → Y a} (hu : ∀ a, IsGluingMap (u a)) {w : Z → Z'}
    (hw : ∀ a x, w (i a x) = i' a (u a x)) : IsGluingMap w := by
  induction ι using Finite.induction_empty_option generalizing Z Z' with
  | of_equiv e ih =>
    exact ih (h.comp_equiv e) (h'.comp_equiv e) (fun a => hu (e a)) fun a => hw (e a)
  | h_empty =>
    obtain ⟨e, rfl⟩ := exists_homeo_of_bijective (h.isPL_of_comp fun a => a.elim)
      (h.bijective_of_comp h' (fun a => a.elim) hw)
    exact isGluingMap_homeo e
  | h_option ih =>
    obtain ⟨R, r, hr⟩ := exists_isDisjointUnion fun a => X (some a)
    obtain ⟨R', r', hr'⟩ := exists_isDisjointUnion fun a => Y (some a)
    obtain ⟨ρ, hρ, hρr⟩ := hr.exists_desc fun a => h.isPL (some a)
    obtain ⟨ρ', hρ', hρr'⟩ := hr'.exists_desc fun a => h'.isPL (some a)
    obtain ⟨v, -, hv⟩ := hr.exists_desc fun a => (hr'.isPL a).comp (hu (some a)).isPL
    refine IsGluingMap.sum (h.isSum hr hρ hρr) (h'.isSum hr' hρ' hρr') (hu none)
      (ih hr hr' (fun a => hu (some a)) hv) (hw none) fun y => ?_
    obtain ⟨a, x, rfl⟩ := hr.exists_eq y
    rw [hρr, hw, hv, comp_apply, hρr']

/-- A family of maps to a manifold is a **gluing decomposition** of it if the disjoint union of the
family can be glued to the manifold in finitely many steps, with these maps as the composites. -/
def IsDecomposition {ι : Type*} {X : ι → Manifold k} {W : Manifold k} (p : ∀ a, X a → W) : Prop :=
  ∃ (Z : Manifold k) (i : ∀ a, X a → Z) (s : GluingSequence Z W), IsDisjointUnion i ∧
    ∀ a x, s.proj (i a x) = p a x

theorem isDecomposition_iff {ι : Type*} {X : ι → Manifold k} {W : Manifold k} {p : ∀ a, X a → W} :
    IsDecomposition p ↔ ∃ (Z : Manifold k) (i : ∀ a, X a → Z) (u : Z → W), IsDisjointUnion i ∧
      IsGluingMap u ∧ ∀ a x, u (i a x) = p a x := by
  constructor
  · rintro ⟨Z, i, s, hi, hs⟩
    exact ⟨Z, i, s.proj, hi, ⟨s, rfl⟩, hs⟩
  · rintro ⟨Z, i, _, hi, ⟨s, rfl⟩, hs⟩
    exact ⟨Z, i, s, hi, hs⟩

namespace IsDecomposition

variable {ι : Type*} {X : ι → Manifold k} {W : Manifold k} {p : ∀ a, X a → W}

/-- A decomposition of a manifold glues to one of any other manifold glued from it. -/
theorem isGluingMap_comp (hp : IsDecomposition p) {W' : Manifold k} {v : W → W'}
    (hv : IsGluingMap v) : IsDecomposition fun a => v ∘ p a := by
  obtain ⟨Z, i, u, hi, hu, hup⟩ := isDecomposition_iff.1 hp
  exact isDecomposition_iff.2 ⟨Z, i, v ∘ u, hi, hv.comp hu, fun a x => congrArg v (hup a x)⟩

/-- The members of a decomposition may be renamed. -/
theorem comp_equiv (hp : IsDecomposition p) {κ : Type*} (e : κ ≃ ι) :
    IsDecomposition fun a => p (e a) := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  exact ⟨Z, _, s, hi.comp_equiv e, fun a => hs (e a)⟩

/-- Decompositions of the parts of a decomposition. -/
theorem comp [Finite ι] (hp : IsDecomposition p) {κ : ι → Type*} {Y : ∀ a, κ a → Manifold k}
    {q : ∀ a b, Y a b → X a} (hq : ∀ a, IsDecomposition (q a)) :
    IsDecomposition fun c : Σ a, κ a => p c.1 ∘ q c.1 c.2 := by
  obtain ⟨Z, i, u, hi, hu, hup⟩ := isDecomposition_iff.1 hp
  choose N j t hj ht htq using fun a => isDecomposition_iff.1 (hq a)
  obtain ⟨M, n, hn⟩ := exists_isDisjointUnion N
  obtain ⟨w, -, hw⟩ := hn.exists_desc fun a => (hi.isPL a).comp (ht a).isPL
  have hnj : Bijective (Sigma.map id fun a (c : Σ b, Y a b) => j a c.1 c.2 :
      (Σ a, Σ b, Y a b) → Σ a, N a) :=
    ⟨injective_id.sigma_map fun a => (hj a).bijective.1,
      surjective_id.sigma_map fun a => (hj a).bijective.2⟩
  exact isDecomposition_iff.2 ⟨M, fun c => n c.1 ∘ j c.1 c.2, u ∘ w,
    ⟨fun c => (hn.isPL c.1).comp ((hj c.1).isPL c.2),
      (hn.bijective.comp hnj).comp (Equiv.sigmaAssoc fun a b => (Y a b : Type)).bijective⟩,
    hu.comp (hn.isGluingMap hi ht hw), fun c y => by simp only [comp_apply, hw, hup, htq]⟩

end IsDecomposition

/-- A homeomorphism is a decomposition. -/
theorem isDecomposition_homeo (ι : Type*) [Unique ι] {X W : Manifold k} (e : X.Homeo W) :
    IsDecomposition fun (_ : ι) (x : X) => e x :=
  ⟨X, fun _ => id, .homeo e, ⟨fun _ => isPL_id, fun _ _ h => Sigma.ext (Subsingleton.elim _ _)
    (heq_of_eq h), fun x => ⟨⟨default, x⟩, rfl⟩⟩, fun _ _ => rfl⟩

/-- A cover by two manifolds that meet in their boundaries is a decomposition. -/
theorem IsCover.isDecomposition {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X}
    {b : M' → X} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c') :
    IsDecomposition (X := fun t => cond t M M') (Bool.rec b a) := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  exact isDecomposition_iff.2 ⟨Z, _, _, IsSum.isDisjointUnion hij,
    isGluingMap_proj (gluingOfCover hij h),
    Bool.rec (gluingOfCover_proj_right hij h) (gluingOfCover_proj_left hij h)⟩

end PLTopology
