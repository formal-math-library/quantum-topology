/-
Fields on manifolds that are covered by pieces.
-/
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# Fields on manifolds that are covered by pieces

A field is determined by its restrictions to pieces that cover the manifold.  Fields on pieces that
meet in their boundaries and agree there form a field on the union.

## Main results

* `PLBlob.SystemOfFields.eq_of_restricts₂`, `PLBlob.SystemOfFields.eq_of_restricts₃`: uniqueness.
* `PLBlob.SystemOfFields.restricts_of_isCover`: restrictions to pieces determine those to the union.
* `PLBlob.SystemOfFields.exists_restricts_of_isCover`,
  `PLBlob.SystemOfFields.exists_restricts_of_seams`: existence.
-/

open Set PLTopology

namespace PLBlob.SystemOfFields

variable {n k l : ℕ} (S : SystemOfFields n)

section Union

variable {Z₁ Z₂ Z₃ W : Manifold k}

/-- Functions on the summands of a disjoint union form a function on it. -/
theorem exists_comp_eq_comp_eq {Z : Manifold k} {i : Z₁ → Z} {j : Z₂ → Z}
    (h : Manifold.IsSum i j) {T : Type*} (f₁ : Z₁ → T) (f₂ : Z₂ → T) :
    ∃ f : Z → T, f ∘ i = f₁ ∧ f ∘ j = f₂ := by
  have hb : Function.Bijective (Sum.elim i j) := by
    refine ⟨?_, fun z => ?_⟩
    · rintro (x | x) (y | y) hxy
      · exact congrArg _ (h.injective_left hxy)
      · exact absurd hxy (IsSum.left_ne_right h _ _)
      · exact absurd hxy.symm (IsSum.left_ne_right h _ _)
      · exact congrArg _ (h.injective_right hxy)
    · rcases IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  let e := Equiv.ofBijective _ hb
  exact ⟨Sum.elim f₁ f₂ ∘ e.symm, funext fun x => congrArg _ (e.symm_apply_apply (.inl x)),
    funext fun x => congrArg _ (e.symm_apply_apply (.inr x))⟩

/-- Two maps to a manifold form one map, along which fields with given restrictions to the two
sources have a given restriction. -/
theorem exists_restricts_union {V : Manifold l} (f₁ : Z₁ → V) (f₂ : Z₂ → V) :
    ∃ (Z : Manifold k) (f : Z → V), range f = range f₁ ∪ range f₂ ∧ ∀ z₁ z₂, ∃ z, ∀ c,
      S.Restricts f₁ c z₁ → S.Restricts f₂ c z₂ → S.Restricts f c z := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum Z₁ Z₂
  obtain ⟨f, rfl, rfl⟩ := exists_comp_eq_comp_eq hij f₁ f₂
  refine ⟨Z, f, ?_, fun z₁ z₂ => ?_⟩
  · have h : range i ∪ range j = univ := hij.isCompl_range.sup_eq_top
    rw [range_comp, range_comp, ← image_union, h, image_univ]
  · obtain ⟨z, h₁, h₂⟩ := S.exists_sum hij z₁ z₂
    exact ⟨z, fun c hc₁ hc₂ => S.restricts_sum hij h₁ h₂ hc₁ hc₂⟩

variable {S}

/-- A field is determined by its restrictions to two pieces that cover the manifold. -/
theorem eq_of_restricts₂ {f₁ : Z₁ → W} {f₂ : Z₂ → W} (h : ∀ w, w ∈ range f₁ ∨ w ∈ range f₂)
    {c c' : S.Field W} {z₁ z₂} (h₁ : S.Restricts f₁ c z₁) (h₂ : S.Restricts f₂ c z₂)
    (h₁' : S.Restricts f₁ c' z₁) (h₂' : S.Restricts f₂ c' z₂) : c = c' := by
  obtain ⟨Z, f, hf, H⟩ := S.exists_restricts_union f₁ f₂
  obtain ⟨z, hz⟩ := H z₁ z₂
  exact S.eq_of_restricts_surjective (fun w => (hf ▸ h w : w ∈ range f)) (hz c h₁ h₂)
    (hz c' h₁' h₂')

/-- A field is determined by its restrictions to three pieces that cover the manifold. -/
theorem eq_of_restricts₃ {f₁ : Z₁ → W} {f₂ : Z₂ → W} {f₃ : Z₃ → W}
    (h : ∀ w, w ∈ range f₁ ∨ w ∈ range f₂ ∨ w ∈ range f₃) {c c' : S.Field W} {z₁ z₂ z₃}
    (h₁ : S.Restricts f₁ c z₁) (h₂ : S.Restricts f₂ c z₂) (h₃ : S.Restricts f₃ c z₃)
    (h₁' : S.Restricts f₁ c' z₁) (h₂' : S.Restricts f₂ c' z₂) (h₃' : S.Restricts f₃ c' z₃) :
    c = c' := by
  obtain ⟨Z, f, hf, H⟩ := S.exists_restricts_union f₁ f₂
  obtain ⟨z, hz⟩ := H z₁ z₂
  refine eq_of_restricts₂ (f₁ := f) (f₂ := f₃) (fun w => ?_) (hz c h₁ h₂) h₃ (hz c' h₁' h₂') h₃'
  rw [hf]
  exact (or_assoc (a := w ∈ range f₁)).2 (h w)

end Union

variable {S}

/-- A field on a manifold that is glued from two pieces is the restriction of `v` if its
restrictions to the pieces are those of `v`. -/
theorem restricts_of_restricts₂ {Z₁ Z₂ Z W : Manifold (k + 1)} {V : Manifold l} {i : Z₁ → Z}
    {j : Z₂ → Z} (h : Manifold.IsSum i j) (g : Gluing Z W) {f : W → V} {v w z₁ z₂}
    (h₁ : S.Restricts (g.proj ∘ i) w z₁) (h₂ : S.Restricts (g.proj ∘ j) w z₂)
    (h₁' : S.Restricts (f ∘ g.proj ∘ i) v z₁) (h₂' : S.Restricts (f ∘ g.proj ∘ j) v z₂) :
    S.Restricts f v w := by
  obtain ⟨z, hz₁, hz₂⟩ := S.exists_sum h z₁ z₂
  exact S.restricts_glue g (S.restricts_sum h hz₁ hz₂ h₁ h₂) (S.restricts_sum h hz₁ hz₂ h₁' h₂')

/-- A field on a manifold that is covered by two pieces is the restriction of `v` if its
restrictions to the pieces are those of `v`. -/
theorem restricts_of_isCover {W M M' : Manifold (k + 1)} {V : Manifold l} {N : Manifold k}
    {a : M → W} {b : M' → W} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c')
    {f : W → V} {v w x x'} (hx : S.Restricts a w x) (hx' : S.Restricts b w x')
    (hvx : S.Restricts (f ∘ a) v x) (hvx' : S.Restricts (f ∘ b) v x') : S.Restricts f v w := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  have ha : _ ∘ i = a := funext (gluingOfCover_proj_left hij h)
  have hb : _ ∘ j = b := funext (gluingOfCover_proj_right hij h)
  exact restricts_of_restricts₂ hij (gluingOfCover hij h) (by rwa [ha]) (by rwa [hb]) (by rwa [ha])
    (by rwa [hb])

/-- An empty manifold has only one field. -/
theorem eq_of_isEmpty {X : Manifold k} [IsEmpty X] (x y : S.Field X) : x = y := by
  have h : Manifold.IsSum (id : X → X) id := ⟨isPL_id, isPL_id, Function.injective_id,
    Function.injective_id, .of_eq (Set.ext isEmptyElim) (Set.ext isEmptyElim)⟩
  obtain ⟨z, hx, hy⟩ := S.exists_sum h x y
  exact S.restricts_unique hx hy

/-- Every field restricts to an empty manifold of the same dimension. -/
theorem restricts_of_isEmpty {X E : Manifold k} [IsEmpty E] (f : E → X) (x : S.Field X)
    (e : S.Field E) : S.Restricts f x e := by
  have h : Manifold.IsSum f (id : X → X) := by
    refine ⟨?_, isPL_id, Function.injective_of_subsingleton f, Function.injective_id, ?_⟩
    · exact isPL_of_affine (continuous_of_const isEmptyElim) 0 isEmptyElim
    · rw [range_id, range_eq_empty f]
      exact isCompl_bot_top
  obtain ⟨e', he⟩ := S.exists_restricts_summand h x
  exact eq_of_isEmpty e' e ▸ he

/-- A map whose image lies in the boundary. -/
theorem exists_incl_comp_eq {D : Manifold l} {X : Manifold (k + 1)} {f : D → X} (hf : IsPL f)
    (h : ∀ y, f y ∈ range X.incl) : ∃ g : D → X.boundary, IsPL g ∧ X.incl ∘ g = f := by
  choose g hg using h
  exact ⟨g, (isPL_iff_val fun y => congrArg Subtype.val (hg y).symm).1 hf, funext hg⟩

/-- Two pieces that cover a manifold and meet in their boundaries: fields on them that agree there
form a field on their union. -/
theorem exists_restricts_of_isCover {W M M' : Manifold (k + 1)} {N : Manifold k} {a : M → W}
    {b : M' → W} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c') {x : S.Field M}
    {x' : S.Field M'} {y : S.Field N} (hx : S.Restricts (M.incl ∘ c) x y)
    (hx' : S.Restricts (M'.incl ∘ c') x' y) : ∃ w, S.Restricts a w x ∧ S.Restricts b w x' := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  obtain ⟨z, hz, hz'⟩ := S.exists_sum hij x x'
  have hy : S.Restricts (i ∘ M.incl ∘ c) z y := S.restricts_comp hz hx
  have hy' : S.Restricts (j ∘ M'.incl ∘ c') z y := S.restricts_comp hz' hx'
  obtain ⟨w, hw⟩ := S.exists_glue (gluingOfCover hij h) z y hy hy'
  refine ⟨w, ?_, ?_⟩
  · exact (funext (gluingOfCover_proj_left hij h) : _ ∘ i = a) ▸ S.restricts_comp hw hz
  · exact (funext (gluingOfCover_proj_right hij h) : _ ∘ j = b) ▸ S.restricts_comp hw hz'

/-- Fields on a disjoint union of two pieces and on a third piece, which meet in two copies of a
manifold `D` in their boundaries, form a field on their union if they agree there. -/
theorem exists_restricts_of_seams {W B Y E : Manifold (k + 1)} {D : Manifold k} {β : B → W}
    {τ : Y → W} {σ : E → W} {ι₁ : D → B} {ι₂ : D → Y} {s₁ s₂ : D → E} (hβ : IsPL β) (hτ : IsPL τ)
    (hσ : IsPL σ) (hβi : Function.Injective β) (hτi : Function.Injective τ)
    (hσi : Function.Injective σ) (hι₁ : IsPL ι₁) (hι₂ : IsPL ι₂) (hs₁ : IsPL s₁) (hs₂ : IsPL s₂)
    (hs₁i : Function.Injective s₁) (hs₂i : Function.Injective s₂)
    (hι₁b : ∀ y, ι₁ y ∈ range B.incl) (hι₂b : ∀ y, ι₂ y ∈ range Y.incl)
    (hs₁b : ∀ y, s₁ y ∈ range E.incl) (hs₂b : ∀ y, s₂ y ∈ range E.incl)
    (hcover : ∀ w, w ∈ range β ∨ w ∈ range τ ∨ w ∈ range σ) (hβτ : ∀ x y, β x ≠ τ y)
    (hβσ : ∀ x q, β x = σ q ↔ ∃ y, x = ι₁ y ∧ q = s₁ y)
    (hτσ : ∀ x q, τ x = σ q ↔ ∃ y, x = ι₂ y ∧ q = s₂ y)
    {b : S.Field B} {a : S.Field Y} {z : S.Field E} {d : S.Field D} (hb : S.Restricts ι₁ b d)
    (ha : S.Restricts ι₂ a d) (hz₁ : S.Restricts s₁ z d) (hz₂ : S.Restricts s₂ z d) :
    ∃ c, S.Restricts β c b ∧ S.Restricts τ c a ∧ S.Restricts σ c z := by
  have hβs (y) : β (ι₁ y) = σ (s₁ y) := (hβσ _ _).2 ⟨y, rfl, rfl⟩
  have hτs (y) : τ (ι₂ y) = σ (s₂ y) := (hτσ _ _).2 ⟨y, rfl, rfl⟩
  have hss (x y) : s₁ x ≠ s₂ y := fun h => hβτ (ι₁ x) (ι₂ y) (by rw [hβs, h, hτs])
  have hι₁i : Function.Injective ι₁ := fun x y h => hs₁i (hσi (by rw [← hβs, h, hβs]))
  have hι₂i : Function.Injective ι₂ := fun x y h => hs₂i (hσi (by rw [← hτs, h, hτs]))
  obtain ⟨M, i, j, hij⟩ := exists_isSum B Y
  obtain ⟨N, u, v, huv⟩ := exists_isSum D D
  obtain ⟨f, hf, hfi, hfj⟩ := IsSum.exists_desc hij hβ hτ
  obtain ⟨g, hg, hgu, hgv⟩ := IsSum.exists_desc huv (hij.isPL_left.comp hι₁)
    (hij.isPL_right.comp hι₂)
  obtain ⟨s, hs, hsu, hsv⟩ := IsSum.exists_desc huv hs₁ hs₂
  have hgb : ∀ y, g y ∈ range M.incl := by
    intro y
    rcases IsSum.exists_left_or_right huv y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨x, hx⟩ := hι₁b y
      exact ⟨IsSum.boundaryLeft hij x, by rw [hgu, IsSum.incl_boundaryLeft, hx]; rfl⟩
    · obtain ⟨x, hx⟩ := hι₂b y
      exact ⟨IsSum.boundaryLeft (IsSum.symm hij) x, by rw [hgv, IsSum.incl_boundaryLeft, hx]; rfl⟩
  have hsb : ∀ y, s y ∈ range E.incl := by
    intro y
    rcases IsSum.exists_left_or_right huv y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [hsu y ▸ hs₁b y, hsv y ▸ hs₂b y]
  obtain ⟨g, hg, rfl⟩ := exists_incl_comp_eq hg hgb
  obtain ⟨s, hs, rfl⟩ := exists_incl_comp_eq hs hsb
  have hfi' : f ∘ i = β := funext hfi
  have hfj' : f ∘ j = τ := funext hfj
  have h : IsCover f σ g s := by
    refine ⟨hf, hσ, ?_, hσi, fun w => ?_, hg, hs, ?_, ?_, ?_⟩
    · intro x y hxy
      rcases IsSum.exists_left_or_right hij x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases IsSum.exists_left_or_right hij y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
          simp only [hfi, hfj] at hxy
      exacts [congrArg i (hβi hxy), absurd hxy (hβτ _ _), absurd hxy.symm (hβτ _ _),
        congrArg j (hτi hxy)]
    · rcases hcover w with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h
      exacts [.inl ⟨i x, hfi x⟩, .inl ⟨j x, hfj x⟩, .inr h]
    · intro x y hxy
      have hxy' : (M.incl ∘ g) x = (M.incl ∘ g) y := congrArg M.incl hxy
      rcases IsSum.exists_left_or_right huv x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases IsSum.exists_left_or_right huv y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
          simp only [hgu, hgv] at hxy'
      · exact congrArg u (hι₁i (hij.injective_left hxy'))
      · exact absurd hxy' (IsSum.left_ne_right hij _ _)
      · exact absurd hxy'.symm (IsSum.left_ne_right hij _ _)
      · exact congrArg v (hι₂i (hij.injective_right hxy'))
    · intro x y hxy
      have hxy' : (E.incl ∘ s) x = (E.incl ∘ s) y := congrArg E.incl hxy
      rcases IsSum.exists_left_or_right huv x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases IsSum.exists_left_or_right huv y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
          simp only [hsu, hsv] at hxy'
      · exact congrArg u (hs₁i hxy')
      · exact absurd hxy' (hss _ _)
      · exact absurd hxy'.symm (hss _ _)
      · exact congrArg v (hs₂i hxy')
    · intro x q
      rcases IsSum.exists_left_or_right hij x with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hfi, hβσ]
        constructor
        · rintro ⟨y, rfl, rfl⟩
          exact ⟨u y, (hgu y).symm, (hsu y).symm⟩
        · rintro ⟨p, hp, rfl⟩
          rcases IsSum.exists_left_or_right huv p with ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact ⟨y, hij.injective_left (hp.trans (hgu y)), hsu y⟩
          · exact absurd (hp.trans (hgv y)) (IsSum.left_ne_right hij _ _)
      · rw [hfj, hτσ]
        constructor
        · rintro ⟨y, rfl, rfl⟩
          exact ⟨v y, (hgv y).symm, (hsv y).symm⟩
        · rintro ⟨p, hp, rfl⟩
          rcases IsSum.exists_left_or_right huv p with ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact absurd (hp.trans (hgu y)).symm (IsSum.left_ne_right hij _ _)
          · exact ⟨y, hij.injective_right (hp.trans (hgv y)), hsv y⟩
  have hgu' : (M.incl ∘ g) ∘ u = i ∘ ι₁ := funext hgu
  have hgv' : (M.incl ∘ g) ∘ v = j ∘ ι₂ := funext hgv
  have hsu' : (E.incl ∘ s) ∘ u = s₁ := funext hsu
  have hsv' : (E.incl ∘ s) ∘ v = s₂ := funext hsv
  obtain ⟨x, hxb, hxa⟩ := S.exists_sum hij b a
  obtain ⟨y, hyu, hyv⟩ := S.exists_sum huv d d
  obtain ⟨w, hw, hwz⟩ := exists_restricts_of_isCover h (x := x) (x' := z) (y := y)
    (S.restricts_sum huv hyu hyv (hgu' ▸ S.restricts_comp hxb hb) (hgv' ▸ S.restricts_comp hxa ha))
    (S.restricts_sum huv hyu hyv (hsu' ▸ hz₁) (hsv' ▸ hz₂))
  exact ⟨w, hfi' ▸ S.restricts_comp hw hxb, hfj' ▸ S.restricts_comp hw hxa, hwz⟩


end PLBlob.SystemOfFields
