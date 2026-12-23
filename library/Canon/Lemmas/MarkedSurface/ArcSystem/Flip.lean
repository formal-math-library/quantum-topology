/-
Flips of tagged triangulations.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem.NormalForm
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Basic

/-!
# Flips of tagged triangulations

Suppose that in every triangulation of the system each arc other than one enclosed by a loop of the
triangulation has exactly one flip, each puncture is an end and no loop is alone at its base
puncture.  Then every tagged arc of a tagged triangulation has exactly one flip, and both tagged
triangulations are triangulations with the same change of tags which differ by a flip.  So a rule
that gives triangulations matrices, blind to the exchange of a loop with the arc it encloses and
turning flips into mutations, does the same for tagged triangulations.

* `ArcSystem.HasFlips`: the hypotheses.
* `ArcSystem.HasFlips.existsUnique_taggedFlip`, `HasFlips.exists_flip_presentation`.
* `ArcSystem.HasFlips.matrix_taggedFlip`.
-/

open Set Function

namespace MarkedSurface.ArcSystem

variable {A V : Type*} {S : ArcSystem A V} {X : Set A}

/-- What the theory of tagged flips needs of a system: flips of triangulations, and the arcs at
punctures. -/
structure HasFlips (S : ArcSystem A V) : Prop where
  /-- An arc that no loop of the triangulation encloses has exactly one flip. -/
  existsUnique_flip : ∀ {X : Set A}, S.IsTriangulation X → ∀ x ∈ X,
    (∀ l ∈ X, ∀ b, ¬ S.IsLoop l x b) →
      ∃! x', x' ≠ x ∧ S.IsTriangulation (insert x' (X \ {x}))
  /-- A puncture that is an end of an arc is an end in every triangulation. -/
  exists_mem_ends : ∀ {X : Set A}, S.IsTriangulation X → ∀ {q a}, S.puncture q → q ∈ S.ends a →
    ∃ c ∈ X, q ∈ S.ends c
  /-- A loop of a triangulation is not alone at its base puncture. -/
  exists_ne_mem_ends : ∀ {X : Set A}, S.IsTriangulation X → ∀ x ∈ X, ∀ {q}, S.puncture q →
    S.ends x = {q} → ∃ c ∈ X, c ≠ x ∧ q ∈ S.ends c

/-- An arc that no loop of the triangulation encloses is not alone at any puncture. -/
theorem HasFlips.exists_other (hS : S.HasFlips) (hX : S.IsTriangulation X) {x : A} (hx : x ∈ X)
    (hin : ∀ l ∈ X, ∀ b, ¬ S.IsLoop l x b) {q : V} (hq : S.puncture q) (hqx : q ∈ S.ends x) :
    ∃ c ∈ X, c ≠ x ∧ q ∈ S.ends c := by
  obtain ⟨u, v, huv⟩ := S.exists_ends_eq x
  by_cases hloop : S.ends x = {q}
  · exact hS.exists_ne_mem_ends hX x hx hq hloop
  · by_contra hne
    push Not at hne
    obtain ⟨p, hp, hpq⟩ : ∃ p ∈ S.ends x, p ≠ q := by
      by_contra h
      push Not at h
      exact hloop (Subset.antisymm h (singleton_subset_iff.2 hqx))
    obtain ⟨l, hl⟩ := S.exists_isLoop hq hqx hp hpq
    refine hin l (hX.loop_mem hl hx fun c hc hqc => ?_) q hl
    by_contra e
    exact hne c hc e hqc

/-- The tagged arc of an arc not enclosed in the triangulation has exactly one flip, which is
that of the flipped arc. -/
theorem HasFlips.flip_image_tag (hS : S.HasFlips) (hX : S.IsTriangulation X) {x : A} (hx : x ∈ X)
    (hin : ∀ l ∈ X, ∀ b, ¬ S.IsLoop l x b) :
    ∃ x', x' ≠ x ∧ S.IsTriangulation (insert x' (X \ {x})) ∧
      S.IsTaggedTriangulation (insert (S.tag x') (S.tag '' X \ {S.tag x})) ∧
      ∀ γ, γ ≠ S.tag x → S.IsTaggedTriangulation (insert γ (S.tag '' X \ {S.tag x})) →
        γ = S.tag x' := by
  obtain ⟨x', ⟨hne, htri⟩, huniq⟩ := hS.existsUnique_flip hX x hx hin
  have himg : ∀ z, insert (S.tag z) (S.tag '' X \ {S.tag x}) = S.tag '' insert z (X \ {x}) :=
    fun z => by rw [image_insert_eq, image_sdiff tag_injective, image_singleton]
  refine ⟨x', hne, htri, himg x' ▸ htri.image_tag, fun γ hγ hT => ?_⟩
  -- no puncture has all tags notched after the flip
  have hu : S.unanimous (insert γ (S.tag '' X \ {S.tag x})) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro q ⟨⟨α, -, hqα⟩, hall⟩
    obtain ⟨hqe, hqP⟩ := α.notched_subset hqα
    obtain ⟨c, hc, hqc⟩ := hS.exists_mem_ends hX hqP hqe
    obtain ⟨d, hd, hdx, hqd⟩ : ∃ d ∈ X, d ≠ x ∧ q ∈ S.ends d := by
      by_cases e : c = x
      · exact hS.exists_other hX hx hin hqP (e ▸ hqc)
      · exact ⟨c, hc, e, hqc⟩
    exact not_mem_notched_tag hqd (hall (S.tag d)
      (Or.inr ⟨mem_image_of_mem _ hd, fun h => hdx (tag_injective h)⟩)
      (ends_subset_ends_tag d hqd))
  obtain ⟨Y, hY, hYeq⟩ := hT.exists_image_tag hu
  obtain ⟨z, -, rfl⟩ : γ ∈ S.tag '' Y := hYeq ▸ mem_insert γ _
  rw [himg] at hYeq
  rw [← (image_eq_image tag_injective).1 hYeq] at hY
  exact congrArg _ (huniq z ⟨fun h => hγ (congrArg _ h), hY⟩)

/-- Changing the tags at the enclosed puncture exchanges the tagged arcs of a loop and of the
arc it encloses. -/
theorem toggle_singleton_tag_loop {l a : A} {b : V} (hl : S.IsLoop l a b) :
    (S.tag l).toggle {b} = S.tag a ∧ (S.tag a).toggle {b} = S.tag l := by
  obtain ⟨e1, e2⟩ := tag_of_isLoop hl
  obtain ⟨f1, f2⟩ := tag_of_not_isEnclosing (not_isEnclosing_of_isLoop hl)
  have h : (S.tag l).toggle {b} = S.tag a := by
    refine Tagged.ext (by rw [Tagged.arc_toggle, e1, f1]) (Set.ext fun q => ?_)
    simp only [Tagged.mem_notched_toggle, e2, f2, mem_singleton_iff, not_true, and_false,
      mem_empty_iff_false]
  exact ⟨h, by rw [← h, Tagged.toggle_self]⟩

/-- Changing the tags at an enclosed puncture fixes the tagged arcs of the other arcs of the
triangulation. -/
theorem IsTriangulation.toggle_singleton_tag (hX : S.IsTriangulation X) {l a c : A} {b : V}
    (hl : S.IsLoop l a b) (hlX : l ∈ X) (hc : c ∈ X) (hca : c ≠ a) (hcl : c ≠ l) :
    (S.tag c).toggle {b} = S.tag c := by
  have hb : b ∉ S.ends (S.tag c).arc := by
    intro hb
    by_cases hce : S.IsEnclosing c
    · obtain ⟨a', b', hlc⟩ := hce
      rw [(tag_of_isLoop hlc).1] at hb
      obtain rfl := (hX.enclosed hl hlX).2 a' (hX.enclosed hlc hc).1 hb
      obtain ⟨-, p', -, ha', hlc'⟩ := S.ends_of_isLoop hlc
      by_cases hbb : b' = b
      · subst hbb
        exact hcl (S.isLoop_unique hlc hl)
      · have hbp : b = p' := by
          rw [ha'] at hb
          exact hb.resolve_right (Ne.symm hbb)
        exact hca ((hX.enclosed hl hlX).2 c hc (by rw [hlc', hbp]; exact rfl))
    · rw [(tag_of_not_isEnclosing hce).1] at hb
      exact hca ((hX.enclosed hl hlX).2 c hc hb)
  refine Tagged.ext rfl (Set.ext fun q => ?_)
  rw [Tagged.mem_notched_toggle]
  constructor
  · rintro ⟨⟨hq, -⟩, hq'⟩
    have : q ≠ b := fun e => hb (e ▸ hq)
    simpa [this] using hq'
  · intro hq
    have hq' := (S.tag c).notched_subset hq
    have : q ≠ b := fun e => hb (e ▸ hq'.1)
    exact ⟨hq', by simp [hq, this]⟩

section Labelled

variable {ι : Type*} [DecidableEq ι]

/-- Exchanging the labels of a loop and of the arc it encloses while changing the tags at the
enclosed puncture gives the same labelled tagged arcs. -/
theorem IsTriangulation.toggle_tag_swap {T₀ : ι → A} (hi₀ : Injective T₀)
    (hX : S.IsTriangulation (range T₀)) {k l : ι} {b : V} (hl : S.IsLoop (T₀ l) (T₀ k) b)
    (σ : Set V) (i : ι) :
    (S.tag (T₀ (Equiv.swap k l i))).toggle (symmDiff {b} σ) = (S.tag (T₀ i)).toggle σ := by
  rw [← Tagged.toggle_toggle]
  congr 1
  by_cases hik : i = k
  · rw [hik, Equiv.swap_apply_left, (toggle_singleton_tag_loop hl).1]
  by_cases hil : i = l
  · rw [hil, Equiv.swap_apply_right, (toggle_singleton_tag_loop hl).2]
  rw [Equiv.swap_apply_of_ne_of_ne hik hil, hX.toggle_singleton_tag hl (mem_range_self l)
    (mem_range_self i) (fun e => hik (hi₀ e)) (fun e => hil (hi₀ e))]

omit [DecidableEq ι] in
/-- A tagged triangulation can be written as a triangulation with changed tags so that a given
label is not that of an enclosed arc. -/
theorem exists_presentation {T : ι → S.Tagged} (hinj : Injective T)
    (hT : S.IsTaggedTriangulation (range T)) (k : ι) :
    ∃ (σ : Set V) (T₀ : ι → A), Injective T₀ ∧ S.IsTriangulation (range T₀) ∧
      (∀ i, T i = (S.tag (T₀ i)).toggle σ) ∧ ∀ i b, ¬ S.IsLoop (T₀ i) (T₀ k) b := by
  classical
  obtain ⟨T₀, hass, hi₀, hX, -⟩ := exists_isAssociated hinj hT
  have htag : ∀ i, T i = (S.tag (T₀ i)).toggle (S.unanimous (range T)) := fun i => by
    rw [(isAssociated_iff hT).1 hass i, Tagged.toggle_self]
  by_cases hin : ∀ i b, ¬ S.IsLoop (T₀ i) (T₀ k) b
  · exact ⟨_, T₀, hi₀, hX, htag, hin⟩
  push Not at hin
  obtain ⟨l, b, hl⟩ := hin
  refine ⟨symmDiff {b} (S.unanimous (range T)), T₀ ∘ Equiv.swap k l,
    hi₀.comp (Equiv.injective _), by rwa [EquivLike.range_comp], fun i => ?_, fun i c hc => ?_⟩
  · rw [htag i, comp_apply, hX.toggle_tag_swap hi₀ hl]
  · rw [comp_apply, comp_apply, Equiv.swap_apply_left] at hc
    exact not_isEnclosing_of_isLoop hc ⟨_, _, hl⟩

/-- Replacing a label of an injective family replaces its element of the range. -/
theorem range_update_eq {α : Type*} {T : ι → α} (hinj : Injective T) (k : ι) (γ : α) :
    range (update T k γ) = insert γ (range T \ {T k}) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i = k
    · exact Or.inl (by rw [h, update_self])
    · exact Or.inr ⟨⟨i, (update_of_ne h _ _).symm⟩, by
        rw [update_of_ne h]
        exact fun e => h (hinj e)⟩
  · rintro (rfl | ⟨⟨i, rfl⟩, hi⟩)
    · exact ⟨k, update_self ..⟩
    · exact ⟨i, update_of_ne (fun e => hi (by rw [e]; exact rfl)) _ _⟩

/-- A tagged triangulation and each of its flips are two triangulations that differ by a flip,
with the same change of tags. -/
theorem HasFlips.exists_flip_presentation (hS : S.HasFlips) {T : ι → S.Tagged}
    (hinj : Injective T) (hT : S.IsTaggedTriangulation (range T)) (k : ι) :
    ∃ (σ : Set V) (T₀ : ι → A) (x' : A), Injective T₀ ∧ S.IsTriangulation (range T₀) ∧
      (∀ i, T i = (S.tag (T₀ i)).toggle σ) ∧ (∀ i b, ¬ S.IsLoop (T₀ i) (T₀ k) b) ∧
      x' ≠ T₀ k ∧ Injective (update T₀ k x') ∧ S.IsTriangulation (range (update T₀ k x')) ∧
      (S.tag x').toggle σ ≠ T k ∧
      S.IsTaggedTriangulation (range (update T k ((S.tag x').toggle σ))) ∧
      (∀ i, update T k ((S.tag x').toggle σ) i = (S.tag (update T₀ k x' i)).toggle σ) ∧
      ∀ γ, γ ≠ T k → S.IsTaggedTriangulation (range (update T k γ)) →
        γ = (S.tag x').toggle σ := by
  obtain ⟨σ, T₀, hi₀, hX, htag, hin⟩ := exists_presentation hinj hT k
  obtain ⟨x', hne, htri, hgood, huniq⟩ := hS.flip_image_tag hX (mem_range_self k)
    (fun l ⟨i, hi⟩ b => hi ▸ hin i b)
  have hcomp : ∀ γ, Tagged.toggle σ '' insert γ (S.tag '' range T₀ \ {S.tag (T₀ k)}) =
      insert (γ.toggle σ) (range T \ {T k}) := fun γ => by
    rw [image_insert_eq, image_sdiff (Tagged.toggle_injective σ), image_singleton, htag k,
      ← range_comp, ← range_comp]
    exact congrArg (fun f => insert (γ.toggle σ) (range f \ _)) (funext fun i => (htag i).symm)
  have hx' : ∀ i, i ≠ k → T₀ i ≠ x' := by
    intro i hi e
    -- otherwise the flipped triangulation is contained in the old one
    have hsub : range (update T₀ k x') ⊆ range T₀ := by
      rw [range_update_eq hi₀]
      exact insert_subset ⟨i, e⟩ sdiff_subset
    have hk : T₀ k ∈ range (update T₀ k x') := by
      rw [range_update_eq hi₀]
      exact htri.2 _ fun c hc => hX.compatible (mem_range_self k)
        (hsub (by rw [range_update_eq hi₀]; exact hc))
    rw [range_update_eq hi₀] at hk
    exact hk.elim (Ne.symm hne) fun h => h.2 rfl
  refine ⟨σ, T₀, x', hi₀, hX, htag, hin, hne, ?_, by rw [range_update_eq hi₀]; exact htri, ?_, ?_,
    fun i => ?_, fun γ hγ hγT => ?_⟩
  · intro i j e
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · rw [hi, update_self, update_of_ne hj] at e
      exact absurd e.symm (hx' j hj)
    · rw [hj, update_self, update_of_ne hi] at e
      exact absurd e (hx' i hi)
    · rw [update_of_ne hi, update_of_ne hj] at e
      exact hi₀ e
  · rw [htag k]
    exact fun e => hne (tag_injective (Tagged.toggle_injective σ e))
  · rw [range_update_eq hinj, ← hcomp]
    exact hgood.image_toggle σ
  · by_cases hi : i = k
    · rw [hi, update_self, update_self]
    · rw [update_of_ne hi, update_of_ne hi, htag i]
  · rw [range_update_eq hinj, ← γ.toggle_self σ, ← hcomp] at hγT
    have h2 := hγT.image_toggle σ
    simp only [image_image, Tagged.toggle_self, image_id'] at h2
    have h3 : γ.toggle σ ≠ S.tag (T₀ k) := fun e => hγ (by
      rw [htag k, ← e, Tagged.toggle_self])
    exact (congrArg (Tagged.toggle σ) (huniq _ h3 h2) ▸ (γ.toggle_self σ)).symm

/-- Every tagged arc of a tagged triangulation has exactly one flip. -/
theorem HasFlips.existsUnique_taggedFlip (hS : S.HasFlips) {T : ι → S.Tagged}
    (hinj : Injective T) (hT : S.IsTaggedTriangulation (range T)) (k : ι) :
    ∃! γ, γ ≠ T k ∧ S.IsTaggedTriangulation (range (update T k γ)) := by
  obtain ⟨σ, T₀, x', -, -, -, -, -, -, -, hne, htri, -, huniq⟩ :=
    hS.exists_flip_presentation hinj hT k
  exact ⟨_, ⟨hne, htri⟩, fun γ hγ => huniq γ hγ.1 hγ.2⟩

omit [DecidableEq ι] in
/-- The matrix of associated arcs is that of any way to write the tagged arcs as a triangulation
with changed tags, when loops and the arcs they enclose have equal rows and columns. -/
theorem matrix_of_presentation [Finite ι] {M : (ι → A) → Matrix ι ι ℤ → Prop}
    (hrelabel : ∀ (T₀ : ι → A) B (e : Equiv.Perm ι), M T₀ B → M (T₀ ∘ e) (B.submatrix e e))
    (hpair : ∀ (T₀ : ι → A) B i j b, M T₀ B → S.IsLoop (T₀ i) (T₀ j) b →
      ∀ x, B i x = B j x ∧ B x i = B x j)
    {T : ι → S.Tagged} (hinj : Injective T) (hT : S.IsTaggedTriangulation (range T)) {σ : Set V}
    {T₁ T₀ : ι → A} (hi₁ : Injective T₁) (h₁ : S.IsTriangulation (range T₁))
    (htag : ∀ i, T i = (S.tag (T₁ i)).toggle σ) (hass : S.IsAssociated T T₀)
    {B : Matrix ι ι ℤ} (hB : M T₁ B) : M T₀ B := by
  obtain ⟨T₂, hass₂, hi₂, h₂, huniq⟩ := exists_isAssociated hinj hT
  obtain rfl := huniq T₀ hass
  obtain ⟨e, he, hcase⟩ := exists_perm_of_toggle_tag_eq hi₁ hi₂ h₁ h₂
    (σ := σ) (τ := S.unanimous (range T)) fun i => by
      rw [← htag i, (isAssociated_iff hT).1 hass i, Tagged.toggle_self]
  rw [show T₀ = T₁ ∘ e from funext he]
  convert hrelabel T₁ B e hB
  ext i j
  have hrow : ∀ i x, B (e i) x = B i x ∧ B x (e i) = B x i := fun i x => by
    rcases hcase i with h | ⟨b, h | h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · exact ⟨(hpair _ B _ _ b hB h x).1.symm, (hpair _ B _ _ b hB h x).2.symm⟩
    · exact hpair _ B _ _ b hB h x
  rw [Matrix.submatrix_apply, (hrow i _).1, (hrow j _).2]

/-- A rule that gives triangulations matrices, blind to the exchange of a loop with the arc it
encloses and turning flips into `μ`, turns tagged flips into `μ` on the associated arcs. -/
theorem HasFlips.matrix_taggedFlip [Finite ι] (hS : S.HasFlips)
    {M : (ι → A) → Matrix ι ι ℤ → Prop} {μ : Matrix ι ι ℤ → ι → Matrix ι ι ℤ}
    (hex : ∀ T₀ : ι → A, Injective T₀ → S.IsTriangulation (range T₀) → ∃ B, M T₀ B)
    (huniq : ∀ (T₀ : ι → A) B B', Injective T₀ → S.IsTriangulation (range T₀) → M T₀ B →
      M T₀ B' → B = B')
    (hrelabel : ∀ (T₀ : ι → A) B (e : Equiv.Perm ι), M T₀ B → M (T₀ ∘ e) (B.submatrix e e))
    (hpair : ∀ (T₀ : ι → A) B i j b, M T₀ B → S.IsLoop (T₀ i) (T₀ j) b →
      ∀ x, B i x = B j x ∧ B x i = B x j)
    (hflip : ∀ (T₀ : ι → A) k x' B B', Injective T₀ → S.IsTriangulation (range T₀) →
      (∀ i b, ¬ S.IsLoop (T₀ i) (T₀ k) b) → x' ≠ T₀ k → Injective (update T₀ k x') →
      S.IsTriangulation (range (update T₀ k x')) → M T₀ B → M (update T₀ k x') B' → B' = μ B k)
    {T : ι → S.Tagged} (hinj : Injective T) (hT : S.IsTaggedTriangulation (range T)) {k : ι}
    {γ : S.Tagged} (hγ : γ ≠ T k) (hγT : S.IsTaggedTriangulation (range (update T k γ)))
    {T₀ T₀' : ι → A} (hass : S.IsAssociated T T₀) (hass' : S.IsAssociated (update T k γ) T₀')
    {B B' : Matrix ι ι ℤ} (hB : M T₀ B) (hB' : M T₀' B') : B' = μ B k := by
  obtain ⟨σ, T₁, x', hi₁, h₁, htag₁, hin, hne, hi₁', h₁', -, -, htag₁', huq⟩ :=
    hS.exists_flip_presentation hinj hT k
  obtain rfl := huq γ hγ hγT
  have hinjU : Injective (update T k ((S.tag x').toggle σ)) := fun i j e =>
    hi₁' (tag_injective (Tagged.toggle_injective σ (by rw [← htag₁' i, ← htag₁' j, e])))
  obtain ⟨B₁, hB₁⟩ := hex T₁ hi₁ h₁
  obtain ⟨B₁', hB₁'⟩ := hex _ hi₁' h₁'
  obtain ⟨Ta, haT, hia, hXa, huqa⟩ := exists_isAssociated hinj hT
  obtain ⟨Tb, hbT, hib, hXb, huqb⟩ := exists_isAssociated hinjU hγT
  obtain rfl := huqa T₀ hass
  obtain rfl := huqb T₀' hass'
  have e1 := huniq _ _ _ hia hXa hB
    (matrix_of_presentation hrelabel hpair hinj hT hi₁ h₁ htag₁ hass hB₁)
  have e2 := huniq _ _ _ hib hXb hB'
    (matrix_of_presentation hrelabel hpair hinjU hγT hi₁' h₁' htag₁' hass' hB₁')
  rw [e1, e2]
  exact hflip T₁ k x' B₁ B₁' hi₁ h₁ hin hne hi₁' h₁' hB₁ hB₁'

end Labelled

end MarkedSurface.ArcSystem
