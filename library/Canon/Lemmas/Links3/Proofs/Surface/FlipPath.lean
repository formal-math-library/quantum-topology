/-
Sequences of exchanges of edges of gluing data and words of flips of ideal triangulations.
-/
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip
import Canon.QuantumTeichmuller.FlipWord

/-!
# Sequences of exchanges and words of flips

`Canon.TriangleGluing.FlipPath M` relates two gluing data when one comes from the other by
exchanges of edges of `M`, one after the other.  `FareySet.IdealTriangulation.IsFlipWord` names the
ideal triangulations which come from a given one by the exchanges at the letters of a word.  Read
on the edges on the sides of the faces, the words in the letters of `M` are the sequences of
exchanges of edges of `M`.

## Main definitions and results

* `Published3.Links.FlipPath.SameFaces`: two labellings of the sides of triangles agree up to the
  names of the triangles.
* `Published3.Links.FlipPath.exists_isFlipWord_iff`: words of flips and sequences of exchanges.
-/

open Surface FareySet FareySet.IdealTriangulation

namespace Published3.Links.FlipPath

section Labelling

variable {E F F' F'' : Type*} {s : F → Fin 3 → E} {s' : F' → Fin 3 → E} {s'' : F'' → Fin 3 → E}

/-- The labellings `s` and `s'` of the sides of triangles agree up to the names of the triangles
and the side at which the list of the sides of a triangle begins. -/
def SameFaces (s : F → Fin 3 → E) (s' : F' → Fin 3 → E) : Prop :=
  ∃ π : F ≃ F', ∀ f, Canon.IsRotation (s' (π f)) (s f)

/-- Labellings that agree after a third one agree with each other. -/
theorem SameFaces.trans (h : SameFaces s s') (h' : SameFaces s' s'') : SameFaces s s'' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ρ, hρ⟩ := h'
  refine ⟨π.trans ρ, fun f => ?_⟩
  obtain ⟨d, hd⟩ := hπ f
  obtain ⟨e, he⟩ := hρ (π f)
  exact ⟨e + d, fun n => by rw [Equiv.trans_apply, he, hd, add_assoc]⟩

/-- Agreement of labellings is symmetric. -/
theorem SameFaces.symm (h : SameFaces s s') : SameFaces s' s := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.symm, fun f => ?_⟩
  obtain ⟨d, hd⟩ := hπ (π.symm f)
  rw [Equiv.apply_symm_apply] at hd
  exact ⟨-d, fun n => by rw [hd, neg_add_cancel_right]⟩

/-- The sides of agreeing labellings match by a bijection which commutes with the rotation of the
triangles. -/
theorem SameFaces.exists_sideEquiv (h : SameFaces s s') :
    ∃ ε : F × Fin 3 ≃ F' × Fin 3, (∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1)) ∧
      ∀ c, s' (ε c).1 (ε c).2 = s c.1 c.2 := by
  obtain ⟨π, hπ⟩ := h
  choose d hd using hπ
  exact ⟨⟨fun c => (π c.1, c.2 - d c.1), fun c => (π.symm c.1, c.2 + d (π.symm c.1)),
    fun c => by simp, fun c => by simp⟩, fun c => Prod.ext rfl (add_sub_right_comm _ _ _),
    fun c => by simp [hd]⟩

/-- Labellings whose sides match by such a bijection agree. -/
theorem SameFaces.of_sideEquiv (ε : F × Fin 3 ≃ F' × Fin 3)
    (hrot : ∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1))
    (hside : ∀ c, s' (ε c).1 (ε c).2 = s c.1 c.2) : SameFaces s s' := by
  have hε : ∀ f k, ε (f, k) = ((ε (f, 0)).1, (ε (f, 0)).2 + k) := by
    have h1 : ∀ f, ε (f, 1) = ((ε (f, 0)).1, (ε (f, 0)).2 + 1) := fun f => hrot (f, 0)
    intro f k
    fin_cases k
    · simp
    · exact h1 f
    · refine (hrot (f, 1)).trans ?_
      rw [h1]
      exact Prod.ext rfl (add_assoc _ _ _)
  refine ⟨Equiv.ofBijective (fun f => (ε (f, 0)).1) ⟨fun f g h => ?_, fun f' => ?_⟩, fun f => ?_⟩
  · have h1 : ε (f, (ε (g, 0)).2 - (ε (f, 0)).2) = ε (g, 0) := by
      rw [hε]
      exact Prod.ext h (add_sub_cancel _ _)
    exact congrArg Prod.fst (ε.injective h1)
  · obtain ⟨⟨f, k⟩, h⟩ := ε.surjective (f', 0)
    rw [hε] at h
    exact ⟨f, congrArg Prod.fst h⟩
  · refine ⟨-(ε (f, 0)).2, fun n => ?_⟩
    have h := hside (f, n + -(ε (f, 0)).2)
    rw [hε, add_comm n, add_neg_cancel_left, add_comm] at h
    exact h

variable [DecidableEq F]

/-- The two faces of the square of a diagonal exchange play the same role. -/
theorem flipSide_comm (s : F → Fin 3 → E) {f₁ f₂ : F} (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    flipSide s f₁ k₁ f₂ k₂ = flipSide s f₂ k₂ f₁ k₁ := by
  funext f k
  by_cases h₁ : f = f₁
  · subst h₁
    simp [flipSide, hf, hf.symm]
  · by_cases h₂ : f = f₂
    · subst h₂
      simp [flipSide, hf, hf.symm]
    · simp [flipSide, h₁, h₂]

omit [DecidableEq F] in
/-- Two lists of the sides of a triangle which agree from some side on are rotations. -/
theorem isRotation_of_eq {t t' : Fin 3 → E} (k l : Fin 3) (h0 : t k = t' l)
    (h1 : t (k + 1) = t' (l + 1)) (h2 : t (k + 2) = t' (l + 2)) : Canon.IsRotation t t' := by
  refine ⟨l - k, fun n => ?_⟩
  have e : ∀ k l : Fin 3, k + (l - k) = l ∧ k + 1 + (l - k) = l + 1 ∧ k + 2 + (l - k) = l + 2 := by
    decide
  rcases fin_three_cases k n with rfl | rfl | rfl
  · rw [(e _ l).1, h0]
  · rw [(e _ l).2.1, h1]
  · rw [(e _ l).2.2, h2]

omit [DecidableEq F] in
/-- A triangle with the sides `a`, `b`, `i` has a side on `i`, followed by `a` and `b`. -/
theorem exists_of_isRotation {t : Fin 3 → E} {a b i : E} (h : Canon.IsRotation t ![a, b, i]) :
    ∃ k, t k = i ∧ t (k + 1) = a ∧ t (k + 2) = b := by
  obtain ⟨d, h⟩ := h
  refine ⟨2 - d, ?_, ?_, ?_⟩ <;> rw [h] <;> fin_cases d <;> rfl

/-- The exchanges of an edge of gluing data in terms of the labelling of the sides. -/
theorem isFlip_iff (A : Canon.TriangleGluing E F) (B : Canon.TriangleGluing E F') (i : E) :
    A.IsFlip B i ↔ ∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ A.side f₁ k₁ = i ∧ A.side f₂ k₂ = i ∧
      SameFaces (flipSide A.side f₁ k₁ f₂ k₂) B.side := by
  constructor
  · rintro ⟨j, k, l, m, f₁, f₂, π, hf, h₁, h₂, h₁', h₂', h⟩
    obtain ⟨k₁, a0, a1, a2⟩ := exists_of_isRotation h₁
    obtain ⟨k₂, b0, b1, b2⟩ := exists_of_isRotation h₂
    obtain ⟨n₁, c0, c1, c2⟩ := exists_of_isRotation h₁'
    obtain ⟨n₂, d0, d1, d2⟩ := exists_of_isRotation h₂'
    refine ⟨f₁, k₁, f₂, k₂, hf, a0, b0, (Equiv.swap f₁ f₂).trans π, fun f => ?_⟩
    rw [Equiv.trans_apply]
    by_cases e₁ : f = f₁
    · subst e₁
      rw [Equiv.swap_apply_left]
      refine isRotation_of_eq n₂ k₁ ?_ ?_ ?_
      · rw [flipSide_fst _ _ _ _ _ hf, d0, a0]
      · rw [flipSide_fst_add_one _ _ _ _ _ hf, d1, a2]
      · rw [flipSide_fst_add_two _ _ _ _ _ hf, d2, b1]
    by_cases e₂ : f = f₂
    · subst e₂
      rw [Equiv.swap_apply_right]
      refine isRotation_of_eq n₁ k₂ ?_ ?_ ?_
      · rw [flipSide_snd _ _ _ _ _ hf, c0, b0]
      · rw [flipSide_snd_add_one _ _ _ _ _ hf, c1, b2]
      · rw [flipSide_snd_add_two _ _ _ _ _ hf, c2, a1]
    · rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂,
        show flipSide A.side f₁ k₁ f₂ k₂ f = A.side f from
          funext fun n => flipSide_of_ne _ _ _ _ _ e₁ e₂ n]
      exact h f e₁ e₂
  · rintro ⟨f₁, k₁, f₂, k₂, hf, rfl, hs, π, hπ⟩
    have trans : ∀ {f t}, Canon.IsRotation (flipSide A.side f₁ k₁ f₂ k₂ f) t →
        Canon.IsRotation (B.side (π f)) t := by
      rintro f t ⟨e, he⟩
      obtain ⟨d, hd⟩ := hπ f
      exact ⟨d + e, fun n => by rw [hd, he, add_assoc]⟩
    refine ⟨A.side f₂ (k₂ + 1), A.side f₁ (k₁ + 2), A.side f₁ (k₁ + 1), A.side f₂ (k₂ + 2), f₁, f₂,
      (Equiv.swap f₁ f₂).trans π, hf, isRotation_of_eq k₁ 2 rfl rfl rfl,
      isRotation_of_eq k₂ 2 hs rfl rfl, ?_, ?_, fun f e₁ e₂ => ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      exact trans (isRotation_of_eq k₂ 2 ((flipSide_snd _ _ _ _ _ hf).trans hs)
        (flipSide_snd_add_one _ _ _ _ _ hf) (flipSide_snd_add_two _ _ _ _ _ hf))
    · rw [Equiv.trans_apply, Equiv.swap_apply_right]
      exact trans (isRotation_of_eq k₁ 2 (flipSide_fst _ _ _ _ _ hf)
        (flipSide_fst_add_one _ _ _ _ _ hf) (flipSide_fst_add_two _ _ _ _ _ hf))
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
      exact trans ⟨0, fun n => by rw [add_zero, flipSide_of_ne _ _ _ _ _ e₁ e₂]⟩

end Labelling

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {ι F F' : Type*}

/-- A lifted triangulation lies over every labelling which agrees with one under it. -/
theorem liesOver_of_sameFaces {label : Sym2 C → Option ι} {s : F → Fin 3 → ι}
    {s' : F' → Fin 3 → ι} (h : LiesOver G label s) (hs : SameFaces s s') :
    LiesOver G label s' := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  obtain ⟨ε, hrot, hside⟩ := hs.exists_sideEquiv
  refine ⟨fun t => ε (π t), fun v x y hc => by rw [hside, h1 _ _ _ hc],
    fun v x y hc => (congrArg ε (h2 _ _ _ hc)).trans (hrot _), fun c => ?_,
    fun v x y v' x' y' hc hc' => ε.injective.eq_iff.trans (h4 _ _ _ _ _ _ hc hc')⟩
  obtain ⟨v, x, y, hc, h⟩ := h3 (ε.symm c)
  exact ⟨v, x, y, hc, (congrArg ε h).trans (ε.apply_symm_apply c)⟩

/-- Two labellings under one lifted triangulation agree. -/
theorem sameFaces_of_liesOver {label : Sym2 C → Option ι} {s : F → Fin 3 → ι}
    {s' : F' → Fin 3 → ι} (h : LiesOver G label s) (h' : LiesOver G label s') : SameFaces s s' :=
  let ⟨ε, hrot, hside⟩ := h.exists_sideEquiv h'
  .of_sideEquiv ε hrot hside

variable {T T' : FareySet.IdealTriangulation G p cusp ι} {s : F → Fin 3 → ι} {s' : F' → Fin 3 → ι}

/-- No edge is a side three times of the triangles under a lifted triangulation. -/
theorem sideLeTwo_of_liesOver (h : LiesOver G T.label s) : SideLeTwo s := by
  obtain ⟨n, T₀, h₀⟩ := T.exists_liesOver
  obtain ⟨ε, -, hs⟩ := h.exists_sideEquiv h₀
  intro p q r hpq hqr
  have := T₀.side_le_two (ε p) (ε q) (ε r) (by rw [hs, hs, hpq]) (by rw [hs, hs, hqr])
  simpa only [ε.injective.eq_iff] using this

/-- A flip of a lifted triangulation exchanges the diagonal of a square in the labellings under
the two triangulations. -/
theorem exists_sameFaces_flipSide [DecidableEq F] {i : ι} (hT : T.IsFlip T' i)
    (h : LiesOver G T.label s) (h' : LiesOver G T'.label s') :
    ∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ s f₁ k₁ = i ∧ s f₂ k₂ = i ∧
      SameFaces (flipSide s f₁ k₁ f₂ k₂) s' := by
  obtain ⟨n, T₀, h₀⟩ := T.exists_liesOver
  obtain ⟨π, -⟩ := sameFaces_of_liesOver h h₀
  have hs : SameFaces s fun f => s (π.symm f) := ⟨π, fun f => ⟨0, fun k => by simp⟩⟩
  have h₁ := liesOver_of_sameFaces h hs
  have hsurj : ∀ e, ∃ f k, s (π.symm f) k = e := fun e => by
    obtain ⟨f, k, hfk⟩ := T₀.side_surjective e
    obtain ⟨ε, -, hε⟩ := h₀.exists_sideEquiv h₁
    exact ⟨_, _, (hε (f, k)).trans hfk⟩
  have hle := sideLeTwo_of_liesOver h₁
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h₁
  obtain ⟨T₁', ρ', f₁, f₂, k₁, k₂, hf, hi, hex, c1, c2, c3, c4⟩ := hT.exists_corner_map
    (⟨fun f => s (π.symm f), inferInstance, hsurj, hle, Homeomorph.refl _⟩ :
      Surface.IdealTriangulation (IdealRealization fun f => s (π.symm f)) (Fin n) ι) ρ h1 h2 h3 h4
  refine ⟨π.symm f₁, k₁, π.symm f₂, k₂, π.symm.injective.ne hf, hi, hex.2.1.symm.trans hi,
    SameFaces.trans ⟨π, fun f => ⟨0, fun k => ?_⟩⟩
      (sameFaces_of_liesOver (s := T₁'.side) ⟨ρ', c1, c2, c3, c4⟩ h')⟩
  rw [hex.2.2.1]
  simp [flipSide, Equiv.eq_symm_apply, hf]

/-- An exchange of an edge of gluing data under a lifted triangulation lies under a flip. -/
theorem exists_isFlip_of_isFlip [DecidableEq F] {A : Canon.TriangleGluing ι F}
    {B : Canon.TriangleGluing ι F'} {i : ι} (hA : LiesOver G T.label A.side) (h : A.IsFlip B i) :
    ∃ T', T.IsFlip T' i ∧ LiesOver G T'.label B.side := by
  obtain ⟨f₁, k₁, f₂, k₂, hf, h1, h2, hB⟩ := (isFlip_iff A B i).1 h
  have hle := sideLeTwo_of_liesOver hA
  have hor : ∀ f k, A.side f k = i → (f, k) = (f₁, k₁) ∨ (f, k) = (f₂, k₂) := fun f k hk => by
    rcases hle (f₁, k₁) (f₂, k₂) (f, k) (h1.trans h2.symm) (h2.trans hk.symm) with e | e | e
    exacts [absurd (congrArg Prod.fst e) hf, .inr e.symm, .inl e.symm]
  obtain ⟨T', hT'⟩ := (hA.exists_isFlip_iff i).2 ⟨fun ⟨c, _, hc⟩ =>
    hf (congrArg Prod.fst ((hc (f₁, k₁) h1).trans (hc (f₂, k₂) h2).symm)), fun f k hk hk' => by
      rcases hor f k hk with e | e <;> rcases hor f (k + 1) hk' with e' | e'
      · exact fin_three_add_one_ne k (congrArg Prod.snd (e'.trans e.symm))
      · exact hf ((congrArg Prod.fst e).symm.trans (congrArg Prod.fst e'))
      · exact hf ((congrArg Prod.fst e').symm.trans (congrArg Prod.fst e))
      · exact fin_three_add_one_ne k (congrArg Prod.snd (e'.trans e.symm))⟩
  obtain ⟨n, T₀, h₀⟩ := T'.exists_liesOver
  obtain ⟨g₁, l₁, g₂, l₂, hg, e1, e2, hC⟩ := exists_sameFaces_flipSide hT' hA h₀
  have heq : flipSide A.side g₁ l₁ g₂ l₂ = flipSide A.side f₁ k₁ f₂ k₂ := by
    rcases hor g₁ l₁ e1 with e | e <;> rcases hor g₂ l₂ e2 with e' | e' <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exacts [absurd rfl hg, rfl, flipSide_comm _ hg _ _, absurd rfl hg]
  exact ⟨T', hT', liesOver_of_sameFaces h₀ (hC.symm.trans (heq ▸ hB))⟩

/-- **Words of flips and sequences of exchanges.**  Let the ideal triangulation `T` lie over the
gluing data `A`, and let `M` be a set of edges.  Gluing data `B` lie under an ideal triangulation
named by a word in the letters of `M`, starting from `T`, if and only if they come from `A` by a
sequence of exchanges of edges of `M`, up to the names of the faces. -/
theorem exists_isFlipWord_iff (M : Set ι) {A : Canon.TriangleGluing ι F}
    (hA : LiesOver G T.label A.side) (B : Canon.TriangleGluing ι F') :
    (∃ l T', (∀ α ∈ l, α ∈ M) ∧ T.IsFlipWord l T' 1 ∧ LiesOver G T'.label B.side) ↔
      ∃ A', Canon.TriangleGluing.FlipPath M A A' ∧ SameFaces A'.side B.side := by
  classical
  have := T.isFareyAction
  constructor
  · rintro ⟨l, T', hl, hT', hB⟩
    suffices H : ∀ l T', (∀ α ∈ l, α ∈ M) → T.IsFlipWord l T' 1 →
        ∃ A', Canon.TriangleGluing.FlipPath M A A' ∧ LiesOver G T'.label A'.side from
      let ⟨A', h, h'⟩ := H l T' hl hT'
      ⟨A', h, sameFaces_of_liesOver h' hB⟩
    intro l
    induction l with
    | nil =>
      rintro T' - rfl
      exact ⟨A, .refl, by rwa [reindex_one]⟩
    | cons α l ih =>
      rintro T' hl ⟨U, V, hU, hV, rfl⟩
      obtain ⟨A', hA', h⟩ := ih U (fun β hβ => hl β (List.mem_cons_of_mem _ hβ)) hU
      obtain ⟨n, T₀, h₀⟩ := V.exists_liesOver
      obtain ⟨f₁, k₁, f₂, k₂, hf, rfl, h2, -⟩ := exists_sameFaces_flipSide hV h h₀
      have hab : A'.Glued M (f₁, k₁) (f₂, k₂) :=
        ⟨fun e => hf (congrArg Prod.fst e), h2.symm, hl _ List.mem_cons_self⟩
      obtain ⟨V', hV', h'⟩ :=
        exists_isFlip_of_isFlip h (Canon.TriangleGluing.isFlip_flipAt hab hf)
      exact ⟨_, hA'.tail (Canon.TriangleGluing.flipStep_flipAt hab hf), by
        rwa [reindex_one, hV.unique hV']⟩
  · rintro ⟨A', h, hB⟩
    suffices H : ∃ l T', (∀ α ∈ l, α ∈ M) ∧ T.IsFlipWord l T' 1 ∧ LiesOver G T'.label A'.side from
      let ⟨l, T', hl, hT', h'⟩ := H
      ⟨l, T', hl, hT', liesOver_of_sameFaces h' hB⟩
    clear hB
    induction h with
    | refl => exact ⟨[], T, by simp, (reindex_one T).symm, hA⟩
    | tail _ hstep ih =>
      obtain ⟨l, U, hl, hU, h⟩ := ih
      obtain ⟨i, hi, hstep⟩ := hstep
      obtain ⟨V, hV, h'⟩ := exists_isFlip_of_isFlip h hstep
      exact ⟨i :: l, V, List.forall_mem_cons.2 ⟨hi, hl⟩, ⟨U, V, hU, hV, (reindex_one V).symm⟩, h'⟩

end Published3.Links.FlipPath
