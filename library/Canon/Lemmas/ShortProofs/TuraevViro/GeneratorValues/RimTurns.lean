/-
The turns of a surface along the rim of an immersed disc of its triangles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Inner
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Criterion
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutClosure

/-!
# Turns along the rim of a disc

A part of an immersed disc of triangles of a closed surface, without edges between its rim
vertices but its sides and with inner vertices off a spine, is read in one sense all along its
rim: at every corner the two rim darts follow each other round the vertex among the spine darts,
in one order for all corners.

## Main definitions

* `IsRead S a b c`: the triangle on `a`, `b`, `c` is a cell with the dart from `a` to `b`.
* `ReadsSide S π D σ p`: the triangle at the side `p` is read along it, or against it.

## Main results

* `isRead_or`: a triangle is read in one of the two cyclic orders.
* `exists_rim_sense`: one sense all along a rim, with the turns.
* `eq_of_readsSide_swap`: two parts along a common side have one sense.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex DiscMoves CombinatorialMapB

namespace DiscMoves

variable {U V : Type*} {π : U → V} {w : List U} {D : Finset (Finset U)}

/-- An immersion is one-to-one on each triangle. -/
theorem IsImmersed.injOn_triangle (hπ : IsImmersed π w D) {t : Finset U} (ht : t ∈ D) :
    Set.InjOn π t := by
  intro a ha b hb e
  by_cases haw : a ∈ w
  · by_cases hbw : b ∈ w
    · by_contra hne
      rcases hπ.isSide t ht a ha b hb haw hbw hne with h | h
      exacts [hπ.side_ne _ h e, hπ.side_ne _ h e.symm]
    · exact (hπ.injOn_inner t ht b hb t ht a ha hbw e.symm).symm
  · exact hπ.injOn_inner t ht a ha t ht b hb haw e

variable [DecidableEq U] [DecidableEq V]

/-- **A triangle of an immersed disc is known by its image.** -/
theorem IsImmersed.eq_of_image_eq (hπ : IsImmersed π w D) (hd : Disc w D) {t s : Finset U}
    (ht : t ∈ D) (hs : s ∈ D) (h : t.image π = s.image π) : t = s := by
  obtain ⟨y, hy, hyw⟩ := hπ.exists_inner t ht
  have hys : y ∈ s :=
    mem_of_inner_mem_image hπ hs ht hy hyw (h ▸ Finset.mem_image_of_mem π hy)
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hd.card_eq ht, hd.card_eq hs])
  obtain ⟨z, hz, e⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem π hx)
  by_cases hxw : x ∈ w
  · exact hπ.corner_inj t ht s hs y hy hys hyw x hx z hz hxw (mem_rim_of_eq hd hπ hs hz hxw e)
      e.symm ▸ hz
  · exact hπ.injOn_inner t ht x hx s hs z hz hxw e.symm ▸ hz

omit [DecidableEq U] [DecidableEq V] in
/-- A property that consecutive sides of a cycle share holds on all of them if on one. -/
theorem forall_sides_of_step {P : U × U → Prop}
    (h : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → (P (a, b) ↔ P (b, c))) {p : U × U}
    (hp : p ∈ sides w) (hP : P p) : ∀ q ∈ sides w, P q := by
  have key : ∀ l : List U, (∀ q ∈ pairs l, q ∈ sides w) →
      ∀ q ∈ pairs l, ∀ q' ∈ pairs l, P q → P q' := by
    intro l
    induction l with
    | nil => exact fun _ q hq => absurd hq List.not_mem_nil
    | cons a l ih =>
      cases l with
      | nil => exact fun _ q hq => absurd hq List.not_mem_nil
      | cons b l =>
        intro hsub q hq q' hq'
        have ih' := ih fun r hr => hsub r (List.mem_cons_of_mem _ hr)
        cases l with
        | nil =>
          rw [pairs_cons_cons, pairs_singleton, List.mem_singleton] at hq hq'
          subst hq hq'
          exact id
        | cons c l =>
          have hbc : (b, c) ∈ pairs (b :: c :: l) := by simp [pairs_cons_cons]
          have hst : P (a, b) ↔ P (b, c) :=
            h a b c (hsub _ (by simp [pairs_cons_cons])) (hsub _ (List.mem_cons_of_mem _ hbc))
          intro hPq
          have hb : P (b, c) := by
            rcases List.mem_cons.1 hq with rfl | hq
            exacts [hst.1 hPq, ih' q hq _ hbc hPq]
          rcases List.mem_cons.1 hq' with rfl | hq'
          exacts [hst.2 hb, ih' _ hbc q' hq' hb]
  exact fun q hq => key _ (fun _ hr => hr) p hp q hq hP

end DiscMoves

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : _root_.TuraevViro.DiscClosure K P v)

/-- The triangle on `a`, `b`, `c` is a 2-cell with the dart from `a` to `b` among its sides. -/
def IsRead (a b c : Fin n) : Prop :=
  ∃ (d : K.Dart) (t : K.OrdTriangle), d.1 = (a, b) ∧ S.toMap.face d = Sum.inl t ∧
    ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {a, b, c}

variable {S}

/-- The three corners differ. -/
theorem IsRead.ne {a b c : Fin n} (h : IsRead S a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨d, t, hd, -, ht⟩ := h
  have h3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [← ht]
    exact Finset.card_eq_three.2
      ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩
  have key : ∀ x y : Fin n, ({x, y} : Finset (Fin n)).card ≠ 3 := fun x y e => by
    have := Finset.card_le_two (a := x) (b := y)
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact key a c (by simpa using h3)
  · exact key a b (by simpa [Finset.pair_comm b a] using h3)
  · exact key a b (by simpa using h3)

/-- The sides of a triangle read from `a` to `b` go on from `b` to `c`. -/
theorem IsRead.exists_next {a b c : Fin n} (h : IsRead S a b c) :
    ∃ d e : K.Dart, d.1 = (a, b) ∧ e.1 = (b, c) ∧ S.toMap.rot e = S.toMap.flip d ∧
      S.toMap.face e = S.toMap.face d := by
  obtain ⟨-, hac, hbc⟩ := h.ne
  obtain ⟨d, t, hd, hface, ht⟩ := h
  obtain ⟨hc, h3⟩ := corners_eq_of_face S hface
  have h2 : (S.toMap.rot⁻¹ * S.toMap.flip) ((S.toMap.rot⁻¹ * S.toMap.flip) d) =
      S.toMap.flip (S.toMap.rot d) :=
    (S.toMap.rot⁻¹ * S.toMap.flip).injective (h3.trans (next_flip_rot _ d).symm)
  have hx : S.toMap.vert (S.toMap.flip (S.toMap.rot d)) = c := by
    have : c ∈ corners S.toMap d := by
      rw [hc, ht]
      simp
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    exacts [absurd (e.trans (congrArg Prod.fst hd)) hac.symm,
      absurd (e.trans (congrArg Prod.snd hd)) hbc.symm, e.symm]
  refine ⟨d, (S.toMap.rot⁻¹ * S.toMap.flip) d, hd, Prod.ext ?_ ?_, ?_, face_next _ _⟩
  · exact (vert_next S.toMap d).trans (congrArg Prod.snd hd)
  · exact ((vert_next S.toMap _).symm.trans (congrArg S.toMap.vert h2)).trans hx
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- A read triangle may be read from its next corner. -/
theorem IsRead.rotate {a b c : Fin n} (h : IsRead S a b c) : IsRead S b c a := by
  obtain ⟨d, e, hd, he, -, hf⟩ := h.exists_next
  obtain ⟨d', t, hd', hface, ht⟩ := h
  obtain rfl : d' = d := Subtype.ext (hd'.trans hd.symm)
  refine ⟨e, t, he, hf.trans hface, ht.trans ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Turning from the dart to the next corner gives the reversed side before it. -/
theorem IsRead.rot_eq {a b c : Fin n} (h : IsRead S a b c) {x y : K.Dart} (hx : x.1 = (b, c))
    (hy : y.1 = (b, a)) : S.toMap.rot x = y := by
  obtain ⟨d, e, hd, he, hr, -⟩ := h.exists_next
  obtain rfl : x = e := Subtype.ext (hx.trans he.symm)
  refine hr.trans (Subtype.ext ?_)
  show (d.1.2, d.1.1) = y.1
  rw [hy, hd]

/-- One dart is a side of one triangle. -/
theorem IsRead.third_eq {a b c c' : Fin n} (h : IsRead S a b c) (h' : IsRead S a b c') :
    c = c' := by
  obtain ⟨-, hac, hbc⟩ := h.ne
  obtain ⟨d, t, hd, hface, ht⟩ := h
  obtain ⟨d', t', hd', hface', ht'⟩ := h'
  obtain rfl : d' = d := Subtype.ext (hd'.trans hd.symm)
  obtain rfl : t' = t := Sum.inl.inj (hface'.symm.trans hface)
  have : c ∈ ({a, b, c'} : Finset (Fin n)) := by
    rw [← ht', ht]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with e | e | e
  exacts [absurd e.symm hac, absurd e.symm hbc, e]

/-- No triangle is read in both orders. -/
theorem IsRead.not_swap {a b c : Fin n} (h : IsRead S a b c) : ¬IsRead S c b a := by
  intro h'
  obtain ⟨hab, hac, hbc⟩ := h.ne
  have h'' := h'.rotate
  obtain ⟨d, e, hd, he, -, -⟩ := h.exists_next
  obtain ⟨d₀, t, hd₀, hface, ht⟩ := h
  obtain rfl : d₀ = d := Subtype.ext (hd₀.trans hd.symm)
  obtain ⟨d', t', hd', hface', ht'⟩ := h''
  obtain rfl : t' = t := ordTriangle_eq_of_corners_eq (by
    rw [ht, ht']
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto)
  obtain rfl : d' = S.toMap.flip d₀ := Subtype.ext (by
    show d'.1 = (d₀.1.2, d₀.1.1)
    rw [hd', hd])
  obtain ⟨-, h3⟩ := corners_eq_of_face S hface
  set N := S.toMap.rot⁻¹ * S.toMap.flip
  obtain ⟨k, hk⟩ := ((S.toMap.face_eq_iff _ _).1 (hface.trans hface'.symm)).exists_nat_pow_eq
  have horb : ∀ k : ℕ, (N ^ k) d₀ = d₀ ∨ (N ^ k) d₀ = N d₀ ∨ (N ^ k) d₀ = N (N d₀) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with e | e | e <;> rw [e]
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl h3]
  have h₁ : (N d₀).1 = (b, c) := by
    obtain ⟨d₁, e₁, hd₁, he₁, hr, -⟩ :=
      IsRead.exists_next (S := S) ⟨d₀, t', hd, hface, ht⟩
    obtain rfl : d₁ = d₀ := Subtype.ext (hd₁.trans hd.symm)
    obtain rfl : e₁ = N d₁ := by
      show e₁ = (S.toMap.rot⁻¹ * S.toMap.flip) d₁
      rw [Equiv.Perm.mul_apply, ← hr, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact he₁
  have h₂ : (N (N d₀)).1.1 = c := (vert_next S.toMap _).trans (congrArg Prod.snd h₁)
  have hfd : (S.toMap.flip d₀).1 = (b, a) := hd'
  rcases horb k with e₂ | e₂ | e₂ <;> rw [hk] at e₂
  · exact S.toMap.flip_ne _ e₂
  · exact hac (congrArg Prod.snd ((hfd.symm.trans (congrArg Subtype.val e₂)).trans h₁))
  · exact hbc ((congrArg Prod.fst (hfd.symm.trans (congrArg Subtype.val e₂))).trans h₂)

/-- **A triangle is read in one of the two cyclic orders.** -/
theorem isRead_or {a b c : Fin n} (hf : ({a, b, c} : Finset (Fin n)) ∈ K.faces) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : IsRead S a b c ∨ IsRead S c b a := by
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  let f := ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard
  have himg : ({f 0, f 1, f 2} : Finset (Fin n)) = {a, b, c} := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ _ hcard]
    simp [f, Fin.univ_succ]
  let t : K.OrdTriangle := ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide),
    himg ▸ hf⟩
  set d := S.base.1 (Sum.inl t)
  have hface : S.toMap.face d = Sum.inl t := S.base.2 _
  obtain ⟨hc, -⟩ := corners_eq_of_face S hface
  have ht : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {a, b, c} := himg
  have m₁ : d.1.1 ∈ ({a, b, c} : Finset (Fin n)) := by
    have : d.1.1 ∈ corners S.toMap d := by
      simp only [corners, Finset.mem_insert]
      exact Or.inl rfl
    rwa [hc, ht] at this
  have m₂ : d.1.2 ∈ ({a, b, c} : Finset (Fin n)) := by
    have : d.1.2 ∈ corners S.toMap d := by
      simp only [corners, Finset.mem_insert]
      exact Or.inr (Or.inl rfl)
    rwa [hc, ht] at this
  have hne : d.1.1 ≠ d.1.2 := d.2.1
  have hread : ∀ {x y z}, d.1 = (x, y) → ({x, y, z} : Finset (Fin n)) = {a, b, c} →
      IsRead S x y z := fun {x y z} hd e => ⟨d, t, hd, hface, ht.trans e.symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at m₁ m₂
  have hset : ∀ {x y z : Fin n}, (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧
      (z = a ∨ z = b ∨ z = c) → x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin n)) = {a, b, c} := fun {x y z} h h₁ h₂ h₃ =>
    Finset.eq_of_subset_of_card_le
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton]; exact h)
      (by rw [hcard, Finset.card_eq_three.2 ⟨x, y, z, h₁, h₂, h₃, rfl⟩])
  rcases m₁ with e₁ | e₁ | e₁ <;> rcases m₂ with e₂ | e₂ | e₂ <;>
    first
      | exact absurd (e₁.trans e₂.symm) hne
      | skip
  · exact Or.inl (hread (Prod.ext e₁ e₂) rfl)
  · exact Or.inr (hread (z := b) (Prod.ext e₁ e₂)
      (hset (by simp) hac hab hbc.symm)).rotate
  · exact Or.inr (hread (z := c) (Prod.ext e₁ e₂)
      (hset (by simp) hab.symm hbc hac)).rotate.rotate
  · exact Or.inl (hread (z := a) (Prod.ext e₁ e₂)
      (hset (by simp) hbc hab.symm hac.symm)).rotate.rotate
  · exact Or.inl (hread (z := b) (Prod.ext e₁ e₂)
      (hset (by simp) hac.symm hbc.symm hab)).rotate
  · exact Or.inr (hread (z := a) (Prod.ext e₁ e₂)
      (hset (by simp) hbc.symm hac.symm hab.symm))

variable (S) in
/-- The triangle of `D` at the side `p` is read along `p` when `σ` is true, against it else. -/
def ReadsSide {U : Type*} [DecidableEq U] (π : U → Fin n) (D : Finset (Finset U)) (σ : Bool)
    (p : U × U) : Prop :=
  ∃ z, {p.1, p.2, z} ∈ D ∧
    cond σ (IsRead S (π p.1) (π p.2) (π z)) (IsRead S (π p.2) (π p.1) (π z))

section Disc

variable {U : Type*} [DecidableEq U] {π : U → Fin n} {W : List U} {D : Finset (Finset U)}
  (hd : Disc W D)
  (hπ : IsImmersed π W D) (hK : ∀ t ∈ D, t.image π ∈ K.faces)

include hd hπ hK

/-- Along a fan the triangles are read in one sense. -/
theorem read_fan_or (b : U) : ∀ L : List U, (b :: L).Nodup →
    (∀ p ∈ pairs L, ({b, p.1, p.2} : Finset U) ∈ D) →
    (∀ p ∈ pairs L, IsRead S (π p.1) (π b) (π p.2)) ∨
      ∀ p ∈ pairs L, IsRead S (π p.2) (π b) (π p.1) := by
  intro L
  induction L with
  | nil => exact fun _ _ => Or.inl fun p hp => absurd hp List.not_mem_nil
  | cons x L ih =>
    cases L with
    | nil => exact fun _ _ => Or.inl fun p hp => absurd hp List.not_mem_nil
    | cons y L =>
      intro hnd hD
      simp only [pairs_cons_cons, List.mem_cons, forall_eq_or_imp] at hD ⊢
      obtain ⟨hxy, hD'⟩ := hD
      have hnd' : (b :: y :: L).Nodup := hnd.sublist (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      have hinj := hπ.injOn_triangle hxy
      have hbx : π b ≠ π x := fun e => hnd.1.1 (hinj (by simp) (by simp) e)
      have hby : π b ≠ π y := fun e => hnd.1.2.1 (hinj (by simp) (by simp) e)
      have hxy' : π x ≠ π y := fun e => hnd.2.1.1 (hinj (by simp) (by simp) e)
      have hor : IsRead S (π x) (π b) (π y) ∨ IsRead S (π y) (π b) (π x) := by
        refine isRead_or ?_ hbx.symm hxy' hby
        have e : ({b, x, y} : Finset U).image π = {π x, π b, π y} := by
          simp [Finset.image_insert, Finset.insert_comm (π b) (π x)]
        exact e ▸ hK _ hxy
      cases L with
      | nil =>
        exact hor.imp (fun h => ⟨h, fun p hp => absurd hp List.not_mem_nil⟩)
          fun h => ⟨h, fun p hp => absurd hp List.not_mem_nil⟩
      | cons z L =>
        have hyz : (y, z) ∈ pairs (y :: z :: L) := by simp [pairs_cons_cons]
        have key : ∀ e₁ e₂ : K.Dart, e₁.1 = (π b, π x) → e₂.1 = (π b, π z) → e₁ = e₂ → False := by
          intro e₁ e₂ h₁ h₂ e
          have hxz : π x = π z := by rw [e, h₂] at h₁; exact (congrArg Prod.snd h₁).symm
          have := hπ.eq_of_image_eq hd hxy (hD' _ hyz)
            (by simp [Finset.image_insert, hxz, Finset.pair_comm])
          have hx : x ∈ ({b, y, z} : Finset U) := this ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with e' | e' | e'
          exacts [hnd.1.1 e'.symm, hnd.2.1.1 e', hnd.2.1.2 (by simp [e'])]
        rcases ih hnd' hD' with h | h
        · rcases hor with h₀ | h₀
          · exact Or.inl ⟨h₀, h⟩
          · exfalso
            obtain ⟨d₁, e₁, hd₁, he₁, -, -⟩ := h₀.exists_next
            obtain ⟨d₂, e₂, -, he₂, -, -⟩ := (h _ hyz).exists_next
            have hy : (S.toMap.flip d₁).1 = (π b, π y) := by
              show (d₁.1.2, d₁.1.1) = _
              rw [hd₁]
            exact key e₁ e₂ he₁ he₂ (S.toMap.rot.injective
              ((h₀.rot_eq he₁ hy).trans ((h _ hyz).rot_eq he₂ hy).symm))
        · rcases hor with h₀ | h₀
          · exfalso
            obtain ⟨d₁, e₁, hd₁, he₁, -, -⟩ := h₀.exists_next
            obtain ⟨d₂, -, hd₂, -, -, -⟩ := (h _ hyz).exists_next
            have hx : (S.toMap.flip d₁).1 = (π b, π x) := by
              show (d₁.1.2, d₁.1.1) = _
              rw [hd₁]
            have hz : (S.toMap.flip d₂).1 = (π b, π z) := by
              show (d₂.1.2, d₂.1.1) = _
              rw [hd₂]
            exact key _ _ hx hz
              ((h₀.rot_eq he₁ hx).symm.trans ((h _ hyz).rot_eq he₁ hz))
          · exact Or.inr ⟨h₀, h⟩

omit [DecidableEq U] hd hπ hK in
/-- Along a fan read in one sense the turn skips the inner darts. -/
theorem isNextIn_fan {Γ : Set K.OrdEdge} {b c : U} : ∀ (l : List U) (a : U),
    (∀ p ∈ pairs (a :: l ++ [c]), IsRead S (π p.1) (π b) (π p.2)) →
    (∀ y ∈ l, ¬OnSpine S.toMap Γ (π y)) → ∀ x y : K.Dart, x.1 = (π b, π c) → y.1 = (π b, π a) →
      IsNextIn S.toMap Γ x y := by
  intro l
  induction l with
  | nil =>
    intro a h _ x y hx hy
    exact ⟨0, (h (a, c) (by simp [pairs_cons_cons])).rot_eq hx hy,
      fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | cons u l ih =>
    intro a h hoff x y hx hy
    simp only [List.cons_append, pairs_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨-, e, -, he, -, -⟩ := h.1.exists_next
    obtain ⟨k, hk, hm⟩ := ih u (by simpa using h.2)
      (fun z hz => hoff z (List.mem_cons_of_mem _ hz)) x e hx he
    refine ⟨k + 1, ?_, fun m hm' => ?_⟩
    · rw [Function.iterate_succ_apply', hk]
      exact h.1.rot_eq he hy
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with hm' | rfl
      · exact hm m hm'
      · intro hΓ
        rw [hk] at hΓ
        refine hoff u List.mem_cons_self ⟨S.toMap.flip e, congrArg Prod.snd he, ?_⟩
        rwa [S.toMap.edge_flip_eq]

variable {w : List U} {D₁ : Finset (Finset U)} (hd₁ : Disc w D₁) (hi : IsImmersed id w D₁)
  (hsub : D₁ ⊆ D) {Γ : Set K.OrdEdge}
  (hoff : ∀ t ∈ D₁, ∀ y ∈ t, y ∉ w → ¬OnSpine S.toMap Γ (π y))

include hd₁ hi

omit hd hπ hK in
/-- A side has one sense. -/
theorem eq_of_readsSide {σ σ' : Bool} {p : U × U} (hp : p ∈ sides w)
    (h : ReadsSide S π D₁ σ p) (h' : ReadsSide S π D₁ σ' p) : σ = σ' := by
  obtain ⟨ap, hap⟩ := exists_apex hd₁ hi
  have hz : ∀ {z}, ({p.1, p.2, z} : Finset U) ∈ D₁ →
      ({p.1, p.2, z} : Finset U) = {p.1, p.2, ap p} := fun hz =>
    (hap p hp).2.2 _ hz (by simp) (by simp)
  obtain ⟨z, hzD, hz'⟩ := h
  obtain ⟨z', hzD', hz''⟩ := h'
  obtain rfl : z = z' := by
    have hne : ∀ {z}, ({p.1, p.2, z} : Finset U) ∈ D₁ → z ≠ p.1 ∧ z ≠ p.2 := fun {z} hz => by
      have h3 := hd₁.card_eq hz
      have h2 := Finset.card_le_two (a := p.1) (b := p.2)
      refine ⟨?_, ?_⟩ <;> rintro rfl <;>
      · have : ({p.1, p.2} : Finset U).card = 3 := by
          simpa [Finset.pair_comm] using h3
        omega
    have e : z ∈ ({p.1, p.2, z'} : Finset U) := ((hz hzD).trans (hz hzD').symm) ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with e | e | e
    exacts [absurd e (hne hzD).1, absurd e (hne hzD).2, e]
  cases σ <;> cases σ'
  exacts [rfl, absurd hz'.rotate.rotate hz''.not_swap, absurd hz''.rotate.rotate hz'.not_swap, rfl]

include hd hπ hK hsub hoff

/-- **The turn at a corner of the rim.** -/
theorem exists_corner_sense {a b c : U} (hab : (a, b) ∈ sides w) (hbc : (b, c) ∈ sides w) :
    ∃ σ, ReadsSide S π D₁ σ (a, b) ∧ ReadsSide S π D₁ σ (b, c) ∧
      ∀ x y : K.Dart, x.1 = (π a, π b) → y.1 = (π b, π c) →
        cond σ (IsNextIn S.toMap Γ y (S.toMap.flip x))
          (IsNextIn S.toMap Γ (S.toMap.flip x) y) := by
  obtain ⟨l, hl, hn, hlw, hlt, hfan⟩ := exists_inner_star hd₁ hi hab hbc
  have hD : ∀ p ∈ pairs (a :: (l ++ [c])), ({b, p.1, p.2} : Finset U) ∈ D₁ := fun p hp => by
    have : ({b, p.1, p.2} : Finset U) ∈ fan b (a :: (l ++ [c])) :=
      Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩
    rw [← hfan] at this
    exact (Finset.mem_filter.1 this).1
  have hoff' : ∀ y ∈ l, ¬OnSpine S.toMap Γ (π y) := fun y hy => by
    obtain ⟨t, ht, -, hyt⟩ := hlt y hy
    exact hoff t ht y hyt (hlw y hy)
  obtain ⟨u, l₁, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨m, z, e⟩ : ∃ m z, u :: l₁ = m ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hl).symm⟩
  have hfst : (a, u) ∈ pairs (a :: (u :: l₁ ++ [c])) := by simp [pairs_cons_cons]
  have hlst : (z, c) ∈ pairs (a :: (u :: l₁ ++ [c])) := by
    rw [e, show a :: (m ++ [z] ++ [c]) = (a :: m) ++ z :: [c] by simp, pairs_append_cons]
    simp [pairs_cons_cons]
  have e₁ : ({a, b, u} : Finset U) = {b, a, u} := Finset.insert_comm a b {u}
  have e₂ : ({b, c, z} : Finset U) = {b, z, c} := congrArg (insert b) (Finset.pair_comm c z)
  rcases read_fan_or (S := S) hd hπ hK b _ hn (fun p hp => hsub (hD p hp)) with h | h
  · refine ⟨true, ⟨u, e₁ ▸ hD _ hfst, h _ hfst⟩, ⟨z, e₂ ▸ hD _ hlst, (h _ hlst).rotate⟩,
      fun x y hx hy => ?_⟩
    refine isNextIn_fan (u :: l₁) a h hoff' y _ hy ?_
    show (x.1.2, x.1.1) = _
    rw [hx]
  · refine ⟨false, ⟨u, e₁ ▸ hD _ hfst, (h _ hfst).rotate⟩, ⟨z, e₂ ▸ hD _ hlst, h _ hlst⟩,
      fun x y hx hy => ?_⟩
    refine isNextIn_fan (b := b) (c := a) (u :: l₁).reverse c (fun p hp => ?_)
      (fun v hv => hoff' v (List.mem_reverse.1 hv)) _ y ?_ hy
    · rw [show c :: (u :: l₁).reverse ++ [a] = (a :: (u :: l₁ ++ [c])).reverse by simp,
        mem_pairs_reverse] at hp
      exact h p.swap hp
    · show (x.1.2, x.1.1) = _
      rw [hx]

/-- **One sense all along the rim.** -/
theorem exists_rim_sense : ∃ σ, (∀ p ∈ sides w, ReadsSide S π D₁ σ p) ∧
    ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → ∀ x y : K.Dart, x.1 = (π a, π b) →
      y.1 = (π b, π c) → cond σ (IsNextIn S.toMap Γ y (S.toMap.flip x))
        (IsNextIn S.toMap Γ (S.toMap.flip x) y) := by
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∈ w :=
    List.exists_mem_of_length_pos (by have := hd₁.three_le_length; omega)
  obtain ⟨⟨c₀, hc₀⟩, a₀, ha₀⟩ := exists_mem_sides hb₀
  obtain ⟨σ, hσ, -, -⟩ := exists_corner_sense hd hπ hK hd₁ hi hsub hoff ha₀ hc₀
  have hall : ∀ p ∈ sides w, ReadsSide S π D₁ σ p := by
    refine DiscMoves.forall_sides_of_step (fun a b c hab hbc => ?_) ha₀ hσ
    obtain ⟨σ', h₁, h₂, -⟩ := exists_corner_sense hd hπ hK hd₁ hi hsub hoff hab hbc
    exact ⟨fun h => eq_of_readsSide hd₁ hi hab h₁ h ▸ h₂,
      fun h => eq_of_readsSide hd₁ hi hbc h₂ h ▸ h₁⟩
  refine ⟨σ, hall, fun a b c hab hbc x y hx hy => ?_⟩
  obtain ⟨σ', h₁, -, h⟩ := exists_corner_sense hd hπ hK hd₁ hi hsub hoff hab hbc
  exact eq_of_readsSide hd₁ hi hab h₁ (hall _ hab) ▸ h x y hx hy

end Disc

/-- **Two parts along a common side have one sense.** -/
theorem eq_of_readsSide_swap {U : Type*} [DecidableEq U] {π : U → Fin n} {W : List U}
    {D D₁ D₂ : Finset (Finset U)}
    (hd : Disc W D) (hπ : IsImmersed π W D) (hsub₁ : D₁ ⊆ D) (hsub₂ : D₂ ⊆ D)
    (hdisj : ∀ t ∈ D₁, t ∉ D₂) {σ₁ σ₂ : Bool} {a b : U}
    (h₁ : ReadsSide S π D₁ σ₁ (a, b)) (h₂ : ReadsSide S π D₂ σ₂ (b, a)) : σ₁ = σ₂ := by
  obtain ⟨z, hz, hr⟩ := h₁
  obtain ⟨z', hz', hr'⟩ := h₂
  have key : π z ≠ π z' := fun e => hdisj _ hz <| by
    have := hπ.eq_of_image_eq hd (hsub₁ hz) (hsub₂ hz') (by
      simp [Finset.image_insert, e, Finset.insert_comm])
    exact this ▸ hz'
  cases σ₁ <;> cases σ₂
  exacts [rfl, absurd (hr.third_eq hr') key, absurd (hr.third_eq hr') key, rfl]

end ShortProofs.TuraevViroExtended
