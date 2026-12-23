/-
The ends of drawings next to a box at the wall, in three blocks.
-/
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCounit.WallInside

/-!
# The blocks of the end points

The end points of a drawing with prescribed ends in a box at the wall and none near it are, by
increasing first coordinate, those below the box, those in it and those above it.  Drawings which
agree outside the box have the same blocks outside.  A presentation of a web also presents the
webs with the same frames and vertices and other states.

## Main definitions

* `Skein.SLnCounit.HasWallEnds`: the prescribed ends in the box.
* `Skein.SLnCounit.HasBlocks`: the blocks of a drawing.

## Main results

* `Skein.SLnCounit.Drawing.AgreesOutside.exists_blocks`: common blocks outside.
* `Skein.SLnCounit.Reading.Presents.restate`: other states.
-/

open Set RibbonGraphB
open scoped Manifold

noncomputable section

namespace Skein.SLnCounit

variable {n m : ℕ} {N N' : Net n}

/-! ### Increasing rows -/

/-- Two increasing rows, the first below the second, give an increasing row. -/
theorem strictMono_append {α : Type*} [Preorder α] {k l : ℕ} {f : Fin k → α} {g : Fin l → α}
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ i j, f i < g j) :
    StrictMono (Fin.append f g) := fun i j => by
  refine Fin.addCases (fun a => Fin.addCases (fun b hab => ?_) (fun b _ => ?_) j)
    (fun a => Fin.addCases (fun b hab => ?_) (fun b hab => ?_) j) i <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact hf (show a < b from hab)
  · exact h a b
  · exact absurd hab (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
  · exact hg (show a < b by simp only [Fin.lt_def, Fin.val_natAdd] at hab ⊢; omega)

/-- Increasing rows with the same values are one row. -/
theorem eq_cast_of_range_eq {α : Type*} [LinearOrder α] {k l : ℕ} {f : Fin k → α} {g : Fin l → α}
    (hf : StrictMono f) (hg : StrictMono g) (h : range f = range g) :
    ∃ e : k = l, ∀ i, f i = g (Fin.cast e i) := by
  have e : k = l := by
    have := congrArg Set.ncard h
    rwa [Set.ncard_range_of_injective hf.injective, Set.ncard_range_of_injective hg.injective,
      Nat.card_fin, Nat.card_fin] at this
  subst e
  exact ⟨rfl, fun i => congrFun ((hf.range_inj hg).1 h) i⟩

/-! ### The ends in the box -/

/-- **The drawing has the ends of heights `a` with the directions `k` in the box of size `r`**,
vertical with the framing along the first coordinate, and no others near it. -/
structure HasWallEnds (D : Drawing N) (r : ℝ) (a : Fin m → ℝ) (k : Fin m → Bool) : Prop where
  /-- The ends in the box. -/
  inside : ∀ j, ∃ i, D.reading.pos (N.freeEnd i) = wallEnd r (a j) ∧ (N.freeEnd i).2 = k j ∧
    D.reading.frame (N.freeEnd i) = (1, 0, 0) ∧
    (D.away (N.freeEnd i)).1 = 0 ∧ (D.away (N.freeEnd i)).2.1 = 0
  /-- The other ends are far. -/
  outside : ∀ i, (∃ j, D.reading.pos (N.freeEnd i) = wallEnd r (a j)) ∨
    r ≤ |(D.reading.pos (N.freeEnd i)).1 - 1 / 2|

/-- The ends of a drawing are `kl` ends below the box, those in it and `kr` ends above it. -/
structure HasBlocks (D : Drawing N) (r : ℝ) (a : Fin m → ℝ) (k : Fin m → Bool) {kl kr : ℕ}
    (e : kl + (m + kr) = N.ends) : Prop where
  /-- The ends below. -/
  left : ∀ i : Fin kl, (D.reading.pos (N.freeEnd (Fin.cast e (Fin.castAdd _ i)))).1 ≤ 1 / 2 - r
  /-- The ends in the box. -/
  middle : ∀ j : Fin m,
    D.reading.pos (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j)))) = wallEnd r (a j) ∧
      (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j)))).2 = k j ∧
      D.reading.frame (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j)))) = (1, 0, 0) ∧
      (D.away (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j))))).1 = 0 ∧
      (D.away (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.castAdd kr j))))).2.1 = 0
  /-- The ends above. -/
  right : ∀ i : Fin kr,
    1 / 2 + r ≤ (D.reading.pos (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i))))).1

variable {D : Drawing N} {r : ℝ} {a : Fin m → ℝ} {k : Fin m → Bool}

/-- A drawing with prescribed ends in the box has blocks. -/
theorem HasWallEnds.exists_blocks (h : HasWallEnds D r a k) (hD : D.IsGood) (hr : 0 < r)
    (ha : StrictMono a) (ha' : ∀ j, |a j| < 1) :
    ∃ (kl kr : ℕ) (e : kl + (m + kr) = N.ends), HasBlocks D r a k e := by
  classical
  set x : Fin N.ends → ℝ := fun i => (D.reading.pos (N.freeEnd i)).1 with hx
  have hmono : StrictMono x := hD.embedded.end_order
  set L := Finset.univ.filter fun i => x i ≤ 1 / 2 - r
  set U := Finset.univ.filter fun i => 1 / 2 + r ≤ x i
  choose μ hμp hμd hμf hμ1 hμ2 using h.inside
  have hμx : ∀ j, x (μ j) = 1 / 2 + r * a j := fun j => by simp only [hx, hμp, wallEnd]
  have hbound : ∀ j, 1 / 2 - r < x (μ j) ∧ x (μ j) < 1 / 2 + r := fun j => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (ha' j)
    rw [hμx]
    constructor <;> nlinarith
  have hμmono : StrictMono μ := fun i j hij => hmono.lt_iff_lt.1 (by
    rw [hμx, hμx]
    linarith [mul_lt_mul_of_pos_left (ha hij) hr])
  set uL : Fin L.card → Fin N.ends := ⇑(L.orderEmbOfFin rfl)
  set uR : Fin U.card → Fin N.ends := ⇑(U.orderEmbOfFin rfl)
  have hLx : ∀ i, x (uL i) ≤ 1 / 2 - r := fun i =>
    (Finset.mem_filter.1 (L.orderEmbOfFin_mem rfl i)).2
  have hRx : ∀ i, 1 / 2 + r ≤ x (uR i) := fun i =>
    (Finset.mem_filter.1 (U.orderEmbOfFin_mem rfl i)).2
  have hf : StrictMono (Fin.append uL (Fin.append μ uR)) := by
    refine strictMono_append (L.orderEmbOfFin rfl).strictMono (strictMono_append hμmono
      (U.orderEmbOfFin rfl).strictMono fun i j => hmono.lt_iff_lt.1 ?_) fun i j => ?_
    · linarith [hRx j, (hbound i).2]
    · refine hmono.lt_iff_lt.1 ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Fin.append_left, Fin.append_right]
      · linarith [hLx i, (hbound j).1]
      · linarith [hLx i, hRx j]
  have hsurj : range (Fin.append uL (Fin.append μ uR)) = range (id : Fin N.ends → Fin N.ends) := by
    rw [range_id, eq_univ_iff_forall]
    intro i
    rcases h.outside i with ⟨j, hj⟩ | hfar
    · refine ⟨Fin.natAdd _ (Fin.castAdd _ j), ?_⟩
      rw [Fin.append_right, Fin.append_left]
      exact hmono.injective (by simp only [hx, hμp, hj])
    · rcases le_abs.1 hfar with h1 | h1
      · obtain ⟨j, hj⟩ : i ∈ range uR := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only [hx]; linarith⟩
        exact ⟨Fin.natAdd _ (Fin.natAdd _ j), by rw [Fin.append_right, Fin.append_right, hj]⟩
      · obtain ⟨j, hj⟩ : i ∈ range uL := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only [hx]; linarith⟩
        exact ⟨Fin.castAdd _ j, by rw [Fin.append_left, hj]⟩
  obtain ⟨e, he⟩ := eq_cast_of_range_eq hf strictMono_id hsurj
  refine ⟨L.card, U.card, e, fun i => ?_, fun j => ?_, fun i => ?_⟩
  · rw [← id_eq (Fin.cast e _), ← he, Fin.append_left]
    exact hLx i
  · rw [← id_eq (Fin.cast e _), ← he, Fin.append_right, Fin.append_left]
    exact ⟨hμp j, hμd j, hμf j, hμ1 j, hμ2 j⟩
  · rw [← id_eq (Fin.cast e _), ← he, Fin.append_right, Fin.append_right]
    exact hRx i

/-- The ends outside the box are off it. -/
theorem notMem_wallBox_of_far {ρ : ℝ} (hr : 0 < r) (hρ : ρ < 1) {p : ℝ × ℝ × ℝ}
    (hp : r ≤ |p.1 - 1 / 2|) : p ∉ wallBox r ρ := fun h => by
  have := h.1
  nlinarith

/-- Two ends of two drawings are alike: the same point, direction, velocity and framing. -/
def SameEnd (D : Drawing N) (D' : Drawing N') (x : Fin N.edges × Bool)
    (y : Fin N'.edges × Bool) : Prop :=
  D'.reading.pos y = D.reading.pos x ∧ y.2 = x.2 ∧ D'.away y = D.away x ∧
    D'.reading.frame y = D.reading.frame x

variable [NeZero n] {ρ : ℝ} {D' : Drawing N'} {C : Choice N} {C' : Choice N'}

omit [NeZero n] in
/-- An end outside has an end alike. -/
theorem Drawing.AgreesOutside.exists_sameEnd (h : D.AgreesOutside (wallBox r ρ) C D' C')
    (hr : 0 < r) (hρ : ρ < 1) {i : Fin N.ends}
    (hi : r ≤ |(D.reading.pos (N.freeEnd i)).1 - 1 / 2|) :
    ∃ i', SameEnd D D' (N.freeEnd i) (N'.freeEnd i') := by
  obtain ⟨y, hside, hp, haway, hfr, hiff, -⟩ := h.exists_end _ (notMem_wallBox_of_far hr hρ hi)
  obtain ⟨i', hi'⟩ := hiff i ((N.attach_eq_inl _ i).2 rfl)
  rw [← (N'.attach_eq_inl y i').1 hi'] at hside hp haway hfr
  exact ⟨i', hp, hside, haway, hfr⟩

omit [NeZero n] in
/-- **Drawings that agree outside the box have the same blocks outside.** -/
theorem Drawing.AgreesOutside.exists_blocks {m' : ℕ} {a' : Fin m' → ℝ} {k' : Fin m' → Bool}
    (h : D.AgreesOutside (wallBox r ρ) C D' C') (h' : D'.AgreesOutside (wallBox r ρ) C' D C)
    (hD : D.IsGood) (hD' : D'.IsGood) (hr : 0 < r) (hρ : ρ < 1) (hE : HasWallEnds D r a k)
    (hE' : HasWallEnds D' r a' k') (ha : StrictMono a) (ha1 : ∀ j, |a j| < 1)
    (ha' : StrictMono a') (ha1' : ∀ j, |a' j| < 1) :
    ∃ (kl kr : ℕ) (e : kl + (m + kr) = N.ends) (e' : kl + (m' + kr) = N'.ends),
      HasBlocks D r a k e ∧ HasBlocks D' r a' k' e' ∧
      (∀ i, SameEnd D D' (N.freeEnd (Fin.cast e (Fin.castAdd _ i)))
        (N'.freeEnd (Fin.cast e' (Fin.castAdd _ i)))) ∧
      ∀ i, SameEnd D D' (N.freeEnd (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i))))
        (N'.freeEnd (Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i)))) := by
  obtain ⟨kl, kr, e, hb⟩ := hE.exists_blocks hD hr ha ha1
  obtain ⟨kl', kr', e', hb'⟩ := hE'.exists_blocks hD' hr ha' ha1'
  set p : Fin N.ends → ℝ × ℝ × ℝ := fun i => D.reading.pos (N.freeEnd i) with hp
  set p' : Fin N'.ends → ℝ × ℝ × ℝ := fun i => D'.reading.pos (N'.freeEnd i) with hp'
  have hmono : StrictMono fun i => (p i).1 := hD.embedded.end_order
  have hmono' : StrictMono fun i => (p' i).1 := hD'.embedded.end_order
  -- both blocks outside are the ends on their sides
  have hside : ∀ {M : Net n} (E : Drawing M) {l : ℕ} {b : Fin l → ℝ} {j : Fin l → Bool}
      {u w : ℕ} {f : u + (l + w) = M.ends}, (∀ i, |b i| < 1) → HasBlocks E r b j f → ∀ i,
      ((E.reading.pos (M.freeEnd i)).1 ≤ 1 / 2 - r →
        ∃ i₀, Fin.cast f (Fin.castAdd _ i₀) = i) ∧
      (1 / 2 + r ≤ (E.reading.pos (M.freeEnd i)).1 →
        ∃ i₀, Fin.cast f (Fin.natAdd u (Fin.natAdd l i₀)) = i) := by
    intro M E l b j u w f hb1 hf i
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast f i' = i := ⟨Fin.cast f.symm i, by simp⟩
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · exact ⟨fun _ => ⟨i, rfl⟩, fun h2 => absurd h2 (not_le.2 (by
        linarith [show (E.reading.pos (M.freeEnd (Fin.cast f (Fin.castAdd _ i)))).1 ≤ _ from
          hf.left i]))⟩
    · have hmid : (E.reading.pos (M.freeEnd (Fin.cast f (Fin.natAdd u (Fin.castAdd w i))))).1 =
          1 / 2 + r * b i := congrArg Prod.fst (hf.middle i).1
      obtain ⟨b1, b2⟩ := abs_lt.1 (hb1 i)
      exact ⟨fun h1 => by nlinarith, fun h2 => by nlinarith⟩
    · exact ⟨fun h1 => absurd h1 (not_le.2 (by
        linarith [show 1 / 2 + r ≤
          (E.reading.pos (M.freeEnd (Fin.cast f (Fin.natAdd u (Fin.natAdd l i))))).1 from
          hf.right i])), fun _ => ⟨i, rfl⟩⟩
  have habs : ∀ {x : ℝ}, x ≤ 1 / 2 - r ∨ 1 / 2 + r ≤ x → r ≤ |x - 1 / 2| := fun {x} hx => by
    rw [le_abs]
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  obtain ⟨el, hl⟩ := eq_cast_of_range_eq
    (f := fun i : Fin kl => (p (Fin.cast e (Fin.castAdd _ i))).1)
    (g := fun i : Fin kl' => (p' (Fin.cast e' (Fin.castAdd _ i))).1)
    (fun i j hij => hmono (by
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_castAdd] at hij ⊢
      omega))
    (fun i j hij => hmono' (by
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_castAdd] at hij ⊢
      omega)) (by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨i, rfl⟩
        obtain ⟨i', hs⟩ := h.exists_sameEnd hr hρ (habs (Or.inl (hb.left i)))
        obtain ⟨i₀, rfl⟩ := (hside D' ha1' hb' i').1 (hs.1 ▸ hb.left i)
        exact ⟨i₀, congrArg Prod.fst hs.1⟩
      · rintro _ ⟨i, rfl⟩
        obtain ⟨i', hs⟩ := h'.exists_sameEnd hr hρ (habs (Or.inl (hb'.left i)))
        obtain ⟨i₀, rfl⟩ := (hside D ha1 hb i').1 (hs.1 ▸ hb'.left i)
        exact ⟨i₀, congrArg Prod.fst hs.1⟩)
  subst el
  obtain ⟨er, hr'⟩ := eq_cast_of_range_eq
    (f := fun i : Fin kr => (p (Fin.cast e (Fin.natAdd kl (Fin.natAdd m i)))).1)
    (g := fun i : Fin kr' => (p' (Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i)))).1)
    (fun i j hij => hmono (by
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hij ⊢
      omega))
    (fun i j hij => hmono' (by
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd] at hij ⊢
      omega)) (by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨i, rfl⟩
        obtain ⟨i', hs⟩ := h.exists_sameEnd hr hρ (habs (Or.inr (hb.right i)))
        obtain ⟨i₀, rfl⟩ := (hside D' ha1' hb' i').2 (hs.1 ▸ hb.right i)
        exact ⟨i₀, congrArg Prod.fst hs.1⟩
      · rintro _ ⟨i, rfl⟩
        obtain ⟨i', hs⟩ := h'.exists_sameEnd hr hρ (habs (Or.inr (hb'.right i)))
        obtain ⟨i₀, rfl⟩ := (hside D ha1 hb i').2 (hs.1 ▸ hb'.right i)
        exact ⟨i₀, congrArg Prod.fst hs.1⟩)
  subst er
  refine ⟨kl, kr, e, e', hb, hb', fun i => ?_, fun i => ?_⟩
  · obtain ⟨i', hs⟩ := h.exists_sameEnd hr hρ (habs (Or.inl (hb.left i)))
    obtain rfl : i' = Fin.cast e' (Fin.castAdd _ i) :=
      hmono'.injective ((congrArg Prod.fst hs.1).trans (hl i))
    exact hs
  · obtain ⟨i', hs⟩ := h.exists_sameEnd hr hρ (habs (Or.inr (hb.right i)))
    obtain rfl : i' = Fin.cast e' (Fin.natAdd kl (Fin.natAdd m' i)) :=
      hmono'.injective ((congrArg Prod.fst hs.1).trans (hr' i))
    exact hs

/-! ### States -/

omit [NeZero n] in
/-- The end points with a state, of edges read by a reading. -/
theorem image_webStates {γ : Reading N} {c : Fin N.loops → ℝ → HalfPlaneTangent}
    {e : Fin N.edges → ℝ → HalfPlaneTangent} (hN : N.Fits e) (hr : γ.Reads c e)
    (s : Fin N.edges → Bool → Fin n) (k : Fin n) (p : ℝ × ℝ × ℝ) :
    p ∈ cubeCoord '' webStates e s k ↔
      ∃ i, s (N.freeEnd i).1 (N.freeEnd i).2 = k ∧ γ.pos (N.freeEnd i) = p := by
  constructor
  · rintro ⟨q, ⟨hb, x, rfl, hk⟩, rfl⟩
    cases hx : N.attach x with
    | inl i =>
      obtain rfl := (N.attach_eq_inl x i).1 hx
      exact ⟨i, hk, hr.pos_eq _⟩
    | inr v => exact absurd hb ((mem_interior_halfPlane_iff _).1 (hN.mem_interior x v hx))
  · rintro ⟨i, hk, rfl⟩
    exact ⟨_, ⟨hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl), N.freeEnd i, rfl, hk⟩,
      (hr.pos_eq _).symm⟩

omit [NeZero n] in
/-- **The end points with a state of a presented web.** -/
theorem Reading.Presents.mem_states_iff {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W) {k : Fin n}
    {p : ℝ × ℝ × ℝ} :
    p ∈ cubeCoord '' W.states k ↔ ∃ i, σ i = k ∧ γ.pos (N.freeEnd i) = p := by
  obtain ⟨c, e, s, -, -, -, hs, hN, hr, hσ⟩ := h
  simp only [hs, image_webStates hN hr, hσ]

omit [NeZero n] in
/-- **A presentation presents the webs with other states.** -/
theorem Reading.Presents.restate {γ : Reading N} {σ σ' : Fin N.ends → Fin n}
    {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    (hf : W'.frames = W.frames) (hv : W'.vertices = W.vertices)
    (hs : ∀ k p, p ∈ cubeCoord '' W'.states k ↔ ∃ i, σ' i = k ∧ γ.pos (N.freeEnd i) = p) :
    γ.Presents σ' W' := by
  obtain ⟨c, e, s, hp, hfr, hvt, -, hN, hr, -⟩ := h
  have key : ∀ i, Sum.elim σ' (fun _ => s (N.freeEnd i).1 (N.freeEnd i).2)
      (N.attach (N.freeEnd i)) = σ' i := fun i => by
    rw [(N.attach_eq_inl (N.freeEnd i) i).2 rfl, Sum.elim_inl]
  refine ⟨c, e, fun j b => Sum.elim σ' (fun _ => s j b) (N.attach (j, b)), hp, hf.trans hfr,
    hv.trans hvt, funext fun k => injective_cubeCoord.image_injective (Set.ext fun p => ?_), hN,
    hr, fun i => (key i).symm⟩
  rw [hs, image_webStates hN hr]
  exact exists_congr fun i => and_congr_left' (by rw [← key i])

end Skein.SLnCounit

end
