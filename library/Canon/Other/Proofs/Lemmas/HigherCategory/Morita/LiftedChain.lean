import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Chains lifting a monotone map of ordinals

Given monotone maps `g : [k'] → [k]` and `ξ : [p] → [k]`, a lifted chain from `(a, h₀)` to
`(b, h₁)` is a chain in `[k'] × [p]` with those end points, lying over the diagonal of `[k]` and
cellular in the first coordinate. These are the fibres of the functor between bar indices induced
by `g`, one direction at a time. Their category has a terminal object when `g` is injective on
`[a, b]` and `ξ` skips no value of `g` there, and contracts by a zigzag of natural transformations
when `g` collapses one edge of `[a, b]` and `ξ` is cellular.
-/

open CategoryTheory

namespace Canon

variable {p k' k : ℕ}

/-- A chain in `[k'] × [p]` over `[k]`, cellular in the first coordinate, with given end points. -/
structure LiftedChain (g : Fin (k' + 1) →o Fin (k + 1)) (ξ : Fin (p + 1) →o Fin (k + 1))
    (a b : Fin (k' + 1)) (h₀ h₁ : Fin (p + 1)) where
  /-- The length of the chain. -/
  len : ℕ
  /-- The first coordinates. -/
  fst : Fin (len + 1) →o Fin (k' + 1)
  /-- The second coordinates. -/
  snd : Fin (len + 1) →o Fin (p + 1)
  step : ∀ t : Fin len, (fst t.succ : ℕ) ≤ fst t.castSucc + 1
  fst_zero : fst 0 = a
  fst_last : fst (Fin.last len) = b
  snd_zero : snd 0 = h₀
  snd_last : snd (Fin.last len) = h₁
  comm : ∀ t, g (fst t) = ξ (snd t)

namespace LiftedChain

variable {g : Fin (k' + 1) →o Fin (k + 1)} {ξ : Fin (p + 1) →o Fin (k + 1)}
  {a b : Fin (k' + 1)} {h₀ h₁ : Fin (p + 1)}

/-- A refinement of lifted chains: a monotone map of places fixing the ends and the points. -/
@[ext]
structure Hom (c c' : LiftedChain g ξ a b h₀ h₁) where
  /-- The map of places. -/
  toOrderHom : Fin (c.len + 1) →o Fin (c'.len + 1)
  map_zero : toOrderHom 0 = 0
  map_last : toOrderHom (Fin.last c.len) = Fin.last c'.len
  fst_comp : ∀ t, c'.fst (toOrderHom t) = c.fst t
  snd_comp : ∀ t, c'.snd (toOrderHom t) = c.snd t

instance : Category (LiftedChain g ξ a b h₀ h₁) where
  Hom := Hom
  id c := ⟨OrderHom.id, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f f' := ⟨f'.toOrderHom.comp f.toOrderHom,
    by rw [OrderHom.comp_coe, Function.comp_apply, f.map_zero, f'.map_zero],
    by rw [OrderHom.comp_coe, Function.comp_apply, f.map_last, f'.map_last],
    fun t ↦ by rw [OrderHom.comp_coe, Function.comp_apply, f'.fst_comp, f.fst_comp],
    fun t ↦ by rw [OrderHom.comp_coe, Function.comp_apply, f'.snd_comp, f.snd_comp]⟩

variable (c : LiftedChain g ξ a b h₀ h₁)

theorem fst_mem (t : Fin (c.len + 1)) : c.fst t ∈ Set.Icc a b :=
  ⟨c.fst_zero.ge.trans (c.fst.monotone (Fin.zero_le t)),
    (c.fst.monotone (Fin.le_last t)).trans c.fst_last.le⟩

theorem snd_mem (t : Fin (c.len + 1)) : c.snd t ∈ Set.Icc h₀ h₁ :=
  ⟨c.snd_zero.ge.trans (c.snd.monotone (Fin.zero_le t)),
    (c.snd.monotone (Fin.le_last t)).trans c.snd_last.le⟩

section Injective

/-- A monotone map whose consecutive values skip no `v` reaches every `v` between its ends. -/
theorem exists_eq_of_forall_not_skip {m : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (v : Fin (k + 1)) (hv : ∀ t : Fin m, ¬ (f t.castSucc < v ∧ v < f t.succ))
    {s₀ s₁ : Fin (m + 1)} (hs : s₀ ≤ s₁) (h₀ : f s₀ ≤ v) (h₁ : v ≤ f s₁) :
    ∃ s, s₀ ≤ s ∧ s ≤ s₁ ∧ f s = v := by
  classical
  let S := (Finset.Icc s₀ s₁).filter fun s ↦ f s ≤ v
  have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hs⟩, h₀⟩⟩
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.1 (S.max'_mem hS)
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hmem
  refine ⟨_, hl, hu, hle.eq_of_not_lt fun hlt ↦ ?_⟩
  have hne : S.max' hS ≠ s₁ := fun e ↦ hlt.not_ge (e ▸ h₁)
  have hs₁ : S.max' hS < s₁ := hu.lt_of_ne hne
  let t : Fin m := ⟨S.max' hS, lt_of_lt_of_le (Fin.lt_def.1 hs₁) (Nat.lt_succ_iff.1 s₁.isLt)⟩
  refine hv t ⟨hlt, lt_of_not_ge fun hge ↦ ?_⟩
  have := S.le_max' t.succ (Finset.mem_filter.2
    ⟨Finset.mem_Icc.2 ⟨hl.trans (Fin.le_def.2 (Nat.le_succ _)), Fin.le_def.2 hs₁⟩, hge⟩)
  exact absurd (Fin.le_def.1 this) (Nat.not_succ_le_self _)

/-- If `g` is injective on `[a, b]` and `ξ` skips no value of `g` there, the category of lifted
chains has a terminal object, the chain of all lifts. -/
theorem exists_terminal (hg : Set.InjOn g (Set.Icc a b)) (hab : a ≤ b) (hh : h₀ ≤ h₁)
    (ha : g a = ξ h₀) (hb : g b = ξ h₁)
    (hξ : ∀ t : Fin p, ∀ x ∈ Set.Icc a b, ¬ (ξ t.castSucc < g x ∧ g x < ξ t.succ)) :
    ∃ c : LiftedChain g ξ a b h₀ h₁, Nonempty (Limits.IsTerminal c) := by
  classical
  let S := (Finset.Icc h₀ h₁).filter fun y ↦ ∃ x ∈ Set.Icc a b, g x = ξ y
  have h₀S : h₀ ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hh⟩, a, ⟨le_rfl, hab⟩, ha⟩
  have h₁S : h₁ ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hh, le_rfl⟩, b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨L, hL⟩ : ∃ L, S.card = L + 1 :=
    ⟨S.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨h₀, h₀S⟩)).symm⟩
  let e : Fin (L + 1) ≃o S := S.orderIsoOfFin hL
  have hx : ∀ s : S, ∃ x ∈ Set.Icc a b, g x = ξ s.1 := fun s ↦ (Finset.mem_filter.1 s.2).2
  choose x hxI hxg using hx
  have x_eq : ∀ (s : S) (z), z ∈ Set.Icc a b → g z = ξ s.1 → x s = z :=
    fun s z hz hgz ↦ hg (hxI s) hz ((hxg s).trans hgz.symm)
  have x_mono : Monotone x := fun s s' hs ↦ le_of_not_gt fun hlt ↦
    hlt.ne' (hg (hxI s) (hxI s') (le_antisymm
      (((hxg s).trans_le (ξ.monotone hs)).trans_eq (hxg s').symm) (g.monotone hlt.le)))
  have he0 : (e 0).1 = h₀ := le_antisymm
    (Subtype.coe_le_coe.2 (e.le_iff_le.2 (Fin.zero_le (e.symm ⟨h₀, h₀S⟩)) |>.trans_eq
      (e.apply_symm_apply _)))
    (Finset.mem_Icc.1 (Finset.mem_filter.1 (e 0).2).1).1
  have he1 : (e (Fin.last L)).1 = h₁ := le_antisymm
    (Finset.mem_Icc.1 (Finset.mem_filter.1 (e (Fin.last L)).2).1).2
    (Subtype.coe_le_coe.2 ((e.apply_symm_apply ⟨h₁, h₁S⟩).symm.trans_le
      (e.le_iff_le.2 (Fin.le_last _))))
  let c : LiftedChain g ξ a b h₀ h₁ :=
    { len := L
      fst := ⟨fun t ↦ x (e t), fun _ _ h ↦ x_mono (e.monotone h)⟩
      snd := ⟨fun t ↦ (e t).1, fun _ _ h ↦ e.monotone h⟩
      step := fun t ↦ by
        show (x (e t.succ) : ℕ) ≤ x (e t.castSucc) + 1
        by_contra! hlt
        let z : Fin (k' + 1) := ⟨x (e t.castSucc) + 1, by have := (x (e t.succ)).isLt; omega⟩
        have hz₁ : x (e t.castSucc) < z := Fin.lt_def.2 (Nat.lt_succ_self _)
        have hz₂ : z < x (e t.succ) := Fin.lt_def.2 hlt
        have hzI : z ∈ Set.Icc a b :=
          ⟨(hxI _).1.trans hz₁.le, hz₂.le.trans (hxI _).2⟩
        obtain ⟨s, hs₁, hs₂, hsv⟩ := exists_eq_of_forall_not_skip ξ (g z)
          (fun t' ↦ hξ t' z hzI) (Subtype.coe_le_coe.2 (e.monotone (Fin.castSucc_le_succ _)))
          ((hxg (e t.castSucc)).symm.trans_le (g.monotone hz₁.le))
          ((g.monotone hz₂.le).trans_eq (hxg (e t.succ)))
        have hsS : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2
          ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 (e t.castSucc).2).1).1.trans hs₁,
            hs₂.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 (e t.succ).2).1).2⟩,
          z, hzI, hsv.symm⟩
        have hxs : x ⟨s, hsS⟩ = z := x_eq _ z hzI hsv.symm
        rcases le_or_gt (e.symm ⟨s, hsS⟩) t.castSucc with h | h
        · have := x_mono (e.monotone h)
          rw [e.apply_symm_apply, hxs] at this
          exact this.not_gt hz₁
        · have := x_mono (e.monotone (Fin.castSucc_lt_iff_succ_le.1 h))
          rw [e.apply_symm_apply, hxs] at this
          exact this.not_gt hz₂
      fst_zero := x_eq _ a ⟨le_rfl, hab⟩ (ha.trans (congrArg ξ he0.symm))
      fst_last := x_eq _ b ⟨hab, le_rfl⟩ (hb.trans (congrArg ξ he1.symm))
      snd_zero := he0
      snd_last := he1
      comm := fun t ↦ hxg _ }
  have mem : ∀ (d : LiftedChain g ξ a b h₀ h₁) t, d.snd t ∈ S := fun d t ↦
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (d.snd_mem t), d.fst t, d.fst_mem t, d.comm t⟩
  refine ⟨c, ⟨Limits.IsTerminal.ofUniqueHom (fun d ↦
    { toOrderHom := ⟨fun t ↦ e.symm ⟨d.snd t, mem d t⟩,
        fun _ _ h ↦ e.symm.monotone (d.snd.monotone h)⟩
      map_zero := e.injective ((e.apply_symm_apply _).trans
        (Subtype.ext (d.snd_zero.trans he0.symm)))
      map_last := e.injective ((e.apply_symm_apply _).trans
        (Subtype.ext (d.snd_last.trans he1.symm)))
      fst_comp := fun t ↦ by
        show x (e (e.symm _)) = _
        rw [e.apply_symm_apply]
        exact x_eq _ _ (d.fst_mem t) (d.comm t)
      snd_comp := fun t ↦ congrArg Subtype.val (e.apply_symm_apply _) }) fun d f ↦ ?_⟩⟩
  exact Hom.ext (OrderHom.ext _ _ (funext fun t ↦
    (e.symm_apply_apply _).symm.trans (congrArg e.symm (Subtype.ext (f.snd_comp t)))))

end Injective

section Degeneracy

variable {m : ℕ}

/-- The hypotheses under which lifted chains contract: `g` collapses the edge `{m, m + 1}`, which
lies in `[a, b]`, and `ξ` is cellular. -/
structure Collapse (g : Fin (k' + 1) →o Fin (k + 1)) (ξ : Fin (p + 1) →o Fin (k + 1))
    (a b : Fin (k' + 1)) (h₀ h₁ : Fin (p + 1)) (m : ℕ) : Prop where
  map_eq : ∀ x, (g x : ℕ) = if (x : ℕ) ≤ m then (x : ℕ) else (x : ℕ) - 1
  le_mid : (a : ℕ) ≤ m
  mid_lt : m < (b : ℕ)
  cellular : ∀ t : Fin p, (ξ t.succ : ℕ) ≤ ξ t.castSucc + 1
  zero_eq : g a = ξ h₀
  last_eq : g b = ξ h₁

/-- The `r`-th of the places `h₀, …, i, j, …`, as natural numbers. -/
def segmentPlace (h₀ i j r : ℕ) : ℕ :=
  if r ≤ i - h₀ then h₀ + r else j + (r - (i - h₀) - 1)

/-- The two-segment chain: the places `h₀, …, i` lifted below the collapsed edge and the places
`j, …, h₁` lifted above it. -/
def twoSegment (H : Collapse g ξ a b h₀ h₁ m) (i j : Fin (p + 1)) (hi₀ : h₀ ≤ i) (hij : i ≤ j)
    (hj₁ : j ≤ h₁) (hi : (ξ i : ℕ) = m) (hj : (ξ j : ℕ) = m) : LiftedChain g ξ a b h₀ h₁ :=
  have hlt : ∀ r : Fin ((i - h₀ : ℕ) + 1 + (h₁ - j : ℕ) + 1),
      segmentPlace h₀ i j r < p + 1 := fun r ↦ by
    rw [Fin.le_def] at hi₀ hij hj₁
    simp only [segmentPlace]
    split_ifs <;> omega
  let y : Fin ((i - h₀ : ℕ) + 1 + (h₁ - j : ℕ) + 1) →o Fin (p + 1) :=
    { toFun := fun r ↦ ⟨segmentPlace h₀ i j r, hlt r⟩
      monotone' := fun r r' h ↦ by
        rw [Fin.le_def] at h hi₀ hij hj₁
        simp only [segmentPlace, Fin.mk_le_mk]
        split_ifs <;> omega }
  have hbelow : ∀ r : Fin _, (r : ℕ) ≤ i - h₀ → (ξ (y r) : ℕ) ≤ m := fun r h ↦ by
    refine (Fin.le_def.1 (ξ.monotone (Fin.le_def.2 ?_ : y r ≤ i))).trans hi.le
    show segmentPlace h₀ i j r ≤ i
    rw [Fin.le_def] at hi₀
    rw [segmentPlace, if_pos h]
    omega
  have habove : ∀ r : Fin _, ¬ (r : ℕ) ≤ i - h₀ → m ≤ (ξ (y r) : ℕ) := fun r h ↦ by
    refine hj.ge.trans (Fin.le_def.1 (ξ.monotone (Fin.le_def.2 ?_ : j ≤ y r)))
    show (j : ℕ) ≤ segmentPlace h₀ i j r
    rw [segmentPlace, if_neg h]
    omega
  have hbound : ∀ r, (ξ (y r) : ℕ) + (if (r : ℕ) ≤ i - h₀ then 0 else 1) < k' + 1 := fun r ↦ by
    have := b.isLt
    split_ifs with h
    · have := hbelow r h; have := H.mid_lt; omega
    · have h' : y r ≤ h₁ := Fin.le_def.2 (show segmentPlace h₀ i j r ≤ h₁ by
        rw [Fin.le_def] at hi₀ hj₁
        rw [segmentPlace, if_neg h]
        omega)
      have := Fin.le_def.1 (ξ.monotone h')
      have e := congrArg Fin.val H.last_eq
      rw [H.map_eq, if_neg H.mid_lt.not_ge] at e
      have := H.mid_lt
      omega
  { len := (i - h₀ : ℕ) + 1 + (h₁ - j : ℕ)
    snd := y
    fst :=
      { toFun := fun r ↦ ⟨(ξ (y r) : ℕ) + (if (r : ℕ) ≤ i - h₀ then 0 else 1), hbound r⟩
        monotone' := fun r r' h ↦ by
          have := Fin.le_def.1 (ξ.monotone (y.monotone h))
          rw [Fin.le_def] at h
          simp only [Fin.mk_le_mk]
          split_ifs <;> omega }
    step := fun r ↦ by
      show (ξ (y r.succ) : ℕ) + (if (r.succ : ℕ) ≤ i - h₀ then 0 else 1) ≤
        (ξ (y r.castSucc) : ℕ) + (if (r.castSucc : ℕ) ≤ i - h₀ then 0 else 1) + 1
      rw [Fin.le_def] at hi₀ hij hj₁
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h : (r : ℕ) = i - h₀
      · have e₁ : y r.castSucc = i := Fin.ext (show segmentPlace h₀ i j r = i by
          rw [segmentPlace, if_pos h.le]; omega)
        have e₂ : y r.succ = j := Fin.ext (show segmentPlace h₀ i j (r + 1) = j by
          rw [segmentPlace, if_neg (by omega)]; omega)
        rw [e₁, e₂, hi, hj, if_neg (by omega), if_pos h.le]
      · have hs : segmentPlace h₀ i j (r + 1) = segmentPlace h₀ i j r + 1 := by
          simp only [segmentPlace]
          split_ifs <;> omega
        have hp : segmentPlace h₀ i j r < p := by
          have := hlt r.succ
          rw [Fin.val_succ, hs] at this
          omega
        have := H.cellular ⟨segmentPlace h₀ i j r, hp⟩
        have e₁ : y r.castSucc = (⟨segmentPlace h₀ i j r, hp⟩ : Fin p).castSucc := rfl
        have e₂ : y r.succ = (⟨segmentPlace h₀ i j r, hp⟩ : Fin p).succ := Fin.ext hs
        rw [e₁, e₂]
        split_ifs <;> omega
    fst_zero := by
      have e := congrArg Fin.val H.zero_eq
      rw [H.map_eq, if_pos H.le_mid] at e
      refine Fin.ext ?_
      show (ξ (y 0) : ℕ) + (if ((0 : Fin _) : ℕ) ≤ i - h₀ then 0 else 1) = a
      rw [show y 0 = h₀ from Fin.ext (by simp [y, segmentPlace]), if_pos (by simp), e, add_zero]
    fst_last := by
      rw [Fin.le_def] at hi₀ hij hj₁
      have e := congrArg Fin.val H.last_eq
      rw [H.map_eq, if_neg H.mid_lt.not_ge] at e
      have := H.mid_lt
      refine Fin.ext ?_
      show (ξ (y (Fin.last _)) : ℕ) + (if _ then 0 else 1) = b
      rw [show y (Fin.last _) = h₁ from Fin.ext (show segmentPlace h₀ i j _ = h₁ by
        rw [segmentPlace, if_neg (by simp only [Fin.val_last]; omega), Fin.val_last]; omega),
        if_neg (by simp only [Fin.val_last]; omega)]
      omega
    snd_zero := Fin.ext (by simp [y, segmentPlace])
    snd_last := Fin.ext (show segmentPlace h₀ i j _ = h₁ by
      rw [Fin.le_def] at hi₀ hij hj₁
      rw [segmentPlace, if_neg (by simp only [Fin.val_last]; omega), Fin.val_last]
      omega)
    comm := fun r ↦ by
      refine Fin.ext ((H.map_eq _).trans ?_)
      show (if (ξ (y r) : ℕ) + (if (r : ℕ) ≤ i - h₀ then 0 else 1) ≤ m
          then (ξ (y r) : ℕ) + (if (r : ℕ) ≤ i - h₀ then 0 else 1)
          else (ξ (y r) : ℕ) + (if (r : ℕ) ≤ i - h₀ then 0 else 1) - 1) = (ξ (y r) : ℕ)
      by_cases h : (r : ℕ) ≤ i - h₀
      · simp only [if_pos h, add_zero, if_pos (hbelow r h)]
      · have := habove r h
        simp only [if_neg h]
        rw [if_neg (by omega)]
        exact Nat.add_sub_cancel _ _ }

theorem twoSegment_snd (H : Collapse g ξ a b h₀ h₁ m) (i j : Fin (p + 1)) (hi₀ : h₀ ≤ i)
    (hij : i ≤ j) (hj₁ : j ≤ h₁) (hi : (ξ i : ℕ) = m) (hj : (ξ j : ℕ) = m) (r) :
    ((twoSegment H i j hi₀ hij hj₁ hi hj).snd r : ℕ) =
      if (r : ℕ) ≤ i - h₀ then (h₀ + r : ℕ) else (j + (r - (i - h₀) - 1) : ℕ) :=
  rfl

/-- The side of the collapsed edge of a first coordinate tells the segment. -/
theorem twoSegment_fst_le_iff (H : Collapse g ξ a b h₀ h₁ m) (i j : Fin (p + 1)) (hi₀ : h₀ ≤ i)
    (hij : i ≤ j) (hj₁ : j ≤ h₁) (hi : (ξ i : ℕ) = m) (hj : (ξ j : ℕ) = m) (r) :
    ((twoSegment H i j hi₀ hij hj₁ hi hj).fst r : ℕ) ≤ m ↔ (r : ℕ) ≤ i - h₀ := by
  rw [Fin.le_def] at hi₀ hij hj₁
  have hy := twoSegment_snd H i j hi₀ hij hj₁ hi hj r
  show (ξ ((twoSegment H i j hi₀ hij hj₁ hi hj).snd r) : ℕ) +
    (if (r : ℕ) ≤ i - h₀ then 0 else 1) ≤ m ↔ _
  by_cases h : (r : ℕ) ≤ i - h₀
  · rw [if_pos h] at hy
    rw [if_pos h, add_zero]
    exact iff_of_true ((Fin.le_def.1 (ξ.monotone (Fin.le_def.2 (by omega) :
      (twoSegment H i j hi₀ hij hj₁ hi hj).snd r ≤ i))).trans hi.le) h
  · rw [if_neg h] at hy
    rw [if_neg h]
    have := Fin.le_def.1 (ξ.monotone (Fin.le_def.2 (by omega) :
      j ≤ (twoSegment H i j hi₀ hij hj₁ hi hj).snd r))
    exact iff_of_false (by omega) h

theorem fst_eq_of_snd (H : Collapse g ξ a b h₀ h₁ m) {d d' : LiftedChain g ξ a b h₀ h₁}
    {r : Fin (d.len + 1)} {r' : Fin (d'.len + 1)} (hy : d.snd r = d'.snd r')
    (hx : (d.fst r : ℕ) ≤ m ↔ (d'.fst r' : ℕ) ≤ m) : d.fst r = d'.fst r' := by
  have e₁ := congrArg Fin.val (d.comm r)
  have e₂ := congrArg Fin.val (d'.comm r')
  rw [H.map_eq] at e₁ e₂
  rw [hy] at e₁
  refine Fin.ext ?_
  by_cases h : (d.fst r : ℕ) ≤ m
  · rw [if_pos h] at e₁; rw [if_pos (hx.1 h)] at e₂; omega
  · rw [if_neg h] at e₁; rw [if_neg (mt hx.2 h)] at e₂
    have h' := mt hx.2 h
    omega

/-- When `g` collapses an edge inside `[a, b]` and `ξ` is cellular, the category of lifted chains
contracts by a zigzag of natural transformations. -/
theorem exists_zigzag (H : Collapse g ξ a b h₀ h₁ m) (hh : h₀ ≤ h₁) :
    ∃ (G : LiftedChain g ξ a b h₀ h₁ ⥤ LiftedChain g ξ a b h₀ h₁) (c₀ : LiftedChain g ξ a b h₀ h₁),
      Nonempty (𝟭 _ ⟶ G) ∧ Nonempty ((Functor.const _).obj c₀ ⟶ G) := by
  classical
  have hk : m < k + 1 := by
    have := congrArg Fin.val H.last_eq
    rw [H.map_eq, if_neg H.mid_lt.not_ge] at this
    have := (ξ h₁).isLt; have := H.mid_lt; omega
  -- the cut of a chain at the collapsed edge
  have cut : ∀ c : LiftedChain g ξ a b h₀ h₁, ∃ s : Fin c.len,
      (c.fst s.castSucc : ℕ) = m ∧ (c.fst s.succ : ℕ) = m + 1 ∧
      ∀ r : Fin (c.len + 1), (c.fst r : ℕ) ≤ m ↔ (r : ℕ) ≤ s := fun c ↦ by
    let S := Finset.univ.filter fun r : Fin (c.len + 1) ↦ (c.fst r : ℕ) ≤ m
    have hS : S.Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [c.fst_zero]; exact H.le_mid⟩⟩
    have hs : (c.fst (S.max' hS) : ℕ) ≤ m := (Finset.mem_filter.1 (S.max'_mem hS)).2
    have hlt : S.max' hS < Fin.last c.len := (Fin.le_last _).lt_of_ne fun e ↦ by
      rw [e, c.fst_last] at hs
      exact hs.not_gt H.mid_lt
    let s : Fin c.len := ⟨S.max' hS, Fin.lt_def.1 hlt⟩
    have hs' : ¬ (c.fst s.succ : ℕ) ≤ m := fun h ↦ absurd
      (Fin.le_def.1 (S.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
      (Nat.not_succ_le_self _)
    have := c.step s
    have hsc : (c.fst s.castSucc : ℕ) ≤ m := hs
    refine ⟨s, by omega, by omega, fun r ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · exact Fin.le_def.1 (S.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · exact (Fin.le_def.1 (c.fst.monotone (Fin.le_def.2 h : r ≤ s.castSucc))).trans hsc
  choose s hs₀ hs₁ hs using cut
  let i : LiftedChain g ξ a b h₀ h₁ → Fin (p + 1) := fun c ↦ c.snd (s c).castSucc
  let j : LiftedChain g ξ a b h₀ h₁ → Fin (p + 1) := fun c ↦ c.snd (s c).succ
  have hi : ∀ c, (ξ (i c) : ℕ) = m := fun c ↦ by
    rw [← c.comm, H.map_eq, hs₀, if_pos le_rfl]
  have hj : ∀ c, (ξ (j c) : ℕ) = m := fun c ↦ by
    rw [← c.comm, H.map_eq, hs₁, if_neg (by omega), Nat.add_sub_cancel]
  let T : LiftedChain g ξ a b h₀ h₁ → LiftedChain g ξ a b h₀ h₁ := fun c ↦
    twoSegment H (i c) (j c) (c.snd_mem _).1 (c.snd.monotone (Fin.castSucc_le_succ _))
      (c.snd_mem _).2 (hi c) (hj c)
  -- monotonicity of the cuts
  have mono : ∀ {c c' : LiftedChain g ξ a b h₀ h₁} (f : c ⟶ c'), i c ≤ i c' ∧ j c' ≤ j c := by
    intro c c' f
    constructor
    · refine (f.snd_comp _).symm.trans_le (c'.snd.monotone (Fin.le_def.2 ?_))
      exact (hs c' _).1 (by rw [f.fst_comp, hs₀])
    · refine (c'.snd.monotone (Fin.le_def.2 ?_)).trans_eq (f.snd_comp _)
      have : ¬ (f.toOrderHom (s c).succ : ℕ) ≤ s c' := fun h ↦ by
        have := (hs c' _).2 h
        rw [f.fst_comp, hs₁] at this
        omega
      show (s c' : ℕ) + 1 ≤ _
      omega
  -- maps of two-segment chains
  have seg : ∀ (i i' j j' : Fin (p + 1)) hi₀ hij hj₁ hi hj hi₀' hij' hj₁' hi' hj',
      i ≤ i' → j' ≤ j →
      ∃ f : twoSegment H i j hi₀ hij hj₁ hi hj ⟶ twoSegment H i' j' hi₀' hij' hj₁' hi' hj',
        ∀ r, (f.toOrderHom r : ℕ) =
          if (r : ℕ) ≤ i - h₀ then (r : ℕ) else r + (i' - i : ℕ) + (j - j' : ℕ) := by
    intro i i' j j' hi₀ hij hj₁ hi hj hi₀' hij' hj₁' hi' hj' hii hjj
    have a₁ := Fin.le_def.1 hi₀
    have a₂ := Fin.le_def.1 hij
    have a₃ := Fin.le_def.1 hj₁
    have a₄ := Fin.le_def.1 hij'
    have a₅ := Fin.le_def.1 hii
    have a₆ := Fin.le_def.1 hjj
    let c := twoSegment H i j hi₀ hij hj₁ hi hj
    let c' := twoSegment H i' j' hi₀' hij' hj₁' hi' hj'
    have hc : c.len = (i - h₀ : ℕ) + 1 + (h₁ - j : ℕ) := rfl
    have hc' : c'.len = (i' - h₀ : ℕ) + 1 + (h₁ - j' : ℕ) := rfl
    have hl : (twoSegment H i j hi₀ hij hj₁ hi hj).len = (i - h₀ : ℕ) + 1 + (h₁ - j : ℕ) := rfl
    have hl' : (twoSegment H i' j' hi₀' hij' hj₁' hi' hj').len =
        (i' - h₀ : ℕ) + 1 + (h₁ - j' : ℕ) := rfl
    let f : Fin (c.len + 1) →o Fin (c'.len + 1) :=
      { toFun := fun r ↦ ⟨if (r : ℕ) ≤ i - h₀ then (r : ℕ) else r + (i' - i : ℕ) + (j - j' : ℕ),
          by have := r.isLt; split_ifs <;> omega⟩
        monotone' := fun r r' h ↦ by
          rw [Fin.le_def] at h
          simp only [Fin.mk_le_mk]
          split_ifs <;> omega }
    have hf : ∀ r, (f r : ℕ) =
        if (r : ℕ) ≤ i - h₀ then (r : ℕ) else r + (i' - i : ℕ) + (j - j' : ℕ) := fun r ↦ rfl
    have hsnd : ∀ r, c'.snd (f r) = c.snd r := fun r ↦ by
      refine Fin.ext ((twoSegment_snd H i' j' _ _ _ _ _ _).trans
        (Eq.trans ?_ (twoSegment_snd H i j _ _ _ _ _ _).symm))
      have := r.isLt
      rw [hf]
      split_ifs <;> omega
    refine ⟨⟨f, Fin.ext ?_, Fin.ext ?_, fun r ↦ fst_eq_of_snd H (hsnd r) ?_, hsnd⟩, hf⟩
    · rw [hf, if_pos (by simp)]
      rfl
    · rw [hf, if_neg (by simp only [Fin.val_last]; omega), Fin.val_last, Fin.val_last]
      omega
    · rw [twoSegment_fst_le_iff, twoSegment_fst_le_iff, hf]
      split_ifs <;> omega
  choose sm hsm using fun {c c' : LiftedChain g ξ a b h₀ h₁} (f : c ⟶ c') ↦
    seg (i c) (i c') (j c) (j c') (c.snd_mem _).1 (c.snd.monotone (Fin.castSucc_le_succ _))
      (c.snd_mem _).2 (hi c) (hj c) (c'.snd_mem _).1 (c'.snd.monotone (Fin.castSucc_le_succ _))
      (c'.snd_mem _).2 (hi c') (hj c') (mono f).1 (mono f).2
  let G : LiftedChain g ξ a b h₀ h₁ ⥤ LiftedChain g ξ a b h₀ h₁ :=
    { obj := T
      map := fun f ↦ sm f
      map_id := fun c ↦ Hom.ext (OrderHom.ext _ _ (funext fun r ↦ Fin.ext (by
        rw [hsm]
        show _ = (r : ℕ)
        simp)))
      map_comp := fun {c c' c''} f f' ↦ Hom.ext (OrderHom.ext _ _ (funext fun r ↦ Fin.ext (by
        show _ = ((sm f').toOrderHom ((sm f).toOrderHom r) : ℕ)
        rw [hsm, hsm, hsm]
        have := Fin.le_def.1 (mono f).1
        have := Fin.le_def.1 (mono f).2
        have := Fin.le_def.1 (mono f').1
        have := Fin.le_def.1 (mono f').2
        have := Fin.le_def.1 (c.snd_mem (s c).castSucc).1
        split_ifs <;> omega))) }
  -- from a chain to its two-segment chain
  have unit : ∀ c : LiftedChain g ξ a b h₀ h₁, ∃ f : c ⟶ T c, ∀ r, (f.toOrderHom r : ℕ) =
      if (r : ℕ) ≤ s c then (c.snd r - h₀ : ℕ)
      else (i c - h₀ : ℕ) + 1 + (c.snd r - j c : ℕ) := by
    intro c
    have b₁ : ∀ r : Fin (c.len + 1), (r : ℕ) ≤ s c → (c.snd r : ℕ) ≤ i c := fun r h ↦
      Fin.le_def.1 (c.snd.monotone (Fin.le_def.2 h))
    have b₂ : ∀ r : Fin (c.len + 1), ¬ (r : ℕ) ≤ s c → (j c : ℕ) ≤ c.snd r := fun r h ↦
      Fin.le_def.1 (c.snd.monotone (Fin.le_def.2 (show (s c : ℕ) + 1 ≤ r by omega)))
    have hT : (T c).len = (i c - h₀ : ℕ) + 1 + (h₁ - j c : ℕ) := rfl
    let f : Fin (c.len + 1) →o Fin ((T c).len + 1) :=
      { toFun := fun r ↦ ⟨if (r : ℕ) ≤ s c then (c.snd r - h₀ : ℕ)
          else (i c - h₀ : ℕ) + 1 + (c.snd r - j c : ℕ), by
          have := Fin.le_def.1 (c.snd_mem r).2
          split_ifs with h
          · have := b₁ r h; omega
          · omega⟩
        monotone' := fun r r' h ↦ by
          have := Fin.le_def.1 (c.snd.monotone h)
          rw [Fin.le_def] at h
          simp only [Fin.mk_le_mk]
          split_ifs with h' h'' h'' <;> try omega
          have := b₁ r h'; omega }
    have hf : ∀ r, (f r : ℕ) = if (r : ℕ) ≤ s c then (c.snd r - h₀ : ℕ)
        else (i c - h₀ : ℕ) + 1 + (c.snd r - j c : ℕ) := fun r ↦ rfl
    have hsnd : ∀ r, (T c).snd (f r) = c.snd r := fun r ↦ by
      refine Fin.ext ((twoSegment_snd H (i c) (j c) _ _ _ _ _ _).trans ?_)
      have := Fin.le_def.1 (c.snd_mem r).1
      rw [hf]
      by_cases h : (r : ℕ) ≤ s c
      · have := b₁ r h
        rw [if_pos h, if_pos (by omega)]; omega
      · have := b₂ r h
        rw [if_neg h, if_neg (by omega)]; omega
    refine ⟨⟨f, Fin.ext ?_, Fin.ext ?_, fun r ↦ fst_eq_of_snd H (hsnd r) ?_, hsnd⟩, hf⟩
    · rw [hf, if_pos (by simp), c.snd_zero, Nat.sub_self]
      rfl
    · rw [hf, if_neg (by simp only [Fin.val_last]; have := (s c).isLt; omega), c.snd_last,
        Fin.val_last, hT]
    · rw [twoSegment_fst_le_iff, hs c r, hf]
      by_cases h : (r : ℕ) ≤ s c
      · have := b₁ r h
        rw [if_pos h]; omega
      · rw [if_neg h]; omega
  choose η hη using unit
  -- the smallest two-segment chain
  let M : Finset (Fin (p + 1)) := (Finset.Icc h₀ h₁).filter fun y ↦ (ξ y : ℕ) = m
  obtain ⟨y, hy₀, hy₁, hy⟩ := exists_eq_of_forall_not_skip ξ ⟨m, hk⟩
    (fun t ⟨h, h'⟩ ↦ by
      have := H.cellular t
      rw [Fin.lt_def] at h h'
      simp only at h h'
      omega)
    hh
    (by have := congrArg Fin.val H.zero_eq; rw [H.map_eq, if_pos H.le_mid] at this
        exact Fin.le_def.2 (this.symm.trans_le H.le_mid))
    (by have := congrArg Fin.val H.last_eq; rw [H.map_eq, if_neg H.mid_lt.not_ge] at this
        exact Fin.le_def.2 (show m ≤ (ξ h₁ : ℕ) by have := H.mid_lt; omega))
  have hM : M.Nonempty :=
    ⟨y, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hy₀, hy₁⟩, congrArg Fin.val hy⟩⟩
  obtain ⟨hmin, hminξ⟩ := Finset.mem_filter.1 (M.min'_mem hM)
  obtain ⟨hmax, hmaxξ⟩ := Finset.mem_filter.1 (M.max'_mem hM)
  have hmem : ∀ c, i c ∈ M ∧ j c ∈ M := fun c ↦
    ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (c.snd_mem _), hi c⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (c.snd_mem _), hj c⟩⟩
  choose base hbase using fun c ↦ seg (M.min' hM) (i c) (M.max' hM) (j c)
    (Finset.mem_Icc.1 hmin).1 (M.min'_le_max' hM) (Finset.mem_Icc.1 hmax).2 hminξ hmaxξ
    (c.snd_mem _).1 (c.snd.monotone (Fin.castSucc_le_succ _)) (c.snd_mem _).2 (hi c) (hj c)
    (M.min'_le _ (hmem c).1) (M.le_max' _ (hmem c).2)
  refine ⟨G, twoSegment H (M.min' hM) (M.max' hM) (Finset.mem_Icc.1 hmin).1 (M.min'_le_max' hM)
      (Finset.mem_Icc.1 hmax).2 hminξ hmaxξ,
    ⟨{ app := η, naturality := fun c c' f ↦
        Hom.ext (OrderHom.ext _ _ (funext fun r ↦ Fin.ext ?_)) }⟩,
    ⟨{ app := base, naturality := fun c c' f ↦
        Hom.ext (OrderHom.ext _ _ (funext fun r ↦ Fin.ext ?_)) }⟩⟩
  · show ((η c').toOrderHom (f.toOrderHom r) : ℕ) = ((sm f).toOrderHom ((η c).toOrderHom r) : ℕ)
    rw [hη, hsm, hη, f.snd_comp]
    have h₁' : (f.toOrderHom r : ℕ) ≤ s c' ↔ (r : ℕ) ≤ s c := by
      rw [← hs c', f.fst_comp, hs c]
    have := Fin.le_def.1 (mono f).1
    have := Fin.le_def.1 (mono f).2
    have := Fin.le_def.1 (c.snd_mem r).1
    have : (h₀ : ℕ) ≤ i c := Fin.le_def.1 (c.snd_mem (s c).castSucc).1
    by_cases h : (r : ℕ) ≤ s c
    · have : (c.snd r : ℕ) ≤ i c := Fin.le_def.1 (c.snd.monotone (Fin.le_def.2 h))
      rw [if_pos h, if_pos (h₁'.2 h), if_pos (by omega)]
    · have : (j c : ℕ) ≤ c.snd r :=
        Fin.le_def.1 (c.snd.monotone (Fin.le_def.2 (show (s c : ℕ) + 1 ≤ r by omega)))
      rw [if_neg h, if_neg (mt h₁'.1 h), if_neg (by omega)]
      omega
  · show ((base c').toOrderHom r : ℕ) = ((sm f).toOrderHom ((base c).toOrderHom r) : ℕ)
    rw [hbase, hsm, hbase]
    have := Fin.le_def.1 (mono f).1
    have := Fin.le_def.1 (mono f).2
    have := Fin.le_def.1 (Finset.mem_Icc.1 hmin).1
    have := Fin.le_def.1 (M.min'_le _ (hmem c).1)
    have := Fin.le_def.1 (M.le_max' _ (hmem c).2)
    split_ifs <;> omega

end Degeneracy

end LiftedChain

end Canon
