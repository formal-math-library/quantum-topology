/-
States with prescribed arcs.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# States with prescribed arcs

A pairing of the crossings of a state inside the faces, respecting the gluing, whose arcs do not
cross is the pairing of the arcs of a state with the same coloured points.  The regions of the new
state are what no arc separates.  The two colours are on matching sides at the two ends of an arc,
because the crossings under the arc are paired among themselves.

## Main results

* `NormalSurfaces.Haken.exists_pairingState`.
-/

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {R : State g N}

open State

/-- The far point of a crossing is on every face that the crossing is said to be on. -/
private theorem onFace_far_of_eq {φ : R.Crossing} {f : τ × Fin 4}
    (h : (φ.tetrahedron, φ.face) = f) : φ.far.OnFace f.2 ∧ φ.far ∉ R.pts f.1 :=
  h ▸ ⟨φ.onFace_far, φ.far_notMem⟩

/-- The near point of a crossing is on every face that the crossing is said to be on. -/
private theorem onFace_near_of_eq {φ : R.Crossing} {f : τ × Fin 4}
    (h : (φ.tetrahedron, φ.face) = f) : φ.near.OnFace f.2 ∧ φ.near ∈ R.pts f.1 :=
  h ▸ ⟨φ.onFace_near, φ.near_mem⟩

/-- A near point and a far point of one face have different numbers. -/
private theorem key_near_ne_far {φ ψ : R.Crossing} {f : τ × Fin 4}
    (hφ : (φ.tetrahedron, φ.face) = f) (hψ : (ψ.tetrahedron, ψ.face) = f) :
    φ.near.key f.2 ≠ ψ.far.key f.2 :=
  R.key_ne (onFace_near_of_eq hφ).1 (onFace_far_of_eq hψ).1 (onFace_near_of_eq hφ).2
    (onFace_far_of_eq hψ).2

/-- Two chords between different places are on one side of one another together. -/
private theorem sameSide_comm {a b p q : ℕ} (h1 : p ≠ a) (h2 : p ≠ b) (h3 : q ≠ a) (h4 : q ≠ b)
    (h : SameSide a b p q) : SameSide p q a b := by
  unfold SameSide at h ⊢
  omega

open scoped Classical in
/-- **An even number of crossings lies between two uncoloured places of a face.** -/
private theorem sum_crossings_between {t : τ} {a : Fin 4}
    [Fintype {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)}] {φ φ' : R.Crossing}
    (hf : (φ.tetrahedron, φ.face) = (t, a)) (hf' : (φ'.tetrahedron, φ'.face) = (t, a))
    (hlt : φ.far.key a < φ'.far.key a) :
    ∑ _ψ ∈ Finset.univ.filter (fun ψ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} =>
      φ.far.key a < ψ.1.near.key a ∧ ψ.1.near.key a < φ'.far.key a), (1 : ZMod 2) = 0 := by
  set l := φ.far.key a
  set l' := φ'.far.key a
  have hK : l' < 3 * (N + 1) := Point.key_lt (onFace_far_of_eq hf').1
  let S := Finset.univ.filter fun ψ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} =>
    l < ψ.1.near.key a ∧ ψ.1.near.key a < l'
  have hS : ∀ ψ, ψ ∈ S ↔ l < ψ.1.near.key a ∧ ψ.1.near.key a < l' := fun ψ => by simp [S]
  show ∑ _ψ ∈ S, (1 : ZMod 2) = 0
  have honn : ∀ ψ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)}, ψ.1.near.OnFace a :=
    fun ψ => (onFace_near_of_eq ψ.2).1
  have honf : ∀ ψ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)}, ψ.1.far.OnFace a :=
    fun ψ => (onFace_far_of_eq ψ.2).1
  -- a crossing under the arc changes the colour between two successive places under it
  have hnb : ∀ ψ ∈ S, (ψ.1.far.key a = ψ.1.near.key a + 1 ∨ ψ.1.near.key a = ψ.1.far.key a + 1) ∧
      l ≤ ψ.1.far.key a ∧ ψ.1.far.key a ≤ l' := fun ψ hψ => by
    obtain ⟨h1, h2⟩ := (hS ψ).1 hψ
    rcases Point.key_of_adj (honn ψ) (honf ψ) ψ.1.adj with
      h | h | h | h <;> omega
  let y : ℕ → ZMod 2 := fun x =>
    if ∃ p : Point N, p.OnFace a ∧ p.key a = x ∧ p ∈ R.pts t then 1 else 0
  have hy0 : ∀ (ψ : R.Crossing), (ψ.tetrahedron, ψ.face) = (t, a) →
      y (ψ.far.key a) = 0 ∧ y (ψ.near.key a) = 1 := fun ψ hψ => by
    refine ⟨if_neg fun ⟨p, hp, hk, hY⟩ => ?_, if_pos ⟨ψ.near, (onFace_near_of_eq hψ).1, rfl,
      (onFace_near_of_eq hψ).2⟩⟩
    exact (onFace_far_of_eq hψ).2 (Point.key_injective hp (onFace_far_of_eq hψ).1 hk ▸ hY)
  have htel : ∑ j ∈ Finset.Ico l l', (y (j + 1) + y j) = 0 := by
    simp only [← CharTwo.sub_eq_add]
    rw [Finset.sum_Ico_sub y hlt.le, (hy0 φ hf).1, (hy0 φ' hf').1, sub_zero]
  rw [← htel]
  refine Finset.sum_bij_ne_zero (fun ψ _ _ => min (ψ.1.near.key a) (ψ.1.far.key a)) ?_ ?_ ?_ ?_
  · intro ψ hψ _
    obtain ⟨h, h1, h2⟩ := hnb ψ hψ
    obtain ⟨h3, h4⟩ := (hS ψ).1 hψ
    simp only [Finset.mem_Ico]
    omega
  · intro ψ hψ _ χ hχ _ heq
    obtain ⟨h, -, -⟩ := hnb ψ hψ
    obtain ⟨h', -, -⟩ := hnb χ hχ
    have h5 := key_near_ne_far ψ.2 χ.2
    have h6 := key_near_ne_far χ.2 ψ.2
    change ψ.1.near.key a ≠ χ.1.far.key a at h5
    change χ.1.near.key a ≠ ψ.1.far.key a at h6
    refine Subtype.ext (Crossing.ext ?_ ?_ ?_ ?_)
    · exact congrArg Prod.fst (ψ.2.trans χ.2.symm)
    · exact congrArg Prod.snd (ψ.2.trans χ.2.symm)
    · exact Point.key_injective (honn ψ) (honn χ) (by omega)
    · exact Point.key_injective (honf ψ) (honf χ) (by omega)
  · intro j hj hne0
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    obtain ⟨p, hp, hpk⟩ := Point.exists_key_eq (N := N) a (k := j) (by omega)
    obtain ⟨q, hq, hqk⟩ := Point.exists_key_eq (N := N) a (k := j + 1) (by omega)
    have hp' : y j = if p ∈ R.pts t then 1 else 0 := if_congr
      ⟨fun ⟨p', hp', hk, hY⟩ => Point.key_injective hp' hp (hk.trans hpk.symm) ▸ hY,
        fun hY => ⟨p, hp, hpk, hY⟩⟩ rfl rfl
    have hq' : y (j + 1) = if q ∈ R.pts t then 1 else 0 := if_congr
      ⟨fun ⟨p', hp', hk, hY⟩ => Point.key_injective hp' hq (hk.trans hqk.symm) ▸ hY,
        fun hY => ⟨q, hq, hqk, hY⟩⟩ rfl rfl
    have hadj : p.Adj q := Point.adj_of_key hp hq (Or.inl (by omega))
    rw [hp', hq'] at hne0
    by_cases hpY : p ∈ R.pts t <;> by_cases hqY : q ∈ R.pts t
    · simp [hpY, hqY, CharTwo.add_self_eq_zero] at hne0
    · have hψ : ∀ hh, (⟨⟨t, a, p, q, hp, hq, hadj, hpY, hqY⟩, hh⟩ :
          {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)}) ∈ S := fun hh => by
        refine (hS _).2 ⟨?_, ?_⟩ <;> simp only [hpk]
        · exact hj1.lt_of_ne fun e' => by
            have := (hy0 φ hf).1
            rw [show φ.far.key a = j from e', hp', if_pos hpY] at this
            exact one_ne_zero this
        · exact hj2
      exact ⟨_, hψ rfl, one_ne_zero, by simp [hpk, hqk]⟩
    · have hψ : ∀ hh, (⟨⟨t, a, q, p, hq, hp, hadj.symm, hqY, hpY⟩, hh⟩ :
          {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)}) ∈ S := fun hh => by
        refine (hS _).2 ⟨?_, ?_⟩ <;> simp only [hqk]
        · omega
        · exact (Nat.succ_le_of_lt hj2).lt_of_ne fun e' => by
            have := (hy0 φ' hf').1
            rw [show φ'.far.key a = j + 1 from e'.symm, hq', if_pos hqY] at this
            exact one_ne_zero this
      exact ⟨_, hψ rfl, one_ne_zero, by simp [hpk, hqk]⟩
    · simp [hpY, hqY] at hne0
  · intro ψ hψ _
    obtain ⟨h, -, -⟩ := hnb ψ hψ
    obtain ⟨h0, h1⟩ := hy0 ψ.1 ψ.2
    rcases h with h | h
    · rw [show min (ψ.1.near.key a) (ψ.1.far.key a) = ψ.1.near.key a by omega, ← h, h0, h1,
        zero_add]
    · rw [show min (ψ.1.near.key a) (ψ.1.far.key a) = ψ.1.far.key a by omega, ← h, h0, h1,
        add_zero]

variable {e : R.Crossing → R.Crossing} (hinv : ∀ φ, e (e φ) = φ) (hne : ∀ φ, e φ ≠ φ)
  (hface : ∀ φ, (e φ).tetrahedron = φ.tetrahedron ∧ (e φ).face = φ.face)
  (hsep : ∀ φ ψ : R.Crossing, ψ.tetrahedron = φ.tetrahedron → ψ.face = φ.face → ψ ≠ φ → ψ ≠ e φ →
    SameSide (φ.far.key φ.face) ((e φ).far.key φ.face) (ψ.near.key φ.face) ((e ψ).near.key φ.face))
include hinv hne hface hsep

/-- **At the two ends of an arc the colours are on the same sides**: an even number of colour
changes lies under it. -/
private theorem sameSide_self_ends (φ : R.Crossing) :
    SameSide (φ.far.key φ.face) ((e φ).far.key φ.face) (φ.near.key φ.face)
      ((e φ).near.key φ.face) := by
  classical
  wlog hle : φ.far.key φ.face ≤ (e φ).far.key φ.face generalizing φ
  · have := this (e φ) (by rw [hinv, (hface φ).2]; omega)
    rw [hinv, (hface φ).2] at this
    exact this.swap.symm
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq]
    exact sameSide_self _ _ _
  set a := φ.face
  set t := φ.tetrahedron
  set l := φ.far.key a
  set l' := (e φ).far.key a
  have hf : ((φ.tetrahedron, φ.face) : τ × Fin 4) = (t, a) := rfl
  have hf' : (((e φ).tetrahedron, (e φ).face) : τ × Fin 4) = (t, a) :=
    Prod.ext (hface φ).1 (hface φ).2
  -- the crossings under the arc
  have : Finite {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} :=
    Finite.of_injective (fun ψ => (ψ.1.near, ψ.1.far)) fun x y hxy => by
      simp only [Prod.mk.injEq] at hxy
      have hx := x.2
      have hy := y.2
      simp only [Prod.mk.injEq] at hx hy
      exact Subtype.ext (Crossing.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm) hxy.1 hxy.2)
  let : Fintype {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} := Fintype.ofFinite _
  let S := Finset.univ.filter fun ψ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} =>
    l < ψ.1.near.key a ∧ ψ.1.near.key a < l'
  have hS : ∀ ψ, ψ ∈ S ↔ l < ψ.1.near.key a ∧ ψ.1.near.key a < l' := fun ψ => by simp [S]
  let ε : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} →
      {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} := fun ψ =>
    ⟨e ψ.1, (Prod.ext (hface ψ.1).1 (hface ψ.1).2).trans ψ.2⟩
  have hcount : ∑ _ψ ∈ S, (1 : ZMod 2) = 0 := sum_crossings_between hf hf' hlt
  -- the other crossings under the arc are paired among themselves
  let ψ₀ : {ψ : R.Crossing // (ψ.tetrahedron, ψ.face) = (t, a)} := ⟨φ, hf⟩
  have hT : ∑ _ψ ∈ S \ {ψ₀, ε ψ₀}, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun ψ _ => ε ψ) (fun ψ _ => CharTwo.add_self_eq_zero _)
      (fun ψ _ _ e' => hne ψ.1 (congrArg Subtype.val e')) (fun ψ hψ => ?_)
      (fun ψ _ => Subtype.ext (hinv ψ.1))
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, hS] at hψ ⊢
    obtain ⟨⟨h1, h2⟩, hψ0, hψ1⟩ := hψ
    have hn0 : ψ.1 ≠ φ := fun e' => hψ0 (Subtype.ext e')
    have hn1 : ψ.1 ≠ e φ := fun e' => hψ1 (Subtype.ext e')
    have hs := hsep φ ψ.1 (congrArg Prod.fst ψ.2) (congrArg Prod.snd ψ.2) hn0 hn1
    refine ⟨?_, fun e' => hψ1 ?_, fun e' => hψ0 ?_⟩
    · have h5 := key_near_ne_far (ε ψ).2 hf
      have h6 := key_near_ne_far (ε ψ).2 hf'
      simp only [ε] at h5 h6
      show l < (e ψ.1).near.key a ∧ (e ψ.1).near.key a < l'
      change SameSide l l' (ψ.1.near.key a) ((e ψ.1).near.key a) at hs
      change (e ψ.1).near.key a ≠ l at h5
      change (e ψ.1).near.key a ≠ l' at h6
      unfold SameSide at hs
      omega
    · exact Subtype.ext ((hinv ψ.1).symm.trans (congrArg (fun χ => e χ.1) e'))
    · exact Subtype.ext ((hinv ψ.1).symm.trans ((congrArg (fun χ => e χ.1) e').trans (hinv φ)))
  have hiff : ψ₀ ∈ S ↔ ε ψ₀ ∈ S := by
    rw [← Finset.sum_inter_add_sum_sdiff S {ψ₀, ε ψ₀}, hT, add_zero] at hcount
    have hd : ψ₀ ≠ ε ψ₀ := fun e' => hne φ (congrArg Subtype.val e').symm
    by_cases h1 : ψ₀ ∈ S <;> by_cases h2 : ε ψ₀ ∈ S
    · exact iff_of_true h1 h2
    · rw [Finset.inter_insert_of_mem h1, Finset.inter_singleton_of_notMem h2] at hcount
      simp at hcount
    · rw [Finset.inter_insert_of_notMem h1, Finset.inter_singleton_of_mem h2] at hcount
      simp at hcount
    · exact iff_of_false h1 h2
  rw [hS, hS] at hiff
  have h3 := key_near_ne_far hf hf
  have h4 := key_near_ne_far hf hf'
  have h5 := key_near_ne_far hf' hf
  have h6 := key_near_ne_far hf' hf'
  change (φ.near.key a ≠ l) at h3
  change (φ.near.key a ≠ l') at h4
  change ((e φ).near.key a ≠ l) at h5
  change ((e φ).near.key a ≠ l') at h6
  change (l < φ.near.key a ∧ φ.near.key a < l' ↔ l < (e φ).near.key a ∧ (e φ).near.key a < l')
    at hiff
  unfold SameSide
  omega

/-- **A pairing without crossings is the pairing of the arcs of a state** with the same coloured
points: no arc separates two points of one region. -/
theorem exists_pairingState (hsheet : ∀ φ, e φ.sheetFlip = (e φ).sheetFlip) :
    ∃ (Q : State g N) (E : R.Crossing ≃ Q.Crossing), Q.pts = R.pts ∧
      (∀ φ, (E φ).tetrahedron = φ.tetrahedron ∧ (E φ).face = φ.face ∧ (E φ).near = φ.near ∧
        (E φ).far = φ.far) ∧
      (∀ φ, (E φ).sheetFlip = E φ.sheetFlip) ∧ ∀ φ, (E φ).endFlip = E (e φ) := by
  let rel : τ × Fin 4 → Point N → Point N → Prop := fun f p q =>
    p.OnFace f.2 ∧ q.OnFace f.2 ∧ p ∈ R.pts f.1 ∧ q ∈ R.pts f.1 ∧
      ∀ φ : R.Crossing, (φ.tetrahedron, φ.face) = f →
        SameSide (φ.far.key f.2) ((e φ).far.key f.2) (p.key f.2) (q.key f.2)
  have hef : ∀ {φ : R.Crossing} {f}, (φ.tetrahedron, φ.face) = f →
      ((e φ).tetrahedron, (e φ).face) = f := fun {φ f} hφ =>
    (Prod.ext (hface φ).1 (hface φ).2).trans hφ
  let Q : State g N :=
    { pts := R.pts
      rel := rel
      mem_map := R.mem_map
      rel_map := by
        rintro f p q ⟨hp, hq, hpY, hqY, h⟩
        refine ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp,
          g.vertexMap_self f ▸ Point.onFace_map_iff.2 hq, (R.mem_map f p hp).1 hpY,
          (R.mem_map f q hq).1 hqY, fun ψ hψ => ?_⟩
        have hφ : ((ψ.sheetFlip).tetrahedron, (ψ.sheetFlip).face) = f := by
          show g.partner (ψ.tetrahedron, ψ.face) = f
          rw [hψ, g.partner_partner]
        have hback : ∀ χ : R.Crossing, (χ.tetrahedron, χ.face) = f →
            χ.sheetFlip.far = χ.far.map (g.vertexMap f) := fun χ hχ => by
          subst hχ
          rfl
        have h1 : ψ.far = ψ.sheetFlip.far.map (g.vertexMap f) := by
          rw [← hback _ hφ, Crossing.sheetFlip_sheetFlip]
        have h2 : (e ψ).far = (e ψ.sheetFlip).far.map (g.vertexMap f) := by
          rw [← hback _ (hef hφ), hsheet, Crossing.sheetFlip_sheetFlip]
        rw [h1, h2, ← g.vertexMap_self f]
        exact (Point.sameSide_map_iff (onFace_far_of_eq hφ).1 (onFace_far_of_eq (hef hφ)).1 hp hq
          (fun x => (onFace_far_of_eq hφ).2 (x ▸ hpY)) (fun x => (onFace_far_of_eq hφ).2 (x ▸ hqY))
          (fun x => (onFace_far_of_eq (hef hφ)).2 (x ▸ hpY))
          (fun x => (onFace_far_of_eq (hef hφ)).2 (x ▸ hqY))).2 (h _ hφ)
      rel_mem := fun f p q h => ⟨h.1, h.2.2.1⟩
      rel_refl := fun f p hp hY => ⟨hp, hp, hY, hY, fun φ _ => SameSide.refl _ _ _⟩
      rel_symm := fun f p q h =>
        ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun φ hφ => (h.2.2.2.2 φ hφ).symm⟩
      rel_trans := fun f p q r h h' => ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2.1, fun φ hφ =>
        (h.2.2.2.2 φ hφ).trans (h'.2.2.2.2 φ hφ)⟩
      rel_adj := fun f p q hp hq hadj hpY hqY => by
        refine ⟨hp, hq, hpY, hqY, fun φ hφ => ?_⟩
        have h1 := R.key_ne hp (onFace_far_of_eq hφ).1 hpY (onFace_far_of_eq hφ).2
        have h2 := R.key_ne hq (onFace_far_of_eq hφ).1 hqY (onFace_far_of_eq hφ).2
        have h3 := R.key_ne hp (onFace_far_of_eq (hef hφ)).1 hpY (onFace_far_of_eq (hef hφ)).2
        have h4 := R.key_ne hq (onFace_far_of_eq (hef hφ)).1 hqY (onFace_far_of_eq (hef hφ)).2
        have h5 := Point.key_lt (N := N) (onFace_far_of_eq hφ).1
        have h6 := Point.key_lt (N := N) (onFace_far_of_eq (hef hφ)).1
        rcases Point.key_of_adj hp hq hadj with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          (unfold SameSide; omega)
      noncrossing := fun f p q r s h h' hc => ⟨h.1, h'.1, h.2.2.1, h'.2.2.1, fun φ hφ =>
        sameSide_of_crossing hc (h.2.2.2.2 φ hφ) (h'.2.2.2.2 φ hφ)⟩ }
  let E : R.Crossing ≃ Q.Crossing :=
    { toFun := fun φ => ⟨φ.tetrahedron, φ.face, φ.near, φ.far, φ.onFace_near, φ.onFace_far, φ.adj,
        φ.near_mem, φ.far_notMem⟩
      invFun := fun φ => ⟨φ.tetrahedron, φ.face, φ.near, φ.far, φ.onFace_near, φ.onFace_far,
        φ.adj, φ.near_mem, φ.far_notMem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Q, E, rfl, fun φ => ⟨rfl, rfl, rfl, rfl⟩, fun φ => rfl, fun φ => ?_⟩
  -- the partner of a crossing is the other end of its arc
  have hf' := hef (φ := φ) rfl
  have hrel : rel (φ.tetrahedron, φ.face) φ.near (e φ).near := by
    refine ⟨φ.onFace_near, (onFace_near_of_eq hf').1, φ.near_mem, (onFace_near_of_eq hf').2,
      fun ψ hψ => ?_⟩
    obtain ⟨ht, ha⟩ := Prod.ext_iff.1 hψ
    have ha : ψ.face = φ.face := ha
    rw [← ha]
    by_cases h1 : φ = ψ
    · subst h1
      exact sameSide_self_ends hinv hne hface hsep φ
    by_cases h2 : φ = e ψ
    · subst h2
      rw [hinv]
      exact (sameSide_self_ends hinv hne hface hsep ψ).symm
    · exact hsep ψ φ ht.symm ha.symm h1 h2
  refine Crossing.IsOtherEnd.endFlip_eq ⟨fun x => hne φ (E.injective x), (hface φ).1, (hface φ).2,
    hrel, φ.onFace_far, (onFace_far_of_eq hf').1, φ.far_notMem, (onFace_far_of_eq hf').2,
    fun p q hpq => ?_⟩
  obtain ⟨hp, hq, hpY, hqY, h⟩ := hpq
  exact sameSide_comm (R.key_ne hp φ.onFace_far hpY φ.far_notMem)
    (R.key_ne hp (onFace_far_of_eq hf').1 hpY (onFace_far_of_eq hf').2)
    (R.key_ne hq φ.onFace_far hqY φ.far_notMem)
    (R.key_ne hq (onFace_far_of_eq hf').1 hqY (onFace_far_of_eq hf').2) (h φ rfl)

end NormalSurfaces.Haken
