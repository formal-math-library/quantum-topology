/-
Null walks in a product part that cross the marks at most three times are trivial.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.SideWalks

/-!
# Trivial walks in product parts

A walk in a product part that is null in the complex and crosses the marks at most three times is
trivial, provided that every circle of its boundary is long: it has four marks, or it is no
torsion in the complex. Such a walk stays in the ends, or in the sides, or crosses between them
twice at one end, with at most one vertical mark between.

## Main results

* `IsProductPart.isTrivialWalk`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

namespace IsProductPart

variable {C : PatternedComplex} {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v w : Fin C.size}

include h

/-- A walk that leaves a side at one rim and comes back at another is trivial when it crosses one
vertical mark forwards. -/
private theorem isTrivialWalk_rims_on
    (hw : w ∈ vert) (hk : C.kind w = .lake) {r o : ℤ} {s t₁ t₂ : List (Fin C.size)}
    (hsm : ∀ d ∈ s, C.mark d = false)
    (hval' : C.faceValue s * C.stripEnd C.endCorner w r = 1)
    (h₁ : C.StripPath w 0 t₁ o) (ht₁' : ∀ d ∈ t₁, C.mark d = false)
    (ht₂' : ∀ d ∈ t₂, C.mark d = false)
    (h₃ : C.StripPath w (o + 1) t₂ r) (hm : C.mark ((C.boundaryNext ^ o) w) = true) :
    C.IsTrivialWalk (C.next ((C.boundaryNext ^ r) w) :: s ++
      C.endRim w :: (t₁ ++ (C.boundaryNext ^ o) w :: t₂)) := by
  set F := C.stripFace w
  set G := C.stripEnd C.endCorner w
  have hG0 : G 0 = 1 := linePotential_zero _
  have hGs : ∀ j, G (j + 1) = G j * C.fanStep C.endCorner ((C.boundaryNext ^ j) w) := fun j =>
    linePotential_succ _ j
  obtain ⟨hr, hrk⟩ := h.zpow_lake hw hk r
  have hmnext : C.mark (C.next ((C.boundaryNext ^ r) w)) = true := by
    rw [h.mark_next _ hr, hrk]; rfl
  have hmrim : C.mark (C.endRim w) = true := by rw [h.mark_endRim hw, hk]; rfl
  have hv₁ := fun {j : ℤ} (hj : 0 ≤ j ∧ j < o ∨ o ≤ j ∧ j < 0) =>
    h₁.mark_eq_false_of_between ht₁' hj
  obtain ⟨hj, hjk⟩ := h.zpow_lake hw hk o
  set u := (C.boundaryNext ^ o) w with hu
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hj hjk
  have hnu : C.boundaryNext u = (C.boundaryNext ^ (o + 1)) w :=
    (boundaryNext_zpow_succ w o).symm
  have hs₀ := h.slide hw hk (p := r) (q := o + 1)
    (fun j hj => h₃.mark_eq_false_of_between ht₂' (by omega))
  have hs₁ := (h.slide hw hk (p := 0) (q := o) (fun j hj => hv₁ hj)).reverse
  rw [zpow_zero, Perm.one_apply, h.boundaryMate_next hw (by simp [hk])] at hs₁
  rw [← hnu] at hs₀
  simp only [← hu] at hs₁
  have hb₀ : C.boundaryMate (C.endRim (C.boundaryNext u)) = C.next (C.boundaryNext u) :=
    h.boundaryMate_endRim_of_lake hn (by simp [hnk])
  refine .tripod 0 ![C.next ((C.boundaryNext ^ r) w), C.endRim w, u]
    ![C.endRim (C.boundaryNext u), C.next u, C.boundaryMate u] ![s, t₁, t₂]
    ![(F r)⁻¹ * F (o + 1), ((G o)⁻¹ * G 0)⁻¹, 1] ![(G (o + 1))⁻¹ * G r, ((F 0)⁻¹ * F o)⁻¹, 1]
    ?_ ?_ ?_ ?_ (.inr ?_)
  · simp
  · intro i; fin_cases i <;> first | exact hmnext | exact hmrim | exact hm
  · intro i; fin_cases i <;> assumption
  · exact h.injective_vertex hj hjk
  intro i
  fin_cases i
  · refine ⟨h.sector_next hj hjk, by simpa [hb₀] using hs₀, ?_⟩
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, hG0, turn_apply, h.boundaryMate_next hj (by simp [hjk]),
      h.next_endRim hj, eq_inv_of_mul_eq_one_left hval', hGs o]
    simp only [← hu, fanStep, endCorner]
    group
  · refine ⟨?_, ?_, ?_⟩
    · exact h.sector_mate_next hj hjk (by rw [hm])
    · simpa [h.boundaryMate_next hj (by simp [hjk])] using hs₁
    · simp [h.faceValue_strip hw hk h₁ ht₁', turn_boundaryMate, F]
  · refine ⟨?_, ?_, ?_⟩
    · exact h.sector_endRim_mate hj hjk (by rw [hm])
    · simpa [boundaryMate_boundaryMate] using Slide.refl (C := C) u
    · simp [h.faceValue_strip hw hk h₃ ht₂', h.turn_endRim_boundaryNext hj hjk, F]

/-- A walk that leaves a side at one rim and comes back at another is trivial when it crosses one
vertical mark backwards. -/
private theorem isTrivialWalk_rims_back
    (hw : w ∈ vert) (hk : C.kind w = .lake) {r o : ℤ} {s t₁ t₂ : List (Fin C.size)}
    (hsm : ∀ d ∈ s, C.mark d = false)
    (hval' : C.faceValue s * C.stripEnd C.endCorner w r = 1)
    (h₁ : C.StripPath w 0 t₁ o) (ht₁' : ∀ d ∈ t₁, C.mark d = false)
    (ht₂' : ∀ d ∈ t₂, C.mark d = false)
    (h₃ : C.StripPath w (o - 1) t₂ r)
    (hm : C.mark (C.boundaryMate ((C.boundaryNext ^ (o - 1)) w)) = true) :
    C.IsTrivialWalk (C.next ((C.boundaryNext ^ r) w) :: s ++
      C.endRim w :: (t₁ ++ C.boundaryMate ((C.boundaryNext ^ (o - 1)) w) :: t₂)) := by
  set F := C.stripFace w
  set G := C.stripEnd C.endCorner w
  have hG0 : G 0 = 1 := linePotential_zero _
  have hGs : ∀ j, G (j + 1) = G j * C.fanStep C.endCorner ((C.boundaryNext ^ j) w) := fun j =>
    linePotential_succ _ j
  obtain ⟨hr, hrk⟩ := h.zpow_lake hw hk r
  have hmnext : C.mark (C.next ((C.boundaryNext ^ r) w)) = true := by
    rw [h.mark_next _ hr, hrk]; rfl
  have hmrim : C.mark (C.endRim w) = true := by rw [h.mark_endRim hw, hk]; rfl
  have hv₁ := fun {j : ℤ} (hj : 0 ≤ j ∧ j < o ∨ o ≤ j ∧ j < 0) =>
    h₁.mark_eq_false_of_between ht₁' hj
  obtain ⟨hj, hjk⟩ := h.zpow_lake hw hk (o - 1)
  set u := (C.boundaryNext ^ (o - 1)) w with hu
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hj hjk
  have hnu : C.boundaryNext u = (C.boundaryNext ^ o) w := by
    rw [hu, ← boundaryNext_zpow_succ, sub_add_cancel]
  have hs₀ := h.slide hw hk (p := r) (q := o - 1)
    (fun j hj => h₃.mark_eq_false_of_between ht₂' (by omega))
  have hs₁ := (h.slide hw hk (p := 0) (q := o) (fun j hj => hv₁ hj)).reverse
  rw [zpow_zero, Perm.one_apply, h.boundaryMate_next hw (by simp [hk]), ← hnu,
    h.boundaryMate_next hn (by simp [hnk])] at hs₁
  simp only [← hu] at hs₀
  have hG' : G o = G (o - 1) * C.fanStep C.endCorner u := by
    have := hGs (o - 1)
    rwa [sub_add_cancel] at this
  refine .tripod 0 ![C.next ((C.boundaryNext ^ r) w), C.endRim w, C.boundaryMate u]
    ![C.next u, C.endRim (C.boundaryNext u), C.boundaryMate u] ![s, t₁, t₂]
    ![(F r)⁻¹ * F (o - 1), ((G o)⁻¹ * G 0)⁻¹, 1] ![(G (o - 1))⁻¹ * G r, ((F 0)⁻¹ * F o)⁻¹, 1]
    ?_ ?_ ?_ ?_ (.inl ?_)
  · simp
  · intro i; fin_cases i <;> first | exact hmnext | exact hmrim | exact hm
  · intro i; fin_cases i <;> assumption
  · exact h.injective_vertex' hj hjk
  intro i
  have hmu : C.mark u = true := by rw [← mark_boundaryMate, hm]
  fin_cases i
  · refine ⟨h.sector_next hj hjk, by simpa using hs₀, ?_⟩
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, hG0, turn_apply, h.boundaryMate_next hj (by simp [hjk]),
      h.next_endRim hj, eq_inv_of_mul_eq_one_left hval', hG']
    simp only [fanStep, endCorner]
    group
  · refine ⟨?_, ?_, ?_⟩
    · exact h.sector_endRim_mate hj hjk hmu
    · simpa using hs₁
    · simp [h.faceValue_strip hw hk h₁ ht₁', h.turn_endRim_boundaryNext hj hjk, F]
  · refine ⟨?_, ?_, ?_⟩
    · exact h.sector_mate_next hj hjk hmu
    · simpa using Slide.refl (C := C) (C.boundaryMate u)
    · simp [h.faceValue_strip hw hk h₃ ht₂', turn_boundaryMate, F]

/-- Null closed walks that leave a side at one rim and come back at another are trivial, when
at most one vertical mark is crossed between. -/
theorem isTrivialWalk_rims {l : List (Fin C.size)} (hv : v ∈ vert) (hkv : C.kind v = .lake)
    (hw : w ∈ vert) (hk : C.kind w = .lake) {s t : List (Fin C.size)}
    (he : l = C.next v :: s ++ C.endRim w :: t) (hp : C.IsPath (C.endRim v) s (C.endRim w))
    (hq : C.IsPath w t v) (hs : ∀ d ∈ s, ∃ u ∈ vert, C.kind u = .glued ∧ d = C.endRim u)
    (ht : ∀ d ∈ t, d ∈ vert) (hc : t.countP C.mark ≤ 1) (hpi : C.piValue l = 1) :
    C.IsTrivialWalk l := by
  obtain ⟨r, hpath, hreg⟩ := h.exists_stripPath hw hk t ht 0 (by simpa using hq)
  have hmate := h.endCorner_mate
  obtain ⟨hr, hrk⟩ := h.zpow_lake hw hk r
  have key := congrArg (h.endCochain C.endCorner hmate).hom hpi
  rw [piValue, Cochain.hom_walkValue, map_one, walkValue, he] at key
  simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append] at key
  rw [h.crossing_endCochain_next hmate hv (by simp [hkv]),
    h.crossing_endCochain_endRim_lake hmate hw (by simp [hk]), one_mul, one_mul] at key
  have happ := congrArg (fun e : Perm (Bool × C.FacePi) =>
    e (top ((C.boundaryNext ^ r) w), 1)) key
  simp only [Perm.mul_apply, Perm.one_apply] at happ
  rw [h.strip_walk_apply hmate hw hk hpath, zpow_zero, Perm.one_apply,
    h.end_walk_apply hmate hv hp hs, h.faceValue_end hs] at happ
  obtain ⟨htop, hval⟩ := Prod.ext_iff.1 happ
  obtain rfl : v = (C.boundaryNext ^ r) w := by
    rcases h.eq_or_eq_opposite_of_sameRegion hr hv hreg with e | e
    · exact e
    · rw [e, h.top_opposite _ hr] at htop
      exact absurd htop (by simp)
  simp only [stripEnd, linePotential_zero, inv_one, one_mul, mul_one] at hval
  set a := C.faceValue s with ha
  set F := C.stripFace w
  set G := C.stripEnd C.endCorner w
  have hval' : a * G r = 1 := hval
  have hG0 : G 0 = 1 := linePotential_zero _
  have hGs : ∀ j, G (j + 1) = G j * C.fanStep C.endCorner ((C.boundaryNext ^ j) w) := fun j =>
    linePotential_succ _ j
  have hsm : ∀ d ∈ s, C.mark d = false := fun d hd => by
    obtain ⟨u, hu, hg, rfl⟩ := hs d hd
    rw [h.mark_endRim hu, hg]
    rfl
  have hmnext : C.mark (C.next ((C.boundaryNext ^ r) w)) = true := by
    rw [h.mark_next _ hr, hrk]; rfl
  have hmrim : C.mark (C.endRim w) = true := by rw [h.mark_endRim hw, hk]; rfl
  rcases forall_not_or_exists_first (fun e => C.mark e = true) t with hall |
    ⟨t₁, m, t₂, rfl, ht₁, hm⟩
  · have htm : ∀ d ∈ t, C.mark d = false := fun d hd => by simpa using hall d hd
    have hslide := h.slide hw hk (p := r) (q := 0)
      (fun j hj => hpath.mark_eq_false_of_between htm (by omega))
    rw [zpow_zero, Perm.one_apply] at hslide
    refine .line 0 (d := C.next ((C.boundaryNext ^ r) w)) (x := C.next w) (s := s) (t := t) ?_
      hmnext (by rw [h.mark_next w hw, hk]; rfl)
      (fun d hd => (List.mem_append.1 hd).elim (hsm d) (htm d)) hslide ?_ ?_
    · rw [List.rotate_zero, he, h.boundaryMate_next hw (by simp [hk])]
    · rw [← ha, show C.stripEnd C.endCorner w 0 = 1 from hG0, inv_one, one_mul]
      exact mul_eq_one_comm.1 hval'
    · rw [h.faceValue_strip hw hk hpath htm]
      group
  have ht₁' : ∀ d ∈ t₁, C.mark d = false := fun d hd => by simpa using ht₁ d hd
  have ht₂' : ∀ d ∈ t₂, C.mark d = false := fun d hd => by
    by_contra hmd
    rw [Bool.not_eq_false] at hmd
    have : 0 < t₂.countP C.mark := List.countP_pos_iff.2 ⟨d, hd, hmd⟩
    simp only [List.countP_append, List.countP_cons, hm, if_true] at hc
    omega
  obtain ⟨o, h₁, h₂⟩ := hpath.exists_split
  rcases h₂.cons_cases with ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩
  · exact he ▸ h.isTrivialWalk_rims_on hw hk hsm hval' h₁ ht₁' ht₂' h₃ hm
  · exact he ▸ h.isTrivialWalk_rims_back hw hk hsm hval' h₁ ht₁' ht₂' h₃ hm

/-- A null walk that begins by leaving a side and crosses the marks at most three times is
trivial. -/
private theorem isTrivialWalk_of_rim_start {d : Fin C.size} {rest : List (Fin C.size)}
    (hkind : ∀ e ∈ d :: rest, C.kind e = .lake) (hpath : C.IsPath d (d :: rest) d)
    (hsd : h.IsSideDart d) (hd : h.IsRimDart d) (hc : (d :: rest).countP C.mark ≤ 3)
    (hpi : C.piValue (d :: rest) = 1) : C.IsTrivialWalk (d :: rest) := by
  obtain ⟨v, hv, hkv, rfl | rfl⟩ := hd
  swap
  · exact absurd hsd (h.not_isSideDart_endRim hv)
  obtain ⟨-, hpath⟩ := hpath
  rw [h.boundaryMate_next hv (by simp [hkv])] at hpath
  have hrimv : h.dartSet (C.endRim v) := .inr ⟨v, hv, .inr rfl⟩
  rcases forall_not_or_exists_first h.IsRimDart rest with hall | ⟨s, e, t, rfl, hs, he⟩
  · obtain ⟨-, hiff, -, -⟩ := h.path_type hrimv hpath
      (fun x hx => hkind x (List.mem_cons_of_mem _ hx)) hall
    exact absurd (hiff.2 hsd) (h.not_isSideDart_endRim hv)
  obtain ⟨z, hps, hze, hpt⟩ := isPath_append.1 hpath
  have hps' := hps.congr_right hze
  obtain ⟨-, hiff, -, hends⟩ := h.path_type hrimv hps'
    (fun x hx => hkind x (by simp [hx])) hs
  have hnotside : ¬ h.IsSideDart e := fun hse => h.not_isSideDart_endRim hv (hiff.2 hse)
  obtain ⟨w, hw, hkw, rfl | rfl⟩ := he
  · exact absurd (isSideDart_next h hw) hnotside
  have hcount := hc
  simp only [List.countP_cons, List.countP_append, h.mark_next v hv, hkv, h.mark_endRim hw,
    hkw, decide_true, if_true] at hcount
  rw [h.boundaryMate_endRim_of_lake hw (by simp [hkw])] at hpt
  have hrimw : h.dartSet (C.next w) := .inr ⟨w, hw, .inl rfl⟩
  rcases forall_not_or_exists_first h.IsRimDart t with htall | ⟨t₁, g, t₂, rfl, ht₁, hg⟩
  · obtain ⟨-, -, hsides, -⟩ := h.path_type hrimw hpt
      (fun x hx => hkind x (by simp [hx])) htall
    have hone : ∀ u : Fin C.size, C.SameRegion u (C.next u) := fun u =>
      (Perm.SameCycle.refl C.next u).apply_right
    exact h.isTrivialWalk_rims hv hkv hw hkw (s := s) (t := t) rfl hps'
      ((hpt.congr_left (hone w)).congr_right (hone v).symm) (hends (h.not_isSideDart_endRim hv))
      (hsides (isSideDart_next h hw)) (by omega) hpi
  -- a third rim needs a fourth
  exfalso
  obtain ⟨z', hpt₁, hzg, hpt₂⟩ := isPath_append.1 hpt
  have hgk : C.kind g = .lake := hkind g (by simp)
  obtain ⟨hgd, hiffg, -, -⟩ := h.path_type hrimw (hpt₁.congr_right hzg)
    (fun x hx => hkind x (by simp [hx])) ht₁
  have hgside : h.IsSideDart g := hiffg.1 (isSideDart_next h hw)
  have hgmate : ¬ h.IsSideDart (C.boundaryMate g) := fun e =>
    (h.isSideDart_boundaryMate hgd hgk).1 (iff_of_true e hgside) hg
  rcases forall_not_or_exists_first h.IsRimDart t₂ with ht₂ | ⟨u₁, g', u₂, rfl, -, hg'⟩
  · obtain ⟨-, hiff₂, -, -⟩ := h.path_type (h.dartSet_boundaryMate hgd) hpt₂
      (fun x hx => hkind x (by simp [hx])) ht₂
    exact hgmate (hiff₂.2 hsd)
  · simp only [List.countP_cons, List.countP_append, h.mark_of_isRimDart hg,
      h.mark_of_isRimDart hg', if_true] at hcount
    omega

/-- **Null walks in a product part with few crossings are trivial.** -/
theorem isTrivialWalk (hlong : ∀ w ∈ vert, C.kind w = .lake → C.IsLongCircle w)
    {l : List (Fin C.size)} (hl : C.IsWalk l) (hmem : ∀ d ∈ l, h.dartSet d)
    (hc : l.countP C.mark ≤ 3) (hpi : C.piValue l = 1) : C.IsTrivialWalk l := by
  rcases eq_or_ne l [] with rfl | hne
  · exact .null (by simp) faceValue_nil
  have hrot : ∀ k, (l.rotate k).countP C.mark ≤ 3 := fun k =>
    (List.rotate_perm l k).countP_eq _ ▸ hc
  have hclosed : ∀ (k : ℕ) {d : Fin C.size} {rest : List (Fin C.size)}, l.rotate k = d :: rest →
      C.IsPath d (d :: rest) d := by
    intro k d rest e
    obtain ⟨-, h₀⟩ := isWalk_iff.1 (hl.rotate k)
    obtain ⟨x, hx⟩ := h₀.resolve_left (by simpa using hne)
    rw [e] at hx
    exact (hx.congr_left hx.1.symm).congr_right hx.1
  have hcut : ∀ l₁ f l₂, l = l₁ ++ f :: l₂ → l.rotate l₁.length = f :: (l₂ ++ l₁) := by
    rintro l₁ f l₂ rfl
    rw [List.rotate_append_length_eq]
    rfl
  rcases forall_not_or_exists_first h.IsRimDart l with hall | ⟨l₁, f, l₂, rfl, -, hf⟩
  · obtain ⟨d₀, l₀, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd₀ := hmem d₀ List.mem_cons_self
    obtain ⟨-, -, hside, hend⟩ :=
      h.path_type hd₀ (hclosed 0 (List.rotate_zero _)) hl.1 hall
    by_cases hsd : h.IsSideDart d₀
    · have hvert := hside hsd
      rcases forall_not_or_exists_first (fun e => C.mark e = true) (d₀ :: l₀) with hm |
        ⟨m₁, g, m₂, he, -, hg⟩
      · have hw := hvert d₀ List.mem_cons_self
        have hk := hl.1 d₀ List.mem_cons_self
        exact h.isTrivialWalk_sides hw hk (hlong _ hw hk) (hclosed 0 (List.rotate_zero _)) hvert
          (fun e hme hmk => absurd hmk (hm e hme)) hc hpi
      · have hk' := hcut m₁ g m₂ he
        have hgm : g ∈ d₀ :: l₀ := by rw [he]; simp
        refine IsTrivialWalk.of_rotate (k := m₁.length) ?_
        rw [hk']
        refine h.isTrivialWalk_sides (hvert g hgm) (hl.1 g hgm)
          (hlong _ (hvert g hgm) (hl.1 g hgm)) (hclosed _ hk') (fun e hme => hvert e ?_)
          (fun e _ _ => ⟨_, rfl, hg⟩) (hk' ▸ hrot _) (hk' ▸ piValue_rotate hpi _)
        rw [← hk'] at hme
        exact List.mem_rotate.1 hme
    · have hends := hend hsd
      obtain ⟨u, hu, -, rfl⟩ := hends d₀ List.mem_cons_self
      exact h.isTrivialWalk_ends hu (hclosed 0 (List.rotate_zero _)) hends hpi
  -- some crossing is between a side and an end
  set l := l₁ ++ f :: l₂ with hldef
  have hk₀ := hcut l₁ f l₂ rfl
  have hkind : ∀ d ∈ l, C.kind d = .lake := hl.1
  -- find a rotation that begins by leaving a side
  suffices ∃ k d rest, l.rotate k = d :: rest ∧ h.IsSideDart d ∧ h.IsRimDart d by
    obtain ⟨k, d, rest, hk, hsd, hd⟩ := this
    refine IsTrivialWalk.of_rotate (k := k) (hk.symm ▸ h.isTrivialWalk_of_rim_start
      (fun e he => hkind e (List.mem_rotate.1 (hk ▸ he))) (hclosed k hk) hsd hd (hk ▸ hrot k)
      (hk ▸ piValue_rotate hpi k))
  obtain ⟨-, hpath₀⟩ := hclosed _ hk₀
  by_cases hsf : h.IsSideDart f
  · exact ⟨_, f, _, hk₀, hsf, hf⟩
  have hfd : h.dartSet f := hmem f (by simp [hldef])
  have hfk : C.kind f = .lake := hkind f (by simp [hldef])
  have hmate : h.IsSideDart (C.boundaryMate f) := by
    by_contra e
    exact (h.isSideDart_boundaryMate hfd hfk).1 (iff_of_false e hsf) hf
  rcases forall_not_or_exists_first h.IsRimDart (l₂ ++ l₁) with hnone | ⟨s, e, t, hst, hs, he⟩
  · obtain ⟨-, hiff, -, -⟩ := h.path_type (h.dartSet_boundaryMate hfd) hpath₀
      (fun x hx => hkind x (List.mem_rotate.1 (hk₀ ▸ List.mem_cons_of_mem _ hx))) hnone
    exact absurd (hiff.1 hmate) hsf
  rw [hst] at hpath₀ hk₀
  obtain ⟨z, hps, hze, -⟩ := isPath_append.1 hpath₀
  obtain ⟨-, hiff, -, -⟩ := h.path_type (h.dartSet_boundaryMate hfd) (hps.congr_right hze)
    (fun x hx => hkind x (List.mem_rotate.1 (hk₀ ▸ List.mem_cons_of_mem _ (by simp [hx])))) hs
  refine ⟨l₁.length + (f :: s).length, e, t ++ f :: s, ?_, hiff.1 hmate, he⟩
  rw [← List.rotate_rotate, hk₀, show f :: (s ++ e :: t) = (f :: s) ++ e :: t from rfl,
    List.rotate_append_length_eq]
  rfl

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
