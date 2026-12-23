import Canon.Lyubashenko.Proofs.Contraction.Cable
import Canon.Lyubashenko.Proofs.Contraction.ClosedWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours

/-!
# Which minima of a closed braid close arcs

Above the first minima of the diagram of a closed braid, a minimum of a component that has one of
the first positions continues an arc.  Colours that fit such a part of the diagram are colours of
the braid that come back on top.

## Main definitions

* `Lyubashenko.Contraction.siteRest`: the diagram of a closed braid above its first two minima.

## Main results

* `Lyubashenko.Contraction.joins_siteRest`
-/

open Canon Canon.SlicedTangle Canon.BraidWord Canon.BraidGroup Canon.CableFormula

noncomputable section

namespace Lyubashenko.Contraction

universe w

variable {κ κ' : Type w} {n : ℕ}

/-- The letters of a closed word and its nested maxima. -/
def bodyWord (c : Fin (n + 1) → κ) (v : BraidWord (n + 1)) : List (Slice κ (NoCoupon κ)) :=
  (wordSlices c v).map (Slice.whisker · [] (dualEnds (upEnds c))) ++ capsWord (upEnds c)

theorem map_dualEnds (g : κ' → κ) (S : List (TangleEnd κ')) :
    (dualEnds S).map (relabelEnd g) = dualEnds (S.map (relabelEnd g)) := by
  simp [dualEnds, List.map_map, Function.comp_def, TangleEnd.flip]

/-- A word drawn as nested minima is one of nested minima with its own labels. -/
theorem exists_of_map_cupsWord (g : κ' → κ) : ∀ (S : List (TangleEnd κ))
    {P : List (TangleEnd κ')} {w' : List (Slice κ' (NoCoupon κ'))}
    {X : List (Slice κ (NoCoupon κ))},
    w'.map (Slice.colourStrands (Coupon := NoCoupon κ) g) =
      (cupsWord S).map (Slice.whisker · (P.map (relabelEnd g))
        (dualEnds (P.map (relabelEnd g)))) ++ X →
    IsPath (P ++ dualEnds P) w' [] →
    ∃ S' w'', S'.map (relabelEnd g) = S ∧
      w''.map (Slice.colourStrands (Coupon := NoCoupon κ) g) = X ∧
      IsPath ((P ++ S') ++ dualEnds (P ++ S')) w'' []
  | [], P, w', X, h, hp => ⟨[], w', rfl, by simpa [cupsWord] using h, by simpa using hp⟩
  | a :: S, P, w', X, h, hp => by
    simp only [cupsWord, List.map_cons, List.cons_append] at h
    obtain ⟨⟨l, x, r⟩, w₁, rfl, hx, h₁⟩ := List.map_eq_cons_iff.1 h
    cases x with
    | coupon box => exact nomatch box
    | crossing p q o => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
    | cap p => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
    | cup b =>
      simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
      obtain ⟨hl, hb, -⟩ := hx
      obtain ⟨hsrc, hp⟩ := hp
      have hll : l.length = P.length := by simpa using congrArg List.length hl
      simp only [Slice.src, Generator.src, List.nil_append] at hsrc
      obtain ⟨rfl, rfl⟩ := List.append_inj hsrc hll
      have hh : w₁.map (Slice.colourStrands (Coupon := NoCoupon κ) g) =
          (cupsWord S).map (Slice.whisker · ((l ++ [b]).map (relabelEnd g))
            (dualEnds ((l ++ [b]).map (relabelEnd g)))) ++ X := by
        rw [h₁, List.map_append, List.map_singleton, dualEnds_append,
          show relabelEnd g b = a from hb]
        simp [Function.comp_def, Slice.whisker]
      obtain ⟨S', w'', hS, hw, hp''⟩ := exists_of_map_cupsWord g S hh
        (by simpa [Slice.tgt, Generator.tgt] using hp)
      exact ⟨b :: S', w'', by simp [hS, show relabelEnd g b = a from hb], hw,
        by simpa using hp''⟩

/-- A word drawn as the letters of a braid carries its own colours as they do. -/
theorem exists_of_map_wordSlices (g : κ' → κ) : ∀ (v : BraidWord (n + 1)) {c : Fin (n + 1) → κ'}
    {D : List (TangleEnd κ')} {w' : List (Slice κ' (NoCoupon κ'))}
    {X : List (Slice κ (NoCoupon κ))},
    w'.map (Slice.colourStrands (Coupon := NoCoupon κ) g) =
      (wordSlices (g ∘ c) v).map (Slice.whisker · [] (D.map (relabelEnd g))) ++ X →
    IsPath (upEnds c ++ D) w' [] →
    ∃ w'', w''.map (Slice.colourStrands (Coupon := NoCoupon κ) g) = X ∧
      IsPath (upEnds (topColours c v) ++ D) w'' []
  | [], c, D, w', X, h, hp => ⟨w', by simpa [wordSlices] using h, hp⟩
  | (p, o) :: v, c, D, w', X, h, hp => by
    simp only [wordSlices, List.map_cons, List.cons_append] at h
    obtain ⟨⟨l, x, r⟩, w₁, rfl, hx, h₁⟩ := List.map_eq_cons_iff.1 h
    cases x with
    | coupon box => exact nomatch box
    | cup a => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker, letterSlice] at hx
    | cap a => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker, letterSlice] at hx
    | crossing a b o' =>
      obtain ⟨hsrc, hp⟩ := hp
      have hlen : l.length = p := by
        have e := congrArg (fun y : Slice κ (NoCoupon κ) => y.left.length) hx
        simp [Slice.colourStrands, Slice.whisker, letterSlice, upEnds_eq_ofFn] at e
        omega
      have ht : Slice.tgt (⟨l, .crossing a b o', r⟩ : Slice κ' (NoCoupon κ')) =
          upEnds (coloursAbove c p) ++ D := by
        have e₁ := tgt_letterSlice (Coupon := NoCoupon κ') c (p, o)
        have e₀ := src_letterSlice (Coupon := NoCoupon κ') c (p, o)
        simp only [Slice.tgt, Slice.src, Generator.tgt, Generator.src, letterSlice] at e₀ e₁ hsrc ⊢
        rw [← e₁]
        rw [← e₀, List.append_assoc] at hsrc
        obtain ⟨rfl, hr⟩ := List.append_inj hsrc (by simp [hlen, upEnds_eq_ofFn]; omega)
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        simp
      exact exists_of_map_wordSlices g v (c := coloursAbove c p) h₁ (ht ▸ hp)

/-- A word drawn as nested maxima starts on ends followed by their duals. -/
theorem exists_of_map_capsWord (g : κ' → κ) : ∀ (S : List (TangleEnd κ))
    {P Q : List (TangleEnd κ)} {L T : List (TangleEnd κ')} {w' : List (Slice κ' (NoCoupon κ'))},
    w'.map (Slice.colourStrands (Coupon := NoCoupon κ) g) =
      (capsWord S).map (Slice.whisker · P Q) → IsPath L w' T → T.map (relabelEnd g) = P ++ Q →
    ∃ P' S' Q', S'.length = S.length ∧ P'.length = P.length ∧
      L = P' ++ (S' ++ dualEnds S') ++ Q' ∧ T = P' ++ Q'
  | [], P, Q, L, T, w', h, hp, hT => by
    obtain rfl : w' = [] := by simpa [capsWord] using h
    obtain rfl := hp
    obtain ⟨P', Q', rfl, hP, -⟩ := List.map_eq_append_iff.1 hT
    exact ⟨P', [], Q', rfl, by simpa using congrArg List.length hP, by simp, rfl⟩
  | a :: S, P, Q, L, T, w', h, hp, hT => by
    simp only [capsWord, List.map_append, List.map_cons, List.map_nil] at h
    obtain ⟨w₁, t, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h
    obtain ⟨⟨l, x, r⟩, t, rfl, hx, ht⟩ := List.map_eq_cons_iff.1 h₂
    obtain rfl : t = [] := by simpa using ht
    cases x with
    | coupon box => exact nomatch box
    | crossing p q o => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
    | cup p => simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
    | cap b =>
      simp [Slice.colourStrands, Generator.colourStrands, Slice.whisker] at hx
      obtain ⟨hl, hb, hr⟩ := hx
      obtain ⟨M, hp₁, hM, rfl⟩ := isPath_append_iff.1 hp
      obtain rfl := hM.symm
      simp only [List.map_map, Function.comp_def] at h₁
      obtain ⟨P', S', Q', hS, hP, hL, hT'⟩ := exists_of_map_capsWord g S
        (P := P ++ [a]) (Q := a.flip :: Q) (w' := w₁) (by simpa [Slice.whisker] using h₁) hp₁ (by
          simp [Slice.src, Generator.src, hl, hr, ← hb, TangleEnd.flip])
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append] at hT'
      rw [show l ++ b :: b.flip :: r = (l ++ [b]) ++ b.flip :: r by simp] at hT'
      have hll : l.length = P.length := by simpa using congrArg List.length hl
      obtain ⟨rfl, rfl⟩ := List.append_inj hT' (by simp [hP, hll])
      exact ⟨l, b :: S', r, by simp [hS], hll, by simp [hL],
        by simp [Slice.tgt, Generator.tgt]⟩

/-- Colours that fit below the letters and maxima of a closed word come back on top. -/
theorem topColours_eq_of_fit {g : κ' → κ} {σ : κ → κ'} (hσ : ∀ x, g (σ x) = x)
    {c : Fin (n + 1) → κ} {v : BraidWord (n + 1)} (h : topColours c v = c)
    {c' : Fin (n + 1) → κ'} (hc : g ∘ c' = c)
    (hf : Fit (mate (evs (bodyWord c v))) (upEnds c' ++ dualEnds (upEnds c'))) :
    topColours c' v = c' := by
  have hp : IsPath (upEnds c ++ dualEnds (upEnds c)) (bodyWord c v) [] := by
    refine IsPath.append (t := upEnds c ++ dualEnds (upEnds c)) ?_ (isPath_capsWord _)
    have e := (isPath_wordSlices (Coupon := NoCoupon κ) c v).whisker [] (dualEnds (upEnds c))
    rw [h] at e
    simpa using e
  obtain ⟨w', hw, hmap⟩ := exists_relabel g hσ hp (R := upEnds c' ++ dualEnds (upEnds c'))
    (by rw [List.map_append, map_dualEnds, map_upEnds, hc]) hf
  rw [bodyWord] at hmap
  have hmap' : w'.map (Slice.colourStrands (Coupon := NoCoupon κ) g) =
      (wordSlices (g ∘ c') v).map
          (Slice.whisker · [] ((dualEnds (upEnds c')).map (relabelEnd g))) ++
        (capsWord (upEnds c)).map (Slice.whisker · [] []) := by
    rw [hmap, map_dualEnds, map_upEnds, hc]
    simp [Slice.whisker]
  obtain ⟨w'', hX, hp''⟩ := exists_of_map_wordSlices g v hmap' hw
  obtain ⟨P', S', Q', hS, hP, hL, hT⟩ := exists_of_map_capsWord g (upEnds c) hX hp''
    (T := []) rfl
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hT.symm
  simp only [List.nil_append, List.append_nil] at hL
  obtain ⟨h₁, h₂⟩ := List.append_inj hL (by simp [hS, upEnds_eq_ofFn])
  have e : upEnds (topColours c' v) = upEnds c' := by
    rw [h₁, ← dualEnds_dualEnds S', ← h₂, dualEnds_dualEnds]
  simp only [upEnds_eq_ofFn] at e
  exact funext fun q => congrArg Prod.fst (congrFun (List.ofFn_injective e) q)

variable {m : ℕ}

/-- The diagram of a closed word above its first two minima. -/
def siteRest (c : Fin (m + 2) → κ) (v : BraidWord (m + 2)) : List (Slice κ (NoCoupon κ)) :=
  (cupsWord (upEnds (Fin.tail (Fin.tail c)))).map
      (Slice.whisker · [(c 0, true), (c 1, true)] [(c 1, false), (c 0, false)]) ++ bodyWord c v

theorem slices_eq_siteRest (c : Fin (m + 2) → κ) (v : BraidWord (m + 2))
    (h : topColours c v = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c v h)).slices =
      ⟨[], .cup (c 0, true), []⟩ :: ⟨[(c 0, true)], .cup (c 1, true), [(c 0, false)]⟩ ::
        siteRest c v := by
  rw [slices_closeUp_cutClosure, siteRest, bodyWord,
    show upEnds c = (c 0, true) :: (c 1, true) :: upEnds (Fin.tail (Fin.tail c)) from rfl]
  simp [cupsWord, Slice.whisker, TangleEnd.flip, Function.comp_def]

theorem isPath_siteRest (c : Fin (m + 2) → κ) (v : BraidWord (m + 2)) (h : topColours c v = c) :
    IsPath [(c 0, true), (c 1, true), (c 1, false), (c 0, false)] (siteRest c v) [] := by
  have e := (closeUp (cutClosure (Coupon := NoCoupon κ) c v h)).isPath
  rw [slices_eq_siteRest] at e
  exact e.2.2

variable {δ : Type w}

/-- No further minimum of the component at the second position closes an arc. -/
theorem joins_siteRest {c : Fin (m + 2) → δ ⊕ κ} {v : BraidWord (m + 2)}
    (h : topColours c v = c) {x : δ} (hc : ∀ q, (c q).isLeft → c q = .inl x) (h₁ : c 1 = .inl x)
    (hcyc : ∀ b : Fin (m + 2) → Bool, topColours b v = b → ∀ q, c q = c 1 → b q = b 1) :
    Joins (siteRest c v) := by
  suffices key : ∀ (S P : List (TangleEnd (δ ⊕ κ))), upEnds c = P ++ S → 2 ≤ P.length →
      IsPath (P ++ dualEnds P) ((cupsWord S).map (Slice.whisker · P (dualEnds P)) ++ bodyWord c v)
        [] →
      Joins ((cupsWord S).map (Slice.whisker · P (dualEnds P)) ++ bodyWord c v) by
    exact key (upEnds (Fin.tail (Fin.tail c))) [(c 0, true), (c 1, true)] rfl (by simp)
      (by simpa [siteRest, TangleEnd.flip] using isPath_siteRest c v h)
  intro S
  induction S with
  | nil =>
    intro P _ _ _ u l a r t e
    have hmem : (⟨l, .cup a, r⟩ : Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ))) ∈ bodyWord c v := by
      simp only [cupsWord, List.map_nil, List.nil_append] at e
      rw [e]; simp
    exfalso
    rcases List.mem_append.1 hmem with hm | hm
    · obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hm
      have key : ∀ (v : BraidWord (m + 2)) (c : Fin (m + 2) → δ ⊕ κ),
          y ∈ wordSlices c v → ∃ p q o, y.gen = .crossing p q o := by
        intro v
        induction v with
        | nil => simp [wordSlices]
        | cons p v ih =>
          intro c hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨_, _, _, rfl⟩
          · exact ih _ hy
      obtain ⟨p, q, o, hg⟩ := key v c hy
      have := congrArg Slice.gen hy'
      simp [Slice.whisker, hg] at this
    · have key : ∀ S : List (TangleEnd (δ ⊕ κ)), ∀ y ∈ capsWord (Coupon := NoCoupon (δ ⊕ κ)) S,
          ∃ p, y.gen = .cap p := by
        intro S
        induction S with
        | nil => simp [capsWord]
        | cons b S ih =>
          intro y hy
          simp only [capsWord, List.mem_append, List.mem_map, List.mem_singleton] at hy
          rcases hy with ⟨z, hz, rfl⟩ | rfl
          · exact ih z hz
          · exact ⟨_, rfl⟩
      obtain ⟨p, hp⟩ := key _ _ hm
      simp at hp
  | cons a S ih =>
    intro P hc₀ hP hp
    set T := (cupsWord S).map (Slice.whisker · (P ++ [a]) (dualEnds (P ++ [a]))) ++ bodyWord c v
      with hT
    have eT : (cupsWord (a :: S)).map (Slice.whisker · P (dualEnds P)) ++ bodyWord c v =
        (⟨P, .cup a, dualEnds P⟩ : Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ))) :: T := by
      simp [hT, cupsWord, Slice.whisker, Function.comp_def]
    rw [eT] at hp ⊢
    have hp' : IsPath (P ++ [a] ++ dualEnds (P ++ [a])) T [] := by
      simpa [Slice.tgt, Generator.tgt] using hp.2
    have ih' := ih (P ++ [a]) (by simpa using hc₀) (by simp; omega) hp'
    intro u l b r t e hb
    rcases u with _ | ⟨z, u⟩
    swap
    · exact ih' u l b r t (List.cons.inj e).2 hb
    simp only [List.nil_append, List.cons.injEq, Slice.mk.injEq, Generator.cup.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
    intro hclose
    -- mark the arc closed there
    let g : (δ ⊕ κ) × Bool → δ ⊕ κ := Prod.fst
    have hd : a.2 = true := by
      have hm : a ∈ upEnds c := by rw [hc₀]; simp
      rw [upEnds_eq_ofFn, List.mem_ofFn] at hm
      obtain ⟨q, rfl⟩ := hm
      rfl
    set P' : List (TangleEnd ((δ ⊕ κ) × Bool)) := P.map (relabelEnd (·, false))
    have hV := valid_evs hp'
    have hfP : Fit (mate (.cup P.length a.2 :: evs T)) (P' ++ dualEnds P') := by
      intro k hk
      have e := fit_evs hp k (by simpa [P', Slice.src, Generator.src, dualEnds] using hk)
      rw [show P' ++ dualEnds P' = (P ++ dualEnds P).map (relabelEnd (·, false)) by
        simp [P', map_dualEnds]]
      simp only [List.getElem?_map, Option.map_map, evs, List.map_cons, evOf] at e ⊢
      rw [show (Prod.fst ∘ relabelEnd fun x : δ ⊕ κ => (x, false)) = (·, false) ∘ Prod.fst from rfl,
        ← Option.map_map, ← Option.map_map]
      exact congrArg _ e
    have hlenP : P'.length = P.length := by simp [P']
    have hfit := hfP.insert2_close (w := evs T) a.2 (a.1, true)
      (by simp [P']) hclose (by
        have e' := hV
        simp only [List.map_append, dualEnds_append, List.map_cons, List.map_nil] at e'
        rw [List.map_append, show P.length = (P'.map Prod.snd).length by simp [P'],
          insert2_append]
        simpa [P', TangleEnd.flip, dualEnds, Function.comp_def] using e')
    rw [← hlenP, insert2_append] at hfit
    have hgid : P'.map (relabelEnd g) = P := by
      rw [List.map_map]; exact List.map_id P
    obtain ⟨w', hw', hmap⟩ := exists_relabel g (σ := (·, false)) (fun _ => rfl) hp'
      (R := P' ++ ((a.1, true), a.2) :: ((a.1, true), !a.2) :: dualEnds P')
      (by simp [hgid, map_dualEnds, TangleEnd.flip, g]) hfit
    set Pa : List (TangleEnd ((δ ⊕ κ) × Bool)) := P' ++ [((a.1, true), a.2)]
    have hPa : Pa.map (relabelEnd g) = P ++ [a] := by
      rw [List.map_append, hgid]; rfl
    obtain ⟨S', w'', hS', hX, hp''⟩ := exists_of_map_cupsWord g S (P := Pa) (w' := w')
      (X := bodyWord c v) (by rw [hmap, hPa]) (by simpa [Pa, TangleEnd.flip] using hw')
    have hc' : ∃ c' : Fin (m + 2) → (δ ⊕ κ) × Bool, g ∘ c' = c ∧ upEnds c' = Pa ++ S' := by
      have hl : (Pa ++ S').map (relabelEnd g) = upEnds c := by
        rw [List.map_append, hPa, hS', hc₀]; simp
      have hlen : (Pa ++ S').length = m + 2 := by
        simpa [upEnds_eq_ofFn] using congrArg List.length hl
      have hget : ∀ (k : ℕ) (hk : k < (Pa ++ S').length),
          relabelEnd g (Pa ++ S')[k] = (c ⟨k, by omega⟩, true) := fun k hk => by
        have e := List.getElem_of_eq hl (i := k) (by simpa using hk)
        rw [List.getElem_map] at e
        simp only [upEnds_eq_ofFn, List.getElem_ofFn] at e
        exact e
      refine ⟨fun q => ((Pa ++ S')[(q : ℕ)]'(by omega)).1, funext fun q => ?_, ?_⟩
      · exact congrArg Prod.fst (hget q (by omega))
      · refine List.ext_getElem (by simp [upEnds_eq_ofFn, hlen]) fun k h₁ h₂ => ?_
        simp only [upEnds_eq_ofFn, List.getElem_ofFn]
        exact Prod.ext rfl (congrArg Prod.snd (hget k h₂)).symm
    obtain ⟨c', hgc, hup⟩ := hc'
    have htop := topColours_eq_of_fit (g := g) (σ := (·, false)) (fun _ => rfl) h hgc
      (hX ▸ by rw [evs_colourStrands, hup]; exact fit_evs hp'')
    have hk : P.length < m + 2 := by
      have := congrArg List.length hc₀
      simp [upEnds_eq_ofFn] at this
      omega
    have hat : ∀ (q : Fin (m + 2)), (Pa ++ S')[(q : ℕ)]? = some (c' q, true) := fun q => by
      rw [← hup, upEnds_eq_ofFn, List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
    have hq₁ := hat ⟨P.length, hk⟩
    have hq₀ := hat 1
    simp [Pa, P', hd] at hq₁
    rw [List.getElem?_append_left (by simp [Pa, P']; omega),
      List.getElem?_append_left (by simp [P']; omega)] at hq₀
    have hq : c ⟨P.length, hk⟩ = c 1 := by
      rw [← hgc, Function.comp_apply, ← hq₁]
      show a.1 = g (c' 1)
      have : g (c' 1) = c 1 := congrFun hgc 1
      rw [this, h₁]
      have ha := congrFun hgc ⟨P.length, hk⟩
      simp only [Function.comp_apply, ← hq₁, g] at ha
      exact ha.trans (hc _ (by rw [← ha]; exact hb))
    have := hcyc (Prod.snd ∘ c') (by rw [topColours_comp, htop]) _ hq
    simp only [Function.comp_apply, ← hq₁] at this
    simp only [P', List.getElem?_map] at hq₀
    obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.1 hq₀
    rw [show (c' 1).2 = false from (congrArg (fun z => z.1.2) hy).symm] at this
    exact absurd this (by simp)

end Lyubashenko.Contraction
