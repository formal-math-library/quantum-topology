import Canon.Lyubashenko.Proofs.Contraction.Cable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls

/-!
# The slide at the first two minima

Below a doubled diagram, the first of whose doubled minima closes an arc, a letter between the
strand outside and the nearer copy makes the outer copy part of the strand outside.  Absorbing it
leaves the diagram with one negative curl on that strand, which a positive curl undoes.

## Main results

* `Lyubashenko.Contraction.zv_site_slide`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

/-- A change of the labels keeps a line fitting. -/
theorem Fit.map_relabel {κ : Type w} {κ' : Type w} {m : ℕ → ℕ} {L : List (TangleEnd κ)}
    (h : Fit m L) (g : κ → κ') : Fit m (L.map (relabelEnd g)) := by
  intro n hn
  have e := h n (by simpa using hn)
  simp only [List.getElem?_map, Option.map_map] at e ⊢
  rw [show (Prod.fst ∘ relabelEnd g : TangleEnd κ → κ') = g ∘ Prod.fst from rfl,
    ← Option.map_map, ← Option.map_map, e]

/-- A pairing of two ends. -/
theorem mate_eq_of_valid_pair {A : List Ev} {a b : Bool} (h : Valid A [a, b]) :
    mate A 0 = 1 ∧ mate A 1 = 0 := by
  have h0 := h.mate.ne (n := 0) (by simp)
  have h1 := h.mate.ne (n := 1) (by simp)
  have l0 := h.mate.lt 0 (by simp)
  have l1 := h.mate.lt 1 (by simp)
  simp only [List.length_cons, List.length_nil] at l0 l1
  omega

/-- The events of a curl on the first upward strand. -/
abbrev curlEvs (o : Bool) : List Ev := [.cup 1 true, .cross 0 o, .cap 1]

theorem valid_curlEvs {A : List Ev} (o : Bool) (h : Valid A [true, false]) :
    Valid (curlEvs o ++ A) [true, false] := by
  simpa [curlEvs, Valid, insert2, erase2, SlicedTangle.swapAt] using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem isPath_kink (X : C) (o : Bool) :
    IsPath [(X, true), (X, false)]
      ((curlWord (Coupon := Box C) (X, true) o).map (Slice.whisker · [] [(X, false)]))
      [(X, true), (X, false)] :=
  (isPath_curlWord (X, true) o).whisker [] [(X, false)]

/-- A curl on a single arc reads as the curl of its colour. -/
theorem zv_curlEvs {A : List Ev} (hA : Valid A [true, false]) (o : Bool) (X : C) :
    zv j α (curlEvs o ++ A) [(X, true), (X, false)] =
      pullW ((curlWord (Coupon := Box C) (X, true) o).map (Slice.whisker · [] [(X, false)]))
        (zv j α A) [(X, true), (X, false)] := by
  obtain ⟨m0, m1⟩ := mate_eq_of_valid_pair hA
  have hc : mate (.cross 0 o :: .cap 1 :: A) 1 = 3 := by
    simp [mate, m0, Equiv.swap_apply_def, del2, ins2]
  change zv j α (.cup 1 true :: .cross 0 o :: .cap 1 :: A) _ = _
  rw [zv_cup_read (j := j) (α := α) (.cross 0 o :: .cap 1 :: A) true (k := 1)
    (L := [(X, true), (X, false)]) (l := [(X, true)]) (r := [(X, false)]) (c := X)
    rfl rfl (by omega)
    (by simp [joinColour, hc, del2, endAt, List.getD_eq_getElem?_getD])]
  simp only [curlWord, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.singleton_append]
  refine pullW_congr (w := [_]) (t := [(X, true), (X, true), (X, false), (X, false)])
    (by exact ⟨rfl, rfl⟩) ?_
  rw [zv_cross_read (j := j) (α := α) (.cap 1 :: A) o (k := 0) (l := [])
    (r := [(X, false), (X, false)]) (L := [(X, true), (X, true), (X, false), (X, false)])
    (a := (X, true)) (b := (X, true)) rfl rfl]
  refine pullW_congr (w := [_]) (t := [(X, true), (X, true), (X, false), (X, false)])
    (by exact ⟨rfl, rfl⟩) ?_
  exact zv_cap_read (j := j) (α := α) A (k := 1) (l := [(X, true)]) (r := [(X, false)])
    (a := (X, true)) (b := (X, false)) rfl rfl

/-- The labels of the diagrams: the doubled component, the one outside. -/
abbrev siteLine : List (TangleEnd (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
  [(.inr ⟨⟩, true), (.inl ⟨⟩, true), (.inl ⟨⟩, false), (.inr ⟨⟩, false)]

variable {T : List (Slice (PUnit.{u + 1} ⊕ PUnit.{u + 1}) (NoCoupon _))}

/-- The second position lies on an arc of its own. -/
theorem mate_siteLine (h : IsPath siteLine.{u} T []) : mate (evs T) 1 = 2 := by
  have hm := (valid_evs h).mate
  have hf := fit_evs h 1 (by simp)
  have hlt := hm.lt 1 (by simp)
  have hne := hm.ne (n := 1) (by simp)
  generalize mate (evs T) 1 = q at hf hlt hne ⊢
  simp at hlt
  interval_cases q <;> simp_all

/-- The doubled word pairs the copies in nested arcs. -/
theorem mate_doubleWord_siteLine (h : IsPath siteLine.{u} T []) :
    Valid (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T))
      [true, true, true, false, false, false] ∧
    mate (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)) 0 = 5 ∧
    mate (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)) 1 = 4 ∧
    mate (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)) 2 = 3 := by
  have hv := valid_evs (isPath_doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) h)
  simp [siteLine, doubleLine, doubleEnd] at hv
  have hf := fit_double (fun _ => PUnit.unit) (fun _ => PUnit.unit) h
    (π := fun _ : ULift.{u} (Fin 3) => PUnit.unit) (ρ := _root_.id)
    (A' := fun _ => ⟨1⟩) (U' := fun _ => ⟨2⟩) (fun _ => rfl) (fun _ => rfl)
    (σ := fun _ => ⟨0⟩) (fun _ => rfl) (τ := _root_.id) (fun _ => rfl)
    (R := siteLine.map (relabelEnd (Sum.map _root_.id fun _ => ⟨0⟩))) rfl
    ((fit_evs h).map_relabel _)
  simp [siteLine, doubleLine, doubleEnd] at hf
  set m := mate (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T))
  have key : ∀ n < 6, m n < 6 ∧ m n ≠ n := fun n hn =>
    ⟨by simpa using hv.mate.lt n (by simpa using hn), hv.mate.ne (by simpa using hn)⟩
  refine ⟨hv, ?_, ?_, ?_⟩
  · have h' := hf 0 (by simp)
    obtain ⟨h₁, h₂⟩ := key 0 (by omega)
    generalize m 0 = q at h' h₁ h₂ ⊢
    interval_cases q <;> simp_all
  · have h' := hf 1 (by simp)
    obtain ⟨h₁, h₂⟩ := key 1 (by omega)
    generalize m 1 = q at h' h₁ h₂ ⊢
    interval_cases q <;> simp_all
  · have h' := hf 2 (by simp)
    obtain ⟨h₁, h₂⟩ := key 2 (by omega)
    generalize m 2 = q at h' h₁ h₂ ⊢
    interval_cases q <;> simp_all

/-- The slide at the first two minima, for each colour of the strand outside. -/
theorem zv_site_absorb (hj : IsRightDualCoend F j) (hα : IsAbsorbing j α)
    (h : IsPath siteLine.{u} T []) (hup : ∀ x ∈ T, IsUpward x.gen) (hJ : Joins T) (X : C) :
    zv j α (.cup 1 true :: .cup 2 true :: .cross 0 false ::
        evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)) [(X, true), (X, false)] =
      zv j α (curlEvs false ++ .cup 1 true :: evs T) [(X, true), (X, false)] := by
  obtain ⟨hD, m0, m1, m2⟩ := mate_doubleWord_siteLine h
  have hT : Valid (evs T) [true, true, false, false] := by simpa [siteLine] using valid_evs h
  set D := evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)
  have hV : Valid (.cup 2 true :: .cross 0 false :: D) [true, true, false, false] := by
    simpa [Valid, insert2, SlicedTangle.swapAt] using hD
  have s := sim_cup_cross (j := j) (α := α) hj (k := 0) (k' := 0) (Or.inl ⟨by omega, rfl⟩) hV
  have q0 : mate (.cup 2 true :: D) 0 = 3 := by
    simp [mate_cup, Contraction.jump, ins2, del2, m0]
  have hc : mate (.cross 0 false :: .cup 2 true :: D) 1 = 3 := by
    simp [mate, Equiv.swap_apply_def] at q0 ⊢
    simp [q0]
  have hc' : mate (.cup 2 true :: .cross 0 false :: D) 1 = 3 := by
    rw [s.mate_eq 1 (by simp), hc]
  rw [zv_cup_read (j := j) (α := α) (.cup 2 true :: .cross 0 false :: D) true (k := 1)
    (L := [(X, true), (X, false)]) (l := [(X, true)]) (r := [(X, false)]) (c := X)
    rfl rfl (by omega)
    (by simp [joinColour, hc', del2, endAt, List.getD_eq_getElem?_getD]),
    zv_curlEvs (by simpa [Valid, insert2] using hT) false X]
  simp only [curlWord, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.singleton_append]
  refine pullW_congr (w := [_]) (t := [(X, true), (X, true), (X, false), (X, false)])
    (by exact ⟨rfl, rfl⟩) ?_
  rw [s.zv_eq [(X, true), (X, true), (X, false), (X, false)] rfl fun n hn => by
    have hlt := s.left.mate.lt n hn
    simp at hn hlt
    generalize mate (.cup 2 true :: .cross 0 false :: D) n = q at hlt ⊢
    interval_cases q <;> interval_cases n <;> rfl]
  rw [zv_cross_read (j := j) (α := α) (.cup 2 true :: D) false (k := 0) (l := [])
    (r := [(X, false), (X, false)]) (L := [(X, true), (X, true), (X, false), (X, false)])
    (a := (X, true)) (b := (X, true)) rfl rfl]
  refine pullW_congr (w := [_]) (t := [(X, true), (X, true), (X, false), (X, false)])
    (by exact ⟨rfl, rfl⟩) ?_
  rw [zv_cup_closeV _ _ m2]
  obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := evs T) (l := [(X, true)])
    (r := [(X, false)]) (d := true) (by simpa using hT) (mate_siteLine h)
  have e := hα X [(X, true)] [(X, false)] (zv j α (evs T)) (zv j α D) H hH fun U => ?_
  · refine e.trans ?_
    refine pullW_congr (w := [_]) (t := [(X, true), (X, false)]) (by exact ⟨rfl, rfl⟩) ?_
    exact (zv_cup_closeV true _ (mate_siteLine h)).symm
  · have hd := zv_double (j := j) (α := α) X U hj h hup hJ
      (R := [(Sum.inr X, true), (Sum.inl ⟨⟩, true), (Sum.inl ⟨⟩, false), (Sum.inr X, false)]) rfl
      (fun n hn => by
        have e := fit_evs h n (by simpa using hn)
        have hlt := (valid_evs h).mate.lt n (by simpa using hn)
        simp at hn hlt
        generalize mate (evs T) n = q at e hlt ⊢
        interval_cases q <;> interval_cases n <;> simp_all)
    simp only [mergeLine, mergeBox, bundleLine, doubleLine, doubleEnd, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, Slice.whisker, wholeEnd, Prod.map_apply,
      Sum.elim_inr, Sum.elim_inl, _root_.id_eq] at hd
    refine hd.trans ?_
    refine (pullW_coupon_id [] ((X, true) :: (U, true) :: (U, false) :: (X, false) ::
      [(X, false)]) [(X, true)] _).trans ?_
    refine pullW_congr (t := [(X, true), (X ⊗ U, true), (X ⊗ U, false), (X, false)])
      (isPath_mergeW [(X, true)] [(X, false)] X U) ?_
    exact pullW_coupon_id [(X, true), (X ⊗ U, true), (X ⊗ U, false)] [] [(X, false)] _

/-- **The slide at the first two minima.** -/
theorem zv_site_slide (hj : IsRightDualCoend F j) (hα : IsAbsorbing j α)
    (h : IsPath siteLine.{u} T []) (hup : ∀ x ∈ T, IsUpward x.gen) (hJ : Joins T) :
    zv j α (.cup 0 true :: .cup 1 true :: evs T) [] =
      zv j α (.cup 0 true :: (curlEvs true ++ .cup 1 true :: .cup 2 true :: .cross 0 false ::
        evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T))) [] := by
  have hT : Valid (evs T) [true, true, false, false] := by simpa [siteLine] using valid_evs h
  have hA : Valid (.cup 1 true :: evs T) [true, false] := by simpa [Valid, insert2] using hT
  have hL : Valid (.cup 1 true :: .cup 2 true :: .cross 0 false ::
      evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) T)) [true, false] := by
    simpa [Valid, insert2, SlicedTangle.swapAt] using (mate_doubleWord_siteLine h).1
  rw [zv_cup_closeV _ _ (mate_eq_of_valid_pair hA).1,
    zv_cup_closeV _ _ (mate_eq_of_valid_pair (valid_curlEvs true hL)).1]
  refine closeV_congr 0 true fun X => ?_
  change zv j α _ [(X, true), (X, false)] = zv j α _ [(X, true), (X, false)]
  refine Eq.trans ?_ ((zv_curlEvs hL true X).trans ((pullW_congr (isPath_kink X true)
    (zv_site_absorb hj hα h hup hJ X)).trans
      (zv_curlEvs (valid_curlEvs false hA) true X).symm)).symm
  let P := PUnit.{u + 1} ⊕ PUnit.{u + 1}
  let i : TangleEnd P := (.inr ⟨⟩, true)
  let z : List (Slice P (NoCoupon P)) := ⟨[i], .cup (.inl ⟨⟩, true), [i.flip]⟩ :: T
  have hz : IsPath [i, i.flip] z [] := ⟨rfl, h⟩
  have hw := (wordIsotopic_curlWord_cancel (Coupon := NoCoupon P) i true).whisker [] [i.flip]
  obtain ⟨p, q, e⟩ := hw.appendRight hz
  have s := sim_of_equivalent (j := j) (α := α) hj e
  have hfit : ∀ A : List Ev, Valid A [true, false] → Fit (mate A) [(X, true), (X, false)] := by
    intro A hA n hn
    obtain ⟨a0, a1⟩ := mate_eq_of_valid_pair hA
    simp only [List.length_cons, List.length_nil] at hn
    interval_cases n
    · rw [a0]; rfl
    · rw [a1]; rfl
  have e₂ := s.zv_eq [(X, true), (X, false)] (by simp [i, TangleEnd.flip])
    (hfit _ (by simpa [i, TangleEnd.flip] using s.left))
  simpa [z, i, evs, evOf, curlWord, curlEvs, Slice.whisker, TangleEnd.flip] using e₂.symm

end Lyubashenko.Contraction
