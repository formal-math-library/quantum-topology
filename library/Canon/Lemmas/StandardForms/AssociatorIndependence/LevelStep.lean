/-
One level of a diagram carries the product of a twist from its upper cut to its lower cut.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.Label
import Canon.Lemmas.StandardForms.AssociatorIndependence.Transfer
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.StrandChord.AssociatorPull

/-!
# The product of a twist passes a level

Under a gluing in which the strands of the lower cut continue those of the upper cut, the value
of a level for the twisted associator, with the product of the upper word above it, is its value
for the associator with the product of the lower word below it.

* `StandardForms.AssociatorIndependence.Bundle.map_level`.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion Kontsevich
open Kontsevich.Level (Shape)

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The strand through a numbered point, read backwards. -/
noncomputable def back {n : ℕ} (e : ℕ → ι) (a : ι) : Option (Fin n) :=
  if h : ∃ q : Fin n, e q = a then some h.choose else none

omit [Fintype ι] in
/-- Reading backwards is the partial inverse of different strands. -/
theorem back_eq_some_iff {n : ℕ} {e : ℕ → ι} (he : Set.InjOn e (Set.Iio n)) (a : ι) (q : Fin n) :
    back e a = some q ↔ e q = a := by
  unfold back
  constructor
  · intro h
    split_ifs at h with hx
    exact Option.some.inj h ▸ hx.choose_spec
  · rintro rfl
    have hx : ∃ q' : Fin n, e q' = e q := ⟨q, rfl⟩
    rw [dif_pos hx]
    exact congrArg some (Fin.ext (he hx.choose.isLt q.isLt hx.choose_spec))

namespace Bundle

variable (P : Bundle R) {p : ι → κ × ℕ} {r : ι → Bool}
  (L : CompletedChordAlgebra R κ →ₗ[R] V)

/-- The product of a word passes from strands to the strands that continue them. -/
theorem map_mul_wordTree_of_joined (hp : Function.Injective p) {a b : ℕ → ι}
    (w : NonAssocWord Unit) (ha : Set.InjOn a (Set.Iio w.length))
    (hb : Set.InjOn b (Set.Iio w.length)) (hne : ∀ m < w.length, ∀ n < w.length, a m ≠ b n)
    (hj : ∀ q < w.length, Joined p r (a q) (b q)) (X : CompletedChordAlgebra R ι) :
    (L ∘ₗ glue R p r) (X * (P.wordTree (wordLabel a w)).val) =
      (L ∘ₗ glue R p r) ((P.wordTree (wordLabel b w)).val * X) := by
  rw [← P.wordTree_move_strands w a (back_eq_some_iff ha),
    ← P.wordTree_move_strands w b (back_eq_some_iff hb), val_pullU, val_pullU,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg L ?_
  exact glue_mul_pull_eq_pull_mul (e := fun q : Fin w.length => a q)
    (e' := fun q : Fin w.length => b q) hp (back_eq_some_iff ha) (back_eq_some_iff hb)
    (fun m n => hne m m.isLt n n.isLt) (fun m => hj m m.isLt) X _

/-- The value of a level on the strands of its upper cut. -/
noncomputable def placed [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) (l : Shape)
    (ea : ℕ → ι) : CompletedChordAlgebra R ι :=
  pull R (back ea) (Shape.value Φ l)

omit [Fintype ι] in
/-- A product followed below by a factor that passes a joint. -/
theorem map_slide {K : CompletedChordAlgebra R ι →ₗ[R] V}
    {G v v' G' G'' X Q : CompletedChordAlgebra R ι} (hv : G * v' = v * G')
    (hT : ∀ Z, K (Z * G') = K (G'' * Z)) (hQ : Commute G' Q) (hX : Commute G'' X)
    (hvG : Commute G'' v) : K (X * (G * v') * Q) = K (X * (v * G'') * Q) :=
  calc K (X * (G * v') * Q) = K (X * v * Q * G') := by
        rw [hv, ← mul_assoc X v G', mul_assoc (X * v) G' Q, hQ.eq, ← mul_assoc]
    _ = K (G'' * (X * v * Q)) := hT _
    _ = K (X * (v * G'') * Q) := by
        rw [← mul_assoc, (hX.mul_right hvG).eq, mul_assoc X v G'']

variable [Algebra ℚ R] {ea eb : ℕ → ι} {l : Shape}

/-- **A level.**  With the product of the upper word above the value for the twisted associator,
the lower word takes its place below the value for the associator. -/
theorem map_level (hp : Function.Injective p) (φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (ha : Set.InjOn ea (Set.Iio l.above.length)) (hb : Set.InjOn eb (Set.Iio l.below.length))
    (hab : ∀ m < l.above.length, ∀ n < l.below.length, ea m ≠ eb n)
    (hthru : ∀ m < l.above.length, ¬ l.IsCupEnd m → Joined p r (ea m) (eb (l.thru m)))
    (hcap : ∀ t i (hi : i < FreeMagma.length t), l = Shape.cap t i (hi := hi) →
      HasCap R (L ∘ₗ glue R p r) (eb i) (eb (i + 1)) ∨
        HasCap R (L ∘ₗ glue R p r) (eb (i + 1)) (eb i))
    (hcup : ∀ t i (hi : i < FreeMagma.length t), l = Shape.cup t i (hi := hi) →
      HasCup R (L ∘ₗ glue R p r) (ea i) (ea (i + 1)) ∨
        HasCup R (L ∘ₗ glue R p r) (ea (i + 1)) (ea i))
    (X Q : CompletedChordAlgebra R ι)
    (hQ : ∀ x, SupportedOn R (ea '' Set.Iio l.above.length) x → Commute x Q)
    (hX : ∀ x, SupportedOn R (eb '' Set.Iio l.below.length) x → Commute x X) :
    (L ∘ₗ glue R p r)
        (X * ((P.wordTree (wordLabel ea l.above)).val * placed (P.twisted φ).val l ea) * Q) =
      (L ∘ₗ glue R p r)
        (X * (placed φ.val l ea * (P.wordTree (wordLabel eb l.below)).val) * Q) := by
  have sup : ∀ (e : ℕ → ι) (w : NonAssocWord Unit) (S : Set ι), (∀ q < w.length, e q ∈ S) →
      SupportedOn R S (P.wordTree (wordLabel e w)).val := fun e w S h => by
    refine (P.supportedOn_wordTree _).mono fun c hc => ?_
    rw [wordSupp_wordLabel, Finset.mem_coe] at hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    exact h q (Finset.mem_range.1 hq)
  have supv : ∀ Φ, SupportedOn R (ea '' Set.Iio l.above.length)
      (placed (ι := ι) Φ l ea) := fun Φ =>
    (supportedOn_pull _ _).mono fun c hc => by
      by_contra h
      refine hc (dif_neg fun ⟨q, hq⟩ => h ⟨q, q.isLt, hq⟩)
  have hdisj : Disjoint (eb '' Set.Iio l.below.length) (ea '' Set.Iio l.above.length) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ ⟨m, hm, h⟩
    exact hab m hm n hn h
  have hvB : ∀ Φ x, SupportedOn R (eb '' Set.Iio l.below.length) x →
      Commute x (placed (ι := ι) Φ l ea) := fun Φ x hx =>
    commute_of_supportedOn_of_disjoint hdisj hx (supv Φ)
  have backPlace : ∀ a (q : Fin l.width), back ea a = some q ↔ ea q = a :=
    back_eq_some_iff ha
  cases l with
  | @move rev t i A B C hp' =>
    have hi : i < t.length := hp'
    obtain ⟨e1, e2⟩ := Shape.width_move rev t i A B C hi
    let skip : ℕ → ℕ := fun q => if q < i then q else q + (A.length + B.length + C.length) - 1
    set f : ℕ → ι := fun q => ea (skip q) with hf
    set Al := label (fun q => ea (i + q)) A with hAl
    set Bl := label (fun q => ea (i + (A.length + q))) B with hBl
    set Cl := label (fun q => ea (i + (A.length + (B.length + q)))) C with hCl
    have eR : wordLabel ea (NonAssocWord.substAt (Shape.rightWord A B C) t i) =
        NonAssocWord.substAt ((Al * (Bl * Cl) : FreeMagma ι) : NonAssocWord ι) (label f t) i := by
      have hlr : (Shape.rightWord A B C).length = A.length + (B.length + C.length) := rfl
      exact wordLabel_substAt ea f _ t hi fun q _ _ => by
        simp only [hf, skip, hlr, Nat.add_assoc]
    have eL : wordLabel ea (NonAssocWord.substAt (Shape.leftWord A B C) t i) =
        NonAssocWord.substAt ((Al * Bl * Cl : FreeMagma ι) : NonAssocWord ι) (label f t) i := by
      have hll : (Shape.leftWord A B C).length = A.length + B.length + C.length := rfl
      refine (wordLabel_substAt ea f _ t hi fun q _ _ => by simp only [hf, skip, hll]).trans ?_
      refine congrArg (fun w => NonAssocWord.substAt w (label f t) i) ?_
      show ((label _ A * label _ B * label _ C : FreeMagma ι) : NonAssocWord ι) = _
      refine congrArg (fun s : FreeMagma ι => (s : NonAssocWord ι)) ?_
      refine congrArg (_ * ·) (label_congr C fun q _ => congrArg ea ?_)
      show i + (A.length + B.length + q) = _
      omega
    have hinjA : ∀ m n, m + 1 < t.length + (A.length + B.length + C.length) →
        n + 1 < t.length + (A.length + B.length + C.length) → ea m = ea n → m = n :=
      fun m n hm hn h => ha (by simp; omega) (by simp; omega) h
    have hs : ∀ q, q < t.length →
        skip q + 1 < t.length + (A.length + B.length + C.length) := fun q hq => by
      have := A.length_pos
      simp only [skip]
      split_ifs <;> omega
    have hgood : Good (setLeaf (wordSupp ((Al * (Bl * Cl) : FreeMagma ι) : NonAssocWord ι))
        (label f t) i) ∧ Good (FreeMagma.map Sum.inl (Al * (Bl * Cl))) := by
      have he : Al * (Bl * Cl) = label (fun q => ea (i + q)) (A * (B * C)) := rfl
      have hl' : (A * (B * C)).length = A.length + (B.length + C.length) := rfl
      rw [he]
      refine ⟨(good_setLeaf t hi ?_ ?_).1, good_label _ ?_⟩
      · intro a ha' b hb' h
        simp at ha' hb'
        have := hinjA (skip a) (skip b) (hs a ha'.1) (hs b hb'.1) h
        simp only [skip] at this
        split_ifs at this <;> omega
      · intro q hq hne hmem
        rw [wordSupp_coe, supp_label] at hmem
        obtain ⟨m, hm, h⟩ := Finset.mem_image.1 hmem
        rw [Finset.mem_range] at hm
        have := hinjA (i + m) (skip q) (by omega) (hs q hq) h
        simp only [skip] at this
        split_ifs at this <;> omega
      · intro a ha' b hb' h
        simp at ha' hb'
        have := hinjA _ _ (by omega) (by omega) h
        omega
    have key := P.wordTree_move φ Al Bl Cl (label f t) (i := i)
      (by rw [length_label]; exact hi) hgood.1 hgood.2
    rw [← eR, ← eL] at key
    have hplace : ∀ ψ : (CompletedChordAlgebra R (Fin 3))ˣ,
        pullU R (back ea) (pullU R
          (Shape.cabling (n := (Shape.move rev t i A B C (hi := hp')).width)
          i A.length B.length C.length) ψ) =
        pullU R (sides₃ (supp (FreeMagma.map Sum.inl Al)) (supp (FreeMagma.map Sum.inl Bl))
          (supp (FreeMagma.map Sum.inl Cl))) ψ := fun ψ => by
      refine pullU_pullU_eq R _ _ _ (fun c => ?_) _
      rw [hAl, hBl, hCl, supp_label, supp_label, supp_label]
      cases hbk : (back ea c : Option (Fin (Shape.move rev t i A B C (hi := hp')).width)) with
      | none =>
        have hno : ∀ (k o : ℕ) (g : ℕ → ℕ), (∀ q < k, g q = o + q) →
            o + k + 1 ≤ t.length + (A.length + B.length + C.length) →
            c ∉ (Finset.range k).image (fun q => ea (g q)) := by
          intro k o g hg hk hmem
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hmem
          rw [Finset.mem_range] at hq
          have hw : g q < (Shape.move rev t i A B C (hi := hp')).above.length := by
            rw [hg q hq]; omega
          exact Option.some_ne_none _
            (((back_eq_some_iff ha (ea (g q)) ⟨g q, hw⟩).2 rfl).symm.trans hbk)
        unfold sides₃
        rw [if_neg (hno _ i (i + ·) (fun _ _ => rfl) (by omega)),
          if_neg (hno _ (i + A.length) (fun q => i + (A.length + q))
            (fun _ _ => (Nat.add_assoc ..).symm) (by omega)),
          if_neg (hno _ (i + A.length + B.length) (fun q => i + (A.length + (B.length + q)))
            (fun q _ => by omega) (by omega))]
        rfl
      | some q =>
        obtain rfl := (backPlace c q).1 hbk
        have hq : q.val < (Shape.move rev t i A B C (hi := hp')).above.length := q.isLt
        have hmem : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ x < k,
              g x + 1 < t.length + (A.length + B.length + C.length)) →
            (ea q.val ∈ (Finset.range k).image (fun x => ea (g x)) ↔ ∃ x < k, g x = q.val) := by
          intro k g hg
          rw [Finset.mem_image]
          simp only [Finset.mem_range]
          exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, hinjA _ _ (hg x hx) (by omega) h⟩,
            fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]⟩⟩
        rw [Option.bind_some]
        unfold sides₃ Shape.cabling
        rw [if_congr (hmem A.length (i + ·) (fun x hx => by omega)) rfl rfl,
          if_congr (hmem B.length (fun x => i + (A.length + x)) (fun x hx => by omega)) rfl rfl,
          if_congr (hmem C.length (fun x => i + (A.length + (B.length + x)))
            (fun x hx => by omega)) rfl rfl]
        by_cases c1 : q.val < i
        · rw [if_pos c1, if_neg (by rintro ⟨x, hx, h⟩; omega), if_neg (by rintro ⟨x, hx, h⟩; omega),
            if_neg (by rintro ⟨x, hx, h⟩; omega)]
        rw [if_neg c1]
        by_cases c2 : q.val < i + A.length
        · rw [if_pos c2, if_pos ⟨q.val - i, by omega, by omega⟩]
        rw [if_neg c2, if_neg (show ¬ ∃ x, x < A.length ∧ i + x = q.val by
          rintro ⟨x, hx, h⟩; omega)]
        by_cases c3 : q.val < i + A.length + B.length
        · rw [if_pos c3, if_pos ⟨q.val - i - A.length, by omega, by omega⟩]
        rw [if_neg c3, if_neg (show ¬ ∃ x, x < B.length ∧ i + (A.length + x) = q.val by
          rintro ⟨x, hx, h⟩; omega)]
        by_cases c4 : q.val < i + A.length + B.length + C.length
        · rw [if_pos c4, if_pos ⟨q.val - i - A.length - B.length, by omega, by omega⟩]
        rw [if_neg c4, if_neg (show ¬ ∃ x, x < C.length ∧
            i + (A.length + (B.length + x)) = q.val by rintro ⟨x, hx, h⟩; omega)]
    rw [← hplace, ← hplace] at key
    have hlen : (Shape.move rev t i A B C (hi := hp')).below.length =
        (Shape.move rev t i A B C (hi := hp')).above.length := by omega
    refine map_slide (G' := (P.wordTree (wordLabel ea
        (Shape.move rev t i A B C (hi := hp')).below)).val) ?_ ?_ ?_ ?_ ?_
    · cases rev
      · exact congrArg Units.val key
      · simp only [placed, Shape.value, if_true, Ring.inverse_unit]
        have key' := eq_mul_inv_of_mul_eq key
        exact congrArg Units.val (show P.wordTree (wordLabel ea
            (NonAssocWord.substAt (Shape.leftWord A B C) t i)) *
          pullU R (back ea) (pullU R (Shape.cabling i A.length B.length C.length)
            (P.twisted φ)⁻¹) = pullU R (back ea) (pullU R (Shape.cabling i A.length B.length
            C.length) φ⁻¹) * P.wordTree (wordLabel ea
            (NonAssocWord.substAt (Shape.rightWord A B C) t i)) by
          rw [map_inv, map_inv, map_inv, map_inv, key']
          group)
    · refine P.map_mul_wordTree_of_joined L hp _ (hlen ▸ ha) hb
        (fun m hm n hn => hab m (hlen ▸ hm) n hn) fun q hq => hthru q (hlen ▸ hq) id
    · exact hQ _ (sup _ _ _ fun q hq => ⟨q, hlen ▸ hq, rfl⟩)
    · exact hX _ (sup _ _ _ fun q hq => ⟨q, hq, rfl⟩)
    · exact hvB _ _ (sup _ _ _ fun q hq => ⟨q, hq, rfl⟩)
  | @crossing pos t i hp' =>
    have hi : i < t.length := hp'
    obtain ⟨e1, e2⟩ := Shape.width_crossing pos t i hi
    have hpl : Shape.pair.length = 2 := rfl
    let sw : ℕ → ℕ := fun q => if q = i then i + 1 else if q = i + 1 then i else q
    let skip : ℕ → ℕ := fun q => if q < i then q else q + 1
    set f : ℕ → ι := fun q => ea (skip q) with hf
    have eA : wordLabel ea (NonAssocWord.substAt Shape.pair t i) =
        NonAssocWord.substAt (pairWord (ea i) (ea (i + 1))) (label f t) i :=
      wordLabel_substAt ea f _ t hi fun q _ _ => by simp only [hf, skip, hpl]; rfl
    have eB : wordLabel (ea ∘ sw) (NonAssocWord.substAt Shape.pair t i) =
        NonAssocWord.substAt (pairWord (ea (i + 1)) (ea i)) (label f t) i := by
      refine (wordLabel_substAt (ea ∘ sw) f _ t hi fun q _ hne => ?_).trans ?_
      · simp only [hf, skip, sw, Function.comp_apply, hpl]
        exact congrArg ea (by split_ifs <;> omega)
      · refine congrArg (fun w => NonAssocWord.substAt w (label f t) i) ?_
        show pairWord (ea (sw (i + 0))) (ea (sw (i + 1))) = _
        simp [sw]
    have hne : ea i ≠ ea (i + 1) := fun h => by
      have := ha (show i ∈ Set.Iio _ by simp; omega) (show i + 1 ∈ Set.Iio _ by simp; omega) h
      omega
    have hgood : Good (setLeaf {ea i, ea (i + 1)} (label f t) i) := by
      refine (good_setLeaf t hi ?_ ?_).1
      · intro a ha' b hb' h
        simp at ha' hb'
        have := ha (show skip a ∈ Set.Iio _ by simp [skip]; split_ifs <;> omega)
          (show skip b ∈ Set.Iio _ by simp [skip]; split_ifs <;> omega) h
        simp only [skip] at this
        split_ifs at this <;> omega
      · intro q hq hne' hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;>
        · have := ha (show skip q ∈ Set.Iio _ by simp [skip]; split_ifs <;> omega)
            (show _ ∈ Set.Iio _ by simp; omega) h
          simp only [skip] at this
          split_ifs at this <;> omega
    have hi1 : i + 1 < (Shape.crossing pos t i (hi := hp')).width := by
      show i + 1 < (Shape.crossing pos t i (hi := hp')).above.length
      omega
    have hr : pullU R (back ea) (rMatrix R (⟨i, by omega⟩ :
        Fin (Shape.crossing pos t i (hi := hp')).width) ⟨i + 1, hi1⟩) =
        pullU R (pairOn (ea i) (ea (i + 1))) (rMatrix R (0 : Fin 2) 1) := by
      rw [pullU_rMatrix_of_filter R _ (a := ea i) (b := ea (i + 1)) (by simp) ?_ ?_,
        pullU_rMatrix_of_filter R _ (a := ea i) (b := ea (i + 1)) (by decide) ?_ ?_] <;>
        refine Finset.ext fun c => ?_ <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      · by_cases h : c = ea i <;> by_cases h' : c = ea (i + 1) <;> simp_all [pairOn]
      · by_cases h : c = ea i <;> by_cases h' : c = ea (i + 1) <;> simp_all [pairOn]
      · exact (back_eq_some_iff ha c _).trans eq_comm
      · exact (back_eq_some_iff ha c _).trans eq_comm
    set z : (CompletedChordAlgebra R (Fin 2))ˣ :=
      if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹ with hz
    have hzc : ∀ x, Commute z x := fun x => by
      have h1 : Commute (rMatrix R (0 : Fin 2) 1) x := Units.ext (commute_rMatrix R x.val)
      rw [hz]
      split_ifs
      · exact h1
      · exact h1.inv_left
    have hv : ∀ Φ : CompletedChordAlgebra R (Fin 3), placed (ι := ι) Φ
        (Shape.crossing pos t i (hi := hp')) ea =
        (pullU R (pairOn (ea i) (ea (i + 1))) z).val := fun Φ => by
      rw [placed, Shape.value, dif_pos hi1, ← val_pullU, hz]
      cases pos
      · simp only [Bool.false_eq_true, if_false, map_inv, hr]
      · simp only [if_true, hr]
    refine map_slide (G' := (P.wordTree (wordLabel (ea ∘ sw)
        (Shape.crossing pos t i (hi := hp')).below)).val) ?_ ?_ ?_ ?_ ?_
    · rw [hv, hv, ← Units.val_mul, ← Units.val_mul]
      refine congrArg Units.val ?_
      show P.wordTree (wordLabel ea (NonAssocWord.substAt Shape.pair t i)) * _ =
        _ * P.wordTree (wordLabel (ea ∘ sw) (NonAssocWord.substAt Shape.pair t i))
      rw [eA, eB, ← P.wordTree_exchange hne (by rw [length_label]; exact hi) hgood,
        (P.commute_wordTree_pair hne (by rw [length_label]; exact hi) hgood z hzc).eq]
    · have hsw : ∀ q, q < t.length + 1 → sw q < t.length + 1 := fun q hq => by
        simp only [sw]; split_ifs <;> omega
      refine P.map_mul_wordTree_of_joined L hp _ (fun a ha' b hb' h => ?_) hb
        (fun m hm n hn => hab (sw m) (e1.symm ▸ hsw m (e2 ▸ hm)) n hn) fun q hq => ?_
      · have := ha (show sw a ∈ Set.Iio _ from e1.symm ▸ hsw a (e2 ▸ ha'))
          (show sw b ∈ Set.Iio _ from e1.symm ▸ hsw b (e2 ▸ hb')) h
        simp only [sw] at this
        split_ifs at this <;> omega
      · have hj := hthru (sw q) (e1.symm ▸ hsw q (e2 ▸ hq)) id
        have : (Shape.crossing pos t i (hi := hp')).thru (sw q) = q := by
          simp only [Shape.thru, sw]
          split_ifs <;> omega
        rwa [this] at hj
    · refine hQ _ (sup _ _ _ fun q hq => ⟨sw q, ?_, rfl⟩)
      have : q < t.length + 1 := e2 ▸ hq
      simp only [Set.mem_Iio, sw]
      split_ifs <;> omega
    · exact hX _ (sup _ _ _ fun q hq => ⟨q, hq, rfl⟩)
    · exact hvB _ _ (sup _ _ _ fun q hq => ⟨q, hq, rfl⟩)
  | @cap t i hp' =>
    have hi : i < t.length := hp'
    obtain ⟨e1, e2⟩ := Shape.width_cap t i hi
    have hpl : Shape.pair.length = 2 := rfl
    let th : ℕ → ℕ := fun q => if q < i then q else q + 2
    set f : ℕ → ι := fun q => eb (if q < i then q else q + 1) with hf
    have eA : wordLabel (eb ∘ th) (NonAssocWord.substAt 1 t i) =
        NonAssocWord.substAt 1 (label f t) i :=
      wordLabel_substAt (eb ∘ th) f 1 t hi fun q _ hne => by
        simp only [hf, th, Function.comp_apply, NonAssocWord.length_one]
        exact congrArg eb (by split_ifs <;> omega)
    have eB : wordLabel eb (NonAssocWord.substAt Shape.pair t i) =
        NonAssocWord.substAt (pairWord (eb i) (eb (i + 1))) (label f t) i :=
      wordLabel_substAt eb f _ t hi fun q _ _ => by simp only [hf, hpl]; rfl
    have hne : eb i ≠ eb (i + 1) := fun h => by
      have := hb (show i ∈ Set.Iio _ by simp; omega) (show i + 1 ∈ Set.Iio _ by simp; omega) h
      omega
    have hgood : Good (setLeaf {eb i, eb (i + 1)} (label f t) i) := by
      refine (good_setLeaf t hi ?_ ?_).1
      · intro a ha' b hb' h
        simp at ha' hb'
        have := hb (show (if a < i then a else a + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega)
          (show (if b < i then b else b + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega) h
        split_ifs at this <;> omega
      · intro q hq hne' hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;>
        · have := hb (show (if q < i then q else q + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega)
            (show _ ∈ Set.Iio _ by simp; omega) h
          split_ifs at this <;> omega
    have hv : ∀ Φ : CompletedChordAlgebra R (Fin 3), placed (ι := ι) Φ
        (Shape.cap t i (hi := hp')) ea = 1 := fun _ => map_one _
    rw [hv, hv, mul_one, one_mul]
    have hGb : ∀ Z, (L ∘ₗ glue R p r) ((P.wordTree (wordLabel eb
          (Shape.cap t i (hi := hp')).below)).val * Z) =
        (L ∘ₗ glue R p r) ((P.wordTree (wordLabel (eb ∘ th)
          (Shape.cap t i (hi := hp')).above)).val * Z) := fun Z => by
      show (L ∘ₗ glue R p r) ((P.wordTree (wordLabel eb
          (NonAssocWord.substAt Shape.pair t i))).val * Z) =
        (L ∘ₗ glue R p r) ((P.wordTree (wordLabel (eb ∘ th) (NonAssocWord.substAt 1 t i))).val * Z)
      rw [eA, eB]
      rcases hcap t i hi rfl with h | h
      · exact P.map_wordTree_cap hne h (by rw [length_label]; exact hi) hgood Z
      · rw [P.wordTree_exchange hne (by rw [length_label]; exact hi) hgood]
        exact P.map_wordTree_cap hne.symm h (by rw [length_label]; exact hi)
          (by rwa [Finset.pair_comm]) Z
    have hth : ∀ q, q + 1 < t.length → th q < t.length + 1 := fun q hq => by
      simp only [th]; split_ifs <;> omega
    have hT := P.map_mul_wordTree_of_joined L hp (b := eb ∘ th)
      (Shape.cap t i (hi := hp')).above ha
      (fun a ha' b hb' h => by
        simp at ha' hb'
        have := hb (show th a ∈ Set.Iio _ by simp; have := hth a (by omega); omega)
          (show th b ∈ Set.Iio _ by simp; have := hth b (by omega); omega) h
        simp only [th] at this
        split_ifs at this <;> omega)
      (fun m hm n hn => hab m hm (th n) (by have := hth n (by omega); omega))
      (fun q hq => hthru q hq id)
    have cQ := hQ _ (sup ea (Shape.cap t i (hi := hp')).above _ fun q hq => ⟨q, hq, rfl⟩)
    have cX := hX _ (sup eb (Shape.cap t i (hi := hp')).below _ fun q hq => ⟨q, hq, rfl⟩)
    rw [mul_assoc X _ Q, cQ.eq, ← mul_assoc, hT, ← hGb, ← mul_assoc, cX.eq]
  | @cup t i hp' =>
    have hi : i < t.length := hp'
    obtain ⟨e1, e2⟩ := Shape.width_cup t i hi
    have hpl : Shape.pair.length = 2 := rfl
    let th : ℕ → ℕ := fun q => if q < i then q else q + 2
    set f : ℕ → ι := fun q => ea (if q < i then q else q + 1) with hf
    have eB : wordLabel (ea ∘ th) (NonAssocWord.substAt 1 t i) =
        NonAssocWord.substAt 1 (label f t) i :=
      wordLabel_substAt (ea ∘ th) f 1 t hi fun q _ hne => by
        simp only [hf, th, Function.comp_apply, NonAssocWord.length_one]
        exact congrArg ea (by split_ifs <;> omega)
    have eA : wordLabel ea (NonAssocWord.substAt Shape.pair t i) =
        NonAssocWord.substAt (pairWord (ea i) (ea (i + 1))) (label f t) i :=
      wordLabel_substAt ea f _ t hi fun q _ _ => by simp only [hf, hpl]; rfl
    have hne : ea i ≠ ea (i + 1) := fun h => by
      have := ha (show i ∈ Set.Iio _ by simp; omega) (show i + 1 ∈ Set.Iio _ by simp; omega) h
      omega
    have hgood : Good (setLeaf {ea i, ea (i + 1)} (label f t) i) := by
      refine (good_setLeaf t hi ?_ ?_).1
      · intro a ha' b hb' h
        simp at ha' hb'
        have := ha (show (if a < i then a else a + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega)
          (show (if b < i then b else b + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega) h
        split_ifs at this <;> omega
      · intro q hq hne' hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;>
        · have := ha (show (if q < i then q else q + 1) ∈ Set.Iio _ by simp; split_ifs <;> omega)
            (show _ ∈ Set.Iio _ by simp; omega) h
          split_ifs at this <;> omega
    have hv : ∀ Φ : CompletedChordAlgebra R (Fin 3), placed (ι := ι) Φ
        (Shape.cup t i (hi := hp')) ea = 1 := fun _ => map_one _
    rw [hv, hv, mul_one, one_mul]
    have hGa : ∀ Z, (L ∘ₗ glue R p r) (Z * (P.wordTree (wordLabel ea
          (Shape.cup t i (hi := hp')).above)).val) =
        (L ∘ₗ glue R p r) (Z * (P.wordTree (wordLabel (ea ∘ th)
          (Shape.cup t i (hi := hp')).below)).val) := fun Z => by
      show (L ∘ₗ glue R p r) (Z * (P.wordTree (wordLabel ea
          (NonAssocWord.substAt Shape.pair t i))).val) =
        (L ∘ₗ glue R p r) (Z * (P.wordTree (wordLabel (ea ∘ th) (NonAssocWord.substAt 1 t i))).val)
      rw [eA, eB]
      rcases hcup t i hi rfl with h | h
      · exact P.map_wordTree_cup hne h (by rw [length_label]; exact hi) hgood Z
      · rw [P.wordTree_exchange hne (by rw [length_label]; exact hi) hgood]
        exact P.map_wordTree_cup hne.symm h (by rw [length_label]; exact hi)
          (by rwa [Finset.pair_comm]) Z
    have hth : ∀ q, q + 1 < t.length → th q < t.length + 1 := fun q hq => by
      simp only [th]; split_ifs <;> omega
    have hT := P.map_mul_wordTree_of_joined L hp (a := ea ∘ th) (b := eb)
      (Shape.cup t i (hi := hp')).below
      (fun a ha' b hb' h => by
        simp at ha' hb'
        have := ha (show th a ∈ Set.Iio _ by simp; have := hth a (by omega); omega)
          (show th b ∈ Set.Iio _ by simp; have := hth b (by omega); omega) h
        simp only [th] at this
        split_ifs at this <;> omega)
      hb (fun m hm n hn => hab (th m) (by have := hth m (by omega); omega) n hn)
      (fun q hq => by
        have hq' : th q < (Shape.cup t i (hi := hp')).above.length := by
          have := hth q (by omega); omega
        have hj := hthru (th q) hq' (by simp only [Shape.IsCupEnd, th]; split_ifs <;> omega)
        have : (Shape.cup t i (hi := hp')).thru (th q) = q := by
          simp only [Shape.thru, th]
          split_ifs <;> omega
        rwa [this] at hj)
    have cQ := hQ _ (sup ea (Shape.cup t i (hi := hp')).above _ fun q hq => ⟨q, hq, rfl⟩)
    have cX := hX _ (sup eb (Shape.cup t i (hi := hp')).below _ fun q hq => ⟨q, hq, rfl⟩)
    rw [mul_assoc X _ Q, cQ.eq, ← mul_assoc, hGa, hT, ← mul_assoc, cX.eq]

end Bundle

end StandardForms.AssociatorIndependence
