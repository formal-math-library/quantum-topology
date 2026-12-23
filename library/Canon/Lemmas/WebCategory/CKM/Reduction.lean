/-
Every web between powers of 1⁺ is made from crossings and determinants.
-/
import Canon.Lemmas.WebCategory.CKM.Strands
import Canon.Lemmas.WebCategory.CKM.Words

/-!
# Webs between powers of `1⁺` are made from crossings and determinants

A web between two words is carried to powers of `1⁺` by the retractions of the words. For each
generating piece the result is made from split-merges of strands `1⁺` and the determinant pair,
and this property is kept by stacking, by strands beside, and by the relations.

* `Skein.CKM.Reduces`: the property.
* `Skein.CKM.reduces`: every web has it.
* `Skein.CKM.gen_webMor`: every web between powers of `1⁺` is made from the data.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n) (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)

/-- The combination carried to powers of `1⁺`. -/
def conjugate (x y : List (signature n).Colour) (m : (signature n).Diagram K) :
    (signature n).Diagram K :=
  fromWord K hn x * m * toWord K hn y

/-- The boundary words of the combination carried to powers of `1⁺`. -/
theorem conjugate_mem {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K x y) :
    conjugate hn x y m ∈ webSpan K (ones hn (wordCount x)) (ones hn (wordCount y)) :=
  mul_mem_cells (mul_mem_cells (fromWord_mem hn x) h) (toWord_mem hn y)

/-- A combination of diagrams of which the image between powers of `1⁺` is made from the data. -/
def Reduces (x y : List (signature n).Colour) (m : (signature n).Diagram K) : Prop :=
  ∃ h : m ∈ webSpan K x y,
    (detData v hn hv).Gen (webMor v hn (conjugate hn x y m) (conjugate_mem hn h))

variable {v hn hv}

/-- Webs that give the same morphism are made from the data together. -/
theorem gen_congr {a b : ℕ} {m m' : (signature n).Diagram K}
    (h : DiagEq (relations n v) (ones hn a) (ones hn b) m m')
    (hg : (detData v hn hv).Gen (webMor v hn m' h.mem_right)) :
    (detData v hn hv).Gen (webMor v hn m h.mem_left) :=
  webMor_congr h ▸ hg

/-- Equal boundary words. -/
theorem gen_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {m : (signature n).Diagram K}
    {h : m ∈ webSpan K (ones hn a) (ones hn b)} (h' : m ∈ webSpan K (ones hn a') (ones hn b'))
    (hg : (detData v hn hv).Gen (webMor v hn m h)) :
    (detData v hn hv).Gen (webMor v hn m h') := by
  subst ha hb; exact hg

/-- The split after the merge of `k` strands is made from the data. -/
theorem gen_mergeSplitOnes {k : ℕ} (hk : k ≤ n) :
    (detData v hn hv).Gen (webMor v hn (mergeSplitOnes n K k) (mergeSplitOnes_mem hn k)) := by
  rcases k with _ | j
  · refine .mem ?_
    have e : webMor v hn (mergeSplitOnes n K 0) (mergeSplitOnes_mem hn 0) = (strands v hn).one 0 :=
      Hom₂.mk_congr (by simp [mergeSplitOnes, mergeOnes, splitOnes])
    rw [e]
    exact (detData v hn hv).one_mem 0
  · obtain ⟨x, hx, -⟩ := exists_action_eq v hn hv j (by omega)
    exact .mem ⟨x, hx⟩

/-- The property is shared by combinations that give the same web. -/
theorem Reduces.congr {x y : List (signature n).Colour} {m m' : (signature n).Diagram K}
    (h : DiagEq (relations n v) x y m m') (hr : Reduces v hn hv x y m') :
    Reduces v hn hv x y m :=
  ⟨h.mem_left, gen_congr (((DiagEq.refl (fromWord_mem hn x)).mul h).mul
    (DiagEq.refl (toWord_mem hn y))) hr.2⟩

/-- Equal combinations. -/
theorem Reduces.of_eq {x y : List (signature n).Colour} {m m' : (signature n).Diagram K}
    (h : m ∈ webSpan K x y) (e : m = m') (hr : Reduces v hn hv x y m') : Reduces v hn hv x y m :=
  hr.congr (DiagEq.of_eq h e)

/-- Stacking keeps the property. -/
theorem Reduces.mul {x y z : List (signature n).Colour} {m m' : (signature n).Diagram K}
    (h : Reduces v hn hv x y m) (h' : Reduces v hn hv y z m') :
    Reduces v hn hv x z (m * m') := by
  obtain ⟨h, hg⟩ := h
  obtain ⟨h', hg'⟩ := h'
  obtain ⟨r, hr, hy⟩ := exists_toWord_fromWord v hn hv y
  refine ⟨mul_mem_cells h h', ?_⟩
  have e := ((((DiagEq.refl (fromWord_mem (K := K) hn x)).mul (DiagEq.refl h)).mul hy).mul
    (DiagEq.refl (mul_mem_cells h' (toWord_mem hn z)))).smul r⁻¹
  have e1 : DiagEq (relations n v) (ones hn (wordCount x)) (ones hn (wordCount z))
      (conjugate hn x z (m * m')) (r⁻¹ • (conjugate hn x y m * conjugate hn y z m')) := by
    refine (DiagEq.of_eq (conjugate_mem hn (mul_mem_cells h h')) ?_).trans
      (e.symm.trans (DiagEq.of_eq e.mem_left ?_))
    · simp [conjugate, smul_smul, inv_mul_cancel₀ hr, mul_assoc]
    · simp [conjugate, mul_assoc]
  refine gen_congr e1 ?_
  rw [← smul_webMor r⁻¹ (mul_mem_cells (conjugate_mem hn h) (conjugate_mem hn h')),
    ← comp_webMor]
  exact (hg.comp hg').smul _

/-- Multiples keep the property. -/
theorem Reduces.smul {x y : List (signature n).Colour} {m : (signature n).Diagram K} (r : K)
    (h : Reduces v hn hv x y m) : Reduces v hn hv x y (r • m) := by
  obtain ⟨h, hg⟩ := h
  refine ⟨Submodule.smul_mem _ r h, ?_⟩
  have e : webMor v hn (conjugate hn x y (r • m))
      (conjugate_mem hn (Submodule.smul_mem _ r h)) =
        r • webMor v hn (conjugate hn x y m) (conjugate_mem hn h) := by
    rw [smul_webMor]
    exact Hom₂.mk_congr (by simp [conjugate])
  rw [e]
  exact hg.smul r

/-- Sums keep the property. -/
theorem Reduces.add {x y : List (signature n).Colour} {m m' : (signature n).Diagram K}
    (h : Reduces v hn hv x y m) (h' : Reduces v hn hv x y m') :
    Reduces v hn hv x y (m + m') := by
  obtain ⟨h, hg⟩ := h
  obtain ⟨h', hg'⟩ := h'
  refine ⟨add_mem h h', ?_⟩
  have e : webMor v hn (conjugate hn x y (m + m')) (conjugate_mem hn (add_mem h h')) =
      webMor v hn (conjugate hn x y m) (conjugate_mem hn h) +
        webMor v hn (conjugate hn x y m') (conjugate_mem hn h') :=
    Hom₂.mk_congr (by simp [conjugate, mul_add, add_mul])
  rw [e]
  exact hg.add hg'

/-- The zero combination has the property. -/
theorem reduces_zero (x y : List (signature n).Colour) : Reduces v hn hv x y 0 := by
  refine ⟨zero_mem _, ?_⟩
  have e : webMor v hn (conjugate hn x y 0) (conjugate_mem hn (zero_mem _)) = 0 :=
    Hom₂.mk_congr (by simp [conjugate])
  rw [e]
  exact .zero _ _

/-- Strands on the right keep the property. -/
theorem Reduces.whisk_right {x y w : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : Reduces v hn hv x y m) (hw : Reduces v hn hv w w 1) :
    Reduces v hn hv (x ++ w) (y ++ w) (whisk K [] w m) := by
  obtain ⟨h, hg⟩ := h
  obtain ⟨h1, hgw⟩ := hw
  have hm : whisk K [] w m ∈ webSpan K (x ++ w) (y ++ w) := whisk_mem [] w h rfl rfl
  refine ⟨hm, ?_⟩
  have hl : whisk K (ones hn (wordCount x)) [] (fromWord K hn w) ∈
      webSpan K (ones hn (wordCount x + wordCount w)) (ones hn (wordCount x) ++ w) :=
    whisk_mem _ [] (fromWord_mem hn w) (by rw [List.append_nil, ones_add]) (List.append_nil _)
  have e := (DiagEq.refl (rel := relations n v) hl).mul
    (diagEq_exchange (rel := relations n v) (toWord_mem (K := K) hn w) (conjugate_mem hn h))
  have e1 : DiagEq (relations n v) (ones hn (wordCount x + wordCount w))
      (ones hn (wordCount y + wordCount w)) (conjugate hn (x ++ w) (y ++ w) (whisk K [] w m))
      (whisk K (ones hn (wordCount x)) [] (conjugate hn w w 1) *
        whisk K [] (ones hn (wordCount w)) (conjugate hn x y m)) := by
    refine (DiagEq.of_eq ?_ ?_).trans ((e.cast rfl (ones_add hn _ _).symm).trans
      (DiagEq.of_eq (e.cast rfl (ones_add hn _ _).symm).mem_right ?_))
    · simpa only [wordCount_append] using conjugate_mem (K := K) hn hm
    · simp [conjugate, fromWord_append, toWord_append, map_mul, mul_assoc]
    · simp [conjugate, map_mul, mul_assoc]
  have hg1 := hgw.left_whisker (wordCount x)
  rw [one_tens_webMor] at hg1
  have hg2 := hg.whisker (wordCount w)
  rw [tens_one_webMor] at hg2
  have hg3 := hg1.comp hg2
  rw [comp_webMor] at hg3
  exact gen_cast (wordCount_append x w).symm (wordCount_append y w).symm _ (gen_congr e1 hg3)

/-- Strands on the left keep the property. -/
theorem Reduces.whisk_left {x y u : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : Reduces v hn hv x y m) (hu : Reduces v hn hv u u 1) :
    Reduces v hn hv (u ++ x) (u ++ y) (whisk K u [] m) := by
  obtain ⟨h, hg⟩ := h
  obtain ⟨h1, hgu⟩ := hu
  have hm : whisk K u [] m ∈ webSpan K (u ++ x) (u ++ y) :=
    whisk_mem u [] h (List.append_nil _) (List.append_nil _)
  refine ⟨hm, ?_⟩
  have hl : whisk K (ones hn (wordCount u)) [] (fromWord K hn x) ∈
      webSpan K (ones hn (wordCount u + wordCount x)) (ones hn (wordCount u) ++ x) :=
    whisk_mem _ [] (fromWord_mem hn x) (by rw [List.append_nil, ones_add]) (List.append_nil _)
  have hr : whisk K [] y (toWord K hn u) * whisk K (ones hn (wordCount u)) [] (toWord K hn y) ∈
      webSpan K (u ++ y) (ones hn (wordCount u + wordCount y)) :=
    mul_mem_cells (whisk_mem [] y (toWord_mem hn u) rfl rfl)
      (whisk_mem _ [] (toWord_mem hn y) (by simp) (by rw [List.append_nil, ones_add]))
  have e := ((DiagEq.refl (rel := relations n v) hl).mul
    (diagEq_exchange (rel := relations n v) h (fromWord_mem (K := K) hn u))).mul
      (DiagEq.refl (rel := relations n v) hr)
  have hl2 : whisk K (ones hn (wordCount u)) [] (fromWord K hn x * m) ∈
      webSpan K (ones hn (wordCount u + wordCount x)) (ones hn (wordCount u) ++ y) :=
    whisk_mem _ [] (mul_mem_cells (fromWord_mem hn x) h) (by rw [List.append_nil, ones_add])
      (List.append_nil _)
  have e' := (DiagEq.refl (rel := relations n v) hl2).mul
    (diagEq_exchange (rel := relations n v) (toWord_mem (K := K) hn y) (conjugate_mem hn h1))
  have e1 : DiagEq (relations n v) (ones hn (wordCount u + wordCount x))
      (ones hn (wordCount u + wordCount y)) (conjugate hn (u ++ x) (u ++ y) (whisk K u [] m))
      (whisk K (ones hn (wordCount u)) [] (conjugate hn x y m) *
        whisk K [] (ones hn (wordCount y)) (conjugate hn u u 1)) := by
    refine (DiagEq.of_eq ?_ ?_).trans (e.trans ((DiagEq.of_eq e.mem_right ?_).trans
      ((e'.cast rfl (ones_add hn _ _).symm).trans
        (DiagEq.of_eq (e'.cast rfl (ones_add hn _ _).symm).mem_right ?_))))
    · simpa only [wordCount_append] using conjugate_mem (K := K) hn hm
    · simp [conjugate, fromWord_append, toWord_append, mul_assoc]
    · simp [conjugate, map_mul, mul_assoc]
    · simp [conjugate, map_mul, mul_assoc]
  have hg1 := hg.left_whisker (wordCount u)
  rw [one_tens_webMor] at hg1
  have hg2 := hgu.whisker (wordCount y)
  rw [tens_one_webMor] at hg2
  have hg3 := hg1.comp hg2
  rw [comp_webMor] at hg3
  exact gen_cast (wordCount_append u x).symm (wordCount_append u y).symm _ (gen_congr e1 hg3)

/-- The straight strand of one colour has the property. -/
theorem reduces_one_singleton (c : (signature n).Colour) : Reduces v hn hv [c] [c] 1 := by
  refine ⟨one_mem_webSpan rfl, gen_cast (Nat.add_zero _).symm (Nat.add_zero _).symm _
    (?_ : (detData v hn hv).Gen (webMor v hn (conjugate hn [c] [c] 1)
      (a := colourCount c) (b := colourCount c) (by
        simpa [wordCount] using conjugate_mem (K := K) hn (one_mem_webSpan (x := [c]) rfl))))⟩
  have hc := mul_mem_cells (fromOne_mem (K := K) hn c) (toOne_mem (K := K) hn c)
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine gen_congr (DiagEq.of_eq ?_ ?_) (gen_cast (colourCount_upward k).symm
      (colourCount_upward k).symm ?_ (gen_mergeSplitOnes k.2.2.le))
    · simpa [conjugate] using hc
    · simp [conjugate, mergeSplitOnes]
    · simpa [mergeSplitOnes] using hc
  · have h1 := tag_cotag (K := K) v k.compl
    rw [k.compl_compl] at h1
    have hm := mergeOnes_mem (K := K) hn k.compl.1
    have hs := splitOnes_mem (K := K) hn k.compl.1
    rw [strand_of_mem k.compl.2] at hm hs
    have e := ((DiagEq.refl (rel := relations n v) hm).mul h1).mul
      (DiagEq.refl (rel := relations n v) hs)
    have e' : DiagEq (relations n v) (ones hn (colourCount (downward k)))
        (ones hn (colourCount (downward k))) (conjugate hn [downward k] [downward k] 1)
        (mergeSplitOnes n K k.compl.1) := by
      refine (DiagEq.of_eq (by simpa [conjugate] using hc) ?_).trans
        ((e.cast (by rw [colourCount_downward]) (by rw [colourCount_downward])).trans
          (DiagEq.of_eq (by simpa using e.mem_right) ?_))
      · simp [conjugate, mul_assoc]
      · simp [mergeSplitOnes]
    exact gen_congr e' (gen_cast (colourCount_downward k).symm (colourCount_downward k).symm _
      (gen_mergeSplitOnes k.compl.2.2.le))

/-- Straight strands have the property. -/
theorem reduces_one : ∀ x : List (signature n).Colour, Reduces v hn hv x x 1
  | [] => by
    refine ⟨one_mem_webSpan rfl, .mem ?_⟩
    have e : webMor v hn (conjugate hn [] [] 1) (conjugate_mem hn (one_mem_webSpan rfl)) =
        (strands v hn).one 0 := Hom₂.mk_congr (by simp [conjugate, toWord, fromWord])
    rw [e]
    exact (detData v hn hv).one_mem 0
  | c :: w => ((reduces_one_singleton c).whisk_right (reduces_one w)).of_eq
      (one_mem_webSpan rfl) (map_one _).symm

/-- Strands on both sides keep the property. -/
theorem Reduces.whisk {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : Reduces v hn hv x y m) (u w : List (signature n).Colour) :
    Reduces v hn hv (u ++ x ++ w) (u ++ y ++ w) (PresentedBicategory.whisk K u w m) := by
  have h' := (h.whisk_left (reduces_one u)).whisk_right (reduces_one w)
  refine h'.of_eq (whisk_mem u w h.1 rfl rfl) ?_
  simp [whisk_whisk]

/-- The inclusion of two upward strands after their split is the split into ones. -/
theorem splitWeb_toWord (k l : Label n) (h : k.1 + l.1 ≤ n) :
    DiagEq (relations n v) (strand n (k.1 + l.1)) (ones hn (k.1 + l.1))
      (splitWeb K k.1 l.1 * toWord K hn [upward k, upward l]) (splitOnes n K (k.1 + l.1)) := by
  have hk := splitOnes_mem (K := K) hn k.1
  have hl := splitOnes_mem (K := K) hn l.1
  rw [strand_of_mem k.2] at hk
  rw [strand_of_mem l.2] at hl
  have hs := splitWeb_mem (n := n) (K := K) k.1 l.1
  rw [strand_of_mem k.2, strand_of_mem l.2] at hs
  have e := (DiagEq.refl (rel := relations n v) hs).mul
    ((diagEq_exchange (rel := relations n v) hl hk).cast rfl (ones_add hn _ _).symm)
  have e2 := (splitOnes_add v hn k.1 l.1 h (K := K)).symm
  rw [strand_of_mem k.2] at e2
  refine ((DiagEq.of_eq ?_ ?_).trans e).trans e2
  · exact mul_mem_cells hs (by simpa [wordCount] using toWord_mem (K := K) hn [upward k, upward l])
  · simp [toWord]

/-- The merge of two upward strands after the projection to them is the merge of ones. -/
theorem fromWord_mergeWeb (k l : Label n) (h : k.1 + l.1 ≤ n) :
    DiagEq (relations n v) (ones hn (k.1 + l.1)) (strand n (k.1 + l.1))
      (fromWord K hn [upward k, upward l] * mergeWeb K k.1 l.1) (mergeOnes n K (k.1 + l.1)) := by
  have hk := mergeOnes_mem (K := K) hn k.1
  have hl := mergeOnes_mem (K := K) hn l.1
  rw [strand_of_mem k.2] at hk
  rw [strand_of_mem l.2] at hl
  have hs := mergeWeb_mem (n := n) (K := K) k.1 l.1
  rw [strand_of_mem k.2, strand_of_mem l.2] at hs
  have e := ((diagEq_exchange (rel := relations n v) hl hk).symm.cast (ones_add hn _ _).symm
    rfl).mul (DiagEq.refl (rel := relations n v) hs)
  have e2 := (mergeOnes_add v hn k.1 l.1 h (K := K)).symm
  rw [strand_of_mem k.2] at e2
  refine ((DiagEq.of_eq ?_ ?_).trans e).trans e2
  · exact mul_mem_cells (by simpa [wordCount] using fromWord_mem (K := K) hn [upward k, upward l]) hs
  · simp [fromWord, mul_assoc]

/-- A combination from the empty word that becomes a multiple of the split into `n` ones. -/
theorem reduces_of_splitOnes {w : List (signature n).Colour} {m : (signature n).Diagram K}
    (hw : wordCount w = n) (hm : m ∈ webSpan K [] w) {r : K}
    (h : DiagEq (relations n v) [] (ones hn n) (m * toWord K hn w) (r • splitOnes n K n)) :
    Reduces v hn hv [] w m := by
  refine ⟨hm, gen_cast rfl hw.symm _ (gen_congr (a := 0) (b := n)
    ((DiagEq.of_eq (by simpa [wordCount, hw] using conjugate_mem (K := K) hn hm)
      (show conjugate hn [] w m = m * toWord K hn w by simp [conjugate, fromWord])).trans h) ?_)⟩
  rw [← smul_webMor r (splitOnes_mem_top hn)]
  exact (detData v hn hv).gen_C.smul r

/-- A combination to the empty word that becomes a multiple of the merge of `n` ones. -/
theorem reduces_of_mergeOnes {w : List (signature n).Colour} {m : (signature n).Diagram K}
    (hw : wordCount w = n) (hm : m ∈ webSpan K w []) {r : K}
    (h : DiagEq (relations n v) (ones hn n) [] (fromWord K hn w * m) (r • mergeOnes n K n)) :
    Reduces v hn hv w [] m := by
  refine ⟨hm, gen_cast hw.symm rfl _ (gen_congr (a := n) (b := 0)
    ((DiagEq.of_eq (by simpa [wordCount, hw] using conjugate_mem (K := K) hn hm)
      (show conjugate hn w [] m = fromWord K hn w * m by simp [conjugate, toWord])).trans h) ?_)⟩
  rw [← smul_webMor r (mergeOnes_mem_top hn)]
  exact (detData v hn hv).gen_D.smul r

end Skein.CKM
