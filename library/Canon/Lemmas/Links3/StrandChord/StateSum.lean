/-
State sums of chord diagrams on strands with values in a tensor power of an algebra.
-/
import Canon.Lemmas.StrandChord.RawFourTerm
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.PiTensorProduct

/-!
# State sums of chord diagrams on strands

Let `β` be a finite family of elements of an algebra `A`.  A state of a set of chords on strands
gives a member of the family to every chord; its value is the tensor of the products, strand by
strand and from the top to the bottom, of the members at the end points.  The sum of the values
over all states does not change when the end points are moved without changing their order, it is
multiplicative for stacking, and it respects the four-term relations when the tensor `∑ β k ⊗ β k`
commutes with the family in the sense of `IsInvariantFamily`.
-/

noncomputable section

namespace Published3.strandLieWeight

open StrandChord StrandChord.Diagram
open scoped TensorProduct

section Labels

variable {ι κ A : Type*} [DecidableEq ι]

/-- The labels `m`, with the label `a` put at both ends of the chord `c`. -/
def put (c : Sym2 (ι × ℕ)) (a : A) (m : ι × ℕ → A) (p : ι × ℕ) : A := if p ∈ c then a else m p

open Classical in
/-- The labels of a state `σ` of the chords `T`: each end point of a chord has the label of the
chord, and the other points keep their label `m`. -/
def label (β : κ → A) (T : Finset (Sym2 (ι × ℕ))) (σ : T → κ) (m : ι × ℕ → A) (p : ι × ℕ) : A :=
  if h : ∃ c : T, p ∈ c.1 then β (σ h.choose) else m p

theorem label_eq {β : κ → A} {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {σ : T → κ}
    {m : ι × ℕ → A} {p : ι × ℕ} {c : Sym2 (ι × ℕ)} (hc : c ∈ T) (hp : p ∈ c) :
    label β T σ m p = β (σ ⟨c, hc⟩) := by
  unfold label
  have h : ∃ c : T, p ∈ c.1 := ⟨⟨c, hc⟩, hp⟩
  rw [dif_pos h]
  congr 2
  exact Subtype.ext (hT.eq_of_mem h.choose.2 hc h.choose_spec hp)

theorem label_eq_of_notMem {β : κ → A} {T : Finset (Sym2 (ι × ℕ))} {σ : T → κ}
    {m : ι × ℕ → A} {p : ι × ℕ} (hp : p ∉ Raw.points T) : label β T σ m p = m p := by
  unfold label
  rw [dif_neg]
  rintro ⟨⟨c, hc⟩, h⟩
  exact hp (Raw.mem_points.2 ⟨c, hc, h⟩)

end Labels

variable {ι κ A : Type*} (K : Type*) [CommRing K] [Ring A] [Algebra K A]

/-- The tensor of the products of labels `m (i, h)` on each strand `i`, from the height `n i - 1`
at the top to the height `0` at the bottom. -/
def word (n : ι → ℕ) (m : ι × ℕ → A) : ⨂[K] _ : ι, A :=
  ⨂ₜ[K] i, ((List.range (n i)).reverse.map fun h => m (i, h)).prod

/-- The value of labels that are all `1`. -/
theorem word_one (n : ι → ℕ) : word K n (1 : ι × ℕ → A) = 1 := by
  unfold word
  rw [PiTensorProduct.one_def]
  exact congrArg _ (funext fun i => by simp)

variable [DecidableEq ι] [Fintype κ]

/-- The sum over the states of the chords `T` of the values of their labels. -/
def stateSum (β : κ → A) (T : Finset (Sym2 (ι × ℕ))) (n : ι → ℕ) (m : ι × ℕ → A) :
    ⨂[K] _ : ι, A :=
  ∑ σ : T → κ, word K n (label β T σ m)

variable {K}

theorem stateSum_empty (β : κ → A) (n : ι → ℕ) (m : ι × ℕ → A) :
    stateSum K β ∅ n m = word K n m := by
  unfold stateSum
  rw [Fintype.sum_unique]
  refine congrArg (word K n) (funext fun p => label_eq_of_notMem ?_)
  simp [Raw.points]

/-- A state of one more chord gives a member of the family to this chord. -/
theorem stateSum_insert (β : κ → A) {T : Finset (Sym2 (ι × ℕ))} {c : Sym2 (ι × ℕ)}
    (hv : Raw.IsValid (insert c T)) (hc : c ∉ T) (n : ι → ℕ) (m : ι × ℕ → A) :
    stateSum K β (insert c T) n m = ∑ k, stateSum K β T n (put c (β k) m) := by
  classical
  have hT : Raw.IsValid T := ⟨fun d hd => hv.1 d (Finset.mem_insert_of_mem hd),
    fun d hd d' hd' => hv.2 d (Finset.mem_insert_of_mem hd) d' (Finset.mem_insert_of_mem hd')⟩
  have hcT : ∀ p ∈ c, p ∉ Raw.points T := by
    intro p hp hpT
    obtain ⟨d, hd, hpd⟩ := Raw.mem_points.1 hpT
    exact hc (hv.eq_of_mem (Finset.mem_insert_self c T) (Finset.mem_insert_of_mem hd) hp hpd ▸ hd)
  unfold stateSum
  rw [← Fintype.sum_prod_type']
  let e : (↥(insert c T) → κ) ≃ κ × (T → κ) :=
    ((Finset.subtypeInsertEquivOption hc).arrowCongr (Equiv.refl κ)).trans
      (Equiv.piOptionEquivProd (β := fun _ => κ))
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  congr 1
  funext p
  have h1 : (e σ).1 = σ ⟨c, Finset.mem_insert_self c T⟩ := rfl
  have h2 : ∀ d : T, (e σ).2 d = σ ⟨d.1, Finset.mem_insert_of_mem d.2⟩ := fun d => rfl
  by_cases hp : p ∈ c
  · rw [label_eq hv (Finset.mem_insert_self c T) hp, label_eq_of_notMem (hcT p hp), h1, put,
      if_pos hp]
  · by_cases hpT : p ∈ Raw.points T
    · obtain ⟨d, hd, hpd⟩ := Raw.mem_points.1 hpT
      rw [label_eq hv (Finset.mem_insert_of_mem hd) hpd, label_eq hT hd hpd, h2]
    · rw [label_eq_of_notMem hpT, put, if_neg hp, label_eq_of_notMem]
      rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset]
      exact fun h => h.elim hp hpT

/-- The value of labels depends only on the order of the points with a label other than `1`. -/
theorem word_eq {n n' : ι → ℕ} {m m' : ι × ℕ → A} {P : Finset (ι × ℕ)} {ρ : ι × ℕ → ι × ℕ}
    (hρ : ∀ p, (ρ p).1 = p.1) (hlt : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p.2 < q.2 → (ρ p).2 < (ρ q).2)
    (hn : ∀ p ∈ P, p.2 < n p.1) (hn' : ∀ p ∈ P, (ρ p).2 < n' p.1)
    (hm : ∀ p ∉ P, m p = 1) (hm' : ∀ p ∉ P.image ρ, m' p = 1) (h : ∀ p ∈ P, m' (ρ p) = m p) :
    word K n m = word K n' m' := by
  have hfilter : ∀ (l : List ℕ) (f : ℕ → A) (q : ℕ → Prop) [DecidablePred q],
      (∀ a, ¬ q a → f a = 1) → (l.map f).prod = ((l.filter q).map f).prod := by
    intro l f q _ hf
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : q a
      · simp [ha, ih]
      · simp [ha, ih, hf a ha]
  unfold word
  congr 1
  funext i
  rw [hfilter _ _ (fun h => (i, h) ∈ P) fun a ha => hm _ ha,
    hfilter _ _ (fun h => (i, h) ∈ P.image ρ) fun a ha => hm' _ ha]
  have hdec : ∀ k, (List.range k).reverse.Pairwise fun a b => b < a := fun k =>
    List.pairwise_reverse.2 List.pairwise_lt_range
  have h1 : ((List.range (n' i)).reverse.filter fun h => (i, h) ∈ P.image ρ).Pairwise
      fun a b => b < a := (hdec _).filter _
  have h2 : (((List.range (n i)).reverse.filter fun h => (i, h) ∈ P).map
      fun h => (ρ (i, h)).2).Pairwise fun a b => b < a := by
    rw [List.pairwise_map]
    refine ((hdec _).filter _).imp_of_mem fun {a b} ha hb hab => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hlt _ hb.2 _ ha.2 rfl hab
  have hlist : ((List.range (n' i)).reverse.filter fun h => (i, h) ∈ P.image ρ) =
      ((List.range (n i)).reverse.filter fun h => (i, h) ∈ P).map fun h => (ρ (i, h)).2 := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm) h1 h2 ?_
    refine (List.perm_ext_iff_of_nodup (h1.imp fun h => h.ne') (h2.imp fun h => h.ne')).2
      fun a => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, Finset.mem_image, List.mem_reverse,
      List.mem_range]
    constructor
    · rintro ⟨-, p, hp, hpa⟩
      have hi : p.1 = i := (hρ p).symm.trans (congrArg Prod.fst hpa)
      subst hi
      exact ⟨p.2, ⟨hn p hp, hp⟩, congrArg Prod.snd hpa⟩
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩
      exact ⟨hn' _ hk, _, hk, Prod.ext (hρ _) rfl⟩
  rw [hlist, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at ha
  have h3 : (i, (ρ (i, a)).2) = ρ (i, a) := Prod.ext (hρ (i, a)).symm rfl
  rw [Function.comp_apply, h3, h _ ha.2]

/-- The state sum depends only on the order of the end points. -/
theorem stateSum_image (β : κ → A) {n n' : ι → ℕ} {P : Finset (ι × ℕ)} {ρ : ι × ℕ → ι × ℕ}
    (hρ : ∀ p, (ρ p).1 = p.1) (hlt : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p.2 < q.2 → (ρ p).2 < (ρ q).2)
    (hn : ∀ p ∈ P, p.2 < n p.1) (hn' : ∀ p ∈ P, (ρ p).2 < n' p.1)
    {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (hTP : Raw.points T ⊆ P) {m m' : ι × ℕ → A}
    (hm : ∀ p ∉ P, m p = 1) (hm' : ∀ p ∉ P.image ρ, m' p = 1) (h : ∀ p ∈ P, m' (ρ p) = m p) :
    stateSum K β T n m = stateSum K β (T.image (Sym2.map ρ)) n' m' := by
  have hinj : Set.InjOn ρ (P : Set (ι × ℕ)) := by
    intro p hp q hq hpq
    have h1 : p.1 = q.1 := by rw [← hρ p, ← hρ q, hpq]
    rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact absurd (congrArg Prod.snd hpq) (hlt p hp q hq h1 h2).ne
    · exact Prod.ext h1 h2
    · exact absurd (congrArg Prod.snd hpq) (hlt q hq p hp h1.symm h2).ne'
  induction T using Finset.induction_on generalizing m m' with
  | empty => rw [stateSum_empty, Finset.image_empty, stateSum_empty, word_eq hρ hlt hn hn' hm hm' h]
  | insert c T hc ih =>
    have hT' : Raw.IsValid T := ⟨fun d hd => hT.1 d (Finset.mem_insert_of_mem hd),
      fun d hd d' hd' => hT.2 d (Finset.mem_insert_of_mem hd) d' (Finset.mem_insert_of_mem hd')⟩
    rw [Raw.points_insert] at hTP
    have hcP : ∀ p ∈ c, p ∈ P := fun p hp =>
      hTP (Finset.mem_union_left _ (Sym2.mem_toFinset.2 hp))
    have hv : Raw.IsValid ((insert c T).image (Sym2.map ρ)) :=
      hT.image (hinj.mono (by rw [Raw.points_insert]; exact_mod_cast hTP))
    have hc' : Sym2.map ρ c ∉ T.image (Sym2.map ρ) := by
      intro hmem
      obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 hmem
      refine hc (Raw.map_injOn (T := insert c T) (φ := ρ) (hinj.mono ?_)
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hd))
        (Finset.mem_coe.2 (Finset.mem_insert_self c T)) hdc ▸ hd)
      rw [Raw.points_insert]
      exact_mod_cast hTP
    rw [stateSum_insert β hT hc, Finset.image_insert, stateSum_insert β
      (by rwa [Finset.image_insert] at hv) hc']
    refine Finset.sum_congr rfl fun k _ => ih hT' (Finset.union_subset_right hTP) ?_ ?_ ?_
    · intro p hp
      rw [put, if_neg fun h => hp (hcP p h), hm p hp]
    · intro p hp
      rw [put, if_neg, hm' p hp]
      intro h
      obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 h
      exact hp (Finset.mem_image_of_mem ρ (hcP q hq))
    · intro p hp
      have hiff : ρ p ∈ Sym2.map ρ c ↔ p ∈ c := by
        rw [Sym2.mem_map]
        exact ⟨fun ⟨q, hq, hqp⟩ => hinj (hcP q hq) hp hqp ▸ hq, fun h => ⟨p, h, rfl⟩⟩
      simp only [put, hiff, h p hp]

/-- A part of a valid set of chords is valid. -/
theorem isValid_of_subset {S T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (h : S ⊆ T) :
    Raw.IsValid S :=
  ⟨fun c hc => hT.1 c (h hc), fun c hc d hd => hT.2 c (h hc) d (h hd)⟩

/-- The labels `m'` on top of the labels `m`, which take up the heights below `n i` on the
strand `i`. -/
def above (n : ι → ℕ) (m' m : ι × ℕ → A) (p : ι × ℕ) : A :=
  if p.2 < n p.1 then m p else m' (p.1, p.2 - n p.1)

omit [DecidableEq ι] in
/-- Labels on top of each other have the product of the values. -/
theorem word_above (n' n : ι → ℕ) (m' m : ι × ℕ → A) :
    word K (fun i => n' i + n i) (above n m' m) = word K n' m' * word K n m := by
  unfold word
  rw [PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  dsimp only
  rw [Pi.mul_apply, Nat.add_comm, List.range_add, List.reverse_append, List.map_append,
    List.prod_append, ← List.map_reverse, List.map_map]
  congr 2
  · refine List.map_congr_left fun h _ => ?_
    simp [above]
  · refine List.map_congr_left fun h hh => ?_
    rw [List.mem_reverse, List.mem_range] at hh
    simp [above, hh]

/-- The state sum of chords on top of other chords is the product of the two state sums. -/
theorem stateSum_above (β : κ → A) (n' n : ι → ℕ) {S T : Finset (Sym2 (ι × ℕ))}
    (hv : Raw.IsValid (S ∪ T.image (Sym2.map fun p => (p.1, p.2 + n p.1))))
    (hS : ∀ p ∈ Raw.points S, p.2 < n p.1) (hT : Raw.IsValid T) (m' m : ι × ℕ → A) :
    stateSum K β (S ∪ T.image (Sym2.map fun p => (p.1, p.2 + n p.1))) (fun i => n' i + n i)
      (above n m' m) = stateSum K β T n' m' * stateSum K β S n m := by
  set s : ι × ℕ → ι × ℕ := fun p => (p.1, p.2 + n p.1) with hs
  have hinj : Function.Injective s := by
    intro p q hpq
    obtain ⟨h1, h2⟩ : p.1 = q.1 ∧ p.2 + n p.1 = q.2 + n q.1 := Prod.mk.inj hpq
    exact Prod.ext h1 (by rw [h1] at h2; exact Nat.add_right_cancel h2)
  induction T using Finset.induction_on generalizing m' with
  | empty =>
    rw [Finset.image_empty, Finset.union_empty, stateSum_empty]
    replace hv : Raw.IsValid S := isValid_of_subset hv Finset.subset_union_left
    clear hT
    induction S using Finset.induction_on generalizing m with
    | empty => rw [stateSum_empty, stateSum_empty, word_above]
    | insert c S hc ih =>
      rw [stateSum_insert β hv hc, stateSum_insert β hv hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ih (fun p hp => hS p (by rw [Raw.points_insert]; exact Finset.mem_union_right _ hp)) _
        (isValid_of_subset hv (Finset.subset_insert c S))]
      congr 1
      funext p
      by_cases hp : p ∈ c
      · have h1 := hS p (Raw.mem_points.2 ⟨c, Finset.mem_insert_self c S, hp⟩)
        simp [put, above, hp, h1]
      · simp [put, above, hp]
  | insert c T hc ih =>
    have hc' : Sym2.map s c ∉ S ∪ T.image (Sym2.map s) := by
      intro h
      rcases Finset.mem_union.1 h with h | h
      · have hx := (Sym2.mem_map (f := s)).2 ⟨_, Sym2.out_fst_mem c, rfl⟩
        have := hS _ (Raw.mem_points.2 ⟨_, h, hx⟩)
        simp [hs] at this
      · obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 h
        exact hc (Sym2.map.injective hinj hdc ▸ hd)
    rw [Finset.image_insert, Finset.union_insert] at hv ⊢
    rw [stateSum_insert β hv hc', stateSum_insert β hT hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ih (isValid_of_subset hT (Finset.subset_insert c T)) _
      (isValid_of_subset hv (Finset.subset_insert _ _))]
    congr 1
    funext p
    by_cases hp : p.2 < n p.1
    · have h1 : p ∉ Sym2.map s c := by
        intro h
        obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 h
        simp [hs] at hp
      simp [put, above, hp, h1]
    · have h1 : s (p.1, p.2 - n p.1) = p := Prod.ext rfl (Nat.sub_add_cancel (not_lt.1 hp))
      have h2 : p ∈ Sym2.map s c ↔ (p.1, p.2 - n p.1) ∈ c := by
        conv_lhs => rw [← h1]
        rw [Sym2.mem_map]
        exact ⟨fun ⟨q, hq, hqp⟩ => hinj hqp ▸ hq, fun h => ⟨_, h, rfl⟩⟩
      simp only [put, above, hp, h2, if_false]

omit [DecidableEq ι] in
/-- The value of labels depends only on the product of the labels at two neighbouring heights. -/
theorem word_congr {n : ι → ℕ} {m m' : ι × ℕ → A} {i : ι} {h : ℕ} (hn : h + 1 < n i)
    (hm : ∀ p, p ≠ (i, h) → p ≠ (i, h + 1) → m p = m' p)
    (hi : m (i, h + 1) * m (i, h) = m' (i, h + 1) * m' (i, h)) : word K n m = word K n m' := by
  unfold word
  congr 1
  funext x
  by_cases hx : x = i
  · subst hx
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hn
    have hsplit : ∀ f : ℕ → A, ((List.range (n x)).reverse.map f).prod =
        (((List.range r).reverse.map fun k => f (h + 2 + k)).prod) * (f (h + 1) * f h) *
          ((List.range h).reverse.map f).prod := by
      intro f
      rw [hr, show h + 1 + r + 1 = h + 1 + 1 + r by omega, List.range_add, List.range_succ,
        List.range_succ]
      simp [← List.map_reverse, Function.comp_def, mul_assoc]
    rw [hsplit, hsplit, hi]
    congr 2
    · congr 1
      refine List.map_congr_left fun k _ => hm _ (fun e => ?_) fun e => ?_ <;>
        (replace e := congrArg Prod.snd e; dsimp only at e; omega)
    · refine List.map_congr_left fun k hk => ?_
      rw [List.mem_reverse, List.mem_range] at hk
      refine hm _ ?_ ?_ <;> simp <;> omega
  · congr 1
    refine List.map_congr_left fun k _ => hm _ ?_ ?_ <;> simp [hx]

/-- A label just below a point can be multiplied into the label of the point from the right. -/
theorem word_update_below {n : ι → ℕ} {m : ι × ℕ → A} {p : ι × ℕ} (hp : 0 < p.2)
    (hn : p.2 < n p.1) (hm : m (p.1, p.2 - 1) = 1) (a : A) :
    word K n (Function.update m (p.1, p.2 - 1) a) = word K n (Function.update m p (m p * a)) := by
  obtain ⟨i, h⟩ := p
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change word K n (Function.update m (i, h) a) = _
  refine word_congr (i := i) (h := h) hn (fun q h1 h2 => ?_) ?_
  · rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · have h1 : m (i, h) = 1 := hm
    simp [h1]

/-- A label just above a point can be multiplied into the label of the point from the left. -/
theorem word_update_above {n : ι → ℕ} {m : ι × ℕ → A} {p : ι × ℕ} (hn : p.2 + 1 < n p.1)
    (hm : m (p.1, p.2 + 1) = 1) (a : A) :
    word K n (Function.update m (p.1, p.2 + 1) a) = word K n (Function.update m p (a * m p)) := by
  obtain ⟨i, h⟩ := p
  refine word_congr (i := i) (h := h) hn (fun q h1 h2 => ?_) ?_
  · rw [Function.update_of_ne h2, Function.update_of_ne h1]
  · have h1 : m (i, h + 1) = 1 := hm
    simp [h1]

/-- The value of labels is linear in the label at each point. -/
theorem exists_word_update (n : ι → ℕ) (m : ι × ℕ → A) {p : ι × ℕ} (hp : p.2 < n p.1) :
    ∃ ℓ : A →ₗ[K] ⨂[K] _ : ι, A, ∀ a, word K n (Function.update m p a) = ℓ a := by
  obtain ⟨i, h⟩ := p
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hp
  refine ⟨(PiTensorProduct.tprod K).toLinearMap
    (fun x => ((List.range (n x)).reverse.map fun k => m (x, k)).prod) i ∘ₗ
      LinearMap.mulLeft K (((List.range r).reverse.map fun k => m (i, h + 1 + k)).prod) ∘ₗ
        LinearMap.mulRight K ((List.range h).reverse.map fun k => m (i, k)).prod, fun a => ?_⟩
  unfold word
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  congr 1
  funext x
  by_cases hx : x = i
  · subst hx
    rw [Function.update_self, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have hr' : n x = h + 1 + r := by simp only at hr; omega
    rw [hr', List.range_add, List.range_succ]
    simp only [List.reverse_append, List.map_append, List.prod_append, List.reverse_singleton,
      List.map_singleton, List.prod_singleton, Function.update_self, ← List.map_reverse,
      List.map_map]
    congr 2
    · refine List.map_congr_left fun k _ => ?_
      rw [Function.comp_apply, Function.update_of_ne]
      simp
      omega
    · congr 1
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_reverse, List.mem_range] at hk
      rw [Function.update_of_ne]
      simp
      omega
  · rw [Function.update_of_ne hx]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [Function.update_of_ne]
    simp [hx]

/-- The value of labels is bilinear in the labels at two different points. -/
theorem exists_word_update_update (n : ι → ℕ) (m : ι × ℕ → A) {p q : ι × ℕ} (hpq : p ≠ q)
    (hp : p.2 < n p.1) (hq : q.2 < n q.1) :
    ∃ F : A →ₗ[K] A →ₗ[K] ⨂[K] _ : ι, A,
      ∀ a b, word K n (Function.update (Function.update m p a) q b) = F a b := by
  choose f hf using fun a => exists_word_update (K := K) n (Function.update m p a) hq
  choose g hg using fun b => exists_word_update (K := K) n (Function.update m q b) hp
  have hfg : ∀ a b, f a b = g b a := fun a b => by
    rw [← hf, ← hg, Function.update_comm hpq]
  refine ⟨LinearMap.mk₂ K (fun a b => f a b) (fun a a' b => ?_) (fun c a b => ?_)
    (fun a b b' => map_add _ _ _) (fun c a b => map_smul _ _ _), fun a b => hf a b⟩
  · simp only [hfg, map_add]
  · simp only [hfg, map_smul]

/-- The invariance of the tensor `∑ k, β k ⊗ β k` of a family of elements of an algebra under the
commutators with the members of the family. -/
def IsInvariantFamily (K : Type*) [CommRing K] [Algebra K A] (β : κ → A) (M : Type*)
    [AddCommGroup M] [Module K M] : Prop :=
  ∀ (F : A →ₗ[K] A →ₗ[K] M) (j : κ),
    ∑ k, (F (β k * β j) (β k) + F (β k) (β k * β j)) =
      ∑ k, (F (β j * β k) (β k) + F (β k) (β j * β k))

/-- The state sums of an invariant family respect the four-term relations. -/
theorem stateSum_fourTerm {β : κ → A} (hβ : IsInvariantFamily K β (⨂[K] _ : ι, A))
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) (hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2)
    {P Q X : ι × ℕ} (hPQ : s(P, Q) ∈ S) (hX : X.2 % 4 = 0) {n : ι → ℕ} (hP : P.2 + 1 < n P.1)
    (hQ : Q.2 + 1 < n Q.1) :
    stateSum K β (insert s(X, (P.1, P.2 - 1)) S) n 1 +
        stateSum K β (insert s(X, (Q.1, Q.2 - 1)) S) n 1 =
      stateSum K β (insert s(X, (P.1, P.2 + 1)) S) n 1 +
        stateSum K β (insert s(X, (Q.1, Q.2 + 1)) S) n 1 := by
  have hPm := hmod P (Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_left P Q⟩)
  have hQm := hmod Q (Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_right P Q⟩)
  have hne : P ≠ Q := fun h => hS.1 _ hPQ (Sym2.mk_isDiag_iff.2 h)
  set S₀ := S.erase s(P, Q) with hS₀
  have hSins : insert s(P, Q) S₀ = S := Finset.insert_erase hPQ
  have hpts : ∀ z, z.2 % 4 ≠ 2 → z ∉ Raw.points S₀ := by
    intro z hz h
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 h
    exact hz (hmod z (Raw.mem_points.2 ⟨c, Finset.mem_of_mem_erase hc, hzc⟩))
  have hPQS₀ : ∀ z ∈ s(P, Q), z ∉ Raw.points S₀ := by
    intro z hz h
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 h
    exact Finset.ne_of_mem_erase hc (hS.eq_of_mem (Finset.mem_of_mem_erase hc) hPQ hzc hz)
  have expand : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      stateSum K β (insert s(X, Y) S) n 1 = ∑ j, ∑ σ : S₀ → κ, ∑ k,
        word K n (label β S₀ σ (put s(P, Q) (β k) (put s(X, Y) (β j) 1))) := by
    intro Y hY
    have hv := isValid_insert_of_mod hS hmod hX hY
    have hc : s(X, Y) ∉ S := fun h => by
      have := hmod X (Raw.mem_points.2 ⟨_, h, Sym2.mem_mk_left X Y⟩)
      omega
    rw [stateSum_insert β hv hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← hSins]
    rw [stateSum_insert β (by rwa [hSins]) (Finset.notMem_erase _ _), Finset.sum_comm]
    rfl
  rw [expand _ (Or.inl (by dsimp only; omega)), expand _ (Or.inl (by dsimp only; omega)),
    expand _ (Or.inr (by dsimp only; omega)), expand _ (Or.inr (by dsimp only; omega)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  set M : ι × ℕ → A := Function.update (label β S₀ σ 1) X (β j) with hM
  have hM1 : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) → M Y = 1 := by
    intro Y hY
    have hYX : Y ≠ X := fun h => by rw [h] at hY; omega
    rw [hM, Function.update_of_ne hYX, label_eq_of_notMem (hpts Y (by omega)), Pi.one_apply]
  have hlabel : ∀ (k : κ) (Y : ι × ℕ), (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      label β S₀ σ (put s(P, Q) (β k) (put s(X, Y) (β j) 1)) =
        Function.update (Function.update (Function.update M P (β k)) Q (β k)) Y (β j) := by
    intro k Y hY
    have hYP : Y ≠ P := fun h => by rw [h] at hY; omega
    have hYQ : Y ≠ Q := fun h => by rw [h] at hY; omega
    have hXP : X ≠ P := fun h => by rw [h] at hX; omega
    have hXQ : X ≠ Q := fun h => by rw [h] at hX; omega
    funext p
    by_cases hp : p ∈ Raw.points S₀
    · have h1 : p ∉ s(P, Q) := fun h => hPQS₀ p h hp
      rw [Sym2.mem_iff, not_or] at h1
      have h2 : p ≠ Y := fun h => hpts p (by rw [h]; omega) hp
      have h3 : p ≠ X := fun h => hpts p (by rw [h]; omega) hp
      obtain ⟨c, hc, hpc⟩ := Raw.mem_points.1 hp
      have hv := isValid_of_subset hS (Finset.erase_subset s(P, Q) S)
      rw [Function.update_of_ne h2, Function.update_of_ne h1.2, Function.update_of_ne h1.1, hM,
        Function.update_of_ne h3, label_eq hv hc hpc, label_eq hv hc hpc]
    · rw [label_eq_of_notMem hp]
      by_cases h1 : p = Y
      · subst h1
        rw [Function.update_self, put, if_neg (by simp [hYP, hYQ]), put, if_pos (by simp)]
      rw [Function.update_of_ne h1]
      by_cases h2 : p = Q
      · subst h2
        rw [Function.update_self, put, if_pos (by simp)]
      rw [Function.update_of_ne h2]
      by_cases h3 : p = P
      · subst h3
        rw [Function.update_self, put, if_pos (by simp)]
      rw [Function.update_of_ne h3, put, if_neg (by simp [h2, h3]), hM]
      by_cases h4 : p = X
      · subst h4
        rw [Function.update_self, put, if_pos (by simp)]
      · rw [Function.update_of_ne h4, label_eq_of_notMem hp, put, if_neg (by simp [h1, h4])]
  obtain ⟨F, hF⟩ := exists_word_update_update (K := K) n M hne (Nat.lt_of_succ_lt hP)
    (Nat.lt_of_succ_lt hQ)
  have hN : ∀ (k : κ) (Y : ι × ℕ), (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Function.update (Function.update M P (β k)) Q (β k) Y = 1 := by
    intro k Y hY
    rw [Function.update_of_ne fun h => by rw [h] at hY; omega,
      Function.update_of_ne fun h => by rw [h] at hY; omega, hM1 Y hY]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    ((hβ F j).trans (Finset.sum_congr rfl fun k _ => ?_))
  · rw [hlabel k _ (Or.inl (by dsimp only; omega)), hlabel k _ (Or.inl (by dsimp only; omega)),
      word_update_below (by omega) (by omega) (hN k _ (Or.inl (by dsimp only; omega))),
      word_update_below (by omega) (by omega) (hN k _ (Or.inl (by dsimp only; omega))),
      Function.update_self, Function.update_of_ne hne, Function.update_self, Function.update_idem,
      Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, hF, hF]
  · rw [hlabel k _ (Or.inr (by dsimp only; omega)), hlabel k _ (Or.inr (by dsimp only; omega)),
      word_update_above hP (hN k _ (Or.inr (by dsimp only; omega))),
      word_update_above hQ (hN k _ (Or.inr (by dsimp only; omega))),
      Function.update_self, Function.update_of_ne hne, Function.update_self, Function.update_idem,
      Function.update_comm hne, Function.update_idem, Function.update_comm hne.symm, hF, hF]

/-- The state sum of the diagram of a raw chord set is read off the raw chord set. -/
theorem stateSum_ofRaw (β : κ → A) {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {n : ι → ℕ}
    (hn : ∀ p ∈ Raw.points T, p.2 < n p.1) :
    stateSum K β (ofRaw T).chords (ofRaw T).count 1 = stateSum K β T n 1 := by
  have h : (ofRaw T).chords = T.image (Sym2.map (Raw.rank (Raw.points T))) :=
    chords_ofRaw_of_isValid hT
  rw [h]
  refine (stateSum_image β (P := Raw.points T) (ρ := Raw.rank (Raw.points T)) (fun p => rfl)
    (fun p hp q _ h1 h2 => Raw.rank_lt_rank hp h1 h2) hn (fun p hp => ?_) hT subset_rfl
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).symm
  refine ((ofRaw T).mem_points_iff p.1 _).1 ?_
  rw [h, Raw.points_image]
  exact Finset.mem_image_of_mem _ hp

/-- The state sum is multiplicative for stacking. -/
theorem stateSum_mul (β : κ → A) (D E : Diagram ι) :
    stateSum K β (D * E).chords (D * E).count 1 =
      stateSum K β D.chords D.count 1 * stateSum K β E.chords E.count 1 := by
  have h1 : (D * E).count = fun i => D.count i + E.count i := funext (count_mul D E)
  have h2 : (1 : ι × ℕ → A) = above E.count 1 1 := by
    funext p
    simp [above]
  have hv := (D * E).isValid_chords
  rw [chords_mul] at hv
  rw [h1, chords_mul]
  conv_lhs => rw [h2]
  exact stateSum_above β D.count E.count hv (fun p hp => (E.mem_points_iff p.1 p.2).1 hp)
    D.isValid_chords 1 1

/-- The state sums of the four diagrams of a four-term relation. -/
theorem stateSum_diagram_fourTerm {β : κ → A} (hβ : IsInvariantFamily K β (⨂[K] _ : ι, A))
    {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    stateSum K β (T 0).chords (T 0).count 1 + stateSum K β (T 2).chords (T 2).count 1 =
      stateSum K β (T 1).chords (T 1).count 1 + stateSum K β (T 3).chords (T 3).count 1 := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP := Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ := Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Y.2 ≤ (Raw.points S).sup Prod.snd + 1 →
      stateSum K β (ofRaw (insert s(X, Y) S)).chords (ofRaw (insert s(X, Y) S)).count 1 =
        stateSum K β (insert s(X, Y) S)
          (fun _ => (Raw.points S).sup Prod.snd + X.2 + 2) 1 := by
    intro Y hY hYle
    refine stateSum_ofRaw β (isValid_insert_of_mod hS hmod hX hY) fun p hp => ?_
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hp
    rcases hp with (rfl | rfl) | hp
    · omega
    · omega
    · have := snd_le_sup hp
      omega
  have hPle := snd_le_sup hP
  have hQle := snd_le_sup hQ
  have h := stateSum_fourTerm hβ hS hmod hPQ hX
    (n := fun _ => (Raw.points S).sup Prod.snd + X.2 + 2) (by omega) (by omega)
  rw [← key _ (Or.inl (by dsimp only; omega)) (by dsimp only; omega),
    ← key _ (Or.inl (by dsimp only; omega)) (by dsimp only; omega),
    ← key _ (Or.inr (by dsimp only; omega)) (by dsimp only; omega),
    ← key _ (Or.inr (by dsimp only; omega)) (by dsimp only; omega)] at h
  exact h

/-- The state sum of a diagram, as a sum over the labellings of the end points that take the same
value at the two ends of every chord. -/
theorem sum_states (β : κ → A) (D : Diagram ι) {W : Finset ((i : ι) → Fin (D.count i) → κ)}
    (hW : ∀ a, a ∈ W ↔ ∀ i h j k, s((i, ↑h), (j, ↑k)) ∈ D.chords → a i h = a j k) :
    (∑ a ∈ W, ⨂ₜ[K] i, (List.ofFn fun h => β (a i h)).reverse.prod) =
      stateSum K β D.chords D.count 1 := by
  classical
  have hex : ∀ i (h : Fin (D.count i)), ∃ c : D.chords, (i, (h : ℕ)) ∈ c.1 := fun i h => by
    obtain ⟨c, hc, hi⟩ := Raw.mem_points.1 ((D.mem_points_iff i h).2 h.2)
    exact ⟨⟨c, hc⟩, hi⟩
  choose C hC using hex
  have huniq : ∀ i (h : Fin (D.count i)) (c : D.chords), (i, (h : ℕ)) ∈ c.1 → C i h = c :=
    fun i h c hc => Subtype.ext (D.isValid_chords.eq_of_mem (C i h).2 c.2 (hC i h) hc)
  have hlt : ∀ (c : D.chords) (p : ι × ℕ), p ∈ c.1 → p.2 < D.count p.1 := fun c p hp =>
    (D.mem_points_iff p.1 p.2).1 (Raw.mem_points.2 ⟨c, c.2, hp⟩)
  symm
  unfold stateSum
  refine Finset.sum_bij' (fun σ _ i h => σ (C i h))
    (fun a _ c => a c.1.out.1.1 ⟨c.1.out.1.2, hlt c _ (Sym2.out_fst_mem c.1)⟩)
    (fun σ _ => (hW _).2 fun i h j k hc => ?_) (fun a _ => Finset.mem_univ _) (fun σ _ => ?_)
    (fun a ha => ?_) fun σ _ => ?_
  · rw [huniq i h ⟨_, hc⟩ (Sym2.mem_mk_left _ _), huniq j k ⟨_, hc⟩ (Sym2.mem_mk_right _ _)]
  · funext c
    dsimp only
    rw [huniq _ _ c (Sym2.out_fst_mem c.1)]
  · have hcast : ∀ (p : ι × ℕ) (hp : p.2 < D.count p.1) i (h : Fin (D.count i)), p = (i, ↑h) →
        a p.1 ⟨p.2, hp⟩ = a i h := by
      rintro p hp i h rfl
      rfl
    funext i h
    have h1 := Sym2.out_fst_mem (C i h).1
    by_cases h2 : (C i h).1.out.1 = (i, ↑h)
    · exact hcast _ _ i h h2
    · refine (hW a).1 ha _ ⟨_, hlt _ _ h1⟩ i h ?_
      rw [← (Sym2.mem_and_mem_iff h2).1 ⟨h1, hC i h⟩]
      exact (C i h).2
  · unfold word
    congr 1
    funext i
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, ← List.map_reverse, ← List.map_reverse,
      List.map_map]
    congr 1
    exact List.map_congr_left fun h _ => label_eq D.isValid_chords (C i h).2 (hC i h)

end Published3.strandLieWeight

end
