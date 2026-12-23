import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.Links3.QuantumGroup.WordPairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.WordPairing

/-!
# The pairing of words and canonical series

`Canon.CartanDatum.wordPairing` is the pairing of words `Published3.QuantumGroup.wordPairing` with
the values `⟨F_i, E_i⟩ = 1`. A canonical series of the first kind,
`Canon.CartanDatum.IsCanonicalSeries`, has the first word read backwards and the values multiplied
by a sign and a power of `q` that depend on the degree; after this change it is one of the second
kind, and every such series arises once.

## Main definition and results

* `Published3.Links.WordPairing.wordPairing_toOther`: the pairings are equal.
* `Published3.Links.WordPairing.wordPairing_comm`: they are symmetric.
* `Published3.Links.WordPairing.series`: the change of a series.
* `Published3.Links.WordPairing.isCanonicalSeries_iff`: a series is canonical exactly if the changed
  one is.
* `Published3.Links.WordPairing.bijOn_series`: the change is a bijection of canonical series.
* `Published3.Links.WordPairing.isCanonicalSeries_inv_iff`: without any change, a series is canonical
  at `q` in the first sense exactly if it is canonical at `q⁻¹` in the second, with the two words
  exchanged.
-/

noncomputable section

open Set

namespace Published3.Links.WordPairing

open Published3.QuantumGroup Canon.RootDatum.TriangularModel
open _root_.QuantumGroup (CartanDatum)

variable {I : Type*} (C : CartanDatum I) {k : Type*} [CommRing k] (q : kˣ)

/-- The form of a simple root and the degree of a word. -/
theorem form_wordDegree (i : I) (w : List I) :
    C.toOther.form (Finsupp.single i 1) (Pos.wordDegree w) = (w.map (C.pairing i)).sum := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [Pos.wordDegree_cons, map_add, ih]
    simp [Canon.CartanDatum.dot, CartanDatum.pairing]

/-- **The two pairings of words are the same.** -/
theorem wordPairing_toOther : ∀ u v, C.toOther.wordPairing q u v = wordPairing q C 1 u v
  | [], v => by simp only [Canon.CartanDatum.wordPairing, wordPairing]
  | i :: u, v => by
    simp only [Canon.CartanDatum.wordPairing, wordPairing_one_cons, wordPairing_toOther u,
      form_wordDegree]
    rfl

/-- The pairing by the first letter of the second word. -/
theorem wordPairing_cons (j : I) : ∀ u v : List I, open Classical in
    wordPairing q C 1 u (j :: v) = ∑ p : Fin u.length, if u.get p = j then
      ((q ^ ((u.take p).map (C.pairing j)).sum : kˣ) : k) * wordPairing q C 1 (u.eraseIdx p) v
        else 0
  | [], v => by simp [wordPairing]
  | i :: u, v => by
    classical
    have hsymm : C.pairing i j = C.pairing j i := C.symm i j
    have h : ∀ p : Fin v.length, ∀ r : Fin u.length, (if v.get p = i then
        ((q ^ (C.pairing i j + ((v.take p).map (C.pairing i)).sum) : kˣ) : k) *
          (if u.get r = j then ((q ^ ((u.take r).map (C.pairing j)).sum : kˣ) : k) *
            wordPairing q C 1 (u.eraseIdx r) (v.eraseIdx p) else 0) else 0) =
        if u.get r = j then ((q ^ (C.pairing j i + ((u.take r).map (C.pairing j)).sum) : kˣ) : k) *
          (if v.get p = i then ((q ^ ((v.take p).map (C.pairing i)).sum : kˣ) : k) *
            wordPairing q C 1 (u.eraseIdx r) (v.eraseIdx p) else 0) else 0 := fun p r => by
      split_ifs <;> simp only [zpow_add, Units.val_mul, hsymm, mul_zero]
      ring
    rw [wordPairing_one_cons]
    simp only [List.length_cons, Fin.sum_univ_succ]
    congr 1
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        List.map_cons, List.sum_cons, List.eraseIdx_cons_succ, wordPairing_cons j u]
      refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun r _ => (Finset.sum_congr rfl fun p _ => h p r).trans ?_))
      · by_cases hp : v.get p = i
        · simp only [← List.get_eq_getElem, if_pos hp, Finset.mul_sum]
        · simp only [← List.get_eq_getElem, if_neg hp, Finset.sum_const_zero]
      · by_cases hr : u.get r = j
        · simp only [← List.get_eq_getElem, if_pos hr, ← Finset.mul_sum, wordPairing_one_cons]
        · simp only [← List.get_eq_getElem, if_neg hr, Finset.sum_const_zero]

/-- The pairing of words is symmetric. -/
theorem wordPairing_comm : ∀ u v, wordPairing q C 1 u v = wordPairing q C 1 v u
  | [], [] => rfl
  | [], j :: v => by simp [wordPairing]
  | i :: u, v => by
    rw [wordPairing_cons, wordPairing_one_cons]
    exact Finset.sum_congr rfl fun p _ => by rw [wordPairing_comm u]

/-- Words of which the pairing is not zero are permutations of each other. -/
theorem perm_of_wordPairing_ne_zero : ∀ {u v : List I}, wordPairing q C 1 u v ≠ 0 → u.Perm v
  | [], v, h => by
    by_cases hv : v = []
    · rw [hv]
    · simp [wordPairing, hv] at h
  | i :: u, v, h => by
    classical
    rw [wordPairing_one_cons] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hi : v.get p = i
    · rw [if_pos hi] at hp
      rw [← hi]
      exact ((perm_of_wordPairing_ne_zero (right_ne_zero_of_mul hp)).cons _).trans
        (List.getElem_cons_eraseIdx_perm p.2)
    · exact absurd (if_neg hi) hp

/-- The series of the quasi-R-matrix that belongs to a series of `Canon.CartanDatum`: the first
word is read backwards, and each term is multiplied by a sign and a power of `q`. -/
def series (θ : List I → List I →₀ k) (u v : List I) : k :=
  (-1) ^ u.length * ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree u)) : kˣ) : k) *
    θ u.reverse v

variable {C q} in
/-- The double sum of the series in terms of the given one. -/
theorem sum_series {θ : List I → List I →₀ k} (hθ : ∀ a b, θ a b ≠ 0 → a.Perm b) (x y : List I) :
    open Classical in
    ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
      series C q θ u v * wordPairing q C 1 u x * wordPairing q C 1 y v =
    (-1) ^ x.length * ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree x)) : kˣ) : k) *
      ∑ a ∈ x.permutations.toFinset, (θ a).sum fun b r =>
        r * C.toOther.wordPairing q x a.reverse * C.toOther.wordPairing q b y := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' List.reverse List.reverse (fun u hu => ?_) (fun u hu => ?_)
    (fun u _ => u.reverse_reverse) (fun u _ => u.reverse_reverse) fun u hu => ?_
  · rw [List.mem_toFinset, List.mem_permutations] at hu ⊢
    exact u.reverse_perm.trans hu
  · rw [List.mem_toFinset, List.mem_permutations] at hu ⊢
    exact u.reverse_perm.trans hu
  · rw [List.mem_toFinset, List.mem_permutations] at hu
    rw [Finsupp.sum_of_support_subset _ (s := x.permutations.toFinset) (fun b hb => ?_) _
      (by simp), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [series, hu.length_eq, Canon.wordDegree_eq_iff_perm.2 hu, List.reverse_reverse,
        wordPairing_toOther, wordPairing_toOther, wordPairing_comm C q u, wordPairing_comm C q y]
      ring
    · rw [List.mem_toFinset, List.mem_permutations]
      exact ((hθ _ _ (Finsupp.mem_support_iff.1 hb)).symm.trans u.reverse_perm).trans hu

/-- **A series is canonical in the one sense exactly if the changed series is in the other.** -/
theorem isCanonicalSeries_iff (θ : List I → List I →₀ k) :
    C.toOther.IsCanonicalSeries q θ ↔ IsCanonicalSeries q C (series C q θ) := by
  classical
  have hunit : ∀ x : List I, IsUnit
      ((-1) ^ x.length * ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree x)) : kˣ) : k)) :=
    fun x => (isUnit_neg_one.pow _).mul (Units.isUnit _)
  have hscalar : ∀ x y : List I,
      (-1) ^ x.length * ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree x)) : kˣ) : k) *
        (C.toOther.wordScalar q x * C.toOther.wordPairing q x y) =
      (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)).prod *
        wordPairing q C 1 y x := fun x y => by
    have h : (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)) =
        (x.map fun i => ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)).map Neg.neg := by
      simp
    rw [h, List.prod_map_neg, List.length_map, wordPairing_toOther, wordPairing_comm C q x,
      Canon.CartanDatum.wordScalar, mul_assoc, mul_assoc, mul_assoc, zpow_neg]
    congr 1
    rw [mul_left_comm, ← mul_assoc (((q ^ _)⁻¹ : kˣ) : k), Units.inv_mul, one_mul]
    rfl
  have hne : ∀ u v, series C q θ u v ≠ 0 ↔ θ u.reverse v ≠ 0 := fun u v =>
    (hunit u).mul_right_eq_zero.not
  refine ⟨fun h => ⟨fun u v huv => ?_, fun x y => ?_⟩, fun h => ?_⟩
  · exact u.reverse_perm.symm.trans (h.perm _ _ (Finsupp.mem_support_iff.2 ((hne u v).1 huv)))
  · rw [sum_series (fun a b hab => h.perm a b (Finsupp.mem_support_iff.2 hab)), ← hscalar]
    by_cases hxy : x.Perm y
    · rw [← h.sum_pairing x y hxy]
    · have h0 : ∀ {u : List I}, x.Perm u → C.toOther.wordPairing q u y = 0 := fun {u} hu => by
        rw [wordPairing_toOther]
        by_contra hne
        exact hxy (hu.trans (perm_of_wordPairing_ne_zero C q hne))
      rw [h0 (.refl x), mul_zero]
      refine congrArg _ (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_)
      rw [List.mem_toFinset, List.mem_permutations] at ha
      exact mul_eq_zero_of_right _ (h0 (ha.symm.trans (h.perm a b hb)))
  · have hθ : ∀ a b, θ a b ≠ 0 → a.Perm b := fun a b hab => by
      have := h.1 a.reverse b ((hne _ _).2 (by rwa [List.reverse_reverse]))
      exact a.reverse_perm.symm.trans this
    refine ⟨?_, fun a b hb => hθ a b (Finsupp.mem_support_iff.1 hb), fun x y _ => ?_⟩
    · have h1 := h.2 [] []
      refine Finsupp.ext fun b => ?_
      by_cases hb : b = []
      · subst hb
        simpa [series, wordPairing, Canon.CartanDatum.seriesExponent] using h1
      · rw [Finsupp.single_eq_of_ne hb]
        by_contra hne
        exact hb (hθ _ _ hne).nil_eq.symm
    · have := h.2 x y
      rw [sum_series hθ, ← hscalar] at this
      exact (hunit x).mul_left_cancel this

/-- **The canonical series of the two notions correspond to each other.** -/
theorem bijOn_series : BijOn (series C q) {θ | C.toOther.IsCanonicalSeries q θ}
    {θ | IsCanonicalSeries q C θ} := by
  classical
  refine ⟨fun θ h => (isCanonicalSeries_iff C q θ).1 h, fun θ _ θ' _ h => ?_, fun θ h => ?_⟩
  · funext u
    ext v
    have := congrFun (congrFun h u.reverse) v
    rw [series, series, List.reverse_reverse] at this
    exact ((isUnit_neg_one.pow _).mul (Units.isUnit _)).mul_left_cancel this
  · let e (u : List I) : kˣ := (-1) ^ u.length * q ^ (-C.toOther.seriesExponent (Pos.wordDegree u))
    have he (θ : List I → List I →₀ k) (u v : List I) :
        series C q θ u v = (e u : k) * θ u.reverse v := by simp [series, e]
    let η (u : List I) : List I →₀ k := Finsupp.onFinset u.permutations.toFinset
      (fun v => ((e u.reverse)⁻¹ : kˣ) * θ u.reverse v) fun v hv => by
        rw [List.mem_toFinset, List.mem_permutations]
        exact (u.reverse_perm.symm.trans (h.1 _ _ (right_ne_zero_of_mul hv))).symm
    have hη : series C q η = θ := by
      funext u v
      rw [he]
      simp [η]
    exact ⟨η, (isCanonicalSeries_iff C q η).2 (hη ▸ h), hη⟩

/-- The exponent of the degree of a word, letter by letter. -/
theorem seriesExponent_cons (i : I) (u : List I) :
    C.toOther.seriesExponent (Pos.wordDegree (i :: u)) =
      C.toOther.seriesExponent (Pos.wordDegree u) + (u.map (C.pairing i)).sum := by
  have h1 : C.toOther.form (Finsupp.single i 1) (Finsupp.single i 1) = 2 * C.toOther.d i := by
    simp [Canon.CartanDatum.form, Canon.CartanDatum.dot_self]
  have h2 (β γ : I →₀ ℤ) : ((β + γ).sum fun i n => (C.toOther.d i : ℤ) * n) =
      (β.sum fun i n => (C.toOther.d i : ℤ) * n) + γ.sum fun i n => (C.toOther.d i : ℤ) * n :=
    Finsupp.sum_add_index' (fun i => mul_zero _) fun i => mul_add _
  have h3 : ((Finsupp.single i (1 : ℤ)).sum fun i n => (C.toOther.d i : ℤ) * n) = C.toOther.d i := by
    rw [Finsupp.sum_single_index (mul_zero _), mul_one]
  rw [Canon.CartanDatum.seriesExponent, Canon.CartanDatum.seriesExponent, Pos.wordDegree_cons,
    ← form_wordDegree, h2, h3, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1,
    C.toOther.form_comm (Pos.wordDegree u) (Finsupp.single i 1), ← Int.add_mul_ediv_left _ _ two_ne_zero]
  congr 1
  ring

/-- The pairing of words at `q⁻¹`. -/
theorem wordPairing_inv (u v : List I) : wordPairing q⁻¹ C 1 u v =
    ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree u)) : kˣ) : k) *
      wordPairing q C 1 u v.reverse := by
  classical
  induction u generalizing v with
  | nil => simp [wordPairing, Canon.CartanDatum.seriesExponent]
  | cons i u ih =>
    rw [wordPairing_one_cons, wordPairing_one_cons, Finset.mul_sum]
    refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr v.length_reverse.symm)) _ _ fun p => ?_
    have hr : (((Fin.revPerm.trans (finCongr v.length_reverse.symm)) p : Fin v.reverse.length) : ℕ) =
        v.length - (p + 1) := rfl
    have h1 : (v.reverse.get ((Fin.revPerm.trans (finCongr v.length_reverse.symm)) p)) = v.get p := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
      congr 1
      omega
    have h3 : v.reverse.take (v.length - (p + 1)) = (v.drop (p + 1)).reverse := by
      rw [List.take_reverse, Nat.sub_sub_self p.2]
    have h2 : v.reverse.eraseIdx (v.length - (p + 1)) = (v.eraseIdx p).reverse := by
      rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, h3, List.drop_reverse,
        List.reverse_append, show v.length - (v.length - (p + 1) + 1) = p by omega]
    rw [h1, hr, h2, h3]
    by_cases hp : v.get p = i
    · rw [if_pos hp, if_pos hp, ih]
      by_cases h4 : wordPairing q C 1 u (v.eraseIdx p).reverse = 0
      · rw [h4, mul_zero, mul_zero, mul_zero, mul_zero]
      · have h5 := perm_of_wordPairing_ne_zero C q h4
        have h6 : ((v.take p).map (C.pairing i)).sum + ((v.drop (p + 1)).reverse.map (C.pairing i)).sum =
            (u.map (C.pairing i)).sum := by
          rw [(h5.map _).sum_eq, List.eraseIdx_eq_take_drop_succ, List.reverse_append, List.map_append,
            List.sum_append, add_comm, List.map_reverse (l := v.take p), List.sum_reverse]
        rw [seriesExponent_cons, ← h6, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
          inv_zpow', ← zpow_add, ← zpow_add]
        congr 3
        ring
    · rw [if_neg hp, if_neg hp, mul_zero]

variable {C q} in
/-- The double sum at `q⁻¹` in terms of the given series. -/
theorem sum_swap {θ : List I → List I →₀ k} (hθ : ∀ a b, θ a b ≠ 0 → a.Perm b) (x y : List I) :
    open Classical in
    ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
      θ v u * wordPairing q⁻¹ C 1 u x * wordPairing q⁻¹ C 1 y v =
    ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree x)) : kˣ) : k) *
      ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree y)) : kˣ) : k) *
        ∑ a ∈ x.permutations.toFinset, (θ a).sum fun b r =>
          r * C.toOther.wordPairing q y a.reverse * C.toOther.wordPairing q b x.reverse := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [List.mem_toFinset, List.mem_permutations] at ha
  rw [Finsupp.sum_of_support_subset _ (s := x.permutations.toFinset) (fun b hb => ?_) _ (by simp),
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [List.mem_toFinset, List.mem_permutations] at hb
    rw [wordPairing_inv, wordPairing_inv, wordPairing_toOther, wordPairing_toOther,
      Canon.wordDegree_eq_iff_perm.2 hb]
    ring
  · rw [List.mem_toFinset, List.mem_permutations]
    exact (hθ _ _ (Finsupp.mem_support_iff.1 hb)).symm.trans ha

variable {C q} in
/-- The right sides of the two equations. -/
theorem prod_mul_wordPairing_inv {x y : List I} (hxy : y.Perm x) :
    (x.map fun i => (((q⁻¹ ^ C.d i)⁻¹ : kˣ) : k) - ((q⁻¹ ^ C.d i : kˣ) : k)).prod *
        wordPairing q⁻¹ C 1 y x =
      ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree x)) : kˣ) : k) *
        ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree y)) : kˣ) : k) *
          (C.toOther.wordScalar q y * C.toOther.wordPairing q y x.reverse) := by
  have h1 : (x.map fun i => (((q⁻¹ ^ C.d i)⁻¹ : kˣ) : k) - ((q⁻¹ ^ C.d i : kˣ) : k)).prod =
      (y.map fun i => ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)).prod := by
    rw [(hxy.map _).prod_eq]
    simp only [inv_pow, inv_inv]
  have h2 : ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree y)) : kˣ) : k) *
      ((q ^ C.toOther.seriesExponent (Pos.wordDegree y) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  rw [h1, wordPairing_inv, wordPairing_toOther, Canon.CartanDatum.wordScalar,
    ← Canon.wordDegree_eq_iff_perm.2 hxy]
  change _ = _ * _ * ((y.map fun i => ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)).prod * _ * _)
  linear_combination -((y.map fun i => ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)).prod *
    ((q ^ (-C.toOther.seriesExponent (Pos.wordDegree y)) : kˣ) : k) * wordPairing q C 1 y x.reverse) * h2

/-- **A series is canonical at `q` in the one sense exactly if it is canonical at `q⁻¹` in the other,
with the two words exchanged.** -/
theorem isCanonicalSeries_inv_iff (θ : List I → List I →₀ k) :
    C.toOther.IsCanonicalSeries q θ ↔ IsCanonicalSeries q⁻¹ C fun u v => θ v u := by
  classical
  have hset {x y : List I} (hxy : y.Perm x) : x.permutations.toFinset = y.permutations.toFinset :=
    Finset.ext fun a => by
      rw [List.mem_toFinset, List.mem_toFinset, List.mem_permutations, List.mem_permutations]
      exact ⟨fun h => h.trans hxy.symm, fun h => h.trans hxy⟩
  refine ⟨fun h => ⟨fun u v huv => (h.perm _ _ (Finsupp.mem_support_iff.2 huv)).symm, fun x y => ?_⟩,
    fun h => ?_⟩
  · rw [sum_swap fun a b hab => h.perm a b (Finsupp.mem_support_iff.2 hab)]
    by_cases hxy : y.Perm x
    · rw [prod_mul_wordPairing_inv hxy, hset hxy, h.sum_pairing y x.reverse (hxy.trans x.reverse_perm.symm)]
    · have h0 : ∀ {a : List I}, a.Perm x → C.toOther.wordPairing q y a = 0 := fun {a} ha => by
        rw [wordPairing_toOther]
        by_contra hne
        exact hxy ((perm_of_wordPairing_ne_zero C q hne).trans ha)
      have h1 : wordPairing q⁻¹ C 1 y x = 0 := by
        by_contra hne
        exact hxy (perm_of_wordPairing_ne_zero C q⁻¹ hne)
      rw [h1, mul_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_)
      rw [List.mem_toFinset, List.mem_permutations] at ha
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (h0 (a.reverse_perm.trans ha))) _
  · have hθ : ∀ a b, θ a b ≠ 0 → a.Perm b := fun a b hab => (h.1 b a hab).symm
    refine ⟨?_, fun a b hb => hθ a b (Finsupp.mem_support_iff.1 hb), fun x y hxy => ?_⟩
    · have h1 := h.2 [] []
      refine Finsupp.ext fun b => ?_
      by_cases hb : b = []
      · subst hb
        simpa [wordPairing] using h1
      · rw [Finsupp.single_eq_of_ne hb]
        by_contra hne
        exact hb (hθ _ _ hne).nil_eq.symm
    · have h1 := h.2 y.reverse x
      have h2 : x.Perm y.reverse := hxy.trans y.reverse_perm.symm
      rw [sum_swap hθ, prod_mul_wordPairing_inv h2, hset h2, List.reverse_reverse] at h1
      exact ((Units.isUnit _).mul (Units.isUnit _)).mul_left_cancel h1

end Published3.Links.WordPairing
