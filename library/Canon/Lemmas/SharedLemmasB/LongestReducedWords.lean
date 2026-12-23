/-
The reduced words of the longest element, for a root pairing with a base and for a Cartan datum.
-/
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.RepresentationTheory.QuantumGroup.PBW

/-!
# The reduced words of the longest element

The longest reduced words are defined for a root pairing of Mathlib with a base, by the positive
roots that the product turns negative, and for a Cartan datum, by their length among all reduced
words.  When the Cartan matrix is that of the base, the two kinds of words are the same.

## Main results

* `SharedLemmasB.isReducedWordOfLongest_map_iff`: a word is a longest reduced word of the Cartan datum
  exactly when the simple roots of its letters are a longest reduced sequence for the base.
* `SharedLemmasB.isReducedWordOfLongest_iff`: every longest reduced sequence for the base is of this
  form.
-/

open QuantumGroup QuantumGroup.CartanDatum RootPairing

namespace SharedLemmasB

variable {ι R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {b : P.Base}

namespace LongestWords

/-- The vector of the weight space with given coordinates in the simple roots. -/
noncomputable def vector (e : I ≃ b.support) : (I →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ fun i => P.root (e i)

/-- A simple root has one coordinate. -/
theorem vector_single (e : I ≃ b.support) (i : I) :
    vector e (Finsupp.single i 1) = P.root (e i) :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- A word acts on the weight space as it acts on the coordinates. -/
theorem prod_smul_vector {C : CartanDatum I} (e : I ≃ b.support)
    (he : ∀ i j, P.pairing (e j) (e i) = C.cartan i j) (w : List I) (v : I →₀ ℤ) :
    (w.map fun i => weylGroup.ofIdx P (e i)).prod • vector e v = vector e (C.wordProd w v) := by
  have h : ∀ i v, weylGroup.ofIdx P (e i) • vector e v = vector e (C.rootLatticeReflection i v) :=
    fun i v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => rw [map_add, smul_add, hv, hv', ← map_add, ← map_add]
      | single j n =>
        have h1 : ∀ (k : I) (m : ℤ), vector e (Finsupp.single k m) = m • P.root (e k) := fun k m =>
          Finsupp.linearCombination_single _ _ _
        rw [rootLatticeReflection_single, map_sub, h1, h1, smul_comm, mul_smul, ← smul_sub]
        congr 1
        exact (P.reflection_apply_root _ _).trans (by rw [he, Int.cast_smul_eq_zsmul])
  induction w generalizing v with
  | nil => simp [wordProd_nil]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih, h, wordProd_cons, AddMonoidHom.comp_apply]

variable [CharZero R]

/-- The coordinates in the simple roots are unique. -/
theorem vector_injective (e : I ≃ b.support) : Function.Injective (vector e) :=
  (b.linearIndepOn_root.restrict_scalars' ℤ).comp e e.injective

/-- A root is positive exactly when its coordinates in the simple roots are nonnegative. -/
theorem isPos_iff_exists_nonneg (e : I ≃ b.support) (k : ι) :
    b.IsPos k ↔ ∃ v : I →₀ ℤ, 0 ≤ v ∧ vector e v = P.root k := by
  classical
  have : Fintype I := Fintype.ofEquiv _ e.symm
  have hv : ∀ v : I →₀ ℤ, vector e v = ∑ i, v i • P.root (e i) := fun v => by
    rw [vector, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun i => by simp]
  have hs : ∀ f : ι → ℤ, ∑ j ∈ b.support, f j • P.root j = ∑ i, f (e i) • P.root (e i) :=
    fun f => by
      rw [← Finset.sum_coe_sort, ← e.sum_comp fun j : b.support => f j • P.root j]
  constructor
  · intro hk
    obtain ⟨f, -, hf, hfk⟩ := b.exists_root_eq_sum_int k
    have h0 : 0 < f := hf.resolve_right fun hneg => by
      have h1 := b.isPos_iff.1 hk
      rw [Base.height_eq_sum hfk] at h1
      exact absurd (Finset.sum_nonpos fun j _ => hneg.le j) (not_le.2 h1)
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => f (e i), fun i => h0.le _, ?_⟩
    rw [hv, hfk, hs]
    rfl
  · rintro ⟨v, hv0, hvk⟩
    set f : ι → ℤ := fun j => if h : j ∈ b.support then v (e.symm ⟨j, h⟩) else 0 with hf
    have hfe : ∀ i, f (e i) = v i := fun i => by simp [hf]
    have hfk : P.root k = ∑ j ∈ b.support, f j • P.root j := by
      rw [hs, ← hvk, hv]
      exact Finset.sum_congr rfl fun i _ => by rw [hfe]
    rw [b.isPos_iff', Base.height_eq_sum hfk]
    refine Finset.sum_nonneg fun j hj => ?_
    simp only [hf, hj, dif_pos]
    exact hv0 _

variable [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Every root is the image of a simple root under a word. -/
theorem exists_vector_wordProd_eq {C : CartanDatum I} (e : I ≃ b.support)
    (he : ∀ i j, P.pairing (e j) (e i) = C.cartan i j) (k : ι) :
    ∃ (x : List I) (i : I), vector e (C.wordProd x (Finsupp.single i 1)) = P.root k := by
  have hcons : ∀ (x : List I) (i j : I), vector e (C.wordProd (j :: x) (Finsupp.single i 1)) =
      P.reflection (e j) (vector e (C.wordProd x (Finsupp.single i 1))) := fun x i j => by
    rw [← prod_smul_vector e he, List.map_cons, List.prod_cons, mul_smul, prod_smul_vector e he]
    exact weylGroup.ofIdx_smul _ _ _
  refine b.induction_reflect k (p := fun k => ∃ (x : List I) (i : I),
    vector e (C.wordProd x (Finsupp.single i 1)) = P.root k) (fun k => ?_) (fun k hk => ?_)
    fun k j => ?_
  · rintro ⟨x, i, h⟩
    refine ⟨x ++ [i], i, ?_⟩
    rw [wordProd_append, AddMonoidHom.comp_apply, wordProd_cons, wordProd_nil,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply, rootLatticeReflection_single_self,
      Finsupp.single_neg, map_neg, map_neg, h]
    simp
  · exact ⟨[], e.symm ⟨k, hk⟩, by simp [wordProd_nil, vector_single]⟩
  · rintro ⟨x, i, h⟩ hj
    refine ⟨e.symm ⟨j, hj⟩ :: x, i, ?_⟩
    rw [hcons, h, e.apply_symm_apply, RootPairing.root_reflectionPerm]

/-- A reduced word has at most as many letters as there are positive roots, with equality for a
longest one. -/
theorem length_le {C : CartanDatum I} (e : I ≃ b.support)
    (he : ∀ i j, P.pairing (e j) (e i) = C.cartan i j) {w : List I} (hw : C.IsReducedWord w) :
    w.length ≤ Nat.card {k // b.IsPos k} ∧
      (C.IsLongestWord w → w.length = Nat.card {k // b.IsPos k}) := by
  have h : ∀ r : Fin w.length, ∃ k : {k // b.IsPos k}, P.root k = vector e (C.wordRoot w r) :=
    fun r => by
      have hk := (prod_smul_vector e he (w.take r) (Finsupp.single (w.get r) 1)).symm
      rw [vector_single, P.weylGroup_apply_root] at hk
      exact ⟨⟨_, (isPos_iff_exists_nonneg e _).2 ⟨_, hw.wordRoot_nonneg C r, hk⟩⟩, hk.symm⟩
  choose f hf using h
  have hinj : Function.Injective f := fun r s hrs => hw.wordRoot_injective C (vector_injective e (by
    rw [← hf, ← hf, hrs]))
  refine ⟨by simpa using Nat.card_le_card_of_injective f hinj, fun hl => ?_⟩
  have hsurj : Function.Surjective f := fun k => by
    obtain ⟨v, hv, hvk⟩ := (isPos_iff_exists_nonneg e k).1 k.2
    obtain ⟨x, i, hx⟩ := exists_vector_wordProd_eq e he (k : ι)
    have hxv := vector_injective e (hx.trans hvk.symm)
    obtain ⟨r, hr⟩ := hl.exists_wordRoot_eq C x i (hxv ▸ hv)
    exact ⟨r, Subtype.ext (P.root.injective (by rw [hf, hr, hx]))⟩
  simpa using Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

end LongestWords

open LongestWords

variable [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  {C : CartanDatum I} (e : I ≃ b.support) (he : ∀ i j, b.cartanMatrix (e j) (e i) = C.cartan i j)

include he

/-- **Longest reduced words.** A word is a longest reduced word of a Cartan datum exactly when the
simple roots of its letters are a longest reduced sequence for a base with the same Cartan
matrix. -/
theorem isReducedWordOfLongest_map_iff (w : List I) :
    b.IsReducedWordOfLongest (w.map fun i => (e i : ι)) ↔ C.IsLongestWord w := by
  have he' : ∀ i j, P.pairing (e j) (e i) = C.cartan i j := fun i j => by
    rw [← he, ← eq_intCast (algebraMap ℤ R), Base.algebraMap_cartanMatrixIn_apply]
  have hg : ∀ v k, vector e v = P.root k → vector e (C.wordProd w v) = P.root (P.weylGroupToPerm
      (List.map (weylGroup.ofIdx P) (w.map fun i => (e i : ι))).prod k) := fun v k hv => by
    rw [← prod_smul_vector e he', hv, P.weylGroup_apply_root, List.map_map]
    rfl
  have hlen : ∀ u, C.IsLongestWord u → u.length = Nat.card {k // b.IsPos k} := fun u hu =>
    (length_le e he' hu.1).2 hu
  constructor
  · rintro ⟨-, hneg, hw⟩
    rw [List.length_map] at hw
    obtain ⟨u, hu⟩ : ∃ u, C.IsLongestWord u := by
      have hbdd : BddAbove {n | ∃ u, C.IsReducedWord u ∧ u.length = n} :=
        ⟨Nat.card {k // b.IsPos k}, by rintro _ ⟨u, hu, rfl⟩; exact (length_le e he' hu).1⟩
      have hne : {n | ∃ u, C.IsReducedWord u ∧ u.length = n}.Nonempty :=
        ⟨0, [], C.isReducedWord_nil, rfl⟩
      obtain ⟨u, hu, hmax⟩ := Nat.sSup_mem hne hbdd
      exact ⟨u, hu, fun v hv => hmax ▸ le_csSup hbdd ⟨v, hv, rfl⟩⟩
    -- the word has the same product as a longest one
    have hwu : C.wordProd w = C.wordProd u := by
      have h1 : C.wordProd (u.reverse ++ w) = AddMonoidHom.id _ := by
        refine C.wordProd_eq_id_of_forall_nonneg _ fun j => ?_
        have h2 : C.wordProd w (Finsupp.single j 1) ≤ 0 :=
          (C.wordProd_single_nonneg_or_nonpos w j).resolve_left fun h0 =>
            hneg _ (Base.isPos_of_mem_support (e j).2)
              ((isPos_iff_exists_nonneg e _).2 ⟨_, h0, hg _ _ (vector_single e j)⟩)
        have h3 := IsLongestWord.wordProd_nonpos C (IsLongestWord.reverse C hu) (neg_nonneg.2 h2)
        rw [map_neg] at h3
        rw [wordProd_append, AddMonoidHom.comp_apply]
        exact neg_nonpos.1 h3
      refine AddMonoidHom.ext fun μ => ?_
      have h3 := DFunLike.congr_fun h1 μ
      rw [wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h3
      rw [← C.wordProd_apply_reverse u (C.wordProd w μ), h3]
    have hl : w.length = u.length := hw.trans (hlen u hu).symm
    exact ⟨fun v hv => hl ▸ hu.1 v (hv.trans hwu), fun v hv => hl ▸ hu.2 v hv⟩
  · intro hw
    refine ⟨fun k hk => ?_, fun k hk hk' => ?_, by rw [List.length_map]; exact hlen w hw⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
      exact (e i).2
    · obtain ⟨v, hv, hvk⟩ := (isPos_iff_exists_nonneg e k).1 hk
      obtain ⟨v', hv', hvk'⟩ := (isPos_iff_exists_nonneg e _).1 hk'
      have h1 := vector_injective e (hvk'.trans (hg v k hvk).symm)
      have h2 : v' = 0 := le_antisymm (h1.trans_le (IsLongestWord.wordProd_nonpos C hw hv)) hv'
      exact P.ne_zero _ (by rw [← hvk', h2, map_zero])

/-- **Longest reduced sequences.** The longest reduced sequences for a base are the sequences of
simple roots that the longest reduced words of a Cartan datum with the same Cartan matrix give. -/
theorem isReducedWordOfLongest_iff (l : List ι) :
    b.IsReducedWordOfLongest l ↔ ∃ w, C.IsLongestWord w ∧ (w.map fun i => (e i : ι)) = l := by
  constructor
  · intro hl
    have h : (l.attach.map fun k : {k // k ∈ l} => e.symm ⟨k, hl.1 k k.2⟩).map
        (fun i => (e i : ι)) = l := by
      simp [Function.comp_def]
    exact ⟨_, (isReducedWordOfLongest_map_iff e he _).1 (h.symm ▸ hl), h⟩
  · rintro ⟨w, hw, rfl⟩
    exact (isReducedWordOfLongest_map_iff e he w).2 hw

end SharedLemmasB
