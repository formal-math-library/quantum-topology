import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Embedding

/-!
# The induction on the degree

In every degree the word vectors of `f` and of `V(λ)` are orthonormal or zero modulo `q`,
`P ↦ P v_λ` matches them, and `ẽ_i` sends each to a word vector or to zero modulo `q`.

For a word with first applied letter `j` the weight `n` that is `0` at `j` and `1` elsewhere
sends the word vector to a tensor with both factors of lower degree; this makes the Gram matrix
regular and zero-or-one modulo `q`, and then every `V(λ)` follows.

## Main statements

* `Canon.QuantumGroup.isCrystalDegree`
-/

noncomputable section

open scoped TensorProduct
open Finsupp (single)

namespace Canon

namespace NegativeHalf

variable {I : Type*} {D : CartanDatum I}

lemma wordWeight_apply_eq_zero {l : I} : ∀ {w : List I}, (∀ x ∈ w, x ≠ l) → wordWeight w l = 0
  | [], _ => by simp
  | x :: w, h => by
    rw [wordWeight_cons, Finsupp.add_apply,
      wordWeight_apply_eq_zero fun y hy => h y (List.mem_cons_of_mem _ hy),
      Finsupp.single_eq_of_ne (Ne.symm (h x List.mem_cons_self)), add_zero]

lemma eq_of_mem_of_wordWeight_eq {j : I} {r : ℕ} : ∀ {w : List I}, wordWeight w ≤ single j r →
    ∀ x ∈ w, x = j
  | [], _, x, hx => by simp at hx
  | y :: w, h, x, hx => by
    rw [wordWeight_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · by_contra hne
      have := h x
      simp [hne] at this
    · exact eq_of_mem_of_wordWeight_eq (le_add_self.trans h) x hx

lemma wordWeight_replicate (j : I) : ∀ r, wordWeight (List.replicate r j) = single j r
  | 0 => by simp
  | r + 1 => by
    rw [List.replicate_succ, wordWeight_cons, wordWeight_replicate j r, ← Finsupp.single_add,
      add_comm]

lemma eq_replicate_of_wordWeight {j : I} {r : ℕ} {w : List I} (hw : wordWeight w = single j r) :
    w = List.replicate r j := by
  have hj := eq_of_mem_of_wordWeight_eq hw.le
  have h : w = List.replicate w.length j := List.eq_replicate_iff.2 ⟨rfl, hj⟩
  rw [h, wordWeight_replicate] at hw
  rw [h, Finsupp.single_injective j hw]

end NegativeHalf

namespace CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {L : Submodule regularAtZero M}

/-- A one-member family of norm congruent to one is orthonormal modulo `q`. -/
lemma isOrthonormalModQ_of_subsingleton {ι : Type*} [Subsingleton ι] {x : ι → M}
    (hL : Submodule.span regularAtZero (Set.range x) = L)
    (h : ∀ a, IsSmall (B (x a) (x a) - 1)) : IsOrthonormalModQ B L x where
  span_eq := hL
  zeroOrOne a b := Subsingleton.elim a b ▸ .inr (h a)
  null a ha := absurd ha (not_isSmall_of_sub_one (h a))
  congr a b _ := by simp [Subsingleton.elim a b]

/-- Congruent vectors pair congruently with congruent vectors. -/
lemma isSmall_bilin_sub (hreg : ∀ s ∈ L, ∀ t ∈ L, B s t ∈ regularAtZero) {s s' t t' : M}
    (hs : s - s' ∈ qMul L) (hs' : s' ∈ L) (ht : t - t' ∈ qMul L) (ht' : t ∈ L) :
    IsSmall (B s t - B s' t') := by
  have h1 : IsSmall (B (s - s') t) := by
    have := hreg _ hs _ ht'
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this
  have h2 : IsSmall (B s' (t - t')) := by
    have := hreg _ hs' _ ht
    rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul] at this
  convert h1.add h2 using 1
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- A vector congruent to zero pairs into multiples of `q`. -/
lemma isSmall_bilin_of_mem_qMul (hreg : ∀ s ∈ L, ∀ t ∈ L, B s t ∈ regularAtZero) {s t : M}
    (hs : s ∈ qMul L) (ht : t ∈ L) : IsSmall (B s t) := by
  simpa using isSmall_bilin_sub hreg (s' := 0) (t' := t) (by simpa using hs) L.zero_mem
    (by simp) ht

end CrystalLattice

namespace QuantumGroup

open CrystalLattice BosonTensor
open NegativeHalf (wordWeight)

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {η : I →₀ ℕ}

lemma range_wordVector (η : I →₀ ℕ) :
    Submodule.span regularAtZero (Set.range fun w : {w : List I // wordWeight w = η} =>
      NegativeHalf.wordVector D w.1) = NegativeHalf.latticePart D η :=
  congrArg (Submodule.span regularAtZero)
    (Set.ext fun _ => ⟨fun ⟨⟨w, hw⟩, e⟩ => ⟨w, hw, e⟩, fun ⟨w, hw, e⟩ => ⟨⟨w, hw⟩, e⟩⟩)

lemma range_wordVector_module (η : I →₀ ℕ) :
    Submodule.span regularAtZero (Set.range fun w : {w : List I // wordWeight w = η} =>
      wordVector D n w.1) = latticePart D n η :=
  congrArg (Submodule.span regularAtZero)
    (Set.ext fun _ => ⟨fun ⟨⟨w, hw⟩, e⟩ => ⟨w, hw, e⟩, fun ⟨w, hw, e⟩ => ⟨⟨w, hw⟩, e⟩⟩)

lemma proj_mem (h : ∀ μ < η, IsCrystalDegree D μ) {x : NegativeHalf D}
    (hx : x ∈ NegativeHalf.latticePart D η) :
    projHighestWeight D n x ∈ latticePart D n η := by
  rw [← leftComponent_embed]
  exact leftComponent_mem (embed_mem (fun μ hμ => (h μ hμ).toIsLatticeDegree) hx)

lemma proj_mem_qMul (h : ∀ μ < η, IsCrystalDegree D μ) {x : NegativeHalf D}
    (hx : x ∈ qMul (NegativeHalf.latticePart D η)) :
    projHighestWeight D n x ∈ qMul (latticePart D n η) := by
  rw [mem_qMul, ← map_smul]
  exact proj_mem h hx

/-! ### The weight that is zero at one vertex -/

/-- The weight that is `0` at `j` and `1` at every other index. -/
def offVertex (j : I) : I → ℕ :=
  open scoped Classical in fun l => if l = j then 0 else 1

lemma offVertex_self (j : I) : offVertex j j = 0 := by simp [offVertex]

lemma offVertex_ne {j l : I} (h : l ≠ j) : offVertex j l = 1 := by simp [offVertex, h]

/-- For a word with first applied letter `j` and a weight that vanishes at `j` only, the tensor
of word vectors congruent to the image keeps a nontrivial second factor, and keeps `v_λ` as first
factor only while all letters are `j`. -/
lemma embed_wordVector_middle {j : I} (hj : n j = 0) (hpos : ∀ l, l ≠ j → 0 < n l) :
    ∀ (w : List I), (∀ μ < wordWeight (w ++ [j]), IsCrystalDegree D μ) →
    embed (highestWeightVector D n) (NegativeHalf.wordVector D (w ++ [j])) ∈
        qMul (tensorLattice D n (wordWeight (w ++ [j]))) ∨
      ∃ v u, wordWeight v + wordWeight u = wordWeight (w ++ [j]) ∧ u ≠ [] ∧
        (v = [] → ∀ x ∈ u, x = j) ∧
        embed (highestWeightVector D n) (NegativeHalf.wordVector D (w ++ [j])) -
            wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈
          qMul (tensorLattice D n (wordWeight (w ++ [j])))
  | [], _ => by
    refine .inr ⟨[], [j], by simp, by simp, by simp, ?_⟩
    rw [List.nil_append, NegativeHalf.wordVector_cons, embed_kashiwaraF,
      NegativeHalf.wordVector_nil, embed_one, kashiwaraF_highestWeightVector_tmul hj]
    simp
  | i :: w, h => by
    rw [List.cons_append] at h ⊢
    have hlt := NegativeHalf.wordWeight_lt_cons i (w ++ [j])
    have hl : ∀ μ ≤ wordWeight (w ++ [j]), IsLatticeDegree D μ :=
      fun μ hμ => (h μ (hμ.trans_lt hlt)).toIsLatticeDegree
    have hη := (NegativeHalf.wordWeight_cons i (w ++ [j])).symm
    rw [NegativeHalf.wordVector_cons, embed_kashiwaraF]
    rcases embed_wordVector_middle hj hpos w fun μ hμ => h μ (hμ.trans hlt) with
      h0 | ⟨v, u, hvu, hu, hv, h1⟩
    · exact .inl (kashiwaraF_mem_qMul_tensorLattice hη hl h0)
    have h2 := kashiwaraF_mem_qMul_tensorLattice hη hl h1
    rw [map_sub] at h2
    have hd : ∀ μ ≤ wordWeight v + wordWeight u, IsCrystalDegree D μ :=
      fun μ hμ => h μ ((hμ.trans hvu.le).trans_lt hlt)
    rcases eq_or_ne v [] with rfl | hv0
    · rcases eq_or_ne i j with rfl | hij
      · refine .inr ⟨[], i :: u, ?_, List.cons_ne_nil _ _, fun _ => ?_, ?_⟩
        · rw [NegativeHalf.wordWeight_cons, add_left_comm, hvu, hη]
        · simpa using hv rfl
        · rw [wordVector_nil, kashiwaraF_highestWeightVector_tmul hj] at h2
          simpa using h2
      · refine .inr ⟨[i], u, ?_, hu, fun e => absurd e (List.cons_ne_nil _ _), ?_⟩
        · rw [NegativeHalf.wordWeight_cons, add_assoc, hvu, hη]
        have hk : degreeWeight D n (0 : I →₀ ℕ) i = n i := by simp [degreeWeight]
        have hez : NegativeHalf.skewDerivation i (NegativeHalf.wordVector D u) = 0 :=
          NegativeHalf.skewDerivation_eq_zero_of_apply_eq_zero i
            (NegativeHalf.wordWeight_apply_eq_zero fun x hx => (hv rfl x hx).symm ▸ Ne.symm hij)
            (NegativeHalf.wordVector_mem_weightSpace u)
        have hvu' : single i 1 + wordWeight u = wordWeight (i :: (w ++ [j])) := by
          rw [← hη, ← hvu, NegativeHalf.wordWeight_nil, zero_add]
        have h3 := kashiwaraF_pureString_congr (a := 0) (b := 0)
          (E_smul_highestWeightVector i) (by simpa using wordVector_mem_latticePart D n [])
          hez (NegativeHalf.wordVector_mem_latticePart D u) hk (Nat.zero_le _)
          (η := wordWeight (i :: (w ++ [j]))) (by simpa using hvu')
        rw [if_pos (by simpa using hpos i hij)] at h3
        have e1 : wordVector D n [i] =
            (dividedF i 1 : QuantumGroup D.rootLattice qVar) • highestWeightVector D n := by
          rw [wordVector_cons, wordVector_nil]
          simpa [dividedF_zero_smul] using kashiwaraF_dividedF_smul_of_killed
            (highestWeightVector_mem_degreeSpace (D := D) (n := n))
            (E_smul_highestWeightVector i) 0
        rw [e1]
        simpa [pureString, dividedF_zero_smul] using add_mem h2 h3
    rcases kashiwaraF_wordTensor_congr (n := n) i v u hd (η := wordWeight (i :: (w ++ [j])))
      (by rw [hvu]; exact hη) with h3 | h3 | h3
    · exact .inl (by simpa using add_mem h2 h3)
    · refine .inr ⟨i :: v, u, ?_, hu, fun e => absurd e (List.cons_ne_nil _ _), ?_⟩
      · rw [NegativeHalf.wordWeight_cons, add_assoc, hvu, hη]
      · simpa using add_mem h2 h3
    · refine .inr ⟨v, i :: u, ?_, List.cons_ne_nil _ _, fun e => absurd e hv0, ?_⟩
      · rw [NegativeHalf.wordWeight_cons, add_left_comm, hvu, hη]
      · simpa using add_mem h2 h3

/-- A word of a degree not supported at one index is carried, for a suitable weight, to a
tensor of word vectors of lower degrees. -/
lemma exists_middle (h : ∀ μ < η, IsCrystalDegree D μ) (hη : η ≠ 0)
    (hs : ∀ j r, η ≠ single j r)
    {w : List I} (hw : wordWeight w = η) : ∃ n : I → ℕ,
      embed (highestWeightVector D n) (NegativeHalf.wordVector D w) ∈
          qMul (tensorLattice D n η) ∨
        ∃ v u, wordWeight v + wordWeight u = η ∧ v ≠ [] ∧ u ≠ [] ∧
          embed (highestWeightVector D n) (NegativeHalf.wordVector D w) -
              wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈
            qMul (tensorLattice D n η) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', j, rfl⟩
  · exact absurd hw.symm (by simpa using hη)
  rw [List.concat_eq_append] at hw ⊢
  refine ⟨offVertex j, ?_⟩
  rcases embed_wordVector_middle (n := offVertex j) (offVertex_self j)
      (fun l hl => by simp [offVertex_ne hl]) w' (hw ▸ h) with h0 | ⟨v, u, hvu, hu, hv, h1⟩
  · exact .inl (hw ▸ h0)
  refine .inr ⟨v, u, hvu.trans hw, fun e => ?_, hu, hw ▸ h1⟩
  refine hs j (wordWeight u j) ?_
  rw [← hw, ← hvu, e, NegativeHalf.wordWeight_nil, zero_add]
  ext l
  rcases eq_or_ne l j with rfl | hl
  · simp
  · rw [Finsupp.single_eq_of_ne hl, NegativeHalf.wordWeight_apply_eq_zero fun x hx => ?_]
    rw [hv e x hx]
    exact hl.symm

/-! ### The Gram matrix -/

/-- A bound on the form of `f` bounds the polarisations. -/
lemma polarisation_mul_mem (h : ∀ μ < η, IsCrystalDegree D μ) (hη : η ≠ 0) {c : RatFunc ℚ}
    (hc : c ∈ regularAtZero)
    (hG : ∀ x ∈ NegativeHalf.latticePart D η, ∀ y ∈ NegativeHalf.latticePart D η,
      c * NegativeHalf.form D x y ∈ regularAtZero) :
    ∀ x ∈ latticePart D n η, ∀ y ∈ latticePart D n η,
      c * polarisation D n x y ∈ regularAtZero := by
  intro x' hx' y' hy'
  obtain ⟨x, hx, rfl⟩ := latticePart_le_map h hx'
  obtain ⟨y, hy, rfl⟩ := latticePart_le_map h hy'
  have hl : ∀ μ < η, IsLatticeDegree D μ := fun μ hμ => (h μ hμ).toIsLatticeDegree
  have h1 := bosonForm_sub_extremes_mem (n := n) hl hη (embed_mem hl hx) (embed_mem hl hy)
  rw [bosonForm_embed, leftComponent_embed, leftComponent_embed,
    rightComponent_embed (NegativeHalf.latticePart_le η hx),
    rightComponent_embed (NegativeHalf.latticePart_le η hy), zpow_natCast,
    Units.val_pow_eq_pow_val, coe_qVar] at h1
  have h2 := hG x hx y hy
  have hX := X_pow_mem_regularAtZero (degreePairing D n η)
  change c * polarisation D n (projHighestWeight D n x) (projHighestWeight D n y) ∈ _
  convert sub_mem (sub_mem h2 (mul_mem (mul_mem hX hX) h2)) (mul_mem hc h1) using 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A bound on the form of `f` bounds the forms on the tensor lattices. -/
lemma bosonForm_mul_mem (h : ∀ μ < η, IsCrystalDegree D μ) (hη : η ≠ 0) {c : RatFunc ℚ}
    (hc : c ∈ regularAtZero)
    (hG : ∀ x ∈ NegativeHalf.latticePart D η, ∀ y ∈ NegativeHalf.latticePart D η,
      c * NegativeHalf.form D x y ∈ regularAtZero) :
    ∀ s ∈ tensorLattice D n η, ∀ t ∈ tensorLattice D n η,
      c * bosonForm D n s t ∈ regularAtZero := fun s hs t ht => by
  have h1 := bosonForm_sub_extremes_mem (n := n) (fun μ hμ => (h μ hμ).toIsLatticeDegree) hη hs ht
  convert add_mem (add_mem (mul_mem hc h1)
    (polarisation_mul_mem h hη hc hG _ (leftComponent_mem hs) _ (leftComponent_mem ht)))
    (hG _ (rightComponent_mem hs) _ (rightComponent_mem ht)) using 1
  ring

lemma form_mul_mem_of_words {c : RatFunc ℚ}
    (hG : ∀ a b : {w : List I // wordWeight w = η},
      c * NegativeHalf.form D (NegativeHalf.wordVector D a.1) (NegativeHalf.wordVector D b.1) ∈
        regularAtZero) :
    ∀ x ∈ NegativeHalf.latticePart D η, ∀ y ∈ NegativeHalf.latticePart D η,
      c * NegativeHalf.form D x y ∈ regularAtZero := fun x hx y hy => by
  rw [← range_wordVector] at hx hy
  exact bilin_mem_of_mem_span (B := c • NegativeHalf.form D) hG hx hy

/-- The Gram matrix of the word vectors is regular. -/
lemma form_wordVector_mem (h : ∀ μ < η, IsCrystalDegree D μ) (hs : ∀ j r, η ≠ single j r)
    (hη : η ≠ 0) (a b : {w : List I // wordWeight w = η}) :
    NegativeHalf.form D (NegativeHalf.wordVector D a.1) (NegativeHalf.wordVector D b.1) ∈
      regularAtZero := by
  have hl : ∀ μ < η, IsLatticeDegree D μ := fun μ hμ => (h μ hμ).toIsLatticeDegree
  suffices key : ∀ N : ℕ, (∀ a b : {w : List I // wordWeight w = η}, RatFunc.X ^ N *
      NegativeHalf.form D (NegativeHalf.wordVector D a.1) (NegativeHalf.wordVector D b.1) ∈
        regularAtZero) → ∀ a b : {w : List I // wordWeight w = η},
      NegativeHalf.form D (NegativeHalf.wordVector D a.1) (NegativeHalf.wordVector D b.1) ∈
        regularAtZero by
    have := Fintype.ofFinite {w : List I // wordWeight w = η}
    choose m hm using fun p : {w : List I // wordWeight w = η} × {w : List I // wordWeight w = η} =>
      exists_X_pow_mul_mem
        (NegativeHalf.form D (NegativeHalf.wordVector D p.1.1) (NegativeHalf.wordVector D p.2.1))
    refine key (Finset.univ.sup m) (fun a b => ?_) a b
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) (Finset.mem_univ (a, b)))
    rw [hd, add_comm, pow_add, mul_assoc]
    exact mul_mem (X_pow_mem_regularAtZero d) (hm (a, b))
  intro N
  induction N with
  | zero => exact fun hN a b => by simpa using hN a b
  | succ N ih =>
    refine fun hN => ih fun a b => ?_
    obtain ⟨n, ha⟩ := exists_middle h hη hs a.2
    have hT := bosonForm_mul_mem (n := n) h hη (X_pow_mem_regularAtZero (N + 1))
      (form_mul_mem_of_words hN)
    have hb := embed_mem (n := n) hl (b.2 ▸ NegativeHalf.wordVector_mem_latticePart D b.1)
    rw [← bosonForm_embed (n := n)]
    have hq : ∀ d ∈ qMul (tensorLattice D n η), RatFunc.X ^ N *
        bosonForm D n d (embed (highestWeightVector D n) (NegativeHalf.wordVector D b.1)) ∈
          regularAtZero := fun d hd => by
      have := hT _ hd _ hb
      rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_succ, mul_assoc,
        ← mul_assoc RatFunc.X, mul_inv_cancel₀ RatFunc.X_ne_zero, one_mul] at this
    rcases ha with ha | ⟨v, u, hvu, hv, hu, ha⟩
    · exact hq _ ha
    rw [← sub_add_cancel (embed (highestWeightVector D n) (NegativeHalf.wordVector D a.1))
      (wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u), map_add, LinearMap.add_apply,
      mul_add]
    refine add_mem (hq _ ha) (mul_mem (X_pow_mem_regularAtZero N) ?_)
    have h1 := bosonForm_sub_extremes_mem (n := n) hl hη
      (tmul_mem_tensorLattice hvu (wordVector_mem_latticePart D n v)
        (NegativeHalf.wordVector_mem_latticePart D u)) hb
    simpa [augmentation_wordVector hu, polarisation_highestWeightVector_wordVector hv] using h1

/-! ### Lattice degrees -/

lemma wordWeight_left_lt {v u : List I} (h : wordWeight v + wordWeight u = η) (hu : u ≠ []) :
    wordWeight v < η :=
  h ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 (NegativeHalf.wordWeight_ne_zero hu))

lemma wordWeight_right_lt {v u : List I} (h : wordWeight v + wordWeight u = η) (hv : v ≠ []) :
    wordWeight u < η :=
  h ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 (NegativeHalf.wordWeight_ne_zero hv))

/-- The word vectors of `f` in a degree are orthonormal or zero modulo `q`. -/
lemma isOrthonormalModQ_of_lower (h : ∀ μ < η, IsCrystalDegree D μ) :
    IsOrthonormalModQ (NegativeHalf.form D) (NegativeHalf.latticePart D η)
      fun w : {w : List I // wordWeight w = η} => NegativeHalf.wordVector D w.1 := by
  by_cases hη : η = 0
  · subst hη
    have : Subsingleton {w : List I // wordWeight w = 0} := ⟨fun a b => Subtype.ext <| by
      rw [show a.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e a.2,
        show b.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e b.2]⟩
    refine isOrthonormalModQ_of_subsingleton (range_wordVector 0) fun a => ?_
    rw [show a.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e a.2]
    simp
  by_cases hs : ∃ j r, η = single j r
  · obtain ⟨j, r, rfl⟩ := hs
    have : Subsingleton {w : List I // wordWeight w = single j r} := ⟨fun a b => Subtype.ext <| by
      rw [NegativeHalf.eq_replicate_of_wordWeight a.2,
        NegativeHalf.eq_replicate_of_wordWeight b.2]⟩
    refine isOrthonormalModQ_of_subsingleton (range_wordVector _) fun a => ?_
    rw [NegativeHalf.eq_replicate_of_wordWeight a.2, NegativeHalf.wordVector_replicate]
    exact NegativeHalf.isSmall_dividedNorm_sub_one j r
  push Not at hs
  have hl : ∀ μ < η, IsLatticeDegree D μ := fun μ hμ => (h μ hμ).toIsLatticeDegree
  have hG : ∀ x ∈ NegativeHalf.latticePart D η, ∀ y ∈ NegativeHalf.latticePart D η,
      1 * NegativeHalf.form D x y ∈ regularAtZero :=
    form_mul_mem_of_words fun a b => by simpa using form_wordVector_mem h hs hη a b
  have key : ∀ a b : {w : List I // wordWeight w = η},
      IsSmall (NegativeHalf.form D (NegativeHalf.wordVector D a.1)
          (NegativeHalf.wordVector D b.1)) ∧
          (a = b → NegativeHalf.wordVector D a.1 ∈ qMul (NegativeHalf.latticePart D η)) ∨
        IsSmall (NegativeHalf.form D (NegativeHalf.wordVector D a.1)
          (NegativeHalf.wordVector D b.1) - 1) ∧
          NegativeHalf.wordVector D a.1 - NegativeHalf.wordVector D b.1 ∈
            qMul (NegativeHalf.latticePart D η) := by
    intro a b
    obtain ⟨n, ha⟩ := exists_middle h hη hs a.2
    have hT : ∀ s ∈ tensorLattice D n η, ∀ t ∈ tensorLattice D n η,
        bosonForm D n s t ∈ regularAtZero := fun s hs' t ht' => by
      simpa using bosonForm_mul_mem h hη (one_mem _) hG s hs' t ht'
    have ha' := embed_mem (n := n) hl (a.2 ▸ NegativeHalf.wordVector_mem_latticePart D a.1)
    have hb' := embed_mem (n := n) hl (b.2 ▸ NegativeHalf.wordVector_mem_latticePart D b.1)
    simp only [← bosonForm_embed (n := n) (NegativeHalf.wordVector D a.1)]
    rcases ha with ha | ⟨v, u, hvu, hv, hu, ha⟩
    · exact .inl ⟨isSmall_bilin_of_mem_qMul hT ha hb', fun _ => mem_qMul_of_embed h ha⟩
    have ht : wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈ tensorLattice D n η :=
      tmul_mem_tensorLattice hvu (wordVector_mem_latticePart D n v)
        (NegativeHalf.wordVector_mem_latticePart D u)
    have hv₀ := hl _ (wordWeight_left_lt hvu hu)
    have hu₀ := hl _ (wordWeight_right_lt hvu hv)
    by_cases hab : a = b
    · subst hab
      have hcongr := isSmall_bilin_sub hT ha ht ha ha'
      rcases bosonForm_wordTensor (n := n) (v' := v) (w' := u) hv₀ hu₀ hvu with h0 | ⟨h1, -⟩
      · refine .inl ⟨by simpa using hcongr.add h0, fun _ => mem_qMul_of_embed (n := n) h ?_⟩
        simpa using add_mem ha (wordTensor_mem_qMul hv₀ hu₀ hvu h0)
      · exact .inr ⟨by simpa using hcongr.add h1, by simp⟩
    rcases embed_wordVector_congr (n := n) b.1 (b.2.symm ▸ h) with hb | ⟨v', u', -, hb⟩
    · rw [b.2] at hb
      exact .inl ⟨by rw [bosonForm_comm]; exact isSmall_bilin_of_mem_qMul hT hb ha',
        fun e => absurd e hab⟩
    rw [b.2] at hb
    have hcongr := isSmall_bilin_sub hT ha ht hb hb'
    rcases bosonForm_wordTensor (n := n) (v' := v') (w' := u') hv₀ hu₀ hvu with h0 | ⟨h1, hc⟩
    · exact .inl ⟨by simpa using hcongr.add h0, fun e => absurd e hab⟩
    · refine .inr ⟨by simpa using hcongr.add h1, mem_qMul_of_embed h (n := n) ?_⟩
      rw [map_sub]
      convert sub_mem (add_mem ha hc) hb using 1
      abel
  exact ⟨range_wordVector η, fun a b => (key a b).imp And.left And.left,
    fun a ha => (key a a).elim (fun h1 => h1.2 rfl)
      fun h1 => absurd ha (not_isSmall_of_sub_one h1.1),
    fun a b hab => (key a b).elim (fun h1 => absurd h1.1 (not_isSmall_of_sub_one hab)) And.right⟩

/-- A word vector of `V(λ)` is a multiple of `q`, or the image in `V(λ) ⊗ f` of its word is
congruent to its tensor with `1`. -/
lemma wordVector_congr_left (w : List I) (h : ∀ μ < wordWeight w, IsCrystalDegree D μ) :
    wordVector D n w ∈ qMul (latticePart D n (wordWeight w)) ∨
      embed (highestWeightVector D n) (NegativeHalf.wordVector D w) -
          wordVector D n w ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) ∈
        qMul (tensorLattice D n (wordWeight w)) := by
  have hp := proj_wordVector_sub_mem (n := n) w h
  rcases embed_wordVector_congr (n := n) w h with h0 | ⟨v, u, hvu, h1⟩
  · have h2 := leftComponent_mem_qMul h0
    rw [leftComponent_embed] at h2
    exact .inl (by simpa using sub_mem h2 hp)
  have h2 := leftComponent_mem_qMul h1
  rw [map_sub, leftComponent_embed, leftComponent_tmul] at h2
  rcases eq_or_ne u [] with rfl | hu
  · rw [NegativeHalf.wordVector_nil, map_one, one_smul] at h2
    refine .inr ?_
    have h3 := tmul_mem_qMul_tensorLattice_left (η := wordWeight w) (ν' := 0) (add_zero _)
      (sub_mem h2 hp) (y := (1 : NegativeHalf D)) (Submodule.subset_span ⟨[], by simp, rfl⟩)
    rw [sub_sub_sub_cancel_left, TensorProduct.sub_tmul] at h3
    simpa [neg_sub] using sub_mem h1 h3
  · rw [augmentation_wordVector hu, zero_smul, sub_zero] at h2
    exact .inl (by simpa using sub_mem h2 hp)

lemma isLatticeDegree_of_lower (h : ∀ μ < η, IsCrystalDegree D μ) : IsLatticeDegree D η := by
  have hf := isOrthonormalModQ_of_lower h
  refine ⟨hf, fun n => ?_⟩
  by_cases hη : η = 0
  · subst hη
    have : Subsingleton {w : List I // wordWeight w = 0} := ⟨fun a b => Subtype.ext <| by
      rw [show a.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e a.2,
        show b.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e b.2]⟩
    refine isOrthonormalModQ_of_subsingleton (range_wordVector_module 0) fun a => ?_
    rw [show a.1 = [] by by_contra e; exact NegativeHalf.wordWeight_ne_zero e a.2]
    simp
  have hpol : ∀ x ∈ latticePart D n η, ∀ y ∈ latticePart D n η,
      polarisation D n x y ∈ regularAtZero := fun x hx y hy => by
    simpa using polarisation_mul_mem h hη (one_mem _)
      (fun x hx y hy => by simpa using hf.bilin_mem hx hy) x hx y hy
  have hT : ∀ s ∈ tensorLattice D n η, ∀ t ∈ tensorLattice D n η,
      bosonForm D n s t ∈ regularAtZero := fun s hs t ht => by
    simpa using bosonForm_mul_mem h hη (one_mem _)
      (fun x hx y hy => by simpa using hf.bilin_mem hx hy) s hs t ht
  have hmem : ∀ a : {w : List I // wordWeight w = η}, wordVector D n a.1 ∈ latticePart D n η :=
    fun ⟨w, hw⟩ => by subst hw; exact wordVector_mem_latticePart D n w
  have hleft : ∀ a : {w : List I // wordWeight w = η}, wordVector D n a.1 ∈
        qMul (latticePart D n η) ∨
      embed (highestWeightVector D n) (NegativeHalf.wordVector D a.1) -
        wordVector D n a.1 ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) ∈ qMul (tensorLattice D n η) :=
    fun ⟨w, hw⟩ => by subst hw; exact wordVector_congr_left w h
  have key : ∀ a b : {w : List I // wordWeight w = η},
      IsSmall (polarisation D n (wordVector D n a.1) (wordVector D n b.1)) ∧
          (a = b → wordVector D n a.1 ∈ qMul (latticePart D n η)) ∨
        IsSmall (polarisation D n (wordVector D n a.1) (wordVector D n b.1) - 1) ∧
          wordVector D n a.1 - wordVector D n b.1 ∈ qMul (latticePart D n η) := by
    intro a b
    rcases hleft a with ha | ha
    · exact .inl ⟨isSmall_bilin_of_mem_qMul hpol ha (hmem b), fun _ => ha⟩
    rcases hleft b with hb | hb
    · exact .inl ⟨by rw [polarisation_comm]; exact isSmall_bilin_of_mem_qMul hpol hb (hmem a),
        fun e => e ▸ hb⟩
    have hone : ∀ c : {w : List I // wordWeight w = η},
        wordVector D n c.1 ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) ∈ tensorLattice D n η := fun c =>
      tmul_mem_tensorLattice (ν' := 0) (add_zero η) (hmem c)
        (Submodule.subset_span ⟨[], by simp, rfl⟩)
    have hcongr := isSmall_bilin_sub hT ha (hone a) hb
      (embed_mem (fun μ hμ => (h μ hμ).toIsLatticeDegree)
        (hf.mem b))
    rw [bosonForm_embed, bosonForm_tmul, NegativeHalf.form_one_one, one_mul] at hcongr
    have hred : ∀ c : {w : List I // wordWeight w = η},
        projHighestWeight D n (NegativeHalf.wordVector D c.1) - wordVector D n c.1 ∈
          qMul (latticePart D n η) := fun ⟨w, hw⟩ => by
      subst hw
      exact proj_wordVector_sub_mem w h
    rcases hf.zeroOrOne a b with h0 | h1
    · refine .inl ⟨by simpa using h0.sub hcongr, ?_⟩
      rintro rfl
      simpa using sub_mem (proj_mem_qMul (n := n) h (hf.null a h0)) (hred a)
    · refine .inr ⟨by convert h1.sub hcongr using 1; ring, ?_⟩
      have h2 := proj_mem_qMul (n := n) h (hf.congr a b h1)
      rw [map_sub] at h2
      convert add_mem (sub_mem h2 (hred a)) (hred b) using 1
      abel
  exact ⟨range_wordVector_module η, fun a b => (key a b).imp And.left And.left,
    fun a ha => (key a a).elim (fun h1 => h1.2 rfl)
      fun h1 => absurd ha (not_isSmall_of_sub_one h1.1),
    fun a b hab => (key a b).elim (fun h1 => absurd h1.1 (not_isSmall_of_sub_one hab)) And.right⟩

/-! ### The operators `ẽ` -/

variable {i : I} {ν : I →₀ ℕ}

/-- A lattice vector whose image is congruent to a tensor of word vectors is congruent to a word
vector or to zero. -/
lemma exists_word_of_embed_congr (h : ∀ μ ≤ ν, IsCrystalDegree D μ) {y : NegativeHalf D}
    (hy : y ∈ NegativeHalf.latticePart D ν) {v u : List I}
    (hvu : wordWeight v + wordWeight u = ν)
    (hc : embed (highestWeightVector D n) y -
        wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈
      qMul (tensorLattice D n ν)) :
    y ∈ qMul (NegativeHalf.latticePart D ν) ∨ ∃ c, wordWeight c = ν ∧
      y - NegativeHalf.wordVector D c ∈ qMul (NegativeHalf.latticePart D ν) := by
  have hν := (h ν le_rfl).orthonormal
  have hl : ∀ μ ≤ ν, IsLatticeDegree D μ := fun μ hμ => (h μ hμ).toIsLatticeDegree
  refine or_iff_not_imp_left.2 fun hy0 => ?_
  obtain ⟨⟨c, hc'⟩, hns⟩ : ∃ c : {w : List I // wordWeight w = ν},
      ¬IsSmall (NegativeHalf.form D y (NegativeHalf.wordVector D c.1)) := by
    by_contra! hall
    refine hy0 (hν.mem_qMul_of_isSmall
      ((h ν le_rfl).mem_span (NegativeHalf.latticePart_le ν hy)) ?_)
    suffices key : ∀ x ∈ NegativeHalf.latticePart D ν, IsSmall (NegativeHalf.form D y x) from
      key y hy
    intro x hx
    rw [← range_wordVector] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hall a
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
    | smul r a _ ha =>
      rw [show r • a = (r : RatFunc ℚ) • a from rfl, map_smul]
      exact IsSmall.mul_left r.2 ha
  refine ⟨c, hc', ?_⟩
  have hlt : ∀ μ < ν, IsCrystalDegree D μ := fun μ hμ => h μ hμ.le
  have hT : ∀ s ∈ tensorLattice D n ν, ∀ t ∈ tensorLattice D n ν,
      bosonForm D n s t ∈ regularAtZero := fun s hs t ht => by
    rcases eq_or_ne ν 0 with h0 | h0
    · rw [tensorLattice, ← Subtype.range_coe (s := {t | ∃ v w : List I,
        wordWeight v + wordWeight w = ν ∧
          wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w = t})] at hs ht
      refine bilin_mem_of_mem_span ?_ hs ht
      rintro ⟨_, v, w, hvw, rfl⟩ ⟨_, v', w', -, rfl⟩
      exact (bosonForm_wordTensor (hl _ (hvw ▸ le_self_add)) (hl _ (hvw ▸ le_add_self)) rfl).elim
        IsSmall.mem fun h1 => mem_of_sub_one h1.1
    · simpa using bosonForm_mul_mem hlt h0 (one_mem _)
        (fun x hx y hy => by simpa using hν.bilin_mem hx hy) s hs t ht
  have ht : wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D u ∈ tensorLattice D n ν :=
    tmul_mem_tensorLattice hvu (wordVector_mem_latticePart D n v)
      (NegativeHalf.wordVector_mem_latticePart D u)
  have hcm := embed_mem (n := n) (fun μ hμ => hl μ hμ.le)
    (hc' ▸ NegativeHalf.wordVector_mem_latticePart D c)
  rcases embed_wordVector_congr (n := n) c (hc'.symm ▸ hlt) with hb | ⟨v', u', -, hb⟩
  · refine absurd ?_ hns
    rw [hc'] at hb
    rw [← bosonForm_embed (n := n), bosonForm_comm]
    exact isSmall_bilin_of_mem_qMul hT hb (embed_mem (fun μ hμ => hl μ hμ.le) hy)
  rw [hc'] at hb
  rcases bosonForm_wordTensor (n := n) (v' := v') (w' := u') (hl _ (hvu ▸ le_self_add))
    (hl _ (hvu ▸ le_add_self)) hvu with h0 | ⟨-, hc2⟩
  · refine absurd ?_ hns
    rw [← bosonForm_embed (n := n)]
    simpa using (isSmall_bilin_sub hT hc ht hb hcm).add h0
  · refine mem_qMul_of_embed (n := n) hlt ?_
    rw [map_sub]
    convert sub_mem (add_mem hc hc2) hb using 1
    abel

/-- `ẽ` of a word vector of `f` is congruent to a word vector or to zero. -/
lemma kashiwaraE_wordVector_congr (h : ∀ μ < η, IsCrystalDegree D μ)
    (hl : ∀ μ ≤ η, IsLatticeDegree D μ) (hν : single i 1 + ν = η) {w : List I}
    (hw : wordWeight w = η) :
    NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
        qMul (NegativeHalf.latticePart D ν) ∨
      ∃ c, wordWeight c = ν ∧ NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) -
        NegativeHalf.wordVector D c ∈ qMul (NegativeHalf.latticePart D ν) := by
  have hνlt : ν < η := hν ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))
  have hη : η ≠ 0 := fun e => absurd (e ▸ hνlt) not_lt_zero
  by_cases hs : ∃ j r, η = single j r
  · obtain ⟨j, r, rfl⟩ := hs
    have hij : i = j := by
      by_contra hne
      simpa [hne] using DFunLike.congr_fun hν i
    subst hij
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 :=
      ⟨r - 1, by have := DFunLike.congr_fun hν i; simp at this; omega⟩
    refine .inr ⟨List.replicate r i, ?_, ?_⟩
    · rw [NegativeHalf.wordWeight_replicate]
      exact add_left_cancel (a := single i 1) (by rw [hν, ← Finsupp.single_add, add_comm])
    · have h1 := NegativeHalf.kashiwaraE_dividedPower_mul
        (NegativeHalf.skewDerivation_one (D := D) i) r
      rw [mul_one, mul_one] at h1
      rw [NegativeHalf.eq_replicate_of_wordWeight hw, NegativeHalf.wordVector_replicate,
        NegativeHalf.wordVector_replicate, h1, sub_self]
      exact zero_mem _
  push Not at hs
  obtain ⟨n, hn | ⟨v, u, hvu, hv, hu, hn⟩⟩ := exists_middle h hη hs hw
  · exact .inl (kashiwaraE_mem_qMul (by rwa [hν]) (by rw [hν]; exact mem_qMul_of_embed h hn))
  have h1 := kashiwaraE_mem_qMul_tensorLattice hν hl hn
  rw [map_sub, ← embed_kashiwaraE] at h1
  have hy : NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
      NegativeHalf.latticePart D ν :=
    kashiwaraE_mem_latticePart (by rwa [hν])
      (by rw [hν, ← hw]; exact NegativeHalf.wordVector_mem_latticePart D w)
  rcases kashiwaraE_wordTensor_congr (n := n) i v u
      (fun μ hμ => h μ (hμ.trans_lt (wordWeight_left_lt hvu hu)))
      (fun μ hμ => h μ (hμ.trans_lt (wordWeight_right_lt hvu hv))) (hvu.symm ▸ hl)
      (hν.trans hvu.symm) with h2 | ⟨v', u', hvu', h2⟩
  · exact .inl (mem_qMul_of_embed (fun μ hμ => h μ (hμ.trans hνlt))
      (by simpa using add_mem h1 h2))
  · exact exists_word_of_embed_congr (fun μ hμ => h μ (hμ.trans_lt hνlt)) hy hvu'
      (by simpa using add_mem h1 h2)

/-- `ẽ` on tensors with `1` is `ẽ` of the first factor modulo `q`. -/
lemma kashiwaraE_tmul_one_congr (hl : ∀ μ ≤ η, IsLatticeDegree D μ) (hν : single i 1 + ν = η)
    {x : HighestWeightModule D n} (hx : x ∈ latticePart D n η) :
    BosonTensor.kashiwaraE D n i (x ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D)) -
        (highestWeightModule_isIntegrable D n).kashiwaraE i x ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) ∈
      qMul (tensorLattice D n ν) := by
  subst hν
  obtain ⟨c, hc⟩ := exists_isString i (latticePart_le D n _ hx)
  have hm := (hc.mem_latticePart hl hx).1
  rw [hc.kashiwaraE.sum_eq]
  conv in (BosonTensor.kashiwaraE D n i) _ => rw [hc.sum_eq]
  rw [show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, Finset.sum_range_succ',
    TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_add, map_sum,
    dividedF_zero_smul,
    BosonTensor.kashiwaraE_eq_zero (z := c 0 ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D))
      (by simp [mul_smul, hc.killed 0]),
    add_zero, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m hmr => ?_
  rcases eq_or_ne (c (m + 1)) 0 with h0 | h0
  · simp [h0]
  have hle := hc.le_weight _ h0
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans hle)
  have hk' : m + 1 ≤ k := by exact_mod_cast hle.trans hk.le
  have h1 := kashiwaraE_pureString_congr (hc.killed (m + 1)) (hm (m + 1)) (μ' := 0)
    (z := (1 : NegativeHalf D)) (NegativeHalf.skewDerivation_one i)
    (Submodule.subset_span ⟨[], by simp, rfl⟩) hk hk' (b := 0) (N := m) (η := ν) rfl (by
      rw [add_zero, NegativeHalf.single_add_tsub_single_succ, add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (by simp at hmr; omega))])
  simpa [pureString, hk'] using h1

/-- `ẽ` of a word vector of `V(λ)` is congruent to a word vector or to zero. -/
lemma kashiwaraE_wordVector_congr_module (h : ∀ μ < η, IsCrystalDegree D μ)
    (hl : ∀ μ ≤ η, IsLatticeDegree D μ) (hν : single i 1 + ν = η) {w : List I}
    (hw : wordWeight w = η) :
    (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w) ∈
        qMul (latticePart D n ν) ∨
      ∃ c, wordWeight c = ν ∧ (highestWeightModule_isIntegrable D n).kashiwaraE i
        (wordVector D n w) - wordVector D n c ∈ qMul (latticePart D n ν) := by
  have hνlt : ν < η := hν ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))
  rcases wordVector_congr_left (n := n) w (hw.symm ▸ h) with h0 | h0
  · exact .inl (kashiwaraE_mem_qMul_module (by rwa [hν]) (by rwa [hν, ← hw]))
  rw [hw] at h0
  have h1 := kashiwaraE_mem_qMul_tensorLattice hν hl h0
  rw [map_sub, ← embed_kashiwaraE] at h1
  have h2 := leftComponent_mem_qMul
    (add_mem h1 (kashiwaraE_tmul_one_congr hl hν (hw ▸ wordVector_mem_latticePart D n w)))
  rw [sub_add_sub_cancel, map_sub, leftComponent_embed, leftComponent_tmul, map_one,
    one_smul] at h2
  rcases kashiwaraE_wordVector_congr h hl hν hw with h3 | ⟨c, hc, h3⟩
  · have h4 := proj_mem_qMul (n := n) (fun μ hμ => h μ (hμ.trans hνlt)) h3
    exact .inl (by simpa using sub_mem h4 h2)
  · refine .inr ⟨c, hc, ?_⟩
    have h4 := proj_mem_qMul (n := n) (fun μ hμ => h μ (hμ.trans hνlt)) h3
    rw [map_sub] at h4
    have h5 := hc ▸ proj_wordVector_sub_mem (n := n) c
      (fun μ hμ => h μ ((hc ▸ hμ : μ < ν).trans hνlt))
    convert add_mem (sub_mem h4 h2) h5 using 1
    abel

/-- In every degree the word vectors have the properties of the induction. -/
theorem isCrystalDegree (D : CartanDatum I) (η : I →₀ ℕ) : IsCrystalDegree D η := by
  induction η using WellFoundedLT.induction with
  | _ η ih =>
  have hl : ∀ μ ≤ η, IsLatticeDegree D μ := fun μ hμ =>
    hμ.lt_or_eq.elim (fun hlt => (ih μ hlt).toIsLatticeDegree)
      fun e => e ▸ isLatticeDegree_of_lower ih
  exact
    { hl η le_rfl with
      proj_sub := fun _ w hw => hw ▸ proj_wordVector_sub_mem w (hw.symm ▸ ih)
      kashiwaraE_mem := fun _ _ hν _ hw => kashiwaraE_wordVector_congr ih hl hν hw
      kashiwaraE_mem_module := fun _ _ _ hν _ hw =>
        kashiwaraE_wordVector_congr_module ih hl hν hw }

end QuantumGroup

end Canon

end
